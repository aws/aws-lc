# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC

import hashlib
import os
import platform
from collections.abc import Iterator
from contextlib import contextmanager
from functools import cache
from pathlib import Path

import docker
from pydantic import BaseModel
from strands.sandbox.docker import DockerSandbox

from .git import Git
from .target import IntegrationTarget

_RUNNER_TIMEOUT = 3600
_CONTAINER_AWSLC = Path("/aws-lc")
_CONTAINER_SRC = Path("/autofix-src")


class JobResult(BaseModel):
    target: str
    image: str
    exit_code: int
    log: Path


class ReplayResult(BaseModel):
    jobs: list[JobResult]

    @property
    def passed(self) -> bool:
        return bool(self.jobs) and all(job.exit_code == 0 for job in self.jobs)


class Sandbox:
    """Give the harness separate methods to set up, run, and check the fix for one failed integration target."""

    def __init__(self, root: Path, target: IntegrationTarget, registry: str, failing: set[str]):
        """Clone aws-lc and the downstream repos at their failing commits, and set what the agent may edit.

        Raise ValueError if this machine's arch has no failed job, since a replay of no jobs would pass.
        """
        self.jobs = target.on(platform.machine())
        if not self.jobs:
            raise ValueError(f"{target.dir_name} has no failed CI job on {platform.machine()}")

        self.root = root.resolve()
        self.target = target
        self.images = f"{registry}/aws-lc"
        self.docker = docker.from_env()

        self.awslc = Git.clone(target.awslc, self.root / "aws-lc")
        self.src = self.root / "src"
        for repo in target.repos:
            Git.clone(repo, self.src / repo.name)
        self.git_repos = {"aws-lc", *(f"src/{repo.name}" for repo in target.repos)}
        self.other_versions = [other for other in target.other_versions(self.awslc.path)
                               if other.dir_name not in failing]

        patch_dirs = target.patch_dirs(self.awslc.path)
        for patch_dir in patch_dirs:
            (self.awslc.path / patch_dir).mkdir(exist_ok=True)
        self.editable = [*patch_dirs, target.runner]

        self.replay_logs = self.root / "out" / "replay-logs"
        self.replay_logs.mkdir(parents=True)

    @contextmanager
    def agent_container(self) -> Iterator[DockerSandbox]:
        """Start an idle container for the agent's tools to run in, and remove it on exit.

        Everything is read-only except the editable paths. The container has no network and no Linux capabilities.
        """
        container = self.docker.containers.run(
            f"{self.images}/{self.jobs[0].image}",
            ["sleep", "infinity"],
            working_dir=str(self.root),
            volumes=[
                f"{self.root}:{self.root}:ro",
                *(f"{self.awslc.path / path}:{self.awslc.path / path}:rw" for path in self.editable),
            ],
            network_mode="none",
            user=f"{os.getuid()}:{os.getgid()}",
            cap_drop=["ALL"],
            security_opt=["no-new-privileges"],
            detach=True,
        )
        try:
            yield DockerSandbox(container.name)
        finally:
            container.remove(force=True)

    @cache
    def replay(self, diff: str) -> ReplayResult:
        """Rerun the failed CI jobs, then the other versions' jobs, on a fresh aws-lc copy with the diff applied."""
        copy = self.awslc.copy(self.root)
        copy.apply(diff)
        logs = self.replay_logs / hashlib.sha256(diff.encode()).hexdigest()[:12]
        logs.mkdir()
        runs = [(self.target, env) for env in self.jobs] + [
            (other, env) for other in self.other_versions for env in other.on(platform.machine())]
        results = []

        try:
            for index, (target, env) in enumerate(runs):
                git_env = Git.config_env({"safe.directory": "*"} | {
                    f"url.file://{_CONTAINER_SRC / repo.name}.insteadOf": repo.url for repo in target.repos
                })
                container = self.docker.containers.run(
                    f"{self.images}/{env.image}",
                    ["bash", "-c", target.script(env)],
                    working_dir=str(_CONTAINER_AWSLC),
                    volumes=[
                        f"{copy.path}:{_CONTAINER_AWSLC}:rw",
                        *(f"{copy.path / path}:{_CONTAINER_AWSLC / path}:ro" for path in [".git", *self.editable]),
                        f"{self.src}:{_CONTAINER_SRC}:ro",
                    ],
                    network_mode="bridge",
                    environment=env.env_vars | git_env | {"VERBOSE": "1", "CTEST_OUTPUT_ON_FAILURE": "1"},
                    sysctls={"net.ipv6.conf.all.disable_ipv6": "0"} if env.ipv6 else {},
                    security_opt=["no-new-privileges"],
                    init=True,
                    detach=True,
                )
                try:
                    exit_code = container.wait(timeout=_RUNNER_TIMEOUT)["StatusCode"]
                    log = logs / f"{index}-{target.dir_name}.log"
                    log.write_bytes(container.logs())
                    results.append(JobResult(target=target.dir_name, image=env.image, exit_code=exit_code, log=log))
                finally:
                    container.remove(force=True)
                if exit_code != 0 and target is self.target:
                    break
        finally:
            # Delete the copy from the container.
            self.docker.containers.run(
                f"{self.images}/{self.jobs[0].image}",
                ["find", str(_CONTAINER_AWSLC), "-mindepth", "1", "-delete"],
                volumes=[f"{copy.path}:{_CONTAINER_AWSLC}:rw"],
                network_mode="none",
                remove=True,
            )
            copy.path.rmdir()
        return ReplayResult(jobs=results)
