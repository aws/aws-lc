# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC

import json
import os
import sys
from pathlib import Path

from .git import Repo
from .harness import Harness

match sys.argv[1:]:
    case ["recognize", reports]:
        awslc = Repo(f"https://github.com/{os.environ['GITHUB_REPOSITORY']}.git", os.environ["AWSLC_SHA"])
        print(json.dumps(Harness.recognize(Path(reports), awslc)))
    case ["reason"]:
        failing = set(os.environ["FAILING_TARGETS"].split())
        replay = Harness.from_env().reason(os.environ["ECR_REGISTRY"], failing)
        sys.exit(0 if replay.passed else 1)
    case ["review"]:
        sys.exit(not Harness.from_env().review().safe)
    case _:
        sys.exit("usage: python -m autofix recognize REPORTS | reason | review")
