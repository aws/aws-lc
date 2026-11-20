#!/usr/bin/env bash
# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC

set -exuo pipefail

# -e: Exit on any failure
# -x: Print the command before running
# -u: Any variable that is not set will cause an error if used
# -o pipefail: Makes sure to exit a pipeline with a non-zero error code if any command in the pipeline exists with a
#              non-zero error code.

# Device Farm project to designate Device Farm runs. The two device pools defined below should also belong to this project.
AWSLC_DEVICEFARM_PROJECT='arn:aws:devicefarm:us-west-2:620771051181:project:d1e78543-a776-49c5-9452-9a2b3448b728'
# Device pool arn for FIPS.
AWSLC_FIPS_DEVICEFARM_DEVICE_POOL='arn:aws:devicefarm:us-west-2:620771051181:devicepool:d1e78543-a776-49c5-9452-9a2b3448b728/4726586b-cdbc-4dc0-98a5-38e7448e3691'
# Device pool arn for non-FIPS.
AWSLC_NON_FIPS_DEVICEFARM_DEVICE_POOL='arn:aws:devicefarm:us-west-2:620771051181:devicepool:d1e78543-a776-49c5-9452-9a2b3448b728/4e72604c-86eb-41b6-9383-7797c04328b4'

###########################
# Main and related helper #
###########################

function script_helper() {
  cat <<EOF
This script helps compile AWSLCAndroidTestRunner and kick off the device farm python script with the arguments needed.

Options:
    --help                          Displays this help menu
    --test-name						          Name of current test.
    --devicefarm-project-arn         The Device Farm project's ARN (legacy CodeBuild default).
    --devicefarm-device-pool-arn     The device pool's ARN.
    --devicefarm-project-name        Look up a project by name instead of using an ARN.
    --devicefarm-device-pool-name    Look up a pool by name within the selected project.
    --fips                          If we're compiling for FIPS or not. Will always compile for the FIPS, shared, release build.
    --release                       If we're compiling for Release or Debug.
    --shared                        If we're compiling for Shared or Static.
    --max-wait-minutes               Run wait budget; includes uploads for run-job. Default: 60.
    --resumable                     If the run has not finished after --max-wait-minutes, leave it running and
                                    exit successfully so that 'devicefarm_job.py wait' can resume it later.
    --action                        Required. The value can be:
                                       'build': compiles APKs with the modern GHA toolchain.
                                       'run-job': runs those APKs in named Device Farm resources by default.
                                       'start-job': legacy build and synchronous run with ARN defaults.
EOF
}

function export_global_variables() {
  # If these variables are not set or empty, defaults are exported, but the |main-apk| and |test-apk| must be set.
  if [[ -z "${ANDROID_TEST_NAME+x}" || -z "${ANDROID_TEST_NAME}" ]]; then
    export ANDROID_TEST_NAME='AWS-LC Android Test'
  fi
  if [[ -z "${DEVICEFARM_PROJECT:-}" && -z "${DEVICEFARM_PROJECT_NAME:-}" ]]; then
    if [[ "${ACTION}" = run-job ]]; then
      export DEVICEFARM_PROJECT_NAME='aws-lc-ci'
    else
      export DEVICEFARM_PROJECT=$AWSLC_DEVICEFARM_PROJECT
    fi
  fi
  if [[ -z "${FIPS+x}" || -z "${FIPS}" ]]; then
    export FIPS=false
  fi
  if [[ -z "${RELEASE+x}" || -z "${RELEASE}" ]]; then
    export RELEASE=false
  fi
  if [[ -z "${SHARED+x}" || -z "${SHARED}" ]]; then
    export SHARED=false
  fi
  if [[ -z "${DEVICEFARM_DEVICE_POOL:-}" && -z "${DEVICEFARM_DEVICE_POOL_NAME:-}" ]]; then
    if [[ "${ACTION}" = run-job ]]; then
      if [[ "${FIPS}" = true ]]; then
        export DEVICEFARM_DEVICE_POOL_NAME='android-fips'
      else
        export DEVICEFARM_DEVICE_POOL_NAME='android'
      fi
    elif [[ "${FIPS}" = true ]]; then
      export DEVICEFARM_DEVICE_POOL=$AWSLC_FIPS_DEVICEFARM_DEVICE_POOL
    else
      export DEVICEFARM_DEVICE_POOL=$AWSLC_NON_FIPS_DEVICEFARM_DEVICE_POOL
    fi
  fi
  if [[ -z "${AWS_REGION+x}" || -z "${AWS_REGION}" ]]; then
    export AWS_REGION='us-west-2'
  fi
  if [[ -z "${MAX_WAIT_MINUTES+x}" || -z "${MAX_WAIT_MINUTES}" ]]; then
    export MAX_WAIT_MINUTES=60
  fi
  if [[ -z "${RESUMABLE+x}" || -z "${RESUMABLE}" ]]; then
    export RESUMABLE=false
  fi
}

function export_apk_paths() {
  # |ANDROID_APK| and |ANDROID_TEST_APK| are apk names corresponding to the settings in the test runner gradle file.
  local apk_location='android/AWSLCAndroidTestRunner/app/build/outputs/apk'
  local apk_name
  if [[ "${FIPS}" = true ]]; then
    apk_name='awslc_fips'
  elif [[ "${RELEASE}" = true ]]; then
    if [[ "${SHARED}" = true ]]; then
      apk_name='awslc_shared_rel'
    else
      apk_name='awslc_static_rel'
    fi
  else
    if [[ "${SHARED}" = true ]]; then
      apk_name='awslc_shared_dbg'
    else
      apk_name='awslc_static_dbg'
    fi
  fi
  export ANDROID_APK="${apk_location}/debug/${apk_name}.apk"
  export ANDROID_TEST_APK="${apk_location}/androidTest/debug/${apk_name}-androidTest.apk"
}

function compile_for_android() {
  # The split GHA build uses the modern image; legacy start-job keeps its existing toolchain.
  local gradle=./gradlew
  if [[ "${ACTION}" = build ]]; then
    gradle=./gradlew-modern
  fi
  # The working directory of this script should be `tests/ci`.
  # AWSLCAndroidTestRunner should be at `tests/ci/android/AWSLCAndroidTestRunner`.
  pushd android/AWSLCAndroidTestRunner
  if [[ "${FIPS}" = true ]]; then
    if [[ "${SHARED}" = true ]]; then
      # FIPS (Release Shared)
      "${gradle}" assembleDebug assembleAndroidTest -PFIPS -PShared --offline
    else
      # FIPS (Release Static), go dependencies need to be copied from AWS-LC.
      mkdir app/src/main/cpp/util
      cp -r ../../../../util/godeps.go app/src/main/cpp/util/godeps.go
      cp -r ../../../../go.mod app/src/main/cpp/go.mod
      cp -r ../../../../go.sum app/src/main/cpp/go.sum
      "${gradle}" assembleDebug assembleAndroidTest -PFIPS --offline
    fi
  else
    if [[ "${RELEASE}" = true ]]; then
      if [[ "${SHARED}" = true ]]; then
        # Release Shared
        "${gradle}" assembleDebug assembleAndroidTest -PRelease -PShared --offline
      else
        # Release Static
        "${gradle}" assembleDebug assembleAndroidTest -PRelease --offline
      fi
    else
      if [[ "${SHARED}" = true ]]; then
        # Debug Shared
        "${gradle}" assembleDebug assembleAndroidTest -PShared --offline
      else
        # Debug Static
        "${gradle}" assembleDebug assembleAndroidTest --offline
      fi
    fi
  fi
  popd
}

function run_devicefarm_job() {
  export_apk_paths
  local args=(start --max-wait-minutes "${MAX_WAIT_MINUTES}")
  if [[ "${ACTION}" = start-job ]]; then
    args+=(--legacy-timeouts)
  fi
  if [[ "${RESUMABLE}" = true ]]; then
    args+=(--resumable)
  fi
  python3 -u ./devicefarm_job.py "${args[@]}"
}

function main() {
  # parse arguments.
  while [[ $# -gt 0 ]]; do
    case ${1} in
    --help)
      script_helper
      exit 0
      ;;
    --test-name)
      export ANDROID_TEST_NAME="${2}"
      shift
      ;;
    --devicefarm-project-arn)
      export DEVICEFARM_PROJECT="${2}"
      unset DEVICEFARM_PROJECT_NAME
      shift
      ;;
    --devicefarm-device-pool-arn)
      export DEVICEFARM_DEVICE_POOL="${2}"
      unset DEVICEFARM_DEVICE_POOL_NAME
      shift
      ;;
    --devicefarm-project-name)
      export DEVICEFARM_PROJECT_NAME="${2}"
      unset DEVICEFARM_PROJECT
      shift
      ;;
    --devicefarm-device-pool-name)
      export DEVICEFARM_DEVICE_POOL_NAME="${2}"
      unset DEVICEFARM_DEVICE_POOL
      shift
      ;;
    --fips)
      export FIPS="${2}"
      shift
      ;;
    --release)
      export RELEASE="${2}"
      shift
      ;;
    --shared)
      export SHARED="${2}"
      shift
      ;;
    --max-wait-minutes)
      export MAX_WAIT_MINUTES="${2}"
      shift
      ;;
    --resumable)
      export RESUMABLE=true
      ;;
    --action)
      export ACTION="${2}"
      shift
      ;;
    *)
      echo "${1} is not supported."
      exit 1
      ;;
    esac
    # Check next option -- key/value.
    shift
  done

  # Make sure action is set.
  if [[ -z "${ACTION+x}" || -z "${ACTION}" ]]; then
    echo "--action is required input."
    exit 1
  fi

  # Export global variables, which provides the contexts needed by ci setup/destroy.
  export_global_variables

  # Execute the action.
  case ${ACTION} in
  build)
    compile_for_android
    ;;
  run-job)
    run_devicefarm_job
    ;;
  start-job)
    compile_for_android
    run_devicefarm_job
    ;;
  *)
    echo "--action is required. Use '--help' to see allowed actions."
    exit 1
    ;;
  esac
}

# Invoke main
main "$@"