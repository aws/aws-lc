# Android CI for AWS-LC
AWS-LC wants to ensure that our tests and build work correctly on Android. Insipred from the CRT Team's [`AWSCRTAndroidTestRunner`](https://github.com/awslabs/aws-c-common/tree/main/AWSCRTAndroidTestRunner), this mini Android test harness is intended to be used within our Android CI with AWS Device Farm. The tests will include `crypto_test`, `urandom_test` and `ssl_test`, referenced from regular test dimensions. This app can be tested with the docker image at `tests/ci/docker_images/linux-x86/ubuntu-20.04_android`.

Android CI cross-compiles AWS-LC using AWSLCAndroidTestRunner and the NDK in either legacy CodeBuild or GitHub Actions. The current cross-compilation types are `x86_64`,`armeabi-v7a`, `arm64-v8a` for non-FIPS and `arm64-v8a` for FIPS. CI then runs tests on real devices in AWS Device Farm using `tests/ci/kickoff_devicefarm_job.sh`, `boto3`, and the apk artifacts created.

## Build profiles
Run these commands from `tests/ci/android/AWSLCAndroidTestRunner`:

* Legacy CodeBuild (`ubuntu-20.04_android_latest`, JDK 8, Gradle 5.6.4): `./gradlew assembleDebug assembleAndroidTest --offline`
* GitHub Actions (`aws-lc/android:latest`, JDK 17, Gradle 7.6.4): `./gradlew-modern assembleDebug assembleAndroidTest --offline`

Both profiles build the same app and test APKs under `app/build/outputs/apk`. Add `-PRelease` for a native release build, `-PShared` for shared libraries, or `-PFIPS` for an ARM64 FIPS release build. Use separate checkouts or clean the build outputs before switching profiles.

The containers are for cross-compiling and packaging APKs, not running `connectedCheck` on an emulator or connected device. To build the legacy image locally, run this from the repository root and mount the checkout into the resulting container:

```sh
docker build -t ubuntu-20.04:android -f tests/ci/docker_images/linux-x86/ubuntu-20.04_android/Dockerfile tests/ci/docker_images
```

## CI entry points

Run `kickoff_devicefarm_job.sh` from `tests/ci`. `--action start-job` retains the legacy toolchain and ARN defaults. GitHub Actions uses `--action build` for the modern toolchain, then `--action run-job` to upload the APKs to the `aws-lc-ci` project and its `android` or `android-fips` pool. Explicit `--devicefarm-*-arn` or `--devicefarm-*-name` options override these defaults and the corresponding environment settings; explicit ARNs avoid list APIs.

The split run supports `--max-wait-minutes 50 --resumable`. While a run is pending, `devicefarm-run.json` records it for `python3 devicefarm_job.py wait` or `stop` with fresh credentials. Legacy `start-job` remains synchronous, with 30 minutes for each upload to process and a separate 60-minute run budget. HTTP uploads have a five-minute timeout in both modes.

Offline helper regressions require only Python's standard library and Bash; they do not contact AWS:

```sh
python3 -m unittest discover -s tests/ci -p 'test_*devicefarm*.py'
python3 -m unittest discover -s tests/ci -p 'test_android_ci_helpers.py'
```

Run these test commands from the repository root. The general CI sanity job also runs them.

## Local testing
Alternatively run `./gradlew cC` (or `./gradlew-modern cC` with the modern toolchain) to build both apks, then run the tests locally on a connected Android device/emulator right after. Add the `-PRelease` or `-PFIPS` as needed.\
Emulators are not easily configurable out of the box on Linux, and it would be better to run `./gradlew cC` on a connected Android phone or an emulator running on MacOS. It's also worth noting that accessing your connected Android phone from a docker container will require extra `adb` permission configurations. You could consider using the docker image to build the apks, `chown` on the build output files, and then running `./gradlew cC` to upload the apks on to your external device/emulator.

### Emulator
1. To set up an emulator on Mac OS X, go to https://developer.android.com/studio and download the latest version for Android Studio. Launch and install the dmg file, and the set up wizard should guide you through the setup. Once installed, you get the Welcome to Android Studio window, where you can configure and use SDK manager to install Android SDKs and dependencies.
2. Android emulators are managed through a UI called AVD Manager, which can be accessed from Android Studio. Start the Android Studio app, then create a blank project.
3. Go to the Tools menu -> Android -> AVD Manager. If no emulator has been created you should click the "Create Virtual Device" button.
4. Select "Pixel 2" (or any of the newer preferred options), then select "x86" images and download R (API Level:30, ABI:x86_64, Android 11.0 (Google APIs)). Click through the rest of the virtual device set up and then "Finish". The newly created device should be launchable from the AVD Manager window.
5. Run `./gradlew cC` on `AWSLCAndroidTestRunner`, and the emulator will be automatically detected. Outputted debug logs from the emulator device can be seen from the log interface in any blank project created in Android Studio. You can also use `awslc-test` tag to filter through specific logs outputted from running `AWSLCAndroidTestRunner`.

## Setup Device Farm CI Resources
Although the Android CI's codebuild resources are integrated with our current CI infrastructure, it also relies on additional Device Farm resources to run the real device tests after cross-compiling within Codebuild. Using the cdk script action type `update-android-resources` will create the AWS Device Farm resources the CI needs. For steps on how to use the cdk script, refer to `tests/ci/cdk/README.md`.

The Device Farm resources that will be created are the project arn and the two device pool arns (FIPS/non-FIPS). These resources will always be the same for every CI run (unless deleted), while jobs and test run resources will be re-created in each Codebuild job. Running `update-android-resources` with the cdk script will create and print out the project arn and a pair of corresponding device pool arns (FIPS/non-FIPS). The `tests/ci/kickoff_devicefarm_job.sh` script can then be ran with `--devicefarm-project-arn` and `--devicefarm-device-pool-arn` specified with the created values. If we're updating our team account, change the `DEVICEFARM_PROJECT` and the `DEVICEFARM_DEVICE_POOL` variables to the new values.

The `update-android-resources` command currently uses `aws cli` to create the AWS Device Farm resources needed. The Device Farm resource creation should be moved to the `AwsLcAndroidCIStack` cdk command when `aws-cdk` exposes the cloud formation resources for Device Farm constructs. CDK feature request: https://github.com/aws/aws-cdk/issues/17893

## Known Issues
`AWSLCAndroidTestRunner` is built by building the `aws-lc` test executuables as shared objects to be ran inside the android app. This approach works for most cases, but devices that run OS versions of Android 10 have been known to fail with the FIPS version of `AWSLCAndroidTestRunner`. This is because Android 10 has an "Execute-only Memory (XOM) for AArch64 Binaries" restriction turned on in Android 10 kernels, which clashes with the `bcm.o` in FIPS trying to read test related files/memory during FIPS test executing. \
The provided way to get around this issue is to wrap memory segments in tests as read+execute by calling `mprotect()`, but this could be considered too much tedious work to support the Android 10 edge case when it's only an issue when trying to run test executables from our app. From Android's docs: "XOM is only supported in Android 10 and has been removed in Android 11 and kernel changes removing it have been backported to 4.9(Android common kernel), so the common kernel no longer supports XOM." Most of AWS Device Farm's Android 10 devices still have XOM on, which causes failures when we try to test against those devices.\
One day when all in the world is right and Github Actions/Codebuild supports a MacOSX M1 instance to test upon, we can consider accessing an `armv8` Android emulator via `adb` to run our Android tests. We would have more control over the system images and the support is already there with `util/run_android_tests.go`.

Resources:
* https://source.android.com/devices/tech/debug/execute-only-memory#refactoring
* https://developer.android.com/about/versions/10/behavior-changes-all#xom-binaries
