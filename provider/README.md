# aws-lc-provider

An OpenSSL [provider](https://docs.openssl.org/master/man7/provider/) that implements no
cryptography of its own. It answers OpenSSL's algorithm fetches by delegating each operation to
AWS-LC, so an application keeps calling the OpenSSL APIs while the cryptography underneath it
comes from AWS-LC, with no change to the application.

The algorithms it currently serves are listed in `ALGORITHM_SUPPORT.md`.

## Building

Start in the directory containing the AWS-LC checkout, not in the checkout itself:

```bash
# Build OpenSSL from source. It supplies the provider headers AWS-LC's tree
# does not carry. The minimum required OpenSSL version is 3.5.
git clone https://github.com/openssl/openssl.git
export OPENSSL_ROOT="${PWD}/openssl/install"
cd openssl
./config --prefix="${OPENSSL_ROOT}" --openssldir="${OPENSSL_ROOT}"
make && make install_sw

# Build AWS-LC and the provider. BUILD_SHARED_LIBS=ON is required. The provider uses
# shared libraries and the upstream OpenSSL build for header files and testing.
cd aws-lc
cmake -GNinja -Bbuild -DBUILD_SHARED_LIBS=ON \
  -DBUILD_AWSLC_PROVIDER=ON -DOPENSSL_ROOT_DIR="${OPENSSL_ROOT}"
ninja -C build

# Build with AWS-LC's distribution layout and ELF symbol versioning (Linux only)
cmake -GNinja -Bbuild -DCMAKE_BUILD_TYPE=Release \
  -DBUILD_SHARED_LIBS=ON -DENABLE_DIST_PKG=ON \
  -DENABLE_SYMBOL_VERSIONING=ON -DSYMBOL_VERSION_NAMESPACE=AWS_LC \
  -DBUILD_AWSLC_PROVIDER=ON -DOPENSSL_ROOT_DIR="${OPENSSL_ROOT}"
```

To build against the distribution's OpenSSL instead, install its development package (`openssl-devel`,
3.5 or later) and omit `OPENSSL_ROOT_DIR`. CMake finds it in the system paths.

The provider artifact is `build/provider/awslc.so` (`awslc.dylib` on macOS).

## FIPS

The provider maps OpenSSL's FIPS-facing provider interfaces onto AWS-LC's FIPS
build, self-tests, and service indicator. A deployment claiming FIPS compliance
must build and package the provider with an applicable FIPS build of AWS-LC and
satisfy the requirements of that validation:

```bash
# Building AWS-LC-FIPS with aws-lc-provider
cmake -GNinja -S . -Bbuild -DCMAKE_BUILD_TYPE=Release \
  -DFIPS=1 -DBUILD_SHARED_LIBS=ON -DENABLE_DIST_PKG=ON \
  -DENABLE_SYMBOL_VERSIONING=ON -DSYMBOL_VERSION_NAMESPACE=AWS_LC \
  -DBUILD_AWSLC_PROVIDER=ON -DOPENSSL_ROOT_DIR="${OPENSSL_ROOT}"
```

| Feature | Provider behavior |
|---|---|
| `fips=yes` algorithm property | Published only when the linked AWS-LC reports FIPS mode, on implementations of algorithms AWS-LC can approve. Approved-only fetches must include `fips=yes`. |
| `fips-indicator` operation parameter | Reports whether AWS-LC reports FIPS mode and approved the completed operation. Applications enforcing per-operation approval must read it after each operation. |
| Indicator callback | When AWS-LC reports FIPS mode, invokes OpenSSL's configured indicator callback if an operation is not approved. If the callback vetoes the result, the provider clears the output and returns an error. |
| Key generation progress callback | Runs inside AWS-LC's key generation, where AWS-LC's service indicator does not record other operations. Do not call other functionality from a progress callback and expect `fips-indicator` or the indicator callback to report it correctly. |
| Provider `status` parameter | Reports one after successful provider initialization. AWS-LC terminates the process if a FIPS self-test puts the module into a failure state. |
| `OSSL_PROVIDER_self_test()` | Runs AWS-LC's known-answer self-tests through `BORINGSSL_self_test()`. In FIPS builds a failure terminates the process; otherwise the result is propagated. |
| Provider `buildinfo` parameter | Reports the linked AWS-LC version string, including AWS-LC's FIPS build identity when applicable. |

## Testing

There are two test binaries for `aws-lc-provider`, one per side of the split.

`awslc_provider_test` is the interesting one, and where nearly all coverage belongs. It links
OpenSSL's libcrypto, drives the public EVP API, and reaches AWS-LC only through the module the loader
dlopens, which is exactly the arrangement a consumer has.

`awslc_provider_backend_test` links AWS-LC and no OpenSSL, and calls the backend wrappers directly.
It exists for the guarantees the backend adds on top of AWS-LC that the EVP API cannot reach. Anything
testable through EVP belongs in the frontend binary instead.

```bash
# Frontend, through the OpenSSL EVP and provider APIs
./build/provider/awslc_provider_test

# Backend, against the AWS-LC layer directly
./build/provider/awslc_provider_backend_test
```

## Using the provider

### Installing the module

The module links AWS-LC's libcrypto rather than containing it, so installing it means installing
both. This needs `ENABLE_DIST_PKG` which supplies the suffixed soname and
`ENABLE_SYMBOL_VERSIONING` for the `AWS_LC_1.0` version node, which together keep the module's AWS-LC
references off OpenSSL's libcrypto. Linux only; elsewhere, run out of the build tree.

```bash
# Determine where your openssl searches for providers.
MODULES_DIR="$("${OPENSSL_ROOT}/bin/openssl" version -m | sed 's/^MODULESDIR: //; s/"//g')"

# Install AWS-LC and the module, then put AWS-LC's library directory on the loader path.
export AWSLC_ROOT="${PWD}/build/install"
cmake -GNinja -Bbuild -DCMAKE_BUILD_TYPE=Release \
  -DBUILD_SHARED_LIBS=ON -DENABLE_DIST_PKG=ON \
  -DENABLE_SYMBOL_VERSIONING=ON -DSYMBOL_VERSION_NAMESPACE=AWS_LC \
  -DBUILD_AWSLC_PROVIDER=ON -DOPENSSL_ROOT_DIR="${OPENSSL_ROOT}" \
  -DAWSLC_PROVIDER_MODULESDIR="${MODULES_DIR}" \
  -DCMAKE_INSTALL_PREFIX="${AWSLC_ROOT}"
ninja -C build install
export LD_LIBRARY_PATH="${AWSLC_ROOT}/lib64:${AWSLC_ROOT}/lib${LD_LIBRARY_PATH:+:${LD_LIBRARY_PATH}}"
```

OpenSSL loads a provider by bare name from its modules directory, appending the platform's suffix.
`AWSLC_PROVIDER_MODULESDIR` is where the install puts the module. It defaults to `${CMAKE_INSTALL_LIBDIR}/ossl-modules`.

`LD_LIBRARY_PATH` has to be set for whatever process loads the provider, not just for the install.
Check what the module resolves to:

```console
$ ldd "${MODULES_DIR}/awslc.so" | grep crypto
	libcrypto-awslc.so.1 => /path/to/aws-lc/build/install/lib64/libcrypto-awslc.so.1 (0x...)
```

`libcrypto.so.3` there means the module is bound to OpenSSL rather than AWS-LC.

### Activating it by config file

The file to edit is `openssl.cnf` in the directory `openssl version -d` reports.

Providers are only loaded if the top of the file routes into a provider section, which stock
`openssl.cnf` already does with `openssl_conf = openssl_init`. Under that:

```ini
[openssl_init]
# `random` must come before `providers`. In the other order, OpenSSL deactivates awslc.
random = random_sect
providers = provider_sect
alg_section = evp_properties

# Selects AWS-LC's DRBG for RAND_bytes and RAND_priv_bytes.
[random_sect]
random_provider = awslc

[provider_sect]
awslc = awslc_sect
default = default_sect

[awslc_sect]
activate = 1

[default_sect]
activate = 1

# Leading `?` makes this a preference: fetches AWS-LC cannot serve fall through.
[evp_properties]
default_properties = ?provider=awslc
```

With that in place, an implicit fetch reaches AWS-LC with no flags and no source change:

```console
$ openssl list -providers
Providers:
  awslc
    name: AWS-LC Provider
    version: 0.1.0
    status: active
  default
    name: OpenSSL Default Provider
    ...
```

### Activating it programmatically

For a test or an application that manages its own library context:

```c
OSSL_LIB_CTX *libctx = OSSL_LIB_CTX_new();
OSSL_PROVIDER_set_default_search_path(libctx, "/path/to/build/provider");
OSSL_PROVIDER *awslc = OSSL_PROVIDER_load(libctx, "awslc");
OSSL_PROVIDER_load(libctx, "default");        /* the fallback leg */
RAND_set1_random_provider(libctx, awslc);     /* RAND from AWS-LC's DRBG */

// Use `"provider=awslc"` without the `?` to require this specific provider
EVP_MD *md = EVP_MD_fetch(libctx, "SHA2-256", "provider=awslc");
```

### Asserting that AWS-LC is what served the operation

To verify which provider served an operation:

```c
EVP_MD *md = EVP_MD_fetch(libctx, "SHA2-256", "?provider=awslc");
const char *served_by = OSSL_PROVIDER_get0_name(EVP_MD_get0_provider(md));

if (strcmp(served_by, "awslc") != 0) {
  /* AWS-LC did not serve this. Fail, or log, per your policy. */
}
```

## Source layout

OpenSSL's and AWS-LC's headers cannot coexist in one translation unit: both install as
`openssl/*.h`, and they define the same type names incompatibly. The provider is therefore split,
with each side compiled against only one of the two.

The directory structure states which library each file may see, and separates what grows with the
algorithm count from what does not.

| Path | Sees | Contents |
|---|---|---|
| `boundary.h`, `boundary/` | neither | The contract between the two sides, in plain C types only and includable by either. Operation-wide shapes in `<operation>.h`, one family's entry points in `operations/<family>.h`. |
| `frontend/` | OpenSSL | Private to the OpenSSL side, with headers next to the sources they pair with. The provider entry point, the algorithm registry, and provider-wide services. |
| `frontend/operations/` | OpenSSL | One family's dispatch tables in `<family>.h`. |
| `frontend/operations/<operation>/` | OpenSSL | Operation-wide behavior and its header, and dispatch slots, one file per family. |
| `backend/` | AWS-LC | Private to the AWS-LC side, laid out the same way. Provider-wide AWS-LC bindings. |
| `backend/operations/<operation>/` | AWS-LC | The calls that actually compute, one file per family. |
| `test/frontend/` | OpenSSL | Main test suite, driven through the OpenSSL provider interface. |
| `test/backend/` | AWS-LC | Tests that call `backend/` functions directly. |
