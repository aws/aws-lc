# Algorithm support

To see what a build actually registered, ask it rather than this file:

```console
$ openssl list -digest-algorithms -provider awslc
```

## Asymmetric Ciphers (`OSSL_OP_ASYM_CIPHER`)

None yet.

## Ciphers (`OSSL_OP_CIPHER`)

| Family | Variants |
|---|---|
| AES | `AES-128-ECB`, `AES-192-ECB`, `AES-256-ECB`, `AES-128-CBC`, `AES-192-CBC`, `AES-256-CBC`, `AES-128-CTR`, `AES-192-CTR`, `AES-256-CTR` |

## Digests (`OSSL_OP_DIGEST`)

| Family | Variants |
|---|---|
| SHA-2 | `SHA2-224`, `SHA2-256`, `SHA2-384`, `SHA2-512`, `SHA2-512/224`, `SHA2-512/256` |

## Key Encapsulation Mechanisms (`OSSL_OP_KEM`)

| Family | Variants |
|---|---|
| ML-KEM | `ML-KEM-512`, `ML-KEM-768`, `ML-KEM-1024` |

## Key Derivation Functions (`OSSL_OP_KDF`)

None yet.

## Key Exchanges (`OSSL_OP_KEYEXCH`)

None yet.

## Key Managements (`OSSL_OP_KEYMGMT`)

| Family | Variants |
|---|---|
| ML-KEM | `ML-KEM-512`, `ML-KEM-768`, `ML-KEM-1024` |
| RSA | `RSA`, `RSA-PSS` |

## Message Authentication Codes (`OSSL_OP_MAC`)

None yet.

## Random Number Generators (`OSSL_OP_RAND`)

None yet.

The provider's `random_bytes` hook serves `RAND_bytes` and `RAND_priv_bytes` when configured.

## Signatures (`OSSL_OP_SIGNATURE`)

| Family | Variants |
|---|---|
| RSA | `RSA` |
