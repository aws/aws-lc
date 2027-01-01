# OpenSSL Tools for AWS-LC
*Files expected to change*

Current status:
* Contains initial implementation for OpenSSL x509, rsa, and md5 tools
  * x509 options: -in -out, -req, -signkey, -modulus, -days, -dates,
    -checkend, -noout (x509.cc)
  * rsa options include `-in`, `-out`, `-noout`, `-modulus`, and `-passin` (rsa.cc)
  * md5 options: N/A (md5.cc)
* Unit, integration, and OpenSSL comparison tests (x509_test.cc, rsa_test.cc, md5_test.cc)
  * OpenSSL comparison tests require environment variables for both AWS-LC ("AWSLC_TOOL_PATH") and OpenSSL ("OPENSSL_TOOL_PATH") tools
  * Tests that connect to a live, remote host (s_client_integration_test.cc) are built into the `integration_test` executable, not `tool_openssl_test`


## Notable differences from OpenSSL

### ca

`ca` can act as a CA that signs CSRs, not only self-sign. The signing key comes from `-keyfile` (otherwise the config `private_key`) and the signing certificate from `-cert` (otherwise the config `certificate`), and the two must correspond. `-subj` overrides the subject of the issued certificate. The CA certificate may be supplied as either a plain `CERTIFICATE` or a `TRUSTED CERTIFICATE` PEM block.

`-revoke <cert>` marks an existing entry revoked in the index database, and `-gencrl` writes a CRL covering the revoked entries. `-crldays` sets the CRL's next-update interval (falling back to the config `default_crl_days`) and is required for `-gencrl`; it must be a non-negative integer. `-in`, `-revoke`, and `-gencrl` are mutually exclusive in a single invocation.

Unlike OpenSSL, `-revoke` fails when the certificate is not already in the index database; OpenSSL instead adds the certificate to the database and then revokes it. The certificate's subject name must also match the index entry sharing its serial number, so an unrelated certificate with a colliding serial is rejected.

The certificate validity period is taken from the config `default_days`, falling back to `days`, unless `-enddate` is given. The `<index>.attr` sidecar is optional: when it is absent, `unique_subject` defaults to `yes`, as in OpenSSL.

### verify

`-CAfile` and `-CApath` may be used independently or together; an explicit path replaces the default for that source, and `-no-CAfile`/`-no-CApath` disable the corresponding default (but not an explicit path). Defaults honor `SSL_CERT_FILE` and `SSL_CERT_DIR`. CA directories must be indexed by subject hash, as produced by `openssl rehash`.

`-purpose` checks certificate key usage/EKU and, for purposes with a corresponding trust type (such as `sslserver` and `sslclient`), the auxiliary trust/reject attributes in `TRUSTED CERTIFICATE` PEM trust anchors. `-purpose any` retains the default trust check rather than selecting a purpose-specific trust type.

Exit status follows OpenSSL: 1 for option or trust store setup errors (including a `-CApath` that is not a directory), 2 when any input certificate fails to load or verify. `-verbose` is accepted and has no effect.

### ocsp

`ocsp` is file-based only and has two modes. In request mode, `-reqout` writes a DER-encoded OCSP request for the certificate named by `-cert` under its issuer `-issuer`. In responder mode, `-respout` reads a request from `-reqin`, determines each certificate's status from the CA index database (`-index`) for certificates issued under `-CA`, signs the response with `-rsigner`/`-rkey`, and writes it DER-encoded; `-ndays` sets the next-update interval.

Differences from OpenSSL: there is no HTTP responder (`-port`) and no outgoing request over a URL or host — input and output are files only. The client does not add a nonce, and the responder neither verifies request signatures nor prints responses. Responses are signed with SHA-256. A revoked entry reports the reason stored in its index field (`date,reason`), defaulting to `unspecified` when the index carries none, since AWS-LC's `OCSP_basic_add1_status` requires a concrete reason code. An expired (`E`) index entry is reported as `good`, whereas OpenSSL's responder emits no response for such entries. For a revoked entry, the reason's argument — the `invalidityDate` for `keyTime`/`CAkeyTime` or the `holdInstructionCode` for `holdInstruction` — is not attached as a singleExtension, unlike OpenSSL.

### smime

`smime` supports three bounded forms:

- `-encrypt -binary -aes256 -outform DER -in <input> -out <output>` with one PEM recipient certificate produces RSA-recipient PKCS#7 EnvelopedData encrypted with AES-256-CBC.
- `-sign -signer <certificate> -inkey <private-key>` reads content from stdin and writes a detached `multipart/signed` S/MIME message to stdout. Text is canonicalized to CRLF and signed with SHA-256. The signer certificate and the `contentType`, `signingTime`, `messageDigest`, and `SMIMECapabilities` authenticated attributes are included.
- `-verify -certfile <certificates> -nointern -noverify` reads detached `multipart/signed` S/MIME from stdin and writes the content to stdout only after its signature verifies against a certificate in `-certfile`.

Signing advertises only the AES-256-CBC, AES-192-CBC, and AES-128-CBC capabilities implemented by AWS-LC, rather than OpenSSL 1.1.1's legacy DES and RC2 capabilities. Encrypted private keys are rejected rather than prompting because the bounded signing form does not support `-passin`.

Verification accepts one SHA-256 signer, `application/pkcs7-signature` and the legacy `application/x-pkcs7-signature`, requires strict base64 and complete DER input, and rejects malformed or duplicate MIME headers and parts. Input is limited to 20 MiB, extracted content to 16 MiB, and signature DER to 1 MiB.

Decryption, opaque signed messages, certificate-chain verification, other encryption or signing forms, and repeated options are not implemented.

### x509

`-subject` prints names in modern OpenSSL's `CN=value` form (no spaces around `=`). `-nameopt oneline` restores the previous `CN = value` form.

`-nameopt` accepts only the case-insensitive presets `compat`, `oneline`, `RFC2253`, and `multiline`, not OpenSSL's comma-separated individual flags. When given, it also governs the Issuer/Subject lines of `-text`; otherwise `-text` output is unchanged. `compat` uses `X509_NAME_oneline`, which does not mark multi-valued RDNs with `+`; use `RFC2253` when that distinction matters.

`-serial` prints the certificate serial number as `serial=<HEX>`.

`-addtrust <use>` adds a trusted purpose (such as `clientAuth` or `serverAuth`) and `-trustout` writes the certificate as a `TRUSTED CERTIFICATE` PEM block. As in OpenSSL, `-addtrust` implies `-trustout`, so it emits the trusted form on its own. The trusted form is produced only for PEM output; with `-outform DER`, `-trustout` is ignored and a plain certificate is written, matching OpenSSL. `-CA` accepts both ordinary and trusted PEM certificates, so trusted output can be reused as a CA for signing. The complementary `-addreject`, `-setalias`, `-clrtrust`, and `-clrreject` options are not implemented.

The digest used for `-signkey`/`-CA` signing and `-fingerprint` is selectable with `-md5`, `-ripemd160`, `-sha1`, `-sha224`, `-sha256`, `-sha384`, or `-sha512`, matching the set exposed by `req`. An explicit digest flag governs both signing and `-fingerprint`. With no digest flag, signing defaults to SHA-256 and `-fingerprint` defaults to SHA-1, matching OpenSSL. Signing succeeds only for digest and key combinations supported by AWS-LC.

When signing with `-CA`, AWS-LC persists the serial in a file formed by replacing the CA file's extension with `.srl` (`ca.pem` becomes `ca.srl`). If that file is absent, AWS-LC generates a random serial and persists it whether or not `-CAcreateserial` is present. OpenSSL 3.x also signs with a random serial when the file and flag are absent, but does not persist it. `-CAcreateserial` is accepted for command-line compatibility and has no additional effect in AWS-LC.

When `-in` and `-out` name the same file, the input is read in full before the output is opened, so an in-place rewrite does not truncate its own input.

### dgst

`-mac HMAC` computes an HMAC with the key given by `-macopt key:<string>` (the literal bytes of the string) or `-macopt hexkey:<hex>` (hex-encoded bytes, for keys that cannot be passed as an argument). `-hmac <string>` is equivalent to `-mac HMAC -macopt key:<string>`. The algorithm name is case-insensitive, and HMAC is the only one supported. Repeating `-hmac` or `-macopt` uses the last key supplied; every `-macopt` value must be valid. `-mac`, `-hmac`, `-sign`, and `-verify` are mutually exclusive. AWS-LC rejects `-sigopt` with `-mac` or `-hmac`. With either one, OpenSSL 1.1.1 ignores a `-sigopt` key and OpenSSL 3.x uses it in place of the HMAC key. As in OpenSSL, `-signature` fails with `-mac`, `-hmac`, or `-sign`; only `-verify` reads it.

As in OpenSSL, `-mac HMAC` without a `-macopt` fails rather than using an empty key. Unlike OpenSSL, `-macopt` without `-mac` also fails; OpenSSL ignores it and prints an unkeyed digest. For an empty key, use `-hmac ""` or `-macopt key:` with `-mac HMAC`. OpenSSL 1.1.1 also accepts `key:`, but OpenSSL 3.x rejects it. Like both versions, AWS-LC rejects an empty `hexkey:`. Each byte must be two hex digits; unlike OpenSSL 1.1.1, AWS-LC does not allow `:` separators. Errors about a `-macopt` value do not print it, since it may contain the key.

As in OpenSSL, the last of `-hex` and `-binary` wins. With neither, `-sign` output is binary and all other output is hex. Binary output takes precedence over `-r`.

### enc

`enc` supports raw-key encryption and decryption with `-K` and, when required by the cipher, `-iv`. Supported ciphers are AES-128, AES-192, and AES-256 in CBC, CFB, CTR, ECB, and OFB modes; DES-CBC; and 3DES-CBC. The OpenSSL aliases `aes128` and `aes256` are also supported.

Like OpenSSL 1.1.1, omitting the cipher (or specifying `-none`) copies input unchanged; `-K` and `-iv` are then ignored. When a cipher is selected, short hex keys/IVs are zero-padded on the right and long ones are truncated, with a warning. An odd final hex digit supplies the high nibble of a byte, and an explicitly empty hex value is all zeros. `-nopad` disables block padding. Repeated direction (`-e`/`-d`), filename, key, and IV options use their last values. Unlike OpenSSL 1.1.1, more than one cipher option (including `-none`) is rejected, because OpenSSL 3.x interprets such combinations differently. Output write and flush failures return a nonzero exit status.

Password-based encryption (`-k`, `-pass`, `-kfile`, `-S`, `-salt`, `-pbkdf2`, and `-md`) and base64 encoding (`-a` and `-base64`) are not supported. A selected cipher requires an explicit `-K` rather than prompting for a password.

### pkeyutl

`pkeyutl` supports `-encrypt`, `-decrypt`, `-sign`, and `-verify`. Like OpenSSL 1.1.1, it defaults to `-sign`, and the last operation flag wins. Repeated filename and `-passin` options also use their last values; all `-pkeyopt` options are applied in order. RSA encryption uses PKCS#1 v1.5 padding by default; OAEP and its digest settings can be selected with `-pkeyopt rsa_padding_mode:oaep`, `-pkeyopt rsa_oaep_md:<digest>`, and `-pkeyopt rsa_mgf1_md:<digest>`.

Keys default to private-key PEM input, including for verification, which uses the public component of that key. Encryption or verification with a public-key PEM requires `-pubin -inkey <public-key>`. Signing and decryption reject `-pubin`. Private-key loading supports the existing `-passin` password sources for encrypted keys. Output write and flush failures return a nonzero exit status.

### pkey

`-passin` decrypts encrypted PEM private keys read from a file or stdin, both PKCS#8 (`ENCRYPTED PRIVATE KEY`, such as the PBES2/PBKDF2-HMAC-SHA256/AES-256-CBC keys from `aws acm export-certificate`) and traditional (`Proc-Type: 4,ENCRYPTED`). As in OpenSSL 1.1.1, the last `-passin` wins and `-inform DER` requires unencrypted input. The default private-key output is unencrypted PKCS#8 PEM, byte-identical to `pkcs8 -topk8 -nocrypt -passin`. With `-outform DER`, `pkey` uses the key type's DER encoding instead (for example, PKCS#1 for RSA).

Like OpenSSL 1.1.1, `pkey` prompts for an encrypted key's pass phrase when `-passin` is omitted or set to `pass:`. A blank line supplies an empty password. AWS-LC treats EOF at the prompt as a failure; OpenSSL 1.1.1 can still decrypt a PKCS#8 key encrypted with an empty password.

`pkey` uses the same password sources as the other AWS-LC commands. If `env:NAME` refers to a variable set to the empty string, AWS-LC reports an error; OpenSSL 1.1.1 prompts for an encrypted key. For `file:`, `stdin`, and (on POSIX) `fd:`, AWS-LC strips trailing CR and LF bytes and accepts up to 1022 password bytes. OpenSSL 1.1.1 on POSIX preserves a trailing CR and accepts 1023 password bytes from these sources.

The key is read before `-out` is opened, so a wrong pass phrase does not create or truncate the output file, whereas OpenSSL 1.1.1 creates it first. `-passout` and the cipher options for writing an encrypted key are not supported; use `pkcs8 -topk8 -v2 <cipher> -passout` instead.

### rsa

Like OpenSSL 1.1.1, `rsa` writes unencrypted PKCS#1 private keys in both PEM (`RSA PRIVATE KEY`) and DER, even when reading a PKCS#8 key or using `-passin`. `-pubout` and `-pubin` write SubjectPublicKeyInfo (`PUBLIC KEY` in PEM) instead. To write unencrypted PKCS#8, use `openssl pkcs8 -topk8 -nocrypt`.

Like OpenSSL 1.1.1, `rsa` prompts for encrypted PEM keys when `-passin` is omitted or supplies an empty password (`-passin pass:`). A blank line at the prompt supplies an empty password. Unlike OpenSSL 1.1.1, AWS-LC treats EOF at the prompt as a failure.

### genrsa

Like OpenSSL 1.1.1, `genrsa` writes the traditional `RSA PRIVATE KEY` PEM form; with a cipher option such as `-des3` or `-aes256`, the key is encrypted with the PEM `Proc-Type`/`DEK-Info` headers of RFC 1423. OpenSSL 3.0 and later write PKCS#8 instead unless given `-traditional`.

Traditional PEM encryption derives the key from the passphrase using MD5 with an iteration count of one, even with `-aes256`. This makes offline password guessing cheaper than with encrypted PKCS#8. Unless a consumer requires the traditional format, use `openssl pkcs8 -topk8` to write encrypted PKCS#8 with PBKDF2 instead.

## rehash

`openssl rehash [-compat] [cert-directory]` indexes PEM certificates and CRLs in files ending in `.pem`, `.crt`, `.cer`, or `.crl`. By default it creates modern SHA-1 name-hash links. `-compat` creates both modern SHA-1 and legacy MD5 name-hash links for certificate subjects and CRL issuers. These hashes are directory lookup identifiers, not certificate fingerprints or signature algorithms.

Certificate links use `<hash>.<n>` and CRL links use `<hash>.r<n>`. Existing generated links are removed and rebuilt, and duplicate objects are skipped within each hash/type namespace. Running without `-compat` after a compatibility run restores modern-only links. Input files are not modified. Rehash remains unsupported on Windows.

## req

`-batch` suppresses DN and request-attribute prompts. With `prompt = no`, config values are used directly; with `-subj`, the supplied subject is used unchanged. Otherwise, fields listed in the configured DN/attribute sections use their `_value` or `_default` and fields without a value/default are omitted, in config order. `_value = .` omits a field, and an empty `_value` falls back to `_default`. Password sources such as `-passin stdin` remain explicit input reads, independent of `-batch`.

Batch DN fields and request attributes accept any field name recognized by the library's OID registry. DN fields may use instance prefixes such as `0.organizationName` and `1.organizationalUnitName`; their `_value`, `_default`, `_min`, and `_max` settings use the full prefixed name. A leading `+` after the prefix (for example, `1.+OU`) adds the field to the preceding RDN rather than starting a new one. As in OpenSSL, text through the first `.`, `:`, or `,` is always treated as a prefix, so a dotted OID such as `2.5.4.3` is not recognized as a DN field. Also as in OpenSSL, a field name too long to form its `_default` key in 100 bytes fails. An omitted `attributes` setting is allowed, but an explicitly named section must exist. Length bounds must be complete integers in the platform's `long` range; malformed or overflowing bounds fail rather than being ignored. Unlike OpenSSL, a bound such as `3x` is rejected instead of being interpreted as `3`.

The existing interactive and `prompt = no` paths still support only the tool's built-in DN/attribute fields. Config `utf8 = yes` is not supported: DN and attribute values are interpreted as Latin-1, so UTF-8 input can produce a different value than OpenSSL with `utf8 = yes`.

## pkcs12

`pkcs12` supports importing a bundle and extracting its certificates and private key:

```sh
openssl pkcs12 -nokeys -legacy -in bundle.p12 -password file:password.txt -out chain.pem
openssl pkcs12 -nodes -in bundle.p12 -passin pass:secret -out key_and_chain.pem
```

Supported options are `-in`, `-out`, `-nokeys`, `-nocerts`, `-nodes`, `-noout`, `-passin`, `-password`, `-passout`, `-legacy`, and `-help`. Input and output default to stdin and stdout. Password sources use the same `pass:`, `file:`, `env:`, `stdin`, and (on POSIX) `fd:` forms as the other commands. For import, `-password` overrides `-passin` regardless of their order, as in OpenSSL. `-legacy` is accepted as a no-op so OpenSSL 3 scripts keep working; this tool can already decrypt the RC2/3DES bags that flag loads the legacy provider for.

The entire bundle is parsed and authenticated before output is opened, so a failed import does not truncate `-out`. That is stricter than OpenSSL 1.1.x, which creates or truncates `-out` before parsing. A successful run still opens (and truncates) `-out` even when `-noout` or `-nocerts -nokeys` writes nothing, matching OpenSSL. Certificates are written first, then the private key, matching the output order of OpenSSL for bundles produced by `PKCS12_create`/`pkcs12 -export`. If a private key is to be output, either `-nodes` (unencrypted PKCS#8) or `-passout` (PKCS#8 encrypted with AES-256-CBC) is required; there is no interactive prompt. `-nodes` overrides `-passout`. An explicitly empty password uses `pass:`. Omitting both input password options attempts an empty password.

PKCS#12 passwords for both import and export must be valid UTF-8 and cannot contain characters outside the Basic Multilingual Plane; the underlying password encoder does not support supplementary characters such as most emoji. The shared password helper rejects empty environment-variable values, so use `pass:` rather than `env:NAME` with an empty variable for an empty password.

Differences from OpenSSL: `-info`, `-clcerts`, `-cacerts`, `-twopass`, `-nomacver`, and `-chain` are not implemented, and those unsupported options fail rather than being silently ignored. The `Bag Attributes`, `subject=`, and `issuer=` comment lines OpenSSL prints before each PEM block are omitted. The AWS-LC PKCS#12 parser is stricter than OpenSSL's in a few ways that surface here: bundles without a MAC (such as those produced by `openssl pkcs12 -export -nomac`) are rejected rather than imported with a warning, and bundles containing more than one private key are rejected. Like the other subcommands, this CLI's file reader caps input at 1 MiB.

### Export

```sh
openssl pkcs12 -export -inkey key.pem -in cert.pem -certfile chain.pem -name server -keypbe PBE-SHA1-3DES -certpbe PBE-SHA1-3DES -macalg sha1 -passout pass:secret -out bundle.p12
openssl pkcs12 -export -in combined.pem -passin pass:key-secret -password pass:bundle-secret -out bundle.p12
```

`-export` reads PEM and writes DER PKCS#12. Without `-inkey`, the private key is read from `-in`, including combined key/certificate input on stdin. The first certificate from `-in` matching the key becomes the leaf; the remaining certificates retain their order, followed by all certificates from `-certfile`. No chain building or validation is performed. `-name` sets the key and leaf's friendlyName, and the library links them with the same localKeyID for consumers such as Java `keytool`. Additional certificates retain their existing friendlyName, but unlike OpenSSL, their AUX localKeyID values are not preserved.

`-passin` decrypts the input key. On export, `-password` overrides `-passout` regardless of order and does not supply `-passin`. These alias rules match OpenSSL. All password-source forms listed above work. Like OpenSSL 1.1.1, omitting both `-passout` and `-password` prompts `Enter Export Password:` twice after all input is read, via `/dev/tty` (Windows: the console) or stdin when there is no terminal; a mismatch or unreadable input fails without opening `-out`. Likewise, an encrypted input key without `-passin` prompts for its pass phrase. Use `-passout pass:` for an empty export password without prompting. Export passwords have the same UTF-8/BMP restriction described above for import. Encrypted certificate PEM blocks do not prompt: those in `-in` use `-passin` (empty if omitted), while those in `-certfile` use an empty password. Import does not prompt.

Export defaults follow OpenSSL 1.1.1: `PBE-SHA1-3DES` for keys, `PBE-SHA1-RC2-40` for certificates, and a SHA1 MAC. `-macalg` explicitly selects the bundle MAC digest without changing bag encryption: `sha1`, `sha224`, `sha256`, `sha384`, or `sha512`, matched case-insensitively as in OpenSSL; the last `-macalg` wins. Other MAC digests, such as MD5 and SHA-3, are rejected. Both encryption and MAC iteration counts default to 2048. AWS-LC's `PKCS12_create` cannot generate the PBES2/AES bags used by OpenSSL 3 defaults, so this CLI does not claim those defaults or silently substitute legacy encryption for an explicit AES request. `-keypbe` and `-certpbe` support `PBE-SHA1-3DES`, `PBE-SHA1-RC2-40`, `PBE-SHA1-RC4-128`, and `NONE` (unencrypted); PBES2 cipher names and other algorithms fail explicitly. `-descert` sets the certificate PBE to 3DES; the last `-descert`/`-certpbe` wins. RC2-40, RC4-128, and `NONE` are compatibility options, not recommended protection for new deployments.

Iteration options follow OpenSSL 3, which introduced `-iter`: a positive `-iter N` sets both counts, `-noiter` sets encryption iterations to 1, `-nomaciter` sets MAC iterations to 1 (it does not remove the MAC), and `-maciter` is a no-op. Options are processed in order. OpenSSL 1.1.1 differs only in that `-maciter` resets MAC iterations to 2048 and `-iter` is unavailable.

`-nokeys` omits the key; `-nocerts` omits certificates from `-in` but, like OpenSSL, still includes explicitly supplied `-certfile` certificates. `-nodes` is ignored with a warning during export; use `-keypbe NONE` to omit key encryption. `-noout` or `-nokeys -nocerts` fails with nothing to export. `-legacy` remains a no-op. Export-only flags require `-export` rather than being ignored on import. Unsupported export flags, including `-chain`, `-caname`, `-nomac`, `-CSP`, `-LMK`, `-keyex`, and `-keysig`, fail argument parsing.

All inputs and passwords are validated and the complete PKCS#12 object is built before output is opened, so validation failures preserve an existing `-out`. Input and output may name the same file.
