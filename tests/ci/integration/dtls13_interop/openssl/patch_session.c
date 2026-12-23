/*
 * patch_session: rewrite max_early_data in a PEM SSL_SESSION written by `openssl s_client -sess_out`.
 * AWS-LC servers do not offer early data, so their tickets carry max_early_data 0 and s_client would
 * never try 0-RTT. With the patched session `s_client -sess_in ... -early_data FILE` does send early data,
 * which is how "a peer attempts early data against an AWS-LC server" is produced.
 * Usage: patch_session IN.pem OUT.pem MAX_EARLY_DATA     Build: build-helpers.sh
 */
#include <stdio.h>
#include <stdlib.h>
#include <openssl/pem.h>
#include <openssl/ssl.h>

int main(int argc, char **argv)
{
    if (argc != 4) {
        fprintf(stderr, "usage: %s IN OUT MAX_EARLY_DATA\n", argv[0]);
        return 2;
    }
    BIO *in = BIO_new_file(argv[1], "r");
    SSL_SESSION *s = in ? PEM_read_bio_SSL_SESSION(in, NULL, NULL, NULL) : NULL;
    if (s == NULL) {
        fprintf(stderr, "cannot read session %s\n", argv[1]);
        return 1;
    }
    printf("max_early_data before: %u\n", (unsigned)SSL_SESSION_get_max_early_data(s));
    if (!SSL_SESSION_set_max_early_data(s, (uint32_t)strtoul(argv[3], NULL, 10))) {
        fprintf(stderr, "set_max_early_data failed\n");
        return 1;
    }
    BIO *out = BIO_new_file(argv[2], "w");
    if (out == NULL || !PEM_write_bio_SSL_SESSION(out, s)) {
        fprintf(stderr, "cannot write %s\n", argv[2]);
        return 1;
    }
    BIO_free(out);
    printf("max_early_data after: %u\n", (unsigned)SSL_SESSION_get_max_early_data(s));
    return 0;
}
