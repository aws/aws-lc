/*
 * listener_echo: minimal OpenSSL 4.1 DTLS 1.3 server using the listener API
 * (SSL_new_listener), which is the only OpenSSL path that sends the
 * HelloRetryRequest cookie. `openssl s_server -dtls1_3` does not use it.
 * Blocking mode, one connection, echoes each read back, then exits.
 *
 * Usage: listener_echo PORT CERT KEY [groups|-] [cookie] [nocookie] [quit1]
 * Prints "LISTENING" when ready. Build: see openssl/build-listener.sh.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <sys/socket.h>
#include <openssl/ssl.h>
#include <openssl/err.h>
#include <openssl/bio.h>

int main(int argc, char **argv)
{
    if (argc < 4) {
        fprintf(stderr, "usage: %s PORT CERT KEY [groups|-] [cookie|nocookie] [quit1]\n", argv[0]);
        return 2;
    }
    char port[8];
    snprintf(port, sizeof(port), "%s", argv[1]);
    int nocookie = 0;
    int quit1 = 0;   /* send close_notify after the first echo */
    for (int i = 5; i < argc; i++) {
        if (strcmp(argv[i], "nocookie") == 0) nocookie = 1;
        if (strcmp(argv[i], "quit1") == 0) quit1 = 1;
    }

    SSL_CTX *ctx = SSL_CTX_new(DTLS_server_method());
    if (ctx == NULL
        || !SSL_CTX_set_min_proto_version(ctx, DTLS1_3_VERSION)
        || !SSL_CTX_set_max_proto_version(ctx, DTLS1_3_VERSION)
        || SSL_CTX_use_certificate_chain_file(ctx, argv[2]) != 1
        || SSL_CTX_use_PrivateKey_file(ctx, argv[3], SSL_FILETYPE_PEM) != 1) {
        ERR_print_errors_fp(stderr);
        return 1;
    }
    if (argc > 4 && strcmp(argv[4], "-") != 0 && !SSL_CTX_set1_groups_list(ctx, argv[4])) {
        ERR_print_errors_fp(stderr);
        return 1;
    }

    BIO_ADDRINFO *res = NULL;
    if (!BIO_lookup_ex("127.0.0.1", port, BIO_LOOKUP_SERVER, AF_INET, SOCK_DGRAM, 0, &res)) {
        ERR_print_errors_fp(stderr);
        return 1;
    }
    int fd = BIO_socket(BIO_ADDRINFO_family(res), SOCK_DGRAM, 0, 0);
    if (fd < 0 || !BIO_listen(fd, BIO_ADDRINFO_address(res), BIO_SOCK_REUSEADDR | BIO_SOCK_NONBLOCK)) {
        ERR_print_errors_fp(stderr);
        return 1;
    }
    BIO *bio = BIO_new_dgram(fd, BIO_NOCLOSE);
    SSL *listener = SSL_new_listener(ctx, nocookie ? SSL_LISTENER_FLAG_NO_VALIDATE : 0);
    if (bio == NULL || listener == NULL || !BIO_up_ref(bio)) {
        ERR_print_errors_fp(stderr);
        return 1;
    }
    SSL_set0_rbio(listener, bio);
    SSL_set0_wbio(listener, bio);
    if (SSL_listen(listener) != 1) {
        ERR_print_errors_fp(stderr);
        return 1;
    }
    printf("LISTENING cookie=%s\n", nocookie ? "off" : "on");
    fflush(stdout);

    SSL *conn = SSL_accept_connection(listener, 0);
    if (conn == NULL) {
        fprintf(stderr, "accept_connection failed\n");
        ERR_print_errors_fp(stderr);
        return 1;
    }
    if (SSL_accept(conn) != 1) {
        fprintf(stderr, "handshake failed\n");
        ERR_print_errors_fp(stderr);
        return 1;
    }
    printf("HANDSHAKE_DONE version=%s cipher=%s\n", SSL_get_version(conn), SSL_get_cipher(conn));
    fflush(stdout);
    char buf[2048];
    size_t n, w;
    int total = 0;
    while (SSL_read_ex(conn, buf, sizeof(buf) - 1, &n) == 1) {
        buf[n] = '\0';
        printf("RECV %zu bytes: %s\n", n, buf);
        fflush(stdout);
        total += (int)n;
        if (!SSL_write_ex(conn, buf, n, &w)) {
            ERR_print_errors_fp(stderr);
            break;
        }
        if (quit1)
            break;
    }
    printf("DONE received=%d\n", total);
    SSL_shutdown(conn);
    return 0;
}
