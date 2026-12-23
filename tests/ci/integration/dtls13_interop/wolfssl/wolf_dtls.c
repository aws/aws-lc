/* wolf_dtls: wolfSSL v5.9.6 DTLS client/server for the AWS-LC interop matrix.
 *
 * Written because the wolfSSL example client/server lack knobs the matrix
 * needs (MTU, group list, repeated KeyUpdate, record counts, CID value,
 * in-process resumption, SRTP keying material output).
 *
 * Non-blocking UDP socket, poll() loop driven by wolfSSL_dtls_get_current_timeout
 * (seconds; a quarter of it when wolfSSL_dtls13_use_quick_timeout says so).
 * Prints received payload prefixes ("RECV ...") and one line per connection:
 *   RESULT key=value ...
 * Exit codes: 0 ok, 1 handshake/IO failure, 2 usage, 3 timeout, 4 later step failed.
 * Build: build.sh in this directory.
 */
#include <wolfssl/options.h>
#include <wolfssl/ssl.h>
#include <wolfssl/error-ssl.h>
#ifdef WOLF_INTERNAL
/* test-only: read the DTLS 1.3 write epoch and sequence number, which wolfSSL
   has no public getter for (used to see automatic KeyUpdates at the AEAD limit) */
#include <wolfssl/internal.h>
#endif

#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/time.h>
#include <unistd.h>

typedef struct {
  const char *role;
  int port;
  const char *version, *min_version;
  const char *cipher, *groups, *keyshare, *sigalgs;
  const char *cert, *key, *ca;
  int verify, client_auth, no_client_cert;
  int mtu, ch1_frag;
  int cookie;              /* server: 1 on (wolfSSL default), 0 off */
  const char *cid;         /* hex, "" = empty CID, NULL = no CID */
  const char *alpn, *srtp;
  int records, size, pace, pace_ms;
  long expect_bytes;
  int echo, idle_ms;
  int key_update, key_update_every;
  int resume;              /* client: connect again, resuming */
  const char *resume_version;
  int early_data;          /* client: bytes of early data on resumption */
  int max_early_data;      /* server */
  int tickets;             /* server: extra tickets after the handshake */
  int conns;               /* server */
  int post_auth;           /* server: request cert post-handshake; client: allow */
  const char *close_mode;  /* notify | quiet | none | abort */
  const char *keylog;
  int debug, timeout_s, verbose, quiet_recv;
  int ticket_wait_ms;
  int no_ticket;
  int rcvbuf;
  int linger_ms;           /* keep reading (timers running) this long before closing */
} Opts;

static Opts g = {
    .version = "1.3", .min_version = NULL, .records = 1, .size = 32, .pace_ms = 1,
    .expect_bytes = 1, .idle_ms = 1500, .key_update_every = 1, .cookie = 1,
    .conns = 1, .close_mode = "notify", .timeout_s = 20, .verify = 1,
    .ticket_wait_ms = 1500, .rcvbuf = 4 << 20,
};

static FILE *g_keylog;
static int g_fd = -1;
static double g_deadline;
static double g_tref;  /* last time the DTLS timer was serviced */
static int g_result_printed;  /* run_connection printed this connection's RESULT */
static struct sockaddr_in g_peer;

static double now_s(void) {
  struct timeval tv;
  gettimeofday(&tv, NULL);
  return tv.tv_sec + tv.tv_usec / 1e6;
}
static double g_t0;

static void vlog(const char *fmt, ...) {
  if (!g.verbose) return;
  va_list ap;
  va_start(ap, fmt);
  fprintf(stderr, "[%8.3f wolf-%s] ", now_s() - g_t0, g.role);
  vfprintf(stderr, fmt, ap);
  fputc('\n', stderr);
  va_end(ap);
}

typedef struct {
  char status[16], reason[64];
  char version[24], cipher[64], group[48], sigalg[48], alpn[32], srtp[48], ekm[256], ekm60[128];
  int resumed, ku_done, ku_err, tickets_rx, tickets_tx, cid, early, post_auth;
  long long wepoch, wseq, repoch;
  long sent, recv;
  long recs_rx, max_rec_idx;
  char close[24];
} Result;
static Result R;

static void res_reset(void) {
  memset(&R, 0, sizeof(R));
  strcpy(R.status, "fail");
  strcpy(R.reason, "init");
  R.max_rec_idx = -1;
  R.early = -1;
  R.post_auth = -1;
}

static void print_result(void) {
  printf("RESULT role=%s status=%s reason=%s version=%s cipher=%s group=%s peer_sigalg=%s "
         "resumed=%d alpn=%s srtp=%s srtp_ekm=%s sent=%ld recv=%ld recs_rx=%ld max_rec_idx=%ld "
         "key_updates=%d ku_err=%d tickets_rx=%d tickets_tx=%d cid=%d early=%d post_auth=%d close=%s ekm60=%s "
         "wepoch=%lld wseq=%lld repoch=%lld\n",
         g.role, R.status, R.reason, R.version, R.cipher, R.group, R.sigalg, R.resumed, R.alpn,
         R.srtp, R.ekm[0] ? R.ekm : "-", R.sent, R.recv, R.recs_rx, R.max_rec_idx, R.ku_done,
         R.ku_err, R.tickets_rx, R.tickets_tx, R.cid, R.early, R.post_auth,
         R.close[0] ? R.close : "-", R.ekm60[0] ? R.ekm60 : "-", R.wepoch, R.wseq, R.repoch);
  fflush(stdout);
}

static void err_line(WOLFSSL *ssl, int ret, const char *what) {
  int e = wolfSSL_get_error(ssl, ret);
  char buf[128];
  wolfSSL_ERR_error_string_n(e, buf, sizeof(buf));
  fprintf(stderr, "[wolf-%s] %s: ret=%d err=%d (%s)\n", g.role, what, ret, e, buf);
}

static void keylog_cb(const WOLFSSL *ssl, const char *line) {
  (void)ssl;
  if (g_keylog) {
    fprintf(g_keylog, "%s\n", line);
    fflush(g_keylog);
  }
}

static int ticket_cb(WOLFSSL *ssl, const unsigned char *t, int sz, void *ctx) {
  (void)ssl; (void)t; (void)ctx;
  R.tickets_rx++;
  vlog("session ticket received (%d bytes, #%d)", sz, R.tickets_rx);
  return 0;
}

/* Wait for input or the DTLS timer. Returns 0 on overall deadline. */
static int wait_event(WOLFSSL *ssl, int want_write, int cap_ms) {
  double now = now_s();
  if (now >= g_deadline) return 0;
  int wait_ms = (int)((g_deadline - now) * 1000);
  /* wolfSSL reports the timeout length, not the time left, so keep our own
     reference point: fire wolfSSL_dtls_got_timeout every t ms whatever else
     happens (short capped polls must not postpone it). */
  int t = wolfSSL_dtls_get_current_timeout(ssl) * 1000;
  if (wolfSSL_dtls13_use_quick_timeout(ssl)) t /= 4;
  if (t <= 0) t = 250;
  double due = g_tref + t / 1000.0;
  int timer_ms = (int)((due - now) * 1000);
  if (timer_ms < 0) timer_ms = 0;
  int timer = timer_ms <= wait_ms;
  if (timer) wait_ms = timer_ms;
  if (cap_ms >= 0 && cap_ms < wait_ms) { wait_ms = cap_ms; timer = 0; }
  struct pollfd p = {g_fd, (short)(want_write ? POLLOUT : POLLIN), 0};
  int pr = poll(&p, 1, wait_ms);
  /* shortcut: the reference restarts on incoming data, so a flight is only
     retransmitted after t ms of silence from the peer (calling got_timeout while
     data streams in makes wolfSSL back off to its maximum and fail). */
  if (pr > 0) g_tref = now_s();
  if (pr == 0 && timer) {
    g_tref = now_s();
    int r = wolfSSL_dtls_got_timeout(ssl);
    vlog("dtls_got_timeout -> %d", r);
    if (r != WOLFSSL_SUCCESS && !wolfSSL_want_read(ssl) && !wolfSSL_want_write(ssl))
      return -1;
  }
  return 1;
}

enum { D_FAIL = 0, D_TIMEOUT = -2, D_EOF = -3 };
static int g_last_err;

typedef int (*op_fn)(WOLFSSL *, void *);
static int drive(WOLFSSL *ssl, op_fn op, void *arg, int idle_ms) {
  double idle_start = now_s();
  for (;;) {
    int r = op(ssl, arg);
    if (r > 0) return r;
    int e = wolfSSL_get_error(ssl, r);
    g_last_err = e;
    if (e == WOLFSSL_ERROR_WANT_READ || e == WOLFSSL_ERROR_WANT_WRITE) {
      int cap = -1;
      if (idle_ms >= 0) {
        double left = idle_ms - (now_s() - idle_start) * 1000;
        if (left <= 0) return D_EOF;
        cap = (int)left;
      }
      int w = wait_event(ssl, e == WOLFSSL_ERROR_WANT_WRITE, cap);
      if (w == 0) return D_TIMEOUT;
      if (w < 0) return D_FAIL;
      continue;
    }
    if (e == WOLFSSL_ERROR_ZERO_RETURN) return D_EOF;
    err_line(ssl, r, "op");
    return D_FAIL;
  }
}

static int op_connect(WOLFSSL *s, void *a) { (void)a; return wolfSSL_connect(s) == WOLFSSL_SUCCESS ? 1 : -1; }
static int op_accept(WOLFSSL *s, void *a) { (void)a; return wolfSSL_accept(s) == WOLFSSL_SUCCESS ? 1 : -1; }
typedef struct { const void *p; int n; } wbuf;
static int op_write(WOLFSSL *s, void *a) { wbuf *b = a; return wolfSSL_write(s, b->p, b->n); }
typedef struct { void *p; int n; } rbuf;
static int op_read(WOLFSSL *s, void *a) { rbuf *b = a; return wolfSSL_read(s, b->p, b->n); }

static int name2group(const char *n) {
  struct { const char *n; int v; } m[] = {
      {"X25519", WOLFSSL_ECC_X25519}, {"x25519", WOLFSSL_ECC_X25519},
      {"P-256", WOLFSSL_ECC_SECP256R1}, {"prime256v1", WOLFSSL_ECC_SECP256R1}, {"secp256r1", WOLFSSL_ECC_SECP256R1},
      {"P-384", WOLFSSL_ECC_SECP384R1}, {"secp384r1", WOLFSSL_ECC_SECP384R1},
      {"P-521", WOLFSSL_ECC_SECP521R1}, {"secp521r1", WOLFSSL_ECC_SECP521R1},
      {"X25519MLKEM768", WOLFSSL_X25519MLKEM768},
      {"SecP256r1MLKEM768", WOLFSSL_SECP256R1MLKEM768},
      {"SecP384r1MLKEM1024", WOLFSSL_SECP384R1MLKEM1024},
      {"SecP256r1MLKEM512", WOLFSSL_SECP256R1MLKEM512},
      {"SecP384r1MLKEM768", WOLFSSL_SECP384R1MLKEM768},
      {"SecP521r1MLKEM1024", WOLFSSL_SECP521R1MLKEM1024},
      {"X25519MLKEM512", WOLFSSL_X25519MLKEM512},
      {"MLKEM512", WOLFSSL_ML_KEM_512}, {"MLKEM768", WOLFSSL_ML_KEM_768}, {"MLKEM1024", WOLFSSL_ML_KEM_1024},
      {NULL, 0}};
  for (int i = 0; m[i].n; i++)
    if (!strcmp(m[i].n, n)) return m[i].v;
  return atoi(n);  /* numeric code point */
}

/* IANA / OpenSSL style TLS 1.3 names -> wolfSSL names. Others pass through. */
static void map_ciphers(const char *in, char *out, size_t outsz) {
  struct { const char *a, *b; } m[] = {
      {"TLS_AES_128_GCM_SHA256", "TLS13-AES128-GCM-SHA256"},
      {"TLS_AES_256_GCM_SHA384", "TLS13-AES256-GCM-SHA384"},
      {"TLS_CHACHA20_POLY1305_SHA256", "TLS13-CHACHA20-POLY1305-SHA256"},
      {"TLS_AES_128_CCM_SHA256", "TLS13-AES128-CCM-SHA256"},
      {"TLS_AES_128_CCM_8_SHA256", "TLS13-AES128-CCM-8-SHA256"},
      {NULL, NULL}};
  char tmp[1024];
  snprintf(tmp, sizeof(tmp), "%s", in);
  out[0] = 0;
  for (char *tok = strtok(tmp, ":"); tok; tok = strtok(NULL, ":")) {
    const char *r = tok;
    for (int i = 0; m[i].a; i++)
      if (!strcmp(m[i].a, tok)) r = m[i].b;
    if (out[0]) strncat(out, ":", outsz - strlen(out) - 1);
    strncat(out, r, outsz - strlen(out) - 1);
  }
}

static WOLFSSL_METHOD *method_for(const char *v, int server) {
  if (!strcmp(v, "1.3")) return server ? wolfDTLSv1_3_server_method() : wolfDTLSv1_3_client_method();
  if (!strcmp(v, "1.2")) return server ? wolfDTLSv1_2_server_method() : wolfDTLSv1_2_client_method();
  if (!strcmp(v, "any")) return server ? wolfDTLS_server_method() : wolfDTLS_client_method();
  return NULL;
}

static WOLFSSL_CTX *make_ctx(const char *version, int server) {
  WOLFSSL_METHOD *m = method_for(version, server);
  if (!m) { fprintf(stderr, "bad version %s\n", version); return NULL; }
  WOLFSSL_CTX *ctx = wolfSSL_CTX_new(m);
  if (!ctx) return NULL;
  if (g.min_version && !strcmp(version, "any")) {
    int mv = !strcmp(g.min_version, "1.3") ? WOLFSSL_DTLSV1_3 : WOLFSSL_DTLSV1_2;
    if (wolfSSL_CTX_SetMinVersion(ctx, mv) != WOLFSSL_SUCCESS) {
      fprintf(stderr, "SetMinVersion failed\n");
      return NULL;
    }
  }
  if (g.cipher) {
    char c[1024];
    map_ciphers(g.cipher, c, sizeof(c));
    if (wolfSSL_CTX_set_cipher_list(ctx, c) != WOLFSSL_SUCCESS) {
      fprintf(stderr, "set_cipher_list(%s) failed\n", c);
      return NULL;
    }
  }
  if (g.groups) {
    int gs[32], n = 0;
    char tmp[512];
    snprintf(tmp, sizeof(tmp), "%s", g.groups);
    for (char *t = strtok(tmp, ":,"); t && n < 32; t = strtok(NULL, ":,")) gs[n++] = name2group(t);
    if (wolfSSL_CTX_set_groups(ctx, gs, n) != WOLFSSL_SUCCESS) {
      fprintf(stderr, "set_groups(%s) failed\n", g.groups);
      return NULL;
    }
  }
  if (g.sigalgs && wolfSSL_CTX_set1_sigalgs_list(ctx, g.sigalgs) != WOLFSSL_SUCCESS) {
    fprintf(stderr, "set1_sigalgs_list(%s) failed\n", g.sigalgs);
    return NULL;
  }
  int load_cert = server || (!g.no_client_cert && g.cert);
  if (load_cert && g.cert) {
    if (wolfSSL_CTX_use_certificate_chain_file(ctx, g.cert) != WOLFSSL_SUCCESS) {
      fprintf(stderr, "cannot load cert %s\n", g.cert);
      return NULL;
    }
    if (!g.key || wolfSSL_CTX_use_PrivateKey_file(ctx, g.key, WOLFSSL_FILETYPE_PEM) != WOLFSSL_SUCCESS) {
      fprintf(stderr, "cannot load key %s\n", g.key ? g.key : "(none)");
      return NULL;
    }
  }
  if (g.ca && wolfSSL_CTX_load_verify_locations(ctx, g.ca, NULL) != WOLFSSL_SUCCESS) {
    fprintf(stderr, "cannot load CA %s\n", g.ca);
    return NULL;
  }
  if (server) {
    wolfSSL_CTX_set_verify(ctx, g.client_auth ? (WOLFSSL_VERIFY_PEER | WOLFSSL_VERIFY_FAIL_IF_NO_PEER_CERT)
                                              : WOLFSSL_VERIFY_NONE, NULL);
    if (g.max_early_data) wolfSSL_CTX_set_max_early_data(ctx, g.max_early_data);
    if (g.post_auth) wolfSSL_CTX_set_verify(ctx, WOLFSSL_VERIFY_PEER, NULL);
  } else {
    wolfSSL_CTX_set_verify(ctx, g.verify ? WOLFSSL_VERIFY_PEER : WOLFSSL_VERIFY_NONE, NULL);
    if (g.post_auth) wolfSSL_CTX_allow_post_handshake_auth(ctx);
  }
  if (g.no_ticket) wolfSSL_CTX_NoTicketTLSv12(ctx);
  if (g.srtp && wolfSSL_CTX_set_tlsext_use_srtp(ctx, g.srtp) != 0) {
    fprintf(stderr, "set_tlsext_use_srtp(%s) failed\n", g.srtp);
    return NULL;
  }
  if (g.keylog) {
    if (!g_keylog) g_keylog = fopen(g.keylog, "a");
    wolfSSL_CTX_set_keylog_callback(ctx, keylog_cb);
  }
  return ctx;
}

static int hexval(char c) {
  if (c >= '0' && c <= '9') return c - '0';
  if (c >= 'a' && c <= 'f') return c - 'a' + 10;
  if (c >= 'A' && c <= 'F') return c - 'A' + 10;
  return -1;
}

static int setup_ssl(WOLFSSL *ssl, int server) {
  wolfSSL_set_fd(ssl, g_fd);
  wolfSSL_dtls_set_peer(ssl, &g_peer, sizeof(g_peer));
  wolfSSL_dtls_set_using_nonblock(ssl, 1);
  if (g.srtp) wolfSSL_KeepArrays(ssl);  /* needed by the keying-material exporter */
  if (g.mtu && wolfSSL_dtls_set_mtu(ssl, (unsigned short)g.mtu) != WOLFSSL_SUCCESS) {
    fprintf(stderr, "set_mtu failed\n");
    return 0;
  }
  if (server) {
    if (!g.cookie) wolfSSL_disable_hrr_cookie(ssl);
  } else {
    if (g.ch1_frag) wolfSSL_dtls13_allow_send_ch1_fragmented(ssl, 1);
    wolfSSL_set_SessionTicket_cb(ssl, ticket_cb, NULL);
    if (g.keyshare) {
      if (!strcmp(g.keyshare, "none")) wolfSSL_NoKeyShares(ssl);
      else if (wolfSSL_UseKeyShare(ssl, (word16)name2group(g.keyshare)) != WOLFSSL_SUCCESS) {
        fprintf(stderr, "UseKeyShare(%s) failed\n", g.keyshare);
        return 0;
      }
    }
  }
  if (g.cid) {
    unsigned char cid[64];
    size_t n = strlen(g.cid) / 2;
    for (size_t i = 0; i < n && i < sizeof(cid); i++)
      cid[i] = (unsigned char)(hexval(g.cid[2 * i]) << 4 | hexval(g.cid[2 * i + 1]));
    if (wolfSSL_dtls_cid_use(ssl) != WOLFSSL_SUCCESS ||
        wolfSSL_dtls_cid_set(ssl, n ? cid : NULL, (unsigned)n) != WOLFSSL_SUCCESS) {
      fprintf(stderr, "cid setup failed\n");
      return 0;
    }
  }
  if (g.alpn) {
    char a[256];
    snprintf(a, sizeof(a), "%s", g.alpn);
    if (wolfSSL_UseALPN(ssl, a, (unsigned)strlen(a), WOLFSSL_ALPN_CONTINUE_ON_MISMATCH) != WOLFSSL_SUCCESS) {
      fprintf(stderr, "UseALPN failed\n");
      return 0;
    }
  }
  return 1;
}

static void record_params(WOLFSSL *ssl) {
  snprintf(R.version, sizeof(R.version), "%s", wolfSSL_get_version(ssl));
  const char *c = wolfSSL_get_cipher_name(ssl);
  snprintf(R.cipher, sizeof(R.cipher), "%s", c ? c : "");
  const char *cn = wolfSSL_get_curve_name(ssl);
  snprintf(R.group, sizeof(R.group), "%s", cn ? cn : "none");
  int nid = 0, tnid = 0;
  int h = wolfSSL_get_peer_signature_nid(ssl, &nid) == WOLFSSL_SUCCESS;
  int t = wolfSSL_get_peer_signature_type_nid(ssl, &tnid) == WOLFSSL_SUCCESS;
  if ((h && nid) || (t && tnid))
    snprintf(R.sigalg, sizeof(R.sigalg), "%s/%s", t ? wolfSSL_OBJ_nid2sn(tnid) : "?",
             h ? wolfSSL_OBJ_nid2sn(nid) : "?");
  else
    strcpy(R.sigalg, "none");
  R.resumed = wolfSSL_session_reused(ssl);
  char *proto = NULL;
  unsigned short plen = 0;
  if (wolfSSL_ALPN_GetProtocol(ssl, &proto, &plen) == WOLFSSL_SUCCESS && plen)
    snprintf(R.alpn, sizeof(R.alpn), "%.*s", plen, proto);
  else
    strcpy(R.alpn, "none");
  const WOLFSSL_SRTP_PROTECTION_PROFILE *sp = wolfSSL_get_selected_srtp_profile(ssl);
  if (sp && sp->name) {
    snprintf(R.srtp, sizeof(R.srtp), "%s", sp->name);
    unsigned char ekm[128];
    size_t n = 0;
    wolfSSL_export_dtls_srtp_keying_material(ssl, NULL, &n);  /* length for this profile */
    if (n == 0 || n > sizeof(ekm)) n = sizeof(ekm);
    int er = wolfSSL_export_dtls_srtp_keying_material(ssl, ekm, &n);
    if (er == WOLFSSL_SUCCESS) {
      for (size_t i = 0; i < n && 2 * i + 2 < sizeof(R.ekm); i++) sprintf(R.ekm + 2 * i, "%02x", ekm[i]);
    } else {
      vlog("export_dtls_srtp_keying_material -> %d (n=%zu)", er, n);
    }
    /* 60 bytes with the generic exporter, the length awslc_dtls prints */
    if (wolfSSL_export_keying_material(ssl, ekm, 60, "EXTRACTOR-dtls_srtp", 19, NULL, 0, 0) == WOLFSSL_SUCCESS)
      for (int i = 0; i < 60; i++) sprintf(R.ekm60 + 2 * i, "%02x", ekm[i]);
  } else {
    strcpy(R.srtp, "none");
  }
  R.cid = wolfSSL_dtls_cid_is_enabled(ssl);
  vlog("negotiated: version=%s cipher=%s group=%s peer_sigalg=%s resumed=%d alpn=%s srtp=%s cid=%d",
       R.version, R.cipher, R.group, R.sigalg, R.resumed, R.alpn, R.srtp, R.cid);
}

static void make_payload(char *buf, int idx, int size) {
  int n = snprintf(buf, size + 1, "wolf-%s-rec%d:", g.role, idx);
  for (int i = n; i < size; i++) buf[i] = (char)('a' + i % 26);
  if (size < n) n = size;
  buf[size] = 0;
}

static int do_key_update(WOLFSSL *ssl) {
  int r = wolfSSL_update_keys(ssl);
  vlog("wolfSSL_update_keys #%d -> %d", R.ku_done + 1, r);
  if (r == WOLFSSL_SUCCESS || r == WOLFSSL_ERROR_WANT_WRITE) {
    R.ku_done++;
    return 1;
  }
  R.ku_err++;
  return 0;
}

/* Note received payloads: count records and the highest "rec<N>:" index. */
static void note_recv(const char *p, int n) {
  R.recs_rx++;
  const char *q = memchr(p, ':', n < 40 ? n : 40);
  if (q) {
    const char *r = q;
    while (r > p && r[-1] >= '0' && r[-1] <= '9') r--;
    if (r < q && r - p >= 3 && !memcmp(r - 3, "rec", 3)) {
      long idx = strtol(r, NULL, 10);
      if (idx > R.max_rec_idx) R.max_rec_idx = idx;
    }
  }
  if (!g.quiet_recv || R.recs_rx <= 3 || R.recs_rx % 10000 == 0)
    printf("RECV %.*s\n", n < 48 ? n : 48, p);
}

static int send_phase(WOLFSSL *ssl) {
  char *buf = malloc(g.size + 64);
  for (int i = 0; i < g.records; i++) {
    if (g.key_update > R.ku_done && i > 0 && i % g.key_update_every == 0) do_key_update(ssl);
    make_payload(buf, i, g.size);
    wbuf w = {buf, g.size};
    int r = drive(ssl, op_write, &w, -1);
    if (r <= 0) {
      snprintf(R.reason, sizeof(R.reason), "%s", r == D_TIMEOUT ? "timeout_in_write" : "write_failed");
      free(buf);
      return 0;
    }
    R.sent += r;
    if (g.pace && (i + 1) % g.pace == 0) {
      /* give the peer time to drain and process ACKs */
      unsigned char tmp[2048];
      rbuf rb = {tmp, sizeof(tmp)};
      int rr = drive(ssl, op_read, &rb, g.pace_ms);
      if (rr > 0) { R.recv += rr; note_recv((char *)tmp, rr); }
    }
  }
  while (g.key_update > R.ku_done) {
    if (!do_key_update(ssl)) break;
    make_payload(buf, g.records + R.ku_done, g.size);
    wbuf w = {buf, g.size};
    int r = drive(ssl, op_write, &w, -1);
    if (r <= 0) {
      strcpy(R.reason, "write_after_keyupdate_failed");
      free(buf);
      return 0;
    }
    R.sent += r;
    /* let ACKs come back (AWS-LC delays them by a quarter timer) so the next
       KeyUpdate is not suppressed */
    unsigned char tmp[2048];
    rbuf rb = {tmp, sizeof(tmp)};
    double until = now_s() + 0.4;
    while (now_s() < until) {
      int rr = drive(ssl, op_read, &rb, (int)((until - now_s()) * 1000) + 1);
      if (rr > 0) { R.recv += rr; note_recv((char *)tmp, rr); }
      else if (rr != D_EOF) break;
    }
  }
  free(buf);
  return 1;
}

static int recv_phase(WOLFSSL *ssl, int echo) {
  static unsigned char buf[65536];
  while (echo || R.recv < g.expect_bytes) {
    rbuf rb = {buf, sizeof(buf)};
    int r = drive(ssl, op_read, &rb, echo ? g.idle_ms : -1);
    if (r == D_EOF) {
      if (echo || R.recv >= g.expect_bytes) return 1;
      strcpy(R.reason, "eof_before_data");
      return 0;
    }
    if (r <= 0) {
      snprintf(R.reason, sizeof(R.reason), "%s", r == D_TIMEOUT ? "timeout_in_read" : "read_failed");
      return 0;
    }
    R.recv += r;
    note_recv((char *)buf, r);
    if (echo) {
      wbuf w = {buf, r};
      int x = drive(ssl, op_write, &w, -1);
      if (x <= 0) { strcpy(R.reason, "echo_write_failed"); return 0; }
      R.sent += x;
    }
  }
  return 1;
}

static void drain(WOLFSSL *ssl, int ms) {
  unsigned char b[4096];
  double end = now_s() + ms / 1000.0;
  while (now_s() < end) {
    rbuf rb = {b, sizeof(b)};
    int r = drive(ssl, op_read, &rb, (int)((end - now_s()) * 1000));
    if (r <= 0) break;
    R.recv += r;
    note_recv((char *)b, r);
  }
}

static void do_close(WOLFSSL *ssl) {
  if (!strcmp(g.close_mode, "abort")) { strcpy(R.close, "abort"); return; }
  if (!strcmp(g.close_mode, "none")) { strcpy(R.close, "none"); return; }
  if (!strcmp(g.close_mode, "quiet")) {
    wolfSSL_set_quiet_shutdown(ssl, 1);
    wolfSSL_shutdown(ssl);
    strcpy(R.close, "quiet");
    return;
  }
  int r = wolfSSL_shutdown(ssl);
  if (r == WOLFSSL_SUCCESS) { strcpy(R.close, "notify-both"); return; }
  strcpy(R.close, "notify-sent");
  double end = now_s() + 1.5;
  while (now_s() < end) {
    struct pollfd p = {g_fd, POLLIN, 0};
    poll(&p, 1, 50);
    r = wolfSSL_shutdown(ssl);
    if (r == WOLFSSL_SUCCESS) { strcpy(R.close, "notify-both"); break; }
    int e = wolfSSL_get_error(ssl, r);
    if (e != WOLFSSL_ERROR_WANT_READ && e != WOLFSSL_ERROR_WANT_WRITE && e != 0) {
      /* peer close_notify may already have been processed in a read */
      break;
    }
  }
  vlog("close: %s", R.close);
}

static WOLFSSL_SESSION *g_sess;

/* Returns 0 ok, else exit code. */
static int run_connection(WOLFSSL_CTX *ctx, int server, int resuming) {
  res_reset();
  g_deadline = now_s() + g.timeout_s;
  g_tref = now_s();
  WOLFSSL *ssl = wolfSSL_new(ctx);
  if (!ssl || !setup_ssl(ssl, server)) { strcpy(R.reason, "ssl_setup_failed"); return 1; }
  if (!server && resuming && g_sess) {
    if (wolfSSL_set_session(ssl, g_sess) != WOLFSSL_SUCCESS) fprintf(stderr, "set_session failed\n");
    if (g.early_data) {
      char *ed = malloc(g.early_data + 32);
      snprintf(ed, g.early_data + 1, "wolf-client-early0:");
      for (int i = (int)strlen(ed); i < g.early_data; i++) ed[i] = 'E';
      int outsz = 0;
      for (;;) {
        int r = wolfSSL_write_early_data(ssl, ed, g.early_data, &outsz);
        if (r >= 0) { vlog("write_early_data -> %d written=%d", r, outsz); break; }
        int e = wolfSSL_get_error(ssl, r);
        if (e != WOLFSSL_ERROR_WANT_READ && e != WOLFSSL_ERROR_WANT_WRITE) {
          err_line(ssl, r, "write_early_data");
          break;
        }
        if (wait_event(ssl, e == WOLFSSL_ERROR_WANT_WRITE, -1) <= 0) break;
      }
      free(ed);
    }
  }
  if (server && g.max_early_data) {
    char ed[4096];
    int outsz = 0;
    for (;;) {
      int r = wolfSSL_read_early_data(ssl, ed, sizeof(ed), &outsz);
      if (r > 0 && outsz > 0) { printf("EARLY %.*s\n", outsz < 48 ? outsz : 48, ed); continue; }
      if (r >= 0) break;
      int e = wolfSSL_get_error(ssl, r);
      if (e != WOLFSSL_ERROR_WANT_READ && e != WOLFSSL_ERROR_WANT_WRITE) break;
      if (wait_event(ssl, 0, -1) <= 0) break;
    }
  }
  vlog("starting handshake%s", resuming ? " (resumption)" : "");
  int r = drive(ssl, server ? op_accept : op_connect, NULL, -1);
  if (r <= 0) {
    snprintf(R.reason, sizeof(R.reason), "%s", r == D_TIMEOUT ? "handshake_timeout" : "handshake_failed");
    fprintf(stderr, "handshake failed: err=%d\n", g_last_err);
    wolfSSL_free(ssl);
    return r == D_TIMEOUT ? 3 : 1;
  }
  record_params(ssl);
#ifdef WOLFSSL_EARLY_DATA
  R.early = wolfSSL_get_early_data_status(ssl);
#endif
  int ok = 1;
  if (server) {
    for (int i = 0; i < g.tickets; i++) {
      int tr = wolfSSL_send_SessionTicket(ssl);
      vlog("send_SessionTicket -> %d", tr);
      if (tr == WOLFSSL_SUCCESS) R.tickets_tx++;
    }
    if (g.post_auth) {
      int pr = wolfSSL_request_certificate(ssl);
      R.post_auth = pr == WOLFSSL_SUCCESS ? 1 : 0;
      vlog("request_certificate -> %d", pr);
      if (pr != WOLFSSL_SUCCESS) err_line(ssl, pr, "request_certificate");
    }
    ok = g.echo ? recv_phase(ssl, 1) : (g.expect_bytes <= 0 || recv_phase(ssl, 0));
    if (ok && !g.echo) ok = send_phase(ssl);
    if (ok && g.post_auth) {
      drain(ssl, 1500);
      WOLFSSL_X509 *pc = wolfSSL_get_peer_certificate(ssl);
      R.post_auth = pc ? 2 : R.post_auth;
      if (pc) wolfSSL_X509_free(pc);
    }
  } else {
    ok = send_phase(ssl);
    if (ok && g.expect_bytes > 0) ok = recv_phase(ssl, 0);
  }
  if (ok && !server && (g.resume && !resuming)) {
    drain(ssl, g.ticket_wait_ms);
    g_sess = wolfSSL_get1_session(ssl);
    if (!g_sess) { strcpy(R.reason, "no_session"); ok = 0; }
  } else if (ok && g.ticket_wait_ms > 0 && !server && g.close_mode[0] != 'a') {
    drain(ssl, 300);
  }
  if (ok && R.ku_err) { strcpy(R.reason, "key_update_error"); ok = 0; }
  if (g.linger_ms > 0 && strcmp(g.close_mode, "abort")) {
    /* drain() stops at the peer's close_notify (D_EOF) or after linger_ms */
    double end = now_s() + g.linger_ms / 1000.0;
    unsigned char b[4096];
    while (now_s() < end) {
      rbuf rb = {b, sizeof(b)};
      int rr = drive(ssl, op_read, &rb, (int)((end - now_s()) * 1000) + 1);
      if (rr > 0) { R.recv += rr; note_recv((char *)b, rr); continue; }
      if (rr == D_EOF && g_last_err == WOLFSSL_ERROR_ZERO_RETURN) break;
      if (rr != D_EOF) break;
    }
  }
#ifdef WOLF_INTERNAL
  if (ssl->dtls13EncryptEpoch) {
    R.wepoch = (long long)ssl->dtls13EncryptEpoch->epochNumber.n;
    R.wseq = (long long)ssl->dtls13EncryptEpoch->nextSeqNumber.n;
  }
  R.repoch = (long long)ssl->dtls13PeerEpoch.n;
#endif
  /* Print the result before closing: run_case.sh kills the peer as soon as an
     AWS-LC server exits, which can be while we wait for its close_notify. The
     close outcome follows on a "CLOSED" line (check.py merges it). */
  if (ok) { strcpy(R.status, "ok"); strcpy(R.reason, "none"); }
  strcpy(R.close, "pending");
  print_result();
  g_result_printed = 1;
  do_close(ssl);
  printf("CLOSED close=%s\n", R.close);
  fflush(stdout);
  if (strcmp(g.close_mode, "abort")) wolfSSL_free(ssl);
  if (ok) return 0;
  return strstr(R.reason, "timeout") ? 3 : 4;
}

static int usage(void) {
  fprintf(stderr,
          "usage: wolf_dtls --role client|server --port N [options]\n"
          "  --version 1.2|1.3|any  --min-version 1.2|1.3 (with any)\n"
          "  --cipher LIST  --groups LIST  --keyshare G|none (client)  --sigalgs LIST\n"
          "  --cert F --key F --ca F  --no-verify  --client-auth  --no-client-cert\n"
          "  --mtu N  --ch1-frag  --cookie on|off  --cid HEX|''  --alpn a,b  --srtp P\n"
          "  --records N --size B --pace N (read for --pace-ms MS, default 1, every N records) --expect-bytes B --echo --idle-ms MS --quiet-recv\n"
          "  --key-update N --key-update-every K\n"
          "  --resume [--resume-version V] [--early-data B]  --max-early-data B  --tickets N\n"
          "  --conns N  --post-auth  --close-mode notify|quiet|none|abort\n"
          "  --keylog F  --debug  --timeout S  --ticket-wait-ms MS  --no-ticket  --rcvbuf B  --linger-ms MS  -v\n");
  return 2;
}

int main(int argc, char **argv) {
  g_t0 = now_s();
  for (int i = 1; i < argc; i++) {
    const char *a = argv[i];
#define NEXT() (i + 1 < argc ? argv[++i] : (exit(usage()), (char *)NULL))
    if (!strcmp(a, "--role")) g.role = NEXT();
    else if (!strcmp(a, "--port")) g.port = atoi(NEXT());
    else if (!strcmp(a, "--version")) g.version = NEXT();
    else if (!strcmp(a, "--min-version")) g.min_version = NEXT();
    else if (!strcmp(a, "--cipher")) g.cipher = NEXT();
    else if (!strcmp(a, "--groups")) g.groups = NEXT();
    else if (!strcmp(a, "--keyshare")) g.keyshare = NEXT();
    else if (!strcmp(a, "--sigalgs")) g.sigalgs = NEXT();
    else if (!strcmp(a, "--cert")) g.cert = NEXT();
    else if (!strcmp(a, "--key")) g.key = NEXT();
    else if (!strcmp(a, "--ca")) g.ca = NEXT();
    else if (!strcmp(a, "--no-verify")) g.verify = 0;
    else if (!strcmp(a, "--client-auth")) g.client_auth = 1;
    else if (!strcmp(a, "--no-client-cert")) g.no_client_cert = 1;
    else if (!strcmp(a, "--mtu")) g.mtu = atoi(NEXT());
    else if (!strcmp(a, "--ch1-frag")) g.ch1_frag = 1;
    else if (!strcmp(a, "--cookie")) g.cookie = strcmp(NEXT(), "off") != 0;
    else if (!strcmp(a, "--cid")) g.cid = NEXT();
    else if (!strcmp(a, "--alpn")) g.alpn = NEXT();
    else if (!strcmp(a, "--srtp")) g.srtp = NEXT();
    else if (!strcmp(a, "--records")) g.records = atoi(NEXT());
    else if (!strcmp(a, "--size")) g.size = atoi(NEXT());
    else if (!strcmp(a, "--pace")) g.pace = atoi(NEXT());
    else if (!strcmp(a, "--pace-ms")) g.pace_ms = atoi(NEXT());
    else if (!strcmp(a, "--expect-bytes")) g.expect_bytes = atol(NEXT());
    else if (!strcmp(a, "--echo")) g.echo = 1;
    else if (!strcmp(a, "--idle-ms")) g.idle_ms = atoi(NEXT());
    else if (!strcmp(a, "--quiet-recv")) g.quiet_recv = 1;
    else if (!strcmp(a, "--key-update")) g.key_update = atoi(NEXT());
    else if (!strcmp(a, "--key-update-every")) g.key_update_every = atoi(NEXT());
    else if (!strcmp(a, "--resume")) g.resume = 1;
    else if (!strcmp(a, "--resume-version")) g.resume_version = NEXT();
    else if (!strcmp(a, "--early-data")) g.early_data = atoi(NEXT());
    else if (!strcmp(a, "--max-early-data")) g.max_early_data = atoi(NEXT());
    else if (!strcmp(a, "--tickets")) g.tickets = atoi(NEXT());
    else if (!strcmp(a, "--conns")) g.conns = atoi(NEXT());
    else if (!strcmp(a, "--post-auth")) g.post_auth = 1;
    else if (!strcmp(a, "--close-mode")) g.close_mode = NEXT();
    else if (!strcmp(a, "--keylog")) g.keylog = NEXT();
    else if (!strcmp(a, "--debug")) g.debug = 1;
    else if (!strcmp(a, "--timeout")) g.timeout_s = atoi(NEXT());
    else if (!strcmp(a, "--ticket-wait-ms")) g.ticket_wait_ms = atoi(NEXT());
    else if (!strcmp(a, "--no-ticket")) g.no_ticket = 1;
    else if (!strcmp(a, "--rcvbuf")) g.rcvbuf = atoi(NEXT());
    else if (!strcmp(a, "--linger-ms")) g.linger_ms = atoi(NEXT());
    else if (!strcmp(a, "-v")) g.verbose = 1;
    else return usage();
  }
  if (!g.role || (strcmp(g.role, "client") && strcmp(g.role, "server")) || g.port <= 0) return usage();
  if (g.key_update_every < 1) g.key_update_every = 1;
  int server = !strcmp(g.role, "server");
  wolfSSL_Init();
  if (g.debug) wolfSSL_Debugging_ON();
  WOLFSSL_CTX *ctx = make_ctx(g.version, server);
  if (!ctx) { res_reset(); strcpy(R.reason, "ctx_setup_failed"); print_result(); return 2; }

  int rc = 0;
  memset(&g_peer, 0, sizeof(g_peer));
  g_peer.sin_family = AF_INET;
  if (server) {
    int fd = socket(AF_INET, SOCK_DGRAM, 0);
    int one = 1;
    setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
    setsockopt(fd, SOL_SOCKET, SO_RCVBUF, &g.rcvbuf, sizeof(g.rcvbuf));
    struct sockaddr_in sa = {0};
    sa.sin_family = AF_INET;
    sa.sin_port = htons(g.port);
    inet_pton(AF_INET, "127.0.0.1", &sa.sin_addr);
    if (bind(fd, (struct sockaddr *)&sa, sizeof(sa)) < 0) { perror("bind"); return 1; }
    g_fd = fd;
    printf("LISTENING 127.0.0.1:%d\n", g.port);
    fflush(stdout);
    for (int c = 0; c < g.conns; c++) {
      struct pollfd p = {fd, POLLIN, 0};
      if (poll(&p, 1, g.timeout_s * 1000) <= 0) {
        res_reset(); strcpy(R.reason, "no_client"); print_result(); return 3;
      }
      socklen_t pl = sizeof(g_peer);
      unsigned char tmp[16];
      ssize_t pn = recvfrom(fd, tmp, sizeof(tmp), MSG_PEEK, (struct sockaddr *)&g_peer, &pl);
      if (pn < 14 || tmp[0] != 22 || tmp[13] != 1) {  /* only a ClientHello starts a connection */
        recv(fd, tmp, sizeof(tmp), 0);
        c--;
        continue;
      }
      connect(fd, (struct sockaddr *)&g_peer, pl);
      fcntl(fd, F_SETFL, fcntl(fd, F_GETFL) | O_NONBLOCK);
      vlog("client %s:%d", inet_ntoa(g_peer.sin_addr), ntohs(g_peer.sin_port));
      g_result_printed = 0;
      rc = run_connection(ctx, 1, c > 0);
      if (!g_result_printed) print_result();
      struct sockaddr un = {0};
      un.sa_family = AF_UNSPEC;
      connect(fd, &un, sizeof(un));
      fcntl(fd, F_SETFL, fcntl(fd, F_GETFL) & ~O_NONBLOCK);
      if (rc) break;
    }
  } else {
    int nconn = g.resume ? 2 : 1;
    WOLFSSL_CTX *ctx2 = ctx;
    if (g.resume && g.resume_version) {
      ctx2 = make_ctx(g.resume_version, 0);
      if (!ctx2) return 2;
    }
    /* one socket for every connection, so a proxy sees one client address */
    int fd = socket(AF_INET, SOCK_DGRAM, 0);
    setsockopt(fd, SOL_SOCKET, SO_RCVBUF, &g.rcvbuf, sizeof(g.rcvbuf));
    g_peer.sin_port = htons(g.port);
    inet_pton(AF_INET, "127.0.0.1", &g_peer.sin_addr);
    connect(fd, (struct sockaddr *)&g_peer, sizeof(g_peer));
    fcntl(fd, F_SETFL, fcntl(fd, F_GETFL) | O_NONBLOCK);
    g_fd = fd;
    for (int c = 0; c < nconn; c++) {
      if (c) {  /* discard late datagrams of the previous connection */
        unsigned char junk[2048];
        usleep(300000);
        while (recv(fd, junk, sizeof(junk), 0) > 0) {}
      }
      g_result_printed = 0;
      rc = run_connection(c ? ctx2 : ctx, 0, c > 0);
      if (!g_result_printed) print_result();
      if (rc) break;
    }
    close(fd);
  }
  if (g_keylog) fclose(g_keylog);
  return rc;
}
