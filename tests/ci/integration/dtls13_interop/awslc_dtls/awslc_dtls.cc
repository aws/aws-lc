// awslc_dtls: standalone DTLS client/server over a real UDP socket, linked
// against the AWS-LC libssl/libcrypto of the dtls13 branch.
//
// Driven by a poll() loop on DTLSv1_get_timeout / DTLSv1_handle_timeout.
// Prints one machine-readable line at exit:  RESULT key=value ...
// Exit codes: 0 ok, 1 handshake/IO failure, 2 usage, 3 timeout,
//             4 handshake ok but data/key-update/close step failed.
//
// Build: see CMakeLists.txt / build.sh in this directory.
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <netdb.h>
#include <poll.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/time.h>
#include <unistd.h>

#include <string>
#include <vector>

#include <openssl/bio.h>
#include <openssl/err.h>
#include <openssl/ssl.h>
#include <openssl/x509.h>

namespace {

struct Opts {
  std::string role;  // client | server
  std::string host = "127.0.0.1";
  std::string bind = "127.0.0.1";
  int port = 0;
  std::string min_version = "1.3", max_version = "1.3";
  std::string cipher, groups, sigalgs;
  std::string cert, key, chain, ca, sni, alpn, srtp;
  bool client_auth = false;
  bool verify_peer = false;
  std::string save_session, load_session;
  int mtu = 0;
  int key_update = 0;           // number of KeyUpdates to initiate
  int key_update_every = 1;     // records between KeyUpdates
  std::string key_update_mode = "with-read";  // write-only | with-read
  bool key_update_requested = true;           // update_requested vs not
  int records = 1;              // records to send
  int size = 32;                // bytes per record
  long expect_bytes = 1;        // bytes to read before finishing (0: none)
  bool echo = false;            // server: echo what is read
  int idle_ms = 1500;           // echo mode / drain: stop after idle
  std::string close_mode = "notify";  // notify | quiet | none
  bool hrr = false;
  std::string keylog;
  int conns = 1;                // server: connections to serve in sequence
  int timeout_s = 20;
  int ticket_wait_ms = 1500;    // wait for tickets when --save-session
  bool verbose = false;
  bool no_ticket = false;
  bool recv_first = false;      // client: read expect-bytes before sending
  int ku_burst = 1;             // SSL_key_update calls back to back at each KeyUpdate point
  int pace_us = 0;              // sleep after each application record sent
  int wait_close_ms = 0;        // after the transfer, wait this long for the peer's close/alert
};

Opts g;
FILE *g_keylog = nullptr;

double now_s() {
  struct timeval tv;
  gettimeofday(&tv, nullptr);
  return tv.tv_sec + tv.tv_usec / 1e6;
}
const double g_t0 = now_s();

void vlog(const char *fmt, ...) {
  if (!g.verbose) return;
  va_list ap;
  va_start(ap, fmt);
  fprintf(stderr, "[%8.3f %s] ", now_s() - g_t0, g.role.c_str());
  vfprintf(stderr, fmt, ap);
  fputc('\n', stderr);
  va_end(ap);
}

std::string g_first_err;  // first OpenSSL error string seen (reported as err= in RESULT)

void err_dump(const char *what) {
  unsigned long e;
  while ((e = ERR_get_error()) != 0) {
    char buf[256];
    ERR_error_string_n(e, buf, sizeof(buf));
    if (g_first_err.empty()) g_first_err = buf;
    fprintf(stderr, "[%s] openssl-error: %s\n", what, buf);
  }
}

std::string hex(const uint8_t *p, size_t n) {
  static const char *d = "0123456789abcdef";
  std::string s;
  for (size_t i = 0; i < n; i++) {
    s += d[p[i] >> 4];
    s += d[p[i] & 15];
  }
  return s;
}

// ---- wire sniffer for the HRR / cookie-echo log (plaintext epoch-0 only) ----
struct Sniff {
  int ch_sent = 0, ch_with_cookie = 0, ch_cookie_len = 0;
  int hrr_seen = 0, sh_seen = 0;
  int dgrams_in = 0, dgrams_out = 0;
};
Sniff g_sniff;

const uint8_t kHRRRandom[32] = {
    0xCF, 0x21, 0xAD, 0x74, 0xE5, 0x9A, 0x61, 0x11, 0xBE, 0x1D, 0x8C,
    0x02, 0x1E, 0x65, 0xB8, 0x91, 0xC2, 0xA2, 0x11, 0x16, 0x7A, 0xBB,
    0x8C, 0x5E, 0x07, 0x9E, 0x09, 0xE2, 0xC8, 0xA8, 0x33, 0x9C};

void sniff_dgram(const uint8_t *b, size_t n, bool outgoing) {
  size_t off = 0;
  while (off + 13 <= n) {
    uint8_t type = b[off];
    if (type != 22) {
      // Unified-header or non-handshake record: lengths are not
      // self-describing in general, stop parsing this datagram.
      return;
    }
    uint16_t epoch = (b[off + 3] << 8) | b[off + 4];
    size_t len = (b[off + 11] << 8) | b[off + 12];
    if (off + 13 + len > n) return;
    const uint8_t *f = b + off + 13;
    if (epoch == 0 && len >= 12) {
      uint8_t mt = f[0];
      uint32_t fo = (f[6] << 16) | (f[7] << 8) | f[8];
      uint32_t fl = (f[9] << 16) | (f[10] << 8) | f[11];
      const uint8_t *body = f + 12;
      size_t blen = len - 12;
      if (fo == 0) {  // first fragment may be truncated (fl > blen): parse what is there
        if (mt == 1 && outgoing && blen >= 35) {
          size_t p = 34;
          size_t sid = body[p];
          p += 1 + sid;
          if (p < blen) {
            size_t ck = body[p];
            g_sniff.ch_sent++;
            if (ck == 0) {
              // DTLS 1.3 uses the cookie *extension* (44); legacy cookie is 0.
              size_t q = p + 1;
              if (q + 2 <= blen) {
                size_t cs = (body[q] << 8) | body[q + 1];
                q += 2 + cs;
                if (q < blen) {
                  q += 1 + body[q];
                  if (q + 2 <= blen) {
                    size_t el = (body[q] << 8) | body[q + 1];
                    q += 2;
                    size_t end = q + el < blen ? q + el : blen;
                    while (q + 4 <= end) {
                      unsigned t = (body[q] << 8) | body[q + 1];
                      size_t l = (body[q + 2] << 8) | body[q + 3];
                      if (t == 44 && q + 6 <= end && l >= 2) {  // may be truncated by fragmentation
                        g_sniff.ch_with_cookie++;
                        g_sniff.ch_cookie_len = (body[q + 4] << 8) | body[q + 5];
                      }
                      q += 4 + l;
                    }
                  }
                }
              }
            }
          }
        } else if (mt == 2 && !outgoing && blen >= 34 && fl <= blen) {
          g_sniff.sh_seen++;
          if (memcmp(body + 2, kHRRRandom, 32) == 0) g_sniff.hrr_seen++;
        }
      }
    }
    off += 13 + len;
  }
}

// ---- datagram BIO over a connected, non-blocking UDP socket ----
int g_fd = -1;
int dg_write(BIO *b, const char *buf, int len) {
  BIO_clear_retry_flags(b);
  ssize_t r = send(g_fd, buf, len, 0);
  if (r < 0) {
    if (errno == EAGAIN || errno == EWOULDBLOCK) {
      BIO_set_retry_write(b);
      return -1;
    }
    vlog("send errno=%d (%s)", errno, strerror(errno));
    if (errno == ECONNREFUSED) {  // peer not listening: behave like a drop
      return len;
    }
    return -1;
  }
  g_sniff.dgrams_out++;
  sniff_dgram((const uint8_t *)buf, len, true);
  return (int)r;
}
int dg_read(BIO *b, char *buf, int len) {
  BIO_clear_retry_flags(b);
  ssize_t r = recv(g_fd, buf, len, 0);
  if (r < 0) {
    if (errno == EAGAIN || errno == EWOULDBLOCK || errno == ECONNREFUSED) {
      BIO_set_retry_read(b);
      return -1;
    }
    return -1;
  }
  g_sniff.dgrams_in++;
  sniff_dgram((const uint8_t *)buf, r, false);
  return (int)r;
}
long dg_ctrl(BIO *, int cmd, long, void *) {
  switch (cmd) {
    case BIO_CTRL_FLUSH:
      return 1;
    case BIO_CTRL_DGRAM_QUERY_MTU:
      return 1500;
    default:
      return 0;
  }
}
int dg_create(BIO *b) {
  BIO_set_init(b, 1);
  return 1;
}

BIO_METHOD *dg_method() {
  static BIO_METHOD *m = nullptr;
  if (!m) {
    m = BIO_meth_new(BIO_get_new_index() | BIO_TYPE_SOURCE_SINK, "dgram-sniff");
    BIO_meth_set_write(m, dg_write);
    BIO_meth_set_read(m, dg_read);
    BIO_meth_set_ctrl(m, dg_ctrl);
    BIO_meth_set_create(m, dg_create);
  }
  return m;
}

// ---- generic non-blocking driver ----
double g_deadline = 0;

enum Drive { D_OK = 1, D_FAIL = 0, D_TIMEOUT = -2, D_EOF = -3 };

// Wait for the socket to be readable or for the DTLS timer.
// Returns false on overall-deadline expiry.
bool wait_event(SSL *ssl, bool want_write, int extra_cap_ms) {
  double now = now_s();
  if (now >= g_deadline) return false;
  int wait_ms = (int)((g_deadline - now) * 1000);
  struct timeval tv;
  bool has_timer = DTLSv1_get_timeout(ssl, &tv) == 1;
  int timer_ms = -1;
  if (has_timer) timer_ms = (int)(tv.tv_sec * 1000 + tv.tv_usec / 1000);
  if (has_timer && timer_ms < wait_ms) wait_ms = timer_ms;
  if (extra_cap_ms >= 0 && extra_cap_ms < wait_ms) wait_ms = extra_cap_ms;
  struct pollfd p = {g_fd, (short)(want_write ? POLLOUT : POLLIN), 0};
  int pr = poll(&p, 1, wait_ms < 0 ? 0 : wait_ms);
  if (pr == 0 && has_timer && timer_ms <= wait_ms) {
    int r = DTLSv1_handle_timeout(ssl);
    vlog("DTLSv1_handle_timeout -> %d", r);
  }
  return true;
}

int g_last_err = 0;
// Run |op| until it returns > 0. |idle_ms| >= 0 turns a quiet period into
// D_EOF for read ops (so drain loops can end).
template <typename F>
int drive(SSL *ssl, F op, int idle_ms = -1) {
  double idle_start = now_s();
  for (;;) {
    ERR_clear_error();
    int r = op();
    if (r > 0) return r;
    int e = SSL_get_error(ssl, r);
    g_last_err = e;
    if (e == SSL_ERROR_WANT_READ || e == SSL_ERROR_WANT_WRITE) {
      int cap = -1;
      if (idle_ms >= 0) {
        double left = idle_ms - (now_s() - idle_start) * 1000;
        if (left <= 0) return D_EOF;
        cap = (int)left;
      }
      if (!wait_event(ssl, e == SSL_ERROR_WANT_WRITE, cap)) return D_TIMEOUT;
      continue;
    }
    if (e == SSL_ERROR_ZERO_RETURN) return D_EOF;
    return D_FAIL;
  }
}

// ---- session save ----
SSL_SESSION *g_last_session = nullptr;
int g_conn_idx = 0;  // client --conns: index of the current connection
int new_session_cb(SSL *, SSL_SESSION *s) {
  vlog("new session ticket received");
  if (g_last_session) SSL_SESSION_free(g_last_session);
  g_last_session = s;
  return 1;  // we keep the reference
}

void keylog_cb(const SSL *, const char *line) {
  if (g_keylog) {
    fprintf(g_keylog, "%s\n", line);
    fflush(g_keylog);
  }
}

int alpn_select_cb(SSL *, const uint8_t **out, uint8_t *outlen, const uint8_t *in,
                   unsigned inlen, void *) {
  const std::string &want = g.alpn;
  size_t p = 0;
  while (p < want.size()) {
    size_t c = want.find(',', p);
    if (c == std::string::npos) c = want.size();
    std::string tok = want.substr(p, c - p);
    for (unsigned i = 0; i < inlen;) {
      unsigned l = in[i];
      if (i + 1 + l > inlen) break;
      if (l == tok.size() && memcmp(in + i + 1, tok.data(), l) == 0) {
        *out = in + i + 1;
        *outlen = l;
        return SSL_TLSEXT_ERR_OK;
      }
      i += 1 + l;
    }
    p = c + 1;
  }
  return SSL_TLSEXT_ERR_NOACK;
}

int parse_version(const std::string &v) {
  if (v == "1.3") return DTLS1_3_VERSION;
  if (v == "1.2") return DTLS1_2_VERSION;
  if (v == "1.0") return DTLS1_VERSION;
  return -1;
}
const char *version_name(int v) {
  switch (v) {
    case DTLS1_3_VERSION: return "DTLS1.3";
    case DTLS1_2_VERSION: return "DTLS1.2";
    case DTLS1_VERSION: return "DTLS1.0";
  }
  return "unknown";
}

SSL_CTX *make_ctx(bool server) {
  SSL_CTX *ctx = SSL_CTX_new(DTLS_method());
  if (!ctx) return nullptr;
  int mn = parse_version(g.min_version), mx = parse_version(g.max_version);
  if (mn < 0 || mx < 0) {
    fprintf(stderr, "bad version\n");
    return nullptr;
  }
  if (!SSL_CTX_set_min_proto_version(ctx, mn) || !SSL_CTX_set_max_proto_version(ctx, mx)) {
    fprintf(stderr, "set proto version failed\n");
    err_dump("version");
    return nullptr;
  }
  if (!g.cipher.empty()) {
    // TLS 1.3 names (TLS_*) go to the ciphersuites list, others to the legacy list.
    std::string t13, old;
    size_t p = 0;
    while (p <= g.cipher.size()) {
      size_t c = g.cipher.find(':', p);
      if (c == std::string::npos) c = g.cipher.size();
      std::string tok = g.cipher.substr(p, c - p);
      if (!tok.empty()) (tok.rfind("TLS_", 0) == 0 ? t13 : old) += (tok + ":");
      p = c + 1;
    }
    if (!t13.empty()) {
      t13.pop_back();
      if (!SSL_CTX_set_ciphersuites(ctx, t13.c_str())) {
        fprintf(stderr, "set_ciphersuites(%s) failed\n", t13.c_str());
        err_dump("cipher");
        return nullptr;
      }
    }
    if (!old.empty()) {
      old.pop_back();
      if (!SSL_CTX_set_cipher_list(ctx, old.c_str())) {
        fprintf(stderr, "set_cipher_list(%s) failed\n", old.c_str());
        err_dump("cipher");
        return nullptr;
      }
    }
  }
  std::string groups = g.groups;
  if (groups.empty() && g.hrr) groups = server ? "P-256" : "X25519:P-256";
  if (!groups.empty() && !SSL_CTX_set1_groups_list(ctx, groups.c_str())) {
    fprintf(stderr, "set1_groups_list(%s) failed\n", groups.c_str());
    err_dump("groups");
    return nullptr;
  }
  if (!g.sigalgs.empty() && !SSL_CTX_set1_sigalgs_list(ctx, g.sigalgs.c_str())) {
    fprintf(stderr, "set1_sigalgs_list(%s) failed\n", g.sigalgs.c_str());
    err_dump("sigalgs");
    return nullptr;
  }
  std::string certfile = !g.chain.empty() ? g.chain : g.cert;
  if (!certfile.empty()) {
    if (!SSL_CTX_use_certificate_chain_file(ctx, certfile.c_str())) {
      fprintf(stderr, "cannot load cert %s\n", certfile.c_str());
      err_dump("cert");
      return nullptr;
    }
    if (g.key.empty() || !SSL_CTX_use_PrivateKey_file(ctx, g.key.c_str(), SSL_FILETYPE_PEM)) {
      fprintf(stderr, "cannot load key %s\n", g.key.c_str());
      err_dump("key");
      return nullptr;
    }
  }
  if (!g.ca.empty() && !SSL_CTX_load_verify_locations(ctx, g.ca.c_str(), nullptr)) {
    fprintf(stderr, "cannot load CA %s\n", g.ca.c_str());
    err_dump("ca");
    return nullptr;
  }
  if (server) {
    if (g.client_auth)
      SSL_CTX_set_verify(ctx, SSL_VERIFY_PEER | SSL_VERIFY_FAIL_IF_NO_PEER_CERT, nullptr);
    SSL_CTX_set_session_id_context(ctx, (const uint8_t *)"awslc_dtls", 10);
  } else {
    SSL_CTX_set_verify(ctx, g.verify_peer ? SSL_VERIFY_PEER : SSL_VERIFY_NONE, nullptr);
    SSL_CTX_set_session_cache_mode(ctx, SSL_SESS_CACHE_CLIENT | SSL_SESS_CACHE_NO_INTERNAL);
    SSL_CTX_sess_set_new_cb(ctx, new_session_cb);
  }
  if (g.no_ticket) SSL_CTX_set_options(ctx, SSL_OP_NO_TICKET);
  if (!g.alpn.empty()) {
    if (server) {
      SSL_CTX_set_alpn_select_cb(ctx, alpn_select_cb, nullptr);
    } else {
      std::vector<uint8_t> wire;
      size_t p = 0;
      while (p < g.alpn.size()) {
        size_t c = g.alpn.find(',', p);
        if (c == std::string::npos) c = g.alpn.size();
        wire.push_back((uint8_t)(c - p));
        wire.insert(wire.end(), g.alpn.begin() + p, g.alpn.begin() + c);
        p = c + 1;
      }
      SSL_CTX_set_alpn_protos(ctx, wire.data(), wire.size());
    }
  }
  if (!g.srtp.empty() && SSL_CTX_set_srtp_profiles(ctx, g.srtp.c_str()) != 1) {
    fprintf(stderr, "set_srtp_profiles(%s) failed\n", g.srtp.c_str());
    err_dump("srtp");
    return nullptr;
  }
  if (!g.keylog.empty()) {
    g_keylog = fopen(g.keylog.c_str(), "a");
    if (!g_keylog) {
      perror("keylog");
      return nullptr;
    }
    SSL_CTX_set_keylog_callback(ctx, keylog_cb);
  }
  return ctx;
}

// Result state, printed at exit.
struct Result {
  std::string status = "fail", reason = "init";
  std::string version, cipher, group, sigalg, alpn, srtp, srtp_ekm;
  int resumed = 0;
  long sent = 0, recv = 0;
  int ku_done = 0, ku_err = 0;
  std::string close = "";
  std::string peer_close;
  int exit_code = 1;
};
Result R;

std::string esc_err() {
  std::string e = g_first_err.empty() ? "-" : g_first_err;
  for (char &c : e)
    if (c == ' ') c = '_';
  return e;
}

void print_result() {
  printf("RESULT role=%s status=%s reason=%s version=%s cipher=%s group=%s sigalg=%s "
         "resumed=%d alpn=%s srtp=%s srtp_ekm=%s sent=%ld recv=%ld key_updates=%d "
         "ku_mode=%s hrr=%d ch_sent=%d ch_cookie_echo=%d cookie_len=%d dgrams_out=%d "
         "dgrams_in=%d close=%s peer_close=%s err=%s\n",
         g.role.c_str(), R.status.c_str(), R.reason.c_str(), R.version.c_str(),
         R.cipher.c_str(), R.group.c_str(), R.sigalg.c_str(), R.resumed, R.alpn.c_str(),
         R.srtp.c_str(), R.srtp_ekm.c_str(), R.sent, R.recv, R.ku_done,
         g.key_update_mode.c_str(), g_sniff.hrr_seen, g_sniff.ch_sent,
         g_sniff.ch_with_cookie, g_sniff.ch_cookie_len, g_sniff.dgrams_out,
         g_sniff.dgrams_in, R.close.c_str(), R.peer_close.empty() ? "-" : R.peer_close.c_str(),
         esc_err().c_str());
  fflush(stdout);
}

void record_params(SSL *ssl) {
  R.version = version_name(SSL_version(ssl));
  const SSL_CIPHER *c = SSL_get_current_cipher(ssl);
  R.cipher = c ? SSL_CIPHER_get_name(c) : "";
  const char *gn = SSL_get_group_name(SSL_get_group_id(ssl));
  R.group = gn ? gn : "";
  uint16_t sa = SSL_get_peer_signature_algorithm(ssl);
  const char *san = sa ? SSL_get_signature_algorithm_name(sa, 1) : nullptr;
  R.sigalg = san ? san : (sa ? "unknown" : "none");
  R.resumed = SSL_session_reused(ssl);
  const uint8_t *ap;
  unsigned al;
  SSL_get0_alpn_selected(ssl, &ap, &al);
  R.alpn = al ? std::string((const char *)ap, al) : "none";
  const SRTP_PROTECTION_PROFILE *sp = SSL_get_selected_srtp_profile(ssl);
  if (sp) {
    R.srtp = sp->name;
    uint8_t ekm[60];
    if (SSL_export_keying_material(ssl, ekm, sizeof(ekm), "EXTRACTOR-dtls_srtp", 19,
                                   nullptr, 0, 0)) {
      R.srtp_ekm = hex(ekm, sizeof(ekm));
    }
  } else {
    R.srtp = "none";
  }
  vlog("negotiated: version=%s cipher=%s group=%s sigalg=%s resumed=%d alpn=%s srtp=%s",
       R.version.c_str(), R.cipher.c_str(), R.group.c_str(), R.sigalg.c_str(), R.resumed,
       R.alpn.c_str(), R.srtp.c_str());
  vlog("hello_retry_request seen=%d client_hellos_sent=%d with_cookie_ext=%d cookie_len=%d",
       g_sniff.hrr_seen, g_sniff.ch_sent, g_sniff.ch_with_cookie, g_sniff.ch_cookie_len);
}

std::string make_payload(int idx, int size) {
  std::string s;
  char head[64];
  snprintf(head, sizeof(head), "awslc-%s-rec%d:", g.role.c_str(), idx);
  s = head;
  while ((int)s.size() < size) s += (char)('a' + (s.size() % 26));
  s.resize(size);
  return s;
}

bool do_key_update(SSL *ssl, int n) {
  int type = g.key_update_requested ? SSL_KEY_UPDATE_REQUESTED : SSL_KEY_UPDATE_NOT_REQUESTED;
  vlog("SSL_key_update #%d (%s, mode=%s, burst=%d)", n,
       g.key_update_requested ? "update_requested" : "update_not_requested",
       g.key_update_mode.c_str(), g.ku_burst);
  for (int b = 0; b < g.ku_burst; b++) {
    if (!SSL_key_update(ssl, type)) {
      if (b == 0) {
        err_dump("key_update");
        R.ku_err++;
        return false;
      }
      vlog("burst call %d refused", b + 1);  // later calls may be refused while one is pending
      ERR_clear_error();
    }
  }
  R.ku_done++;
  if (g.key_update_mode == "with-read") {
    // F2: in DTLS 1.3 the KeyUpdate is only flushed from the read path.
    uint8_t tmp[2048];
    ERR_clear_error();
    SSL_peek(ssl, tmp, sizeof(tmp));  // non-blocking; may return WANT_READ
  }
  return true;
}

// Non-blocking read pass used between paced writes: consumes (and counts) application data so the read path keeps
// running (an unread buffered record makes SSL_peek/SSL_read return without reading more datagrams).
void service_reads(SSL *ssl) {
  uint8_t tmp[16384];
  for (int i = 0; i < 64; i++) {
    ERR_clear_error();
    int r = SSL_read(ssl, tmp, sizeof(tmp));
    if (r <= 0) break;
    R.recv += r;
  }
}

// Sleep |g.pace_us| between records but keep the stack running: wait on the socket and the DTLS
// timer, and let the read path process incoming datagrams (ACKs, KeyUpdates) via a non-blocking peek.
void pace(SSL *ssl) {
  if (g.pace_us < 1000) {  // bulk sends: sleep, and run the read path only every 64th record
    static unsigned n = 0;
    usleep(g.pace_us);
    if ((++n & 63) != 0 || (g.key_update > 0 && g.key_update_mode == "write-only")) return;
    struct timeval tv;
    if (DTLSv1_get_timeout(ssl, &tv) == 1 && tv.tv_sec == 0 && tv.tv_usec == 0) DTLSv1_handle_timeout(ssl);
    service_reads(ssl);
    return;
  }
  double end = now_s() + g.pace_us / 1e6;
  for (;;) {
    double left = end - now_s();
    if (left <= 0) break;
    struct timeval tv;
    int wait_ms = (int)(left * 1000) + (left * 1000 > (int)(left * 1000) ? 1 : 0);
    if (DTLSv1_get_timeout(ssl, &tv) == 1) {
      int t = (int)(tv.tv_sec * 1000 + tv.tv_usec / 1000);
      if (t < wait_ms) wait_ms = t;
    }
    struct pollfd p = {g_fd, POLLIN, 0};
    poll(&p, 1, wait_ms);
    if (DTLSv1_get_timeout(ssl, &tv) == 1 && tv.tv_sec == 0 && tv.tv_usec == 0)
      DTLSv1_handle_timeout(ssl);
    if (g.key_update > 0 && g.key_update_mode == "write-only") continue;  // F2 mode never reads
    service_reads(ssl);
  }
}

bool send_phase(SSL *ssl) {
  for (int i = 0; i < g.records; i++) {
    if (g.key_update > R.ku_done && i % g.key_update_every == 0 && i > 0) {
      do_key_update(ssl, R.ku_done + 1);
    }
    std::string p = make_payload(i, g.size);
    int r = drive(ssl, [&] { return SSL_write(ssl, p.data(), (int)p.size()); });
    if (r <= 0) {
      R.reason = r == D_TIMEOUT ? "timeout_in_write" : "write_failed";
      err_dump("write");
      return false;
    }
    R.sent += r;
    vlog("sent record %d (%d bytes)", i, r);
    if (g.pace_us > 0) pace(ssl);
    if (g.key_update > 0 && g.key_update_mode == "with-read") {
      // with-read: let the read path run between writes, which is what processes the peer's
      // ACK of our KeyUpdate and flushes pending KeyUpdates (write-only mode never does).
      service_reads(ssl);
    }
  }
  // any KeyUpdates not yet issued (e.g. single record): issue after data
  while (g.key_update > R.ku_done) {
    do_key_update(ssl, R.ku_done + 1);
    if (g.records > 0 || true) {
      // write one more record so the new keys are exercised
      std::string p = make_payload(g.records + R.ku_done, g.size);
      int r = drive(ssl, [&] { return SSL_write(ssl, p.data(), (int)p.size()); });
      if (r <= 0) {
        R.reason = "write_after_keyupdate_failed";
        err_dump("write");
        return false;
      }
      R.sent += r;
    }
  }
  return true;
}

bool recv_phase(SSL *ssl, bool echo) {
  std::vector<uint8_t> buf(65536);
  long want = g.expect_bytes;
  while (echo || R.recv < want) {
    int r = drive(ssl, [&] { return SSL_read(ssl, buf.data(), (int)buf.size()); },
                  echo ? g.idle_ms : -1);
    if (r == D_EOF) {
      if (echo || R.recv >= want) return true;
      R.reason = "eof_before_data";
      return false;
    }
    if (r <= 0) {
      R.reason = r == D_TIMEOUT ? "timeout_in_read" : "read_failed";
      err_dump("read");
      return false;
    }
    R.recv += r;
    vlog("received %d bytes (total %ld)", r, R.recv);
    if (echo) {
      int w = drive(ssl, [&] { return SSL_write(ssl, buf.data(), r); });
      if (w <= 0) {
        R.reason = "echo_write_failed";
        return false;
      }
      R.sent += w;
    }
  }
  return true;
}

void drain_tickets(SSL *ssl) {
  // DTLS 1.3 tickets arrive after the handshake; read until one is saved.
  uint8_t b[256];
  double end = now_s() + g.ticket_wait_ms / 1000.0;
  while (!g_last_session && now_s() < end) {
    int r = drive(ssl, [&] { return SSL_read(ssl, b, sizeof(b)); },
                  (int)((end - now_s()) * 1000));
    if (r <= 0) break;
    R.recv += r;
  }
}

void do_close(SSL *ssl) {
  if (g.close_mode == "none") {
    R.close = "none";
    return;
  }
  if (g.close_mode == "quiet") {
    SSL_set_quiet_shutdown(ssl, 1);
    SSL_shutdown(ssl);
    R.close = "quiet";
    return;
  }
  // notify: send close_notify, then wait for the peer's.
  double end = now_s() + 1.5;
  int r = 0;
  for (;;) {
    ERR_clear_error();
    r = SSL_shutdown(ssl);
    if (r == 1) {
      R.close = "notify-both";
      break;
    }
    if (now_s() > end) {
      R.close = "notify-sent";
      break;
    }
    if (r < 0) {
      int e = SSL_get_error(ssl, r);
      if (e != SSL_ERROR_WANT_READ && e != SSL_ERROR_WANT_WRITE) {
        R.close = "notify-error";
        break;
      }
    }
    struct pollfd p = {g_fd, POLLIN, 0};
    poll(&p, 1, 50);
    struct timeval tv;
    if (DTLSv1_get_timeout(ssl, &tv) == 1 && tv.tv_sec == 0 && tv.tv_usec == 0)
      DTLSv1_handle_timeout(ssl);
  }
  vlog("close: %s", R.close.c_str());
}

int usage() {
  fprintf(stderr,
          "usage: awslc_dtls --role client|server --port N [options]\n"
          "  --host H (client)   --bind H (server)\n"
          "  --min-version 1.2|1.3  --max-version 1.2|1.3\n"
          "  --cipher LIST (TLS_AES_128_GCM_SHA256:... or 1.2 names)\n"
          "  --groups LIST (e.g. X25519MLKEM768:X25519:P-256)  --sigalgs LIST\n"
          "  --cert F --key F [--chain F]  --ca F  --verify  --client-auth\n"
          "  --sni NAME  --alpn a,b  --srtp PROFILES  --no-ticket\n"
          "  --save-session F  --load-session F\n"
          "  --mtu N  --hrr\n"
          "  --key-update N  --key-update-every K  --key-update-mode write-only|with-read\n"
          "  --key-update-not-requested\n"
          "  --records N  --size B  --expect-bytes B  --echo  --idle-ms MS\n"
          "  --close-mode notify|quiet|none  --keylog F  --conns N (client: resume each)  --timeout S  -v\n"
          "  --recv-first (client: read before writing)  --key-update-burst B\n"
          "  --pace-us N (sleep after each record sent)  --wait-close-ms N (read until the peer closes)\n");
  return 2;
}

// Returns 0 ok, else exit code.
int run_connection(SSL_CTX *ctx, bool server) {
  R = Result();
  g_sniff = Sniff();
  g_deadline = now_s() + g.timeout_s;
  SSL *ssl = SSL_new(ctx);
  BIO *bio = BIO_new(dg_method());
  SSL_set_bio(ssl, bio, bio);
  if (g.mtu) SSL_set_mtu(ssl, g.mtu);
  if (server) {
    SSL_set_accept_state(ssl);
  } else {
    SSL_set_connect_state(ssl);
    if (!g.sni.empty()) SSL_set_tlsext_host_name(ssl, g.sni.c_str());
    if (g_conn_idx > 0 && g_last_session && g.load_session.empty()) {
      SSL_set_session(ssl, g_last_session);  // client --conns: resume the previous connection
    } else if (!g.load_session.empty()) {
      FILE *f = fopen(g.load_session.c_str(), "rb");
      if (!f) {
        R.reason = "cannot_open_session_file";
        return 1;
      }
      std::vector<uint8_t> d(1 << 16);
      size_t n = fread(d.data(), 1, d.size(), f);
      fclose(f);
      SSL_SESSION *s = SSL_SESSION_from_bytes(d.data(), n, ctx);
      if (!s) {
        R.reason = "bad_session_file";
        err_dump("session");
        return 1;
      }
      SSL_set_session(ssl, s);
      SSL_SESSION_free(s);
    }
  }
  vlog("starting handshake");
  int r = drive(ssl, [&] { return server ? SSL_accept(ssl) : SSL_connect(ssl); });
  if (r <= 0) {
    R.reason = r == D_TIMEOUT ? "handshake_timeout" : "handshake_failed";
    err_dump("handshake");
    fprintf(stderr, "handshake failed: ssl_error=%d\n", g_last_err);
    SSL_free(ssl);
    return r == D_TIMEOUT ? 3 : 1;
  }
  record_params(ssl);
  bool ok = true;
  if (server) {
    ok = g.echo ? recv_phase(ssl, true) : (g.expect_bytes <= 0 || recv_phase(ssl, false));
    if (ok && !g.echo) ok = send_phase(ssl);
  } else if (g.recv_first) {
    ok = g.expect_bytes <= 0 || recv_phase(ssl, false);
    if (ok) ok = send_phase(ssl);
  } else {
    ok = send_phase(ssl);
    if (ok && g.expect_bytes > 0) ok = recv_phase(ssl, false);
  }
  if (ok && !server && g.conns > 1 && g.save_session.empty()) drain_tickets(ssl);
  if (ok && !g.save_session.empty()) {
    drain_tickets(ssl);
    if (g_last_session) {
      uint8_t *out;
      size_t n;
      if (SSL_SESSION_to_bytes(g_last_session, &out, &n)) {
        FILE *f = fopen(g.save_session.c_str(), "wb");
        if (f) {
          fwrite(out, 1, n, f);
          fclose(f);
        }
        OPENSSL_free(out);
        vlog("saved session (%zu bytes)", n);
      }
    } else {
      R.reason = "no_ticket_received";
      ok = false;
    }
  }
  if (ok && R.ku_err) {
    R.reason = "key_update_error";
    ok = false;
  }
  if (g.wait_close_ms > 0) {
    std::vector<uint8_t> buf(65536);
    double end = now_s() + g.wait_close_ms / 1000.0;
    for (;;) {
      int left = (int)((end - now_s()) * 1000);
      if (left <= 0) {
        R.peer_close = "timeout";
        break;
      }
      int rr = drive(ssl, [&] { return SSL_read(ssl, buf.data(), (int)buf.size()); }, left);
      if (rr > 0) {
        R.recv += rr;
        continue;
      }
      if (rr == D_EOF && g_last_err == SSL_ERROR_ZERO_RETURN) R.peer_close = "close_notify";
      else if (rr == D_EOF) R.peer_close = "timeout";
      else R.peer_close = "error";
      if (rr == D_FAIL) err_dump("peer_close");
      break;
    }
    vlog("peer_close=%s", R.peer_close.c_str());
  }
  do_close(ssl);
  SSL_free(ssl);
  if (ok) {
    R.status = "ok";
    R.reason = "none";
    return 0;
  }
  return R.reason.find("timeout") != std::string::npos ? 3 : 4;
}

}  // namespace

int main(int argc, char **argv) {
  for (int i = 1; i < argc; i++) {
    std::string a = argv[i];
    auto next = [&]() -> std::string {
      if (i + 1 >= argc) {
        fprintf(stderr, "missing value for %s\n", a.c_str());
        exit(usage());
      }
      return argv[++i];
    };
    if (a == "--role") g.role = next();
    else if (a == "--host") g.host = next();
    else if (a == "--bind") g.bind = next();
    else if (a == "--port") g.port = atoi(next().c_str());
    else if (a == "--min-version") g.min_version = next();
    else if (a == "--max-version") g.max_version = next();
    else if (a == "--cipher") g.cipher = next();
    else if (a == "--groups") g.groups = next();
    else if (a == "--sigalgs") g.sigalgs = next();
    else if (a == "--cert") g.cert = next();
    else if (a == "--key") g.key = next();
    else if (a == "--chain") g.chain = next();
    else if (a == "--ca") g.ca = next();
    else if (a == "--verify") g.verify_peer = true;
    else if (a == "--client-auth") g.client_auth = true;
    else if (a == "--sni") g.sni = next();
    else if (a == "--alpn") g.alpn = next();
    else if (a == "--srtp") g.srtp = next();
    else if (a == "--no-ticket") g.no_ticket = true;
    else if (a == "--save-session") g.save_session = next();
    else if (a == "--load-session") g.load_session = next();
    else if (a == "--mtu") g.mtu = atoi(next().c_str());
    else if (a == "--hrr") g.hrr = true;
    else if (a == "--key-update") g.key_update = atoi(next().c_str());
    else if (a == "--key-update-every") g.key_update_every = atoi(next().c_str());
    else if (a == "--key-update-mode") g.key_update_mode = next();
    else if (a == "--key-update-not-requested") g.key_update_requested = false;
    else if (a == "--records" || a == "--count") g.records = atoi(next().c_str());
    else if (a == "--size") g.size = atoi(next().c_str());
    else if (a == "--expect-bytes") g.expect_bytes = atol(next().c_str());
    else if (a == "--echo") g.echo = true;
    else if (a == "--idle-ms") g.idle_ms = atoi(next().c_str());
    else if (a == "--close-mode") g.close_mode = next();
    else if (a == "--keylog") g.keylog = next();
    else if (a == "--conns") g.conns = atoi(next().c_str());
    else if (a == "--recv-first") g.recv_first = true;
    else if (a == "--key-update-burst") g.ku_burst = atoi(next().c_str());
    else if (a == "--pace-us") g.pace_us = atoi(next().c_str());
    else if (a == "--wait-close-ms") g.wait_close_ms = atoi(next().c_str());
    else if (a == "--timeout") g.timeout_s = atoi(next().c_str());
    else if (a == "-v" || a == "--verbose") g.verbose = true;
    else return usage();
  }
  if ((g.role != "client" && g.role != "server") || g.port <= 0) return usage();
  if (g.key_update_mode != "write-only" && g.key_update_mode != "with-read") return usage();
  if (g.key_update_every < 1) g.key_update_every = 1;
  bool server = g.role == "server";

  SSL_library_init();
  SSL_CTX *ctx = make_ctx(server);
  if (!ctx) {
    R.reason = "ctx_setup_failed";
    print_result();
    return 2;
  }

  int fd = socket(AF_INET, SOCK_DGRAM, 0);
  if (fd < 0) {
    perror("socket");
    return 1;
  }
  g_fd = fd;
  struct sockaddr_in sa;
  memset(&sa, 0, sizeof(sa));
  sa.sin_family = AF_INET;
  sa.sin_port = htons(g.port);
  int rc = 0;
  if (server) {
    inet_pton(AF_INET, g.bind.c_str(), &sa.sin_addr);
    int one = 1;
    setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
    if (bind(fd, (struct sockaddr *)&sa, sizeof(sa)) < 0) {
      perror("bind");
      return 1;
    }
    fprintf(stderr, "LISTENING %s:%d\n", g.bind.c_str(), g.port);
    for (int c = 0; c < g.conns; c++) {
      // Wait for the first datagram, then connect() the socket to its sender.
      struct pollfd p = {fd, POLLIN, 0};
      if (poll(&p, 1, g.timeout_s * 1000) <= 0) {
        R = Result();
        R.reason = "no_client";
        print_result();
        return 3;
      }
      struct sockaddr_in peer;
      socklen_t pl = sizeof(peer);
      uint8_t tmp[16];
      ssize_t pn = recvfrom(fd, tmp, sizeof(tmp), MSG_PEEK, (struct sockaddr *)&peer, &pl);
      // Only a plaintext ClientHello starts a connection; stale datagrams from
      // a previous connection (late ACKs, alerts) are discarded.
      if (pn < 14 || tmp[0] != 22 || tmp[13] != 1) {
        recv(fd, tmp, sizeof(tmp), 0);
        vlog("discarded stray datagram before connection %d", c + 1);
        c--;
        continue;
      }
      if (connect(fd, (struct sockaddr *)&peer, pl) < 0) {
        perror("connect");
        return 1;
      }
      int fl = fcntl(fd, F_GETFL);
      fcntl(fd, F_SETFL, fl | O_NONBLOCK);
      vlog("client %s:%d", inet_ntoa(peer.sin_addr), ntohs(peer.sin_port));
      rc = run_connection(ctx, true);
      R.exit_code = rc;
      print_result();
      // disconnect for the next client
      struct sockaddr un;
      memset(&un, 0, sizeof(un));
      un.sa_family = AF_UNSPEC;
      connect(fd, &un, sizeof(un));
      fl = fcntl(fd, F_GETFL);
      fcntl(fd, F_SETFL, fl & ~O_NONBLOCK);
      if (rc) break;
    }
  } else {
    struct addrinfo hints = {}, *res;
    hints.ai_family = AF_INET;
    hints.ai_socktype = SOCK_DGRAM;
    if (getaddrinfo(g.host.c_str(), nullptr, &hints, &res) != 0) {
      fprintf(stderr, "cannot resolve %s\n", g.host.c_str());
      return 1;
    }
    sa.sin_addr = ((struct sockaddr_in *)res->ai_addr)->sin_addr;
    freeaddrinfo(res);
    if (connect(fd, (struct sockaddr *)&sa, sizeof(sa)) < 0) {
      perror("connect");
      return 1;
    }
    fcntl(fd, F_SETFL, fcntl(fd, F_GETFL) | O_NONBLOCK);
    // --conns N on the client: N connections in sequence on the same socket (so a
    // proxy sees one client address), each resuming the session of the one before.
    for (g_conn_idx = 0; g_conn_idx < g.conns; g_conn_idx++) {
      if (g_conn_idx > 0) {
        usleep(300000);
        uint8_t junk[2048];
        while (recv(fd, junk, sizeof(junk), 0) > 0) {
        }
      }
      rc = run_connection(ctx, false);
      R.exit_code = rc;
      print_result();
      if (rc) break;
    }
  }
  return rc;
}
