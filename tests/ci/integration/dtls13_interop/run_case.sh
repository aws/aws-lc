#!/usr/bin/env bash
# Run one interop case: AWS-LC (awslc_dtls) against one peer.
#
# Usage: run_case.sh --id ID --peer PEER --role client|server [options]
#   --role      role of the AWS-LC endpoint (the peer takes the other role)
#   --cipher C  TLS 1.3 suite name, e.g. TLS_AES_128_GCM_SHA256 ("-" = default)
#   --group G   e.g. X25519MLKEM768 ("-" = default)
#   --cert N    name under certs/ (ecdsa-p256, ecdsa-p384, rsa2048, ed25519,
#               chain3, chain6k); default ecdsa-p256
#   --flags F   "a:<awslc_dtls flags>;p:<peer flags>"  (either part optional; {certs} is certs/)
#   --schedule S  proxy schedule file ("-" = none, direct connection); looked up as given,
#               then <peer>/S, then schedules/S. --seed N sets the proxy seed (default 1)
#   --expected E  pass | unsupported | known-bug:<id>      (default pass)
#   --outdir D  default $DTLS13_INTEROP_OUT/<peer>
#   --timeout S per-case wall limit for each endpoint (default 20)
#
# Prints one results.tsv row on stdout; logs go to <outdir>/<id>.{awslc,peer,proxy}.log.
# Exit code: 0 whenever a row was produced (verdict is in the row), 2 usage error.
#
# Verdicts: PASS, FAIL, EXPECTED-UNSUPPORTED, UNEXPECTED-PASS, KNOWN-BUG:<id>,
#           FIXED?:<id>, NO-PROXY.
#
# Peer definition: <peer>/peer.env (bash, sourced). See README.md.
set -uo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ID=; PEER=; ROLE=; CIPHER=-; GROUP=-; CERT=ecdsa-p256; FLAGS=; SCHED=-; EXPECTED=pass
OUTDIR=; TMO=20; SEED=${SEED:-1}
while [ $# -gt 0 ]; do
  case "$1" in
    --id) ID=$2; shift 2;; --peer) PEER=$2; shift 2;; --role) ROLE=$2; shift 2;;
    --cipher) CIPHER=$2; shift 2;; --group) GROUP=$2; shift 2;; --cert) CERT=$2; shift 2;;
    --flags) FLAGS=$2; shift 2;; --schedule) SCHED=$2; shift 2;; --expected) EXPECTED=$2; shift 2;;
    --outdir) OUTDIR=$2; shift 2;; --seed) SEED=$2; shift 2;; --timeout) TMO=$2; shift 2;;
    *) echo "unknown arg $1" >&2; exit 2;;
  esac
done
[ -n "$ID" ] && [ -n "$PEER" ] && { [ "$ROLE" = client ] || [ "$ROLE" = server ]; } || { sed -n 2,22p "$0" >&2; exit 2; }
[ -f "$HERE/$PEER/peer.env" ] || { echo "no $HERE/$PEER/peer.env" >&2; exit 2; }
OUTDIR="${OUTDIR:-${DTLS13_INTEROP_OUT:-$HERE/out}/$PEER}"; mkdir -p "$OUTDIR"; OUTDIR="$(cd "$OUTDIR" && pwd)"
CERTS="$HERE/certs"
AWSLC="${AWSLC_DTLS:-${DTLS13_INTEROP_OUT:-$HERE/out}/bin/awslc_dtls}"
LA="$OUTDIR/$ID.awslc.log"; LP="$OUTDIR/$ID.peer.log"; LX="$OUTDIR/$ID.proxy.log"; KL="$OUTDIR/$ID.keylog"
: > "$LA"; : > "$LP"; rm -f "$KL"

# ---- peer definition ----
PEER_DIR="$HERE/$PEER"
PEER_SERVER_CMD=; PEER_CLIENT_CMD=; PEER_SERVER_STDIN=; PEER_CLIENT_STDIN=
PEER_READY_REGEX=; PEER_OK_REGEX_SERVER=; PEER_OK_REGEX_CLIENT=; PEER_ENV=; PEER_CWD=.
peer_cipher() { echo "$1"; }   # overridable mappings
peer_group() { echo "$1"; }
# shellcheck disable=SC1090
. "$HERE/$PEER/peer.env"

# ---- split flags ----
AFLAGS=; PFLAGS=
IFS=';' read -ra parts <<< "$FLAGS"
for part in "${parts[@]:-}"; do
  case "$part" in a:*) AFLAGS="$AFLAGS ${part#a:}";; p:*) PFLAGS="$PFLAGS ${part#p:}";; "") ;;
    *) AFLAGS="$AFLAGS $part";; esac
done
# {certs} in either part is the certs/ directory, so case files carry no absolute paths
AFLAGS=${AFLAGS//\{certs\}/$CERTS}; PFLAGS=${PFLAGS//\{certs\}/$CERTS}

# ---- resolve certs ----
CERT_PEM="$CERTS/$CERT.pem"; CERT_KEY="$CERTS/$CERT.key"
[ -f "$CERT_PEM" ] || { echo "no cert $CERT_PEM" >&2; exit 2; }
LEAF="$CERT_PEM"; [ -f "$CERTS/$CERT.leaf.pem" ] && LEAF="$CERTS/$CERT.leaf.pem"
INTER=; [ -f "$CERTS/$CERT.inter.pem" ] && INTER="$CERTS/$CERT.inter.pem"
CA="$CERTS/ca.pem"

SERVER_PORT=$((20000 + (RANDOM % 20000)))
CLIENT_TARGET=$SERVER_PORT
PX="$HERE/proxy/proxy"
if [ "$SCHED" != "-" ] && [ -n "$SCHED" ]; then
  if [ ! -x "$PX" ]; then
    printf '%s\t%s\t%s\tNO-PROXY\t%s\t-\t-\t-\t-\t-\t-\t-\t-\t-\t-\t%s\t%s\n' "$ID" "$PEER" "$ROLE" "$EXPECTED" "$SCHED" "$OUTDIR/$ID"
    exit 0
  fi
  CLIENT_TARGET=proxy   # resolved by start_proxy once the proxy reports its port
fi

# ---- placeholder expansion ----
expand() { # $1 = template
  local t="$1" c g
  c=$CIPHER; g=$GROUP
  [ "$c" != "-" ] && c=$(peer_cipher "$c"); [ "$g" != "-" ] && g=$(peer_group "$g")
  # {name_opt:FLAG} -> "FLAG value" if value non-empty, else nothing
  local name val flag re='\{([a-z]+)_opt:([^}]*)\}'
  while [[ $t =~ $re ]]; do
    name=${BASH_REMATCH[1]}; flag=${BASH_REMATCH[2]}
    case $name in cipher) val=$c;; group) val=$g;; inter) val=$INTER;; *) val=;; esac
    [ "$val" = "-" ] && val=
    t=${t//"${BASH_REMATCH[0]}"/${val:+$flag $val}}
  done
  t=${t//\{port\}/$SERVER_PORT}; t=${t//\{target_port\}/$CLIENT_TARGET}
  t=${t//\{cert\}/$CERT_PEM}; t=${t//\{leaf\}/$LEAF}; t=${t//\{key\}/$CERT_KEY}
  t=${t//\{ca\}/$CA}; t=${t//\{keylog\}/$KL}; t=${t//\{pflags\}/$PFLAGS}
  t=${t//\{cipher\}/$c}; t=${t//\{group\}/$g}; t=${t//\{inter\}/$INTER}
  t=${t//\{clientcert\}/$CERTS/client-ecdsa-p256.pem}; t=${t//\{clientkey\}/$CERTS/client-ecdsa-p256.key}
  echo "$t"
}

awslc_args() {
  local a=(--timeout "$TMO" -v --keylog "$KL")
  [ "$CIPHER" != "-" ] && a+=(--cipher "$CIPHER")
  [ "$GROUP" != "-" ] && a+=(--groups "$GROUP")
  printf '%s\n' "${a[@]}"
}

PIDS=()
cleanup() { for p in "${PIDS[@]:-}"; do [ -n "$p" ] && kill "$p" 2>/dev/null; done; wait 2>/dev/null; }
trap cleanup EXIT

wait_ready() { # $1 logfile $2 regex
  local i
  for i in $(seq 1 50); do
    if [ -n "$2" ] && grep -Eq "$2" "$1" 2>/dev/null; then return 0; fi
    [ -z "$2" ] && { sleep 0.5; return 0; }
    sleep 0.1
  done
  return 1
}

run_peer() { # role of peer: server|client ; port
  local cmd stdin okre
  if [ "$1" = server ]; then cmd=$(expand "$PEER_SERVER_CMD"); stdin=$PEER_SERVER_STDIN
  else cmd=$(expand "$PEER_CLIENT_CMD"); stdin=$PEER_CLIENT_STDIN; fi
  echo "# $cmd" > "$LP"
  if [ -n "$stdin" ]; then
    setsid bash -c "cd $PEER_CWD; { $stdin; } | timeout $TMO env $PEER_ENV stdbuf -oL $cmd" >> "$LP" 2>&1 &
  else
    setsid bash -c "cd $PEER_CWD; timeout $TMO env $PEER_ENV stdbuf -oL $cmd" >> "$LP" 2>&1 < /dev/null &
  fi
  PIDS+=($!)
  PEER_PID=$!
}

start_proxy() {
  [ "$CLIENT_TARGET" != "$SERVER_PORT" ] || return 0
  local sf="$SCHED"; [ -f "$sf" ] || sf="$HERE/$PEER/$SCHED"; [ -f "$sf" ] || sf="$HERE/schedules/$SCHED"
  local pf="$OUTDIR/$ID.proxyport"; rm -f "$pf"
  "$PX" --listen 0 --upstream "127.0.0.1:$SERVER_PORT" --schedule "$sf" --seed "$SEED" \
    --pcap "$OUTDIR/$ID.pcap" --log "$OUTDIR/$ID.proxy.jsonl" --ready-file "$pf" \
    --idle-timeout $((TMO + 10)) > "$LX" 2>&1 &
  PIDS+=($!)
  local i; for i in $(seq 1 100); do [ -s "$pf" ] && break; sleep 0.05; done
  CLIENT_TARGET=$(cat "$pf" 2>/dev/null || echo "$SERVER_PORT")
}

START=$(date +%s.%N)
AW_RC=0; PEER_RC=0
mapfile -t AW_BASE < <(awslc_args)
if [ "$ROLE" = client ]; then
  # peer is the server
  run_peer server
  wait_ready "$LP" "$PEER_READY_REGEX" || echo "# peer not ready (regex $PEER_READY_REGEX)" >> "$LP"
  start_proxy
  echo "# awslc_dtls --role client --port $CLIENT_TARGET (via proxy: $SCHED) ${AW_BASE[*]} --cert $CERT_PEM --ca $CA --verify $AFLAGS" > "$LA"
  # shellcheck disable=SC2086
  "$AWSLC" --role client --port "$CLIENT_TARGET" "${AW_BASE[@]}" --ca "$CA" --verify $AFLAGS >> "$LA" 2>&1
  AW_RC=$?
  # let the peer finish printing, then stop it
  for i in 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20; do kill -0 "$PEER_PID" 2>/dev/null || break; sleep 0.25; done
  kill -- "-$PEER_PID" 2>/dev/null; wait "$PEER_PID" 2>/dev/null
else
  echo "# awslc_dtls --role server --port $SERVER_PORT ${AW_BASE[*]} --cert $CERT_PEM --key $CERT_KEY $AFLAGS" > "$LA"
  # shellcheck disable=SC2086
  "$AWSLC" --role server --port "$SERVER_PORT" "${AW_BASE[@]}" --cert "$CERT_PEM" --key "$CERT_KEY" --ca "$CA" $AFLAGS >> "$LA" 2>&1 &
  AW_PID=$!; PIDS+=($AW_PID)
  wait_ready "$LA" "LISTENING"
  start_proxy
  run_peer client
  wait "$AW_PID"; AW_RC=$?
  kill -- "-$PEER_PID" 2>/dev/null; wait "$PEER_PID" 2>/dev/null
fi
END=$(date +%s.%N)
DUR=$(awk -v a="$START" -v b="$END" 'BEGIN{printf "%.1f", b-a}')

# ---- verdict ----
RES=$(grep -m1 '^RESULT ' "$LA" || true)
field() { echo "$RES" | tr ' ' '\n' | sed -n "s/^$1=//p" | head -1; }
STATUS=$(field status)
OKRE=$PEER_OK_REGEX_SERVER; [ "$ROLE" = server ] && OKRE=$PEER_OK_REGEX_CLIENT   # what the peer must have seen
PEER_SAW=1
[ -n "$OKRE" ] && { grep -Eq "$OKRE" "$LP" || PEER_SAW=0; }
OUTCOME=FAIL
[ "$AW_RC" = 0 ] && [ "$STATUS" = ok ] && [ "$PEER_SAW" = 1 ] && OUTCOME=PASS
case "$EXPECTED" in
  pass) VERDICT=$OUTCOME;;
  unsupported) [ "$OUTCOME" = PASS ] && VERDICT=UNEXPECTED-PASS || VERDICT=EXPECTED-UNSUPPORTED;;
  known-bug:*) [ "$OUTCOME" = PASS ] && VERDICT="FIXED?:${EXPECTED#known-bug:}" || VERDICT="KNOWN-BUG:${EXPECTED#known-bug:}";;
  *) VERDICT="BAD-EXPECTED($EXPECTED)";;
esac
[ -z "$RES" ] && RES="RESULT none"
{
  echo "# outcome=$OUTCOME awslc_rc=$AW_RC peer_saw_ok=$PEER_SAW"
} >> "$LA"
# row (seed is appended to the schedule column):
# row: id peer role verdict expected awslc_rc version cipher group sigalg resumed sent recv hrr cookie_echo dur schedule outdir
printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' \
  "$ID" "$PEER" "$ROLE" "$VERDICT" "$EXPECTED" "$AW_RC" "$(field version)" "$(field cipher)" \
  "$(field group)" "$(field sigalg)" "$(field resumed)" "$(field sent)/$(field recv)" "$(field hrr)" \
  "$(field ch_cookie_echo)" "$DUR" "$SCHED#seed=$SEED" "$OUTDIR/$ID"
exit 0
