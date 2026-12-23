#!/usr/bin/env bash
# Matrix runner for the wolfSSL peer. Wraps ../run_case.sh (unchanged) and adds
# per-case post-checks (check.py), reruns of failures, and failure artifact capture.
#
# Usage: run.sh [--id REGEX] [--file cases.tsv] [--reruns N] [--out results.tsv]
# cases.tsv columns (tab separated, '#' lines ignored):
#   id role peer cipher group cert flags schedule expected timeout seed check class notes
#   (the first 9 are the run_case.sh columns; peer is wolfssl or wolfssl/ex)
# Output: $DTLS13_INTEROP_OUT/wolfssl/results.tsv (appended unless --fresh) and logs,
#         non-PASS cases copied to $DTLS13_INTEROP_OUT/wolfssl/failures/<id>/ with repro.sh.
set -uo pipefail
D="$(cd "$(dirname "$0")" && pwd)"
I="$(cd "$D/.." && pwd)"
O="${DTLS13_INTEROP_OUT:-$I/out}/wolfssl"   # logs, results and failure copies
IDRE=.; FILE="$D/cases.tsv"; RERUNS=3; OUT="$O/results.tsv"; FRESH=0
while [ $# -gt 0 ]; do
  case "$1" in
    --id) IDRE=$2; shift 2;; --file) FILE=$2; shift 2;; --reruns) RERUNS=$2; shift 2;;
    --out) OUT=$2; shift 2;; --fresh) FRESH=1; shift;;
    *) echo "bad arg $1" >&2; exit 2;;
  esac
done
mkdir -p "$O/failures"
HDR=$'id\trole\tpeer\tverdict\texpected\tclass\tversion\tcipher\tgroup\tsigalg\tresumed\tsent/recv\thrr\tcookie_echo\tsecs\tschedule#seed\tfailed_checks\twire\treruns\tnotes'
{ [ "$FRESH" = 1 ] || [ ! -s "$OUT" ]; } && echo "$HDR" > "$OUT"

map_verdict() { # $1 raw PASS|FAIL  $2 expected
  case "$2" in
    pass) echo "$1";;
    unsupported) [ "$1" = PASS ] && echo UNEXPECTED-PASS || echo EXPECTED-UNSUPPORTED;;
    known-bug:*) [ "$1" = PASS ] && echo "FIXED?:${2#known-bug:}" || echo "KNOWN-BUG:${2#known-bug:}";;
    *) echo "BAD-EXPECTED($2)";;
  esac
}

run_one() { # args: id role peer cipher group cert flags sched timeout seed check ; prints "raw<TAB>row<TAB>checkout"
  local id=$1 role=$2 peer=$3 cipher=$4 group=$5 cert=$6 flags=$7 sched=$8 tmo=$9 seed=${10} check=${11}
  local row base raw ck
  row=$("$I/run_case.sh" --id "$id" --peer "$peer" --role "$role" --cipher "$cipher" --group "$group" \
        --cert "$cert" --flags "$flags" --schedule "$sched" --expected pass --timeout "$tmo" \
        --seed "$seed" --outdir "$O" < /dev/null)
  base=$(echo "$row" | cut -f4)
  [ "$base" = PASS ] || base=FAIL
  ck=$(python3 "$D/check.py" "$O/$id" "$role" "$base" "$check")
  raw=$(echo "$ck" | cut -f1)
  printf '%s\t%s\t%s\n' "$raw" "$row" "$ck"
}

while IFS=$'\t' read -r id role peer cipher group cert flags sched expected tmo seed check class notes rest; do
  case "$id" in ""|\#*|id) continue;; esac
  [[ $id =~ $IDRE ]] || continue
  cipher=${cipher:--}; group=${group:--}; cert=${cert:-ecdsa-p256}; [ "$flags" = - ] && flags=
  sched=${sched:--}; expected=${expected:-pass}; tmo=${tmo:-20}; [ "$tmo" = - ] && tmo=20
  seed=${seed:-1}; [ "$seed" = - ] && seed=1; check=${check:--}; class=${class:--}; notes=${notes:--}
  # a proxied case must really have gone through the proxy (a missing schedule makes
  # run_case.sh fall back to a direct connection)
  [ "$sched" != - ] && check="$check wire:dgrams_c2s>=1"
  # and the rule must have fired
  case "$sched" in *drop-*) check="$check wire:drops>=1";; *hold-*) check="$check wire:holds>=1";;
                   *dup-*) check="$check wire:dups>=1";; esac
  res=$(run_one "$id" "$role" "$peer" "$cipher" "$group" "$cert" "$flags" "$sched" "$tmo" "$seed" "$check")
  raw=$(echo "$res" | cut -f1)
  verdict=$(map_verdict "$raw" "$expected")
  reruns=-
  if [ "$raw" = FAIL ] || [ "$verdict" != PASS ]; then
    # keep the first run's artifacts, then rerun to rule out flakes
    fd="$O/failures/$id"; rm -rf "$fd"; mkdir -p "$fd"
    for x in awslc.log peer.log proxy.log proxy.jsonl pcap keylog keylog.wolf; do
      [ -f "$O/$id.$x" ] && cp "$O/$id.$x" "$fd/run1.$x"
    done
    nf=0
    for k in $(seq 1 "$RERUNS"); do
      r2=$(run_one "$id" "$role" "$peer" "$cipher" "$group" "$cert" "$flags" "$sched" "$tmo" "$seed" "$check")
      [ "$(echo "$r2" | cut -f1)" = "$raw" ] && nf=$((nf + 1))
      printf '%s\n' "$r2" >> "$fd/reruns.txt"
    done
    reruns="same:$nf/$RERUNS"
    {
      echo "#!/usr/bin/env bash"
      echo "# one-line repro for case $id (AWS-LC role $role, peer $peer)"
      printf 'cd %q && ./run_case.sh --id %q --peer %q --role %q --cipher %q --group %q --cert %q --flags %q --schedule %q --timeout %q --seed %q --outdir /tmp/repro-%q\n' \
        "$I" "$id" "$peer" "$role" "$cipher" "$group" "$cert" "$flags" "$sched" "$tmo" "$seed" "$id"
      printf '# post-check: python3 %q/wolfssl/check.py /tmp/repro-%s/%s %s <PASS|FAIL> %q\n' "$I" "$id" "$id" "$role" "$check"
    } > "$fd/repro.sh"
    chmod +x "$fd/repro.sh"
  fi
  row=$(echo "$res" | cut -f2-18)
  ck=$(echo "$res" | cut -f19-)
  IFS=$'\t' read -r c_id c_peer c_role c_verdict c_exp c_rc c_ver c_cipher c_group c_sig c_res c_sr c_hrr c_ce c_secs c_sched c_log <<< "$row"
  failedc=$(echo "$ck" | cut -f2); wire=$(echo "$ck" | cut -f3)
  line=$(printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s' \
    "$id" "$role" "$peer" "$verdict" "$expected" "$class" "$c_ver" "$c_cipher" "$c_group" "$c_sig" "$c_res" \
    "$c_sr" "$c_hrr" "$c_ce" "$c_secs" "$sched#seed=$seed" "$failedc" "$wire" "$reruns" "$notes")
  echo "$line" | tee -a "$OUT"
done < "$FILE"
