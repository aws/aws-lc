#!/usr/bin/env bash
# Generate the interop test PKI. Output is committed so runs are deterministic;
# rerun only to regenerate (keys change). Uses the host openssl (1.1.1 is fine).
#
# Files (PEM):
#   ca.pem / ca.key              root CA (ECDSA P-256), signs everything below
#   ecdsa-p256.{pem,key}  ecdsa-p384.{pem,key}  rsa2048.{pem,key}  ed25519.{pem,key}
#   chain3.{pem,key}             leaf+intermediate2+intermediate1 (3 certs, P-256);
#                                 trust anchor: ca.pem
#   chain6k.{pem,key}            leaf + 5 intermediates padded with extensions so the
#                                 Certificate message is ~6 KB; trust anchor: ca.pem
#   client-*.{pem,key}           client-auth certificates (ecdsa-p256, rsa2048)
# chain3 and chain6k also have <name>.leaf.pem (leaf only) and <name>.inter.pem (intermediates).
# All leaves have SAN DNS:localhost, IP:127.0.0.1.
set -euo pipefail
cd "$(dirname "$0")"
OSSL="${OPENSSL:-openssl}"
DAYS=3650
rm -f *.pem *.key *.csr *.srl *.cnf

ext_leaf() { # $1 = file
  cat > "$1" <<E
basicConstraints=CA:FALSE
keyUsage=digitalSignature,keyEncipherment
extendedKeyUsage=serverAuth,clientAuth
subjectAltName=DNS:localhost,IP:127.0.0.1
E
}
ext_ca() {
  cat > "$1" <<E
basicConstraints=critical,CA:TRUE
keyUsage=critical,keyCertSign,cRLSign
E
}

# Root CA
"$OSSL" ecparam -name prime256v1 -genkey -noout -out ca.key
cat > req.cnf <<E
[req]
distinguished_name=dn
prompt=no
x509_extensions=v3
[dn]
CN=DTLS Interop Root CA
[v3]
basicConstraints=critical,CA:TRUE
keyUsage=critical,keyCertSign,cRLSign
subjectKeyIdentifier=hash
E
"$OSSL" req -x509 -new -key ca.key -sha256 -days $DAYS -config req.cnf -out ca.pem

ext_leaf leaf.cnf; ext_ca ca.cnf

issue() { # name keyfile subj signer_pem signer_key extfile
  "$OSSL" req -new -key "$2" -subj "$3" -out "$1.csr"
  "$OSSL" x509 -req -in "$1.csr" -CA "$4" -CAkey "$5" -CAcreateserial -sha256 \
    -days $DAYS -extfile "$6" -out "$1.crt" 2>/dev/null
}

gen_leaf() { # name keygen-args...
  local n=$1; shift
  case $n in
    ecdsa-p256) "$OSSL" ecparam -name prime256v1 -genkey -noout -out $n.key ;;
    ecdsa-p384) "$OSSL" ecparam -name secp384r1 -genkey -noout -out $n.key ;;
    rsa2048)    "$OSSL" genrsa -out $n.key 2048 2>/dev/null ;;
    ed25519)    "$OSSL" genpkey -algorithm ed25519 -out $n.key ;;
  esac
  issue $n $n.key "/CN=localhost/O=$n" ca.pem ca.key leaf.cnf
  mv $n.crt $n.pem
}
for n in ecdsa-p256 ecdsa-p384 rsa2048 ed25519; do gen_leaf $n; done

# Client-auth certs
for n in ecdsa-p256 rsa2048; do
  cp $n.key client-$n.key
  issue client-$n client-$n.key "/CN=interop-client/O=$n" ca.pem ca.key leaf.cnf
  mv client-$n.crt client-$n.pem
done

# 3-cert chain: root -> int1 -> int2 -> leaf; file holds leaf,int2,int1.
mkint() { # name parent_pem parent_key
  "$OSSL" ecparam -name prime256v1 -genkey -noout -out $1.key
  issue $1 $1.key "/CN=DTLS Interop $1" $2 $3 ca.cnf
}
mkint int1 ca.pem ca.key
mkint int2 int1.crt int1.key
"$OSSL" ecparam -name prime256v1 -genkey -noout -out chain3.key
issue chain3-leaf chain3.key "/CN=localhost/O=chain3" int2.crt int2.key leaf.cnf
cat chain3-leaf.crt int2.crt int1.crt > chain3.pem
cp chain3-leaf.crt chain3.leaf.pem; cat int2.crt int1.crt > chain3.inter.pem

# ~6 KB chain: 5 intermediates, each carrying a padding certificatePolicies/
# unknown-OID non-critical extension so each cert is ~1 KB. The leaf file is
# leaf + 5 intermediates (excluding root). Padding OID is private arc 1.3.6.1.4.1.99999.
pad() { # bytes -> hex DER OCTET STRING content for extension
  python3 - "$1" <<'P'
import sys
n=int(sys.argv[1])
print("DER:0482%04x" % n + "00"*n)
P
}
prev_pem=ca.pem; prev_key=ca.key; chain_files=()
for i in 1 2 3 4 5; do
  k=p$i
  "$OSSL" ecparam -name prime256v1 -genkey -noout -out $k.key
  { cat ca.cnf; echo "1.3.6.1.4.1.99999.1=$(pad 700)"; } > $k.cnf
  issue $k $k.key "/CN=DTLS Interop pad $i" $prev_pem $prev_key $k.cnf
  chain_files=($k.crt "${chain_files[@]}")
  prev_pem=$k.crt; prev_key=$k.key
done
"$OSSL" ecparam -name prime256v1 -genkey -noout -out chain6k.key
issue chain6k-leaf chain6k.key "/CN=localhost/O=chain6k" p5.crt p5.key leaf.cnf
cat chain6k-leaf.crt "${chain_files[@]}" > chain6k.pem
cp chain6k-leaf.crt chain6k.leaf.pem; cat "${chain_files[@]}" > chain6k.inter.pem

rm -f *.csr *.srl *.cnf int1.* int2.* p?.* chain3-leaf.crt chain6k-leaf.crt
# Self-check
"$OSSL" verify -CAfile ca.pem ecdsa-p256.pem ecdsa-p384.pem rsa2048.pem ed25519.pem >/dev/null
echo "chain3 certs: $(grep -c BEGIN chain3.pem), chain6k certs: $(grep -c BEGIN chain6k.pem), chain6k DER bytes: $(
  "$OSSL" crl2pkcs7 -nocrl -certfile chain6k.pem | "$OSSL" pkcs7 -print_certs >/dev/null; \
  python3 - <<'Q'
import re,base64
t=open('chain6k.pem').read()
print(sum(len(base64.b64decode(b)) for b in re.findall(r'-----BEGIN CERTIFICATE-----(.*?)-----END',t,re.S)))
Q
)"
