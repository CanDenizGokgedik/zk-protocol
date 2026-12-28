#!/bin/sh
# A private payment end to end: 5 relays in separate processes and three wallets. Payments go through a zone of 4 relays, the fifth is the entry. TEST MONEY ONLY.
# Takes about a minute; everything happens in a temporary folder that is deleted at the end. First run: cargo build
set -e
Z=${ZKP:-$(cd "$(dirname "$0")/.." && pwd)/target/debug/zkp}
P=${PORT:-7300}
D=$(mktemp -d)
R=""
trap 'kill $R 2>/dev/null || true; rm -rf "$D"' EXIT
trap 'exit 1' INT TERM
cd "$D"
say() { echo; echo "\$ zkp cash $*"; "$Z" cash "$@"; }
L=""
for i in 0 1 2 3 4; do L="$L $("$Z" cash key r$i.key)@127.0.0.1:$((P + i))"; done
ALICE=$("$Z" cash wallet alice --fund 1000 --plain)
"$Z" cash wallet bob --plain
"$Z" cash wallet shop --plain
"$Z" cash net net.txt 1 $L --accounts "$ALICE"
for i in 0 1 2 3 4; do "$Z" cash relay net.txt r$i.key log$i & R="$R $!"; done
until "$Z" cash show net.txt alice >/dev/null 2>&1; do sleep 1; done
say lock net.txt alice
B=$("$Z" cash bill net.txt bob)
echo; echo "bob's request: $B"
say pay net.txt alice "$B" 20 cert1 --hurry
say take net.txt bob cert1
B=$("$Z" cash bill net.txt shop)
echo; echo "bob has no account; bob pays the shop directly with the money received (--hurry: to avoid waiting in this demo)"
say pay net.txt bob "$B" 15 cert2 --hurry
say take net.txt shop cert2
say collect net.txt shop
say free net.txt alice
say collect net.txt alice
say show net.txt alice
say show net.txt bob
say show net.txt shop
