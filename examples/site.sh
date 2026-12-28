#!/bin/sh
# Sets up the example site, one member and the browser bridge. Ctrl-C stops it. Everything lives in a temporary folder.
set -e
cd "$(dirname "$0")/.."
cargo build --bin zkp
Z="$PWD/target/debug/zkp"; D=$(mktemp -d)
trap 'kill $S $B 2>/dev/null; rm -rf "$D"' EXIT INT TERM
cp -R examples/site "$D/site"; cd "$D"
"$Z" issuer library
"$Z" enroll library "$("$Z" key alice.key)" 1990
"$Z" serve site "127.0.0.1:${1:-7000}" --issuer library > address & S=$!
"$Z" browse "${2:-7070}" --key alice.key --born 1990 --issuer library > bridge & B=$!
echo "preparing the site's keys ..."
until [ -s address ] && [ -s bridge ]; do kill -0 $S && kill -0 $B; sleep 0.3; done
echo "site:   $(cat address)"
echo "open in a browser: $(cat bridge)$(sed "s|^zkp://||" address)"
wait
