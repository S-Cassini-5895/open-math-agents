#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d="$(mktemp -d)"
trap 'rm -rf "$d"' EXIT
compile() {
    "${CXX:-g++}" -O3 -march=native -std=c++20 "$@" verify.cpp -o "$d/verify"
}
compile
"$d/verify" | tee "$d/verification.log"
diff -u verification.log "$d/verification.log"
"$d/verify" --control > "$d/control.log"
diff -u control.log "$d/control.log"
python3 witness.py "$d/control.log"
compile -DSECOND_RUN
"$d/verify" | tee "$d/second.log"
diff -u second.log "$d/second.log"
echo "All three runs matched."
