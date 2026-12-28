#!/bin/sh
# All computations behind PROOF.md, section 6.
# usage: sh run_all.sh
# Needs python3 and a C compiler. For the cases k = 5 and k = 6 it also needs the
# SAT solver CaDiCaL (https://github.com/arminbiere/cadical) and the proof checker
# drat-trim (https://github.com/marijnheule/drat-trim). Give their paths in the
# variables CADICAL and DRAT_TRIM if they are not in the PATH.
# About 5 minutes on one core and 1 GB of temporary disk space, nearly all for k = 6.
# The exhaustive search for k = 5, n = 20 is not repeated here (27 minutes on 12
# cores; its log is in logs/search_k5_n20.txt); k = 5 is checked with sat.py.
set -eu
cd "$(dirname "$0")"
PY=${PYTHON:-python3}
CADICAL=${CADICAL:-cadical}
DRAT_TRIM=${DRAT_TRIM:-drat-trim}
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT

echo "== check.py"
"$PY" -I check.py

echo "== search.c: exhaustive search, no word may be found"
cc -O3 -o "$T/search" search.c
none() {
    "$T/search" "$1" "$2" "$3" > "$T/out"
    cat "$T/out"
    grep -q ' good=0$' "$T/out"
}
none 1 2 a
none 2 5 a
none 3 9 a
for x in a b; do for y in a b; do none 4 14 "a$x$y"; done; done

if ! command -v "$CADICAL" >/dev/null || ! command -v "$DRAT_TRIM" >/dev/null; then
    echo "CaDiCaL or drat-trim not found: k = 5 and k = 6 NOT CHECKED"
    exit 1
fi

echo "== sat.py: at the width W(k) the formula has a model, and check.py accepts the word"
for kn in "3 10" "4 15"; do
    set -- $kn
    "$PY" -I sat.py "$1" "$2" "$T/f.cnf"
    r=0; "$CADICAL" -q "$T/f.cnf" > "$T/out" || r=$?
    [ "$r" -eq 10 ]
    w=$("$PY" -I sat.py "$1" "$2" --model "$T/out")
    "$PY" -I check.py --word "$1" "$w"
done

echo "== sat.py: at the width W(k)-1 there is no model; the proof is checked by drat-trim"
echo "CaDiCaL $("$CADICAL" --version)"
for kn in "3 9" "4 14" "5 20" "6 26"; do
    set -- $kn
    "$PY" -I sat.py "$1" "$2" "$T/f.cnf"
    r=0; "$CADICAL" -q --no-binary "$T/f.cnf" "$T/f.drat" > "$T/out" || r=$?
    cat "$T/out"
    [ "$r" -eq 20 ]
    # drat-trim writes carriage returns, which would hide the line "s VERIFIED" from grep
    "$DRAT_TRIM" "$T/f.cnf" "$T/f.drat" -t 100000 | tr '\r' '\n' > "$T/out" || true
    grep '^s ' "$T/out"
    grep -q '^s VERIFIED' "$T/out"
    rm -f "$T/f.cnf" "$T/f.drat"
done
echo "ALL COMPUTATIONS PASSED"
