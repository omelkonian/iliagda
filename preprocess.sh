#!/usr/bin/env bash
set -e
cd "$(dirname "$0")/artifacts"

URL="https://raw.githubusercontent.com/PerseusDL/canonical-greekLit/master/data/tlg0012/tlg001/tlg0012.tlg001.perseus-grc2.xml"

curl -fsSL "$URL" -o raw.xml

mkdir -p raw
tr -d '\r' < raw.xml \
  | tr '\n' ' ' \
  | sed -E 's,<note[^>]*>[^<]*</note>,,g; s,<div type="textpart" subtype="Book" n="([^"]*)">,\n=== Book \1 ===\n,g; s,</l>,\n,g' \
  | grep -E '^[[:space:]]*=== Book|<l n=' \
  | sed -E 's/<l n="([0-9]+)"[^>]*>/\1 /; s/<[^>]*>//g; s/^[[:space:]]+//; s/[[:space:]]+$//; s/  +/ /g; s/[ʼ’'\'']/᾽/g' \
  | awk '/^=== Book / { out = "raw/book_" $3 ".txt"; line = 0; next }
         out { n = $1; sub(/^[0-9]+ */, ""); while (++line < n) print "" > out; print > out }'

cd ..
runghc Syllabify.hs
