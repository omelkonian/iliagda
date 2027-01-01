#!/usr/bin/env bash
set -e
cd "$(dirname "$0")"

poem="$1"
case "$poem" in
  iliad)   work=tlg001 ;;
  odyssey) work=tlg002 ;;
  *)       echo "usage: $0 iliad|odyssey" >&2; exit 1 ;;
esac

URL="https://raw.githubusercontent.com/PerseusDL/canonical-greekLit/master/data/tlg0012/$work/tlg0012.$work.perseus-grc2.xml"

mkdir -p "artifacts/$poem/raw" "artifacts/$poem/syllabified"
cd "artifacts/$poem"
curl -fsSL "$URL" -o raw.xml

tr -d '\r' < raw.xml \
  | tr '\n' ' ' \
  | sed -E 's,<note[^>]*>[^<]*</note>,,g; s,<div type="textpart" subtype="Book" n="([^"]*)">,\n=== Book \1 ===\n,g; s,</l>,\n,g' \
  | grep -E '^[[:space:]]*=== Book|<l n=' \
  | sed -E 's/<l n="([0-9]+)"[^>]*>/\1 /; s/<[^>]*>//g; s/^[[:space:]]+//; s/[[:space:]]+$//; s/  +/ /g; s/[ʼ’'\'']/᾽/g' \
  | awk '/^=== Book / { out = "raw/book_" $3 ".txt"; line = 0; next }
         out { n = $1; sub(/^[0-9]+ */, ""); while (++line < n) print "" > out; print > out }'

cd ../..
runghc Syllabify.hs "$poem"
