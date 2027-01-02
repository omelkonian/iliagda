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
  | sed -E 's,<note[^>]*>[^<]*</note>,,g; s,<div ([^>]* )?n="([0-9]+)"[^>]*>,\n=== Book \2 ===\n,g; s,</l>,\n,g' \
  | grep -E '^[[:space:]]*=== Book|<l n=' \
  | sed -E 's/<l n="([0-9]+)"[^>]*>/\1 /; s/<[^>]*>//g; s/^[[:space:]]+//; s/[[:space:]]+$//; s/  +/ /g; s/[ʼ’'\'']/᾽/g' \
  | awk 'function write() { for (n = 1; n <= last; n++) print verse[n] > ("raw/book_" book ".txt"); split("", verse); last = 0 }
         /^=== Book / { write(); book = $3; next }
         { n = $1; sub(/^[0-9]+ */, ""); verse[n] = $0; if (n > last) last = n }
         END { write() }'

cd ../..
runghc Syllabify.hs "$poem"
