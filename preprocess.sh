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
  | sed -E 's/<[^>]*>//g; s/^[[:space:]]+//; s/[[:space:]]+$//; s/  +/ /g; s/[ʼ’'\'']/᾽/g' \
  | awk '/^=== Book / { n = $3; next } n { print > ("raw/book_" n ".txt") }'

# Restore Iliad 9.458–461 (athetized by Aristarchus, omitted by Munro–Allen;
# preserved via Plutarch, De audiendis poetis 26F).
{ head -n 457 raw/book_9.txt
  cat <<'EOF'
τὸν μὲν ἐγὼ βούλευσα κατακτάμεν ὀξέϊ χαλκῷ·
ἀλλά τις ἀθανάτων παῦσεν χόλον, ὅς ῥ᾽ ἐνὶ θυμῷ
δήμου θῆκε φάτιν καὶ ὀνείδεα πόλλ᾽ ἀνθρώπων,
ὡς μὴ πατροφόνος μετ᾽ Ἀχαιοῖσιν καλεοίμην.
EOF
  tail -n +458 raw/book_9.txt
} > raw/book_9.txt.tmp && mv raw/book_9.txt.tmp raw/book_9.txt

cd ..
runghc Syllabify.hs
