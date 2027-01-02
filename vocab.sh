#!/usr/bin/env bash
set -e

cat "$(dirname "$0")/artifacts/${1:?usage: $0 iliad|odyssey}"/raw/book_*.txt \
  | grep -oP '.' \
  | sort -u \
  | tr -d '\n'
echo
