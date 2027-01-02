import json
import re
import sys
from collections import Counter
from difflib import SequenceMatcher
from itertools import accumulate
from pathlib import Path
from unicodedata import normalize

from bs4 import BeautifulSoup

HEXAMETER = re.compile(r"(L(?:L|SS)){5}L[LS]")
DIAERESIS = "\u0308"


def letters(text):
    return "".join(c for c in normalize("NFD", text.lower().replace("ς", "σ")) if "α" <= c <= "ω")


def read_theirs(folder, book):
    soup = BeautifulSoup(next(folder.glob(f"hypotactic/*[a-z]{book}.html")).read_text("utf-8"), "html.parser")
    verses = [line.find_all("span", class_="syll") for line in soup.find_all("div", class_="line")]
    return [
        ([s.get_text().strip() for s in verse], "".join("L" if "long" in s["class"] else "S" for s in verse))
        for verse in verses if verse
    ]


def read_ours(folder, book):
    raw = (folder / f"raw/book_{book}.txt").read_text("utf-8").split("\n")
    verses = json.loads((folder / f"explanations/{book}.json").read_text("utf-8"))["verses"]
    return [(f"{book}.{v['n']}", raw[v["n"] - 1], v["s"]) for v in verses]


def align(ours, theirs):
    blocks = SequenceMatcher(None, ours, theirs, autojunk=False).get_opcodes()
    for tag, i, j, k, l in blocks:
        if tag == "equal":
            yield from zip(range(i, j), range(k, l))
            continue
        free = set(range(k, l))
        for a in range(i, j):
            ratio, b = max(((SequenceMatcher(None, ours[a], theirs[b]).ratio(), b) for b in free), default=(0, None))
            if ratio > 0.75:
                free.remove(b)
                yield a, b


def merges_across_diaeresis(theirs, ours):
    breaks = set(accumulate(len(letters(s)) for s in theirs))
    starts = accumulate((len(letters(s)) for s in ours), initial=0)
    return any(DIAERESIS in normalize("NFD", s[0]) and p not in breaks for p, s in zip(starts, ours))


def classify(text, scansions, theirs):
    if theirs is None:
        return "not comparable: absent in hypotactic"
    syllables, quantities = theirs
    if not HEXAMETER.fullmatch(quantities):
        return "not comparable: no hexameter in hypotactic"
    if not scansions:
        return "not comparable: no scansion of ours"
    if quantities[:-1] in [s["q"][:-1] for s in scansions]:
        return "agree" if len(scansions) == 1 else "agree: theirs is among ours"
    if letters(text) != letters("".join(syllables)):
        return "disagree: different text"
    if len(quantities) < min(len(s["q"]) for s in scansions):
        across = merges_across_diaeresis(syllables, scansions[0]["syl"])
        return f"disagree: they merge {'across a diaeresis' if across else 'without need'}"
    return "disagree: other"


def main(poem):
    folder = Path(__file__).parent / "artifacts" / poem
    causes = Counter()
    for book in range(1, 25):
        ours, theirs = read_ours(folder, book), read_theirs(folder, book)
        partner = dict(align([letters(t) for _, t, _ in ours], [letters("".join(s)) for s, _ in theirs]))
        for i, (verse, text, scansions) in enumerate(ours):
            match = theirs[partner[i]] if i in partner else None
            cause = classify(text, scansions, match)
            causes[cause] += 1
            if cause.startswith("disagree"):
                print(verse, cause, text, match[1], *(s["q"] for s in scansions), sep="\t")
    for cause, count in sorted(causes.items()):
        print(count, cause, file=sys.stderr)


main(*sys.argv[1:])
