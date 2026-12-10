#!/usr/bin/python3.12 -I
"""stats.py SRC: rough token statistics of a golfed Lean tree (comments stripped)."""
import sys, os, re, collections
sys.path.insert(0, sys.argv[2])
import count_lines
res = count_lines.count(sys.argv[1])
text = "\n".join(res.stripped[m] for m in sorted(res.stripped))
print("score", res.score, "files", len(res.files), "chars", sum(len(l.rstrip()) for l in text.split("\n")))
# tokens: identifiers (with dots), numbers, single symbols
tok = re.findall(r"[^\W\d][\w'!?₀-₉]*(?:\.[^\W\d][\w'!?₀-₉]*)*|\d+|\s+|.", text, re.S)
c = collections.Counter(tok)
tot = sum(len(t)*n for t,n in c.items())
print("tokens", len(tok), "distinct", len(c), "chars", tot)
print("--- top tokens by total chars")
for t,n in sorted(c.items(), key=lambda kv: -len(kv[0])*kv[1])[:150]:
    print(f"{len(t)*n:8d} {n:7d} {t!r}")
ws = sum(len(t)*n for t,n in c.items() if t.isspace())
print("whitespace chars", ws)
