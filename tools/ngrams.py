#!/usr/bin/python3.12 -I
"""ngrams.py SRC SCRIPTS: frequent token sequences of the entry and the characters each occupies."""
import sys, os, collections
sys.path.insert(0, sys.argv[2]); sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import count_lines, leanlex
res = count_lines.count(sys.argv[1])
grams = collections.Counter()
N = int(sys.argv[3]) if len(sys.argv) > 3 else 6
for m, t in res.stripped.items():
    toks = [t[a:b] if k != "ws" else " " for k, a, b in leanlex.tokens(t)]
    for n in range(1, N + 1):
        for i in range(len(toks) - n + 1):
            g = toks[i:i + n]
            if g[0] == " " or g[-1] == " ":
                continue
            grams["".join(g)] += 1
rows = sorted(((len(g) - 2) * c, c, g) for g, c in grams.items() if c >= 30 and len(g) >= 4)
for s, c, g in rows[-int(sys.argv[4]) if len(sys.argv) > 4 else -150:][::-1]:
    print(f"{s:8d} {c:7d} {g!r}")
