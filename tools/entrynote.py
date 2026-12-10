#!/usr/bin/python3.12 -I
"""entrynote.py SRC DUMP CONSTS PARSERS: how much one-character notations for the entry's own constants would save."""
import sys, os, json, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import golflib
src, dump, consts_path, parsers_path = sys.argv[1:5]
golflib.set_parsers(parsers_path)
consts = {}
with open(consts_path, encoding="utf-8") as fh:
    for line in fh:
        d = json.loads(line)
        consts[d["n"]] = d
use = collections.defaultdict(collections.Counter)
for name in golflib.module_names(src):
    m = golflib.load_module(src, dump, name)
    for c in m.cmds:
        for a, b, text, cn, ctx in golflib.const_refs(m, c):
            if cn in consts:
                use[cn][(text, ctx)] += 1
tot = 0; n = 0; rows = []
for cn, u in use.items():
    d = consts[cn]
    proof = "prop" in d["f"]
    if "optParam" in d["t"] or "autoParam" in d["t"] or d["k"] == "rec":
        continue
    ok = [(t, ctx, k) for (t, ctx), k in u.items() if ctx == "term" or (proof and ctx in ("simp", "rw") and "simp" not in d["f"])]
    save = sum((len(t) - 1) * k for t, ctx, k in ok)
    cost = 6 + len(cn) + 1
    if save - cost > 10:
        tot += save - cost; n += 1; rows.append((save - cost, cn, sum(k for *_, k in ok)))
rows.sort(reverse=True)
print(f"{n} entry constants, net {tot} characters")
print(rows[:25])
import statistics
print("uses:", sum(r[2] for r in rows))
