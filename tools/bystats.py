#!/usr/bin/python3.12 -I
"""bystats.py SRC DUMP: `by` blocks that consist of one tactic written with keywords only."""
import sys, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import golflib
src, dump = sys.argv[1:3]
cnt = collections.Counter()
for name in golflib.module_names(src):
    m = golflib.load_module(src, dump, name)
    for c in m.cmds:
        for tac, paren, decl, sp in golflib.simple_by(m, c["stx"]):
            cnt[(tac, "paren" if paren else "decl" if decl else "bare")] += 1
tot = collections.Counter()
for (tac, how), n in cnt.items():
    tot[tac] += n
for tac, n in tot.most_common(40):
    print(f"{n:6d} {tac!r:22} paren {cnt[(tac,'paren')]:5d} decl {cnt[(tac,'decl')]:5d} bare {cnt[(tac,'bare')]:5d}")
