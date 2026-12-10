#!/usr/bin/python3.12 -I
"""sanity.py SRC OUT: do the dumped tokens cover the text of each module?"""
import sys, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import golflib
src, out = sys.argv[1], sys.argv[2]
tot = collections.Counter()
for name in golflib.module_names(src):
    if not os.path.isdir(os.path.join(out, name)):
        continue
    m = golflib.load_module(src, out, name)
    if not m.cmds:
        continue
    pos = m.cmds[0]["s"]
    tot["modules"] += 1
    tot["header_bytes"] += pos
    for c in m.cmds:
        tot["cmds"] += 1
        if c["s"] < pos:
            tot["overlap_cmds"] += 1
            continue
        gap = m.data[pos:c["s"]]
        if gap.strip():
            tot["nonws_between_cmds"] += 1
            if tot["nonws_between_cmds"] <= 5: print("GAP", name, pos, repr(gap[:80]))
        p = c["s"]
        for (a, b, t, path) in golflib.leaves(c["stx"]):
            if a < p:
                tot["overlap_tok"] += 1
                continue
            g = m.data[p:a]
            if g.strip():
                tot["nonws_between_toks"] += 1
                if tot["nonws_between_toks"] <= 10: print("TOKGAP", name, p, repr(g[:60].decode()), path[-2:])
            tot["tok"] += 1
            p = b
        if p != c["e"]:
            tot["cmd_end_mismatch"] += 1
        pos = c["e"]
    tail = m.data[pos:]
    if tail.strip():
        tot["nonws_tail"] += 1
        print("TAIL", name, repr(tail[:80]))
print(dict(tot))
