#!/usr/bin/python3.12 -I
"""kinds.py SRC DUMP > kinds.txt : every syntax kind that occurs in the dumps."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import golflib
kinds = set()
for name in golflib.module_names(sys.argv[1]):
    m = golflib.load_module(sys.argv[1], sys.argv[2], name)
    for c in m.cmds:
        for n in golflib.nodes(c["stx"]):
            kinds.add(n[0])
for k in sorted(kinds):
    if "\n" not in k:
        print(k)
