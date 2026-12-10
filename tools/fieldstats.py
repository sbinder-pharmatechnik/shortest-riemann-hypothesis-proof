#!/usr/bin/python3.12 -I
"""fieldstats.py SRC DUMP LIBCONSTS: library theorems reached through field notation (`h.trans`, `(e).symm`, `.mono`)."""
import sys, os, json, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import golflib
src, dump, lib_path = sys.argv[1:4]
lib = {}
for l in open(lib_path, encoding="utf-8"):
    x = json.loads(l); lib[x["n"]] = x
use = collections.Counter()
unknown = collections.Counter()
for name in golflib.module_names(src):
    m = golflib.load_module(src, dump, name)
    for c in m.cmds:
        for s, e, comp, cn in golflib.field_refs(m, c):
            x = lib.get(cn)
            if x is None:
                unknown[cn] += 1
            elif x["prop"] and x["k"] == "thm":
                use[(comp, cn)] += 1
tot = 0; rows = []
bysuf = collections.Counter()
for (comp, cn), n in use.items():
    bysuf[comp] += n
print("field uses of library theorems:", sum(use.values()), "distinct constants", len(use), "distinct names", len(bysuf))
print(bysuf.most_common(40))
print("unknown (not queried):", sum(unknown.values()), unknown.most_common(8))
json.dump([[comp, cn, n] for (comp, cn), n in use.items()], open(sys.argv[4], "w", encoding="utf-8"), ensure_ascii=False)
