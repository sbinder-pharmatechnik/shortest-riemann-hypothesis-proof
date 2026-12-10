#!/usr/bin/python3.12 -I
"""atomstats.py OUTDIR SRCDIR: frequency of keyword atoms by parent syntax kind, from the dump linter."""
import sys, os, json, collections
out, src = sys.argv[1], sys.argv[2]
freq = collections.Counter()
nfiles = ncmd = 0
for mod in sorted(os.listdir(out)):
    p = os.path.join(src, mod + ".lean")
    if not os.path.isfile(p):
        continue
    data = open(p, "rb").read()
    nfiles += 1
    for f in os.listdir(os.path.join(out, mod)):
        try:
            d = json.load(open(os.path.join(out, mod, f), encoding="utf-8"))
        except Exception as e:
            print("bad", mod, f, e, file=sys.stderr); continue
        ncmd += 1
        stack = [(d["stx"], "ROOT")]
        while stack:
            n, parent = stack.pop()
            if n == 0:
                continue
            if n[0] == "a":
                if n[1] >= 0:
                    freq[(parent, data[n[1]:n[2]].decode("utf-8", "replace"))] += 1
            elif n[0] == "i":
                pass
            else:
                for c in n[1:]:
                    stack.append((c, n[0] if n[0] != "null" and n[0] != "group" else parent))
print("files", nfiles, "commands", ncmd)
rows = sorted(freq.items(), key=lambda kv: -(len(kv[0][1]) - 1) * kv[1])
for (k, a), c in rows[:int(sys.argv[3]) if len(sys.argv) > 3 else 100]:
    print(f"{(len(a)-1)*c:7d} {c:6d} {a!r:22} {k}")
