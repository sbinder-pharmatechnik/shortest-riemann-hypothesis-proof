#!/usr/bin/python3.12 -I
"""dead2.py CONSTS SRC DUMP: declarations (whole commands) none of whose constants the five theorems depend on."""
import sys, os, json, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import golflib
consts = {}
with open(sys.argv[1], encoding="utf-8") as fh:
    for line in fh:
        d = json.loads(line)
        if d["m"] != "GolfDump":
            consts[d["n"]] = d
roots = ["riemannHypothesis", "riemannZeta_eq_zero_re", "LFunction_ne_zero_of_half_lt_re", "LFunction_eq_zero_re", "LFunction_eq_zero_re_of_isPrimitive"]
seen, todo = set(), list(roots)
while todo:
    n = todo.pop()
    if n in seen or n not in consts:
        continue
    seen.add(n)
    todo.extend(consts[n]["d"])
src, dump = sys.argv[2], sys.argv[3]
# which command declares which constants: by declaration range (line, column) inside the command's span
tot = 0; cmds = 0; kinds = collections.Counter(); ex = []
bymod = collections.defaultdict(list)
for n, d in consts.items():
    if d["r"]:
        bymod[d["m"]].append(d)
for name in golflib.module_names(src):
    m = golflib.load_module(src, dump, name)
    lines = m.data.split(b"\n")
    starts = [0]
    for l in lines[:-1]:
        starts.append(starts[-1] + len(l) + 1)
    def off(line, col):
        return starts[line - 1] + len(lines[line - 1].decode("utf-8")[:col].encode("utf-8"))
    shift = golflib.B_SHIFT if name == "b" else 0
    spans = [(c["s"], c["e"], c) for c in m.cmds]
    owned = collections.defaultdict(list)
    for d in bymod.get(name, []):
        o = off(d["r"][0], d["r"][1]) - (shift if name == "b" else 0)
        for s, e, c in spans:
            if s <= o < e:
                owned[s].append(d)
                break
    for s, e, c in spans:
        ds = owned.get(s, [])
        if not ds:
            continue
        if all(d["n"] not in seen for d in ds):
            k = c["stx"][0]
            kinds[k] += 1
            tot += len(m.data[s:e].decode("utf-8")); cmds += 1
            if len(ex) < 12: ex.append((name, ds[0]["n"], m.data[s:e].decode("utf-8")[:90]))
print("dead commands:", cmds, "characters (original text):", tot)
print(kinds.most_common(12))
for x in ex: print(x)
