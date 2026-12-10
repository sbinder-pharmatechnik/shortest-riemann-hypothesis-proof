#!/usr/bin/python3.12 -I
"""dead.py consts.jsonl: which entry constants do the five theorems not depend on (kernel level)?"""
import sys, json, collections
consts = {}
with open(sys.argv[1], encoding="utf-8") as fh:
    for line in fh:
        d = json.loads(line)
        consts[d["n"]] = d
roots = ["riemannHypothesis", "riemannZeta_eq_zero_re", "LFunction_ne_zero_of_half_lt_re", "LFunction_eq_zero_re",
         "LFunction_eq_zero_re_of_isPrimitive"]
def reach(roots):
    seen, todo = set(), [r for r in roots if r in consts]
    while todo:
        n = todo.pop()
        if n in seen:
            continue
        seen.add(n)
        for x in consts[n]["d"]:
            if x in consts and x not in seen:
                todo.append(x)
    return seen
live = reach(roots)
live_rh = reach(roots[:1])
print("entry constants", len(consts), "reachable from the five", len(live), "from riemannHypothesis alone", len(live_rh))
dead = [d for n, d in consts.items() if n not in live]
kinds = collections.Counter((d["k"], "internal" in d["f"], d["r"] is not None) for d in dead)
for k, v in kinds.most_common():
    print(v, k)
# dead constants that have a source range of their own and are not internal: candidates for removal
cand = [d for d in dead if d["r"] is not None and "internal" not in d["f"] and d["m"] != "GolfDump"]
size = sum(1 for d in cand)
print("dead, declared in source, not internal:", size)
bymod = collections.Counter(d["m"] for d in cand)
print(bymod.most_common(10))
for d in cand[:40]:
    print(" ", d["k"], d["n"], d["m"], d["r"][:4], ",".join(d["f"]))
