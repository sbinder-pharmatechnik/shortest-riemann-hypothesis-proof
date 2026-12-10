#!/usr/bin/python3.12 -I
"""nophrase.py LOGDIR MAP.json LIST.json: put the commands with errors on the list of commands written without phrases.

A command whose only errors are unknown identifiers or constants is taken to fail because an earlier
declaration failed; it is left alone as long as another command has an error of its own.
Prints NEW=<n> (added now), STUCK=<n> (on the list already and still failing) and MODULES=..."""
import sys, os, re, json
logdir, map_path, list_path = sys.argv[1:4]
maps = json.load(open(map_path, encoding="utf-8"))
ERR = re.compile(r"(?:^|/)([A-Za-z0-9_]+)\.lean:(\d+):(\d+): error(?:\([^)\n]*\))?: ?(.{0,50})", re.M)
have = set(map(tuple, json.load(open(list_path)))) if os.path.exists(list_path) else set()
msgs = {}
for f in sorted(os.listdir(logdir)):
    if not f.endswith(".fancy.log"):
        continue
    t = open(os.path.join(logdir, f), encoding="utf-8", errors="replace").read()
    for mod, line, col, msg in ERR.findall(t):
        line, col = int(line), int(col)
        hit = None
        for o, l0, c0, l1, c1 in maps.get(mod, []):
            if (l0, c0) <= (line, col) < (l1, c1) or ((line, col) == (l1, c1) and hit is None):
                hit = o
        if hit is not None and hit >= 0:
            msgs.setdefault((mod, hit), []).append(msg)
CASCADE = ("Unknown identifier", "Unknown constant", "(kernel) unknown constant", "unknown constant", "unknown identifier")
roots = {k for k, v in msgs.items() if not all(m.startswith(CASCADE) for m in v)}
cand = roots or set(msgs)
new = cand - have
stuck = set(msgs) & have
json.dump(sorted(have | new), open(list_path, "w"))
print(f"failing {len(msgs)}, with an error of their own {len(roots)}")
print(f"NEW={len(new)}")
print(f"STUCK={len(stuck)}")
print("MODULES=" + ",".join(sorted({m for m, _ in msgs})))
