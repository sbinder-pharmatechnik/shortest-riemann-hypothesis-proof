#!/usr/bin/python3.12 -I
"""errs.py LOGDIR MAP.json PLAIN.json: add the commands with errors to the list of commands that are written plainly.

LOGDIR holds <module>.fancy.log from tools/drive.py (or pass a Lake build log as LOGDIR). The map
(written by golf2.py next to the rewritten files) says which command stands where."""
import sys, os, re, json, collections
logdir, map_path, plain_path = sys.argv[1:4]
maps = json.load(open(map_path, encoding="utf-8"))
plain = set(map(tuple, json.load(open(plain_path, encoding="utf-8")))) if os.path.exists(plain_path) else set()
ERR = re.compile(r"(?:^|/)([A-Za-z0-9_]+)\.lean:(\d+):(\d+): error|^error: (?:entry/)?([A-Za-z0-9_]+)\.lean:(\d+):(\d+):", re.M)
texts = []
if os.path.isdir(logdir):
    for f in sorted(os.listdir(logdir)):
        if f.endswith(".fancy.log"):
            texts.append(open(os.path.join(logdir, f), encoding="utf-8", errors="replace").read())
else:
    texts.append(open(logdir, encoding="utf-8", errors="replace").read())
found = collections.Counter()
unmapped = []
for t in texts:
    for g in ERR.findall(t):
        mod, line, col = (g[0], int(g[1]), int(g[2])) if g[0] else (g[3], int(g[4]), int(g[5]))
        hit = None
        for o, l0, c0, l1, c1 in maps.get(mod, []):
            if (l0, c0) <= (line, col) < (l1, c1) or ((line, col) == (l1, c1) and hit is None):
                hit = o
        if hit is None or hit < 0:
            unmapped.append((mod, line, col))
        else:
            found[(mod, hit)] += 1
new = set(found) - plain
plain |= set(found)
json.dump(sorted(plain), open(plain_path, "w", encoding="utf-8"))
print(f"errors in {len(found)} commands ({len(new)} new), {len(plain)} plain commands now; unmapped: {unmapped[:10]}")
by = collections.Counter(m for m, _ in found)
print("by module:", dict(by.most_common(40)))
