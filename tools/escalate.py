#!/usr/bin/python3.12 -I
"""escalate.py LOGDIR MAP.json PREFIX: every command with an error moves one fallback level up.

Levels (files PREFIX_nosimp.json, PREFIX_soft.json, PREFIX_softer.json, PREFIX_plain.json, each a list of
[module, start]): 1 names instead of notations in simp/rw lists, 2 only what writes the same syntax tree
differently, 3 keyword aliases only, 4 the earlier text. Prints the modules to check again and the
golf2.py options."""
import sys, os, re, json, collections
logdir, map_path, prefix = sys.argv[1:4]
maps = json.load(open(map_path, encoding="utf-8"))
ERR = re.compile(r"(?:^|/)([A-Za-z0-9_]+)\.lean:(\d+):(\d+): error(?:\([^)\n]*\))?: ?(.{0,50})", re.M)
NAMES = ["nosimp", "soft", "softer", "plain"]
level = {}
for i, nme in enumerate(NAMES):
    p = f"{prefix}_{nme}.json"
    if os.path.exists(p):
        for mod, pos in json.load(open(p, encoding="utf-8")):
            level[(mod, pos)] = max(level.get((mod, pos), 0), i + 1)
failing = set()
unmapped = []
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
        if hit is None or hit < 0:
            unmapped.append((mod, line, col, msg))
        else:
            failing.add((mod, hit))
stuck = [x for x in failing if level.get(x, 0) >= 4]
START = int(os.environ.get("ESC_START", "1"))      # 2: a new failure goes straight to "soft" (round 8: no notations)
for x in failing:
    level[x] = min(4, max(level.get(x, 0) + 1, START))
for i, nme in enumerate(NAMES):
    # a file holds every command at its level or above only for nosimp/soft (golf2 treats soft as including nosimp)
    items = sorted(x for x, l in level.items() if l == i + 1)
    json.dump(items, open(f"{prefix}_{nme}.json", "w", encoding="utf-8"))
print(f"failing now: {len(failing)}; levels: {dict(collections.Counter(level.values()))}; already plain and still failing: {stuck}; unmapped: {unmapped[:5]}")
print("MODULES=" + ",".join(sorted({m for m, _ in failing})))
