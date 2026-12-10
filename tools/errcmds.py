#!/usr/bin/python3.12 -I
"""errcmds.py LOGDIR MAP.json OUT.json [--kinds]: the commands (module, original start) with errors in LOGDIR/*.fancy.log.

Writes them as a JSON list and prints how many per module."""
import sys, os, re, json, collections
logdir, map_path, out_path = sys.argv[1:4]
maps = json.load(open(map_path, encoding="utf-8"))
# `error:` or `error(lean.unknownIdentifier):` (10.12.2026: the second form was missed at first)
ERR = re.compile(r"(?:^|/)([A-Za-z0-9_]+)\.lean:(\d+):(\d+): error(?:\([^)\n]*\))?: ?(.{0,50})", re.M)
found = collections.defaultdict(list)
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
            found[(mod, hit)].append(msg)
json.dump(sorted(found), open(out_path, "w", encoding="utf-8"))
print(f"{len(found)} commands with errors in {len({m for m, _ in found})} modules; unmapped: {unmapped[:6]}")
if "--kinds" in sys.argv:
    k = collections.Counter(re.sub(r"[`'‘].*", "", msgs[0])[:40] for msgs in found.values())
    print(k.most_common(20))
