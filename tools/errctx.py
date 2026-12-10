#!/usr/bin/python3.12 -I
"""errctx.py FANCYDIR LOG [N] [W]: show the rewritten text around the first N errors of a log."""
import sys, re, os
fancy, log = sys.argv[1], sys.argv[2]
n = int(sys.argv[3]) if len(sys.argv) > 3 else 8
w = int(sys.argv[4]) if len(sys.argv) > 4 else 70
t = open(log, encoding="utf-8", errors="replace").read()
seen = 0
for m in re.finditer(r"([A-Za-z0-9_]+)\.lean:(\d+):(\d+): error[^:]*: ([^\n]*)(?:\n(?!/)[^\n]*){0,3}", t):
    mod, line, col, msg = m.group(1), int(m.group(2)), int(m.group(3)), m.group(0).split("error", 1)[1][:300].replace("\n", " ⏎ ")
    src = open(os.path.join(fancy, mod + ".lean"), encoding="utf-8").read().split("\n")[line - 1]
    print(f"--- {mod}:{line}:{col} {msg}")
    print("    " + src[max(0, col - w):col] + " ‖ " + src[col:col + w])
    seen += 1
    if seen >= n:
        break
