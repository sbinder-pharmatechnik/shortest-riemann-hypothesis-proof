#!/usr/bin/python3.12 -I
"""syncchk.py SRC CHK OLDCFG.json: bring the check tree CHK up to date with SRC and print the changed modules.

CHK holds real copies of the files of SRC; its b.lean ends with the short aliases of the configuration the
comparison libraries were built with (OLDCFG, key "field"), which later rounds no longer declare."""
import json, os, sys
src, chk, oldcfg = sys.argv[1:4]
fld = json.load(open(oldcfg, encoding="utf-8"))["field"]
shim = "\n".join(f"alias {cn.rsplit('.', 1)[0]}.{atom} := {cn}" for cn, atom in sorted(fld.items())) + "\n"
os.makedirs(chk, exist_ok=True)
changed = []
for f in sorted(os.listdir(src)):
    if not f.endswith(".lean"):
        continue
    new = open(os.path.join(src, f), encoding="utf-8").read()
    if f == "b.lean":
        new = new.rstrip("\n") + "\n" + shim
    p = os.path.join(chk, f)
    old = open(p, encoding="utf-8").read() if os.path.exists(p) else None
    if old != new:
        with open(p, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(new)
        changed.append(f[:-5])
print(",".join(changed))
