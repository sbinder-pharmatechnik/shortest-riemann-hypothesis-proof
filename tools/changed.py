#!/usr/bin/python3.12 -I
"""changed.py SRC STATE.json: print the modules of SRC whose text changed since the last call (comma-separated)."""
import hashlib, json, os, sys
src, state = sys.argv[1:3]
old = json.load(open(state)) if os.path.exists(state) else {}
new = {f[:-5]: hashlib.sha256(open(os.path.join(src, f), "rb").read()).hexdigest()
       for f in sorted(os.listdir(src)) if f.endswith(".lean")}
json.dump(new, open(state, "w"))
print(",".join(m for m in new if old.get(m) != new[m]) if old else "")
