#!/usr/bin/python3.12 -I
"""atoms.py SRC SCRIPTS LIBDIR...: identifier components of the entry that occur in no library source,
with the characters a rename to 2 letters would save."""
import sys, os, re, collections
sys.path.insert(0, sys.argv[2])
import count_lines
res = count_lines.count(sys.argv[1])
ID = re.compile(r"[^\W\d][\w'!?₀-₉]*")
entry = collections.Counter()
for m, t in res.stripped.items():
    entry.update(ID.findall(t))
lib = set()
nfiles = 0
for root in sys.argv[3:]:
    for dp, dn, fn in os.walk(root):
        dn[:] = [d for d in dn if d not in (".git", "build")]
        for f in fn:
            if f.endswith(".lean"):
                nfiles += 1
                with open(os.path.join(dp, f), encoding="utf-8", errors="replace") as fh:
                    lib.update(ID.findall(fh.read()))
print("library files", nfiles, "library atoms", len(lib), "entry atoms", len(entry), file=sys.stderr)
own = {a: n for a, n in entry.items() if a not in lib}
save = sum((len(a) - 2) * n for a, n in own.items() if len(a) > 2)
print("own atoms", len(own), "of length>2:", sum(1 for a in own if len(a) > 2), "saving if 2 letters:", save)
for a, n in sorted(own.items(), key=lambda kv: -(len(kv[0]) - 2) * kv[1])[:120]:
    print(f"{(len(a)-2)*n:7d} {n:6d} {a}")
