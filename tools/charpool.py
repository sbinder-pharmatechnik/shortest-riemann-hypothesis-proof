#!/usr/bin/python3.12 -I
"""charpool.py ENTRYDIR LIBDIR... > pool.txt : characters free for alias tokens.
A character qualifies if it is a letter of a script Lean does not use in identifiers, and occurs
neither in the entry nor in any Lean source of the libraries."""
import sys, os, unicodedata
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import leanlex
used = set()
n = 0
for root in sys.argv[1:]:
    for dp, dn, fn in os.walk(root):
        dn[:] = [d for d in dn if d not in (".git", "build")]
        for f in fn:
            if f.endswith(".lean"):
                n += 1
                with open(os.path.join(dp, f), encoding="utf-8", errors="replace") as fh:
                    used.update(fh.read())
ranges = [(0x410, 0x44F), (0x400, 0x40F), (0x450, 0x45F), (0x460, 0x481), (0x48A, 0x4FF), (0x531, 0x556), (0x561, 0x586),
          (0x10D0, 0x10FA), (0x3041, 0x3096), (0x30A1, 0x30FA), (0xAC00, 0xAC00 + 7000), (0x4E00, 0x4E00 + 4500)]
pool = []
for a, b in ranges:
    for o in range(a, b + 1):
        c = chr(o)
        if c in used or leanlex.is_id_first(c) or leanlex.is_id_rest(c) or c.isspace():
            continue
        if not unicodedata.category(c).startswith("L"):
            continue
        pool.append(c)
print(f"{n} files scanned, {len(used)} distinct characters in use, pool {len(pool)}", file=sys.stderr)
sys.stdout.write("".join(pool) + "\n")
