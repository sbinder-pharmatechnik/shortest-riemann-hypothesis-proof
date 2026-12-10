#!/usr/bin/python3.12 -I
"""libsrcatoms.py OUT DIR...: every identifier component that occurs in any Lean source under the directories."""
import sys, os, re
FIRST = r"A-Za-z_α-κμ-ωΑ-ΟΡΤ-Ωϊ-ϻἀ-῾℀-⅏𝒜-𝖟À-ÖØ-öø-ſ"
REST = FIRST + r"0-9'!?₀-₉ₐ-ₜᵢ-ᵪⱼ"
ID = re.compile("[" + FIRST + "][" + REST + "]*")
atoms = set()
n = 0
for root in sys.argv[2:]:
    for dp, dn, fn in os.walk(root):
        dn[:] = [d for d in dn if d not in (".git", "build")]
        for f in fn:
            if f.endswith(".lean"):
                n += 1
                with open(os.path.join(dp, f), encoding="utf-8", errors="replace") as fh:
                    atoms.update(ID.findall(fh.read()))
with open(sys.argv[1], "w", encoding="utf-8") as fh:
    fh.write("\n".join(sorted(atoms)) + "\n")
print(n, "files,", len(atoms), "atoms")
