#!/usr/bin/python3.12 -I
"""rename.py SRC DUMP CONSTS LIBATOMS LIBSRCATOMS SAFECHARS OUT.json: plan short names for the long names that are left.

An *atom* is one component of a dotted identifier. An atom of the entry can be renamed everywhere at
once (in declarations, references, field notation, structure instances, local binders alike) if
  - it occurs in no library constant's name and in no library source (so no library name, binder,
    notation or naming convention can depend on its spelling), and
  - no generated name that the source writes out is derived from it (`foo_apply` from `@[simps]`,
    `foo_iff` from `@[mk_iff]`, ...), and its declaration does not use `to_additive`.
The new name is one that occurs nowhere in the entry or the libraries, so nothing can be captured.
"""
from __future__ import annotations

import collections
import json
import os
import string
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import golflib  # noqa: E402
import leanlex  # noqa: E402

# Names that keep their spelling because a proof depends on it: with `colsMinus`/`colsPlus` renamed, a
# `grind` call in b8 (lemma Data.Âť) no longer closed its goal (10.12.2026; grind's search order depends on names).
KEEP = {"colsMinus", "colsPlus"}
PROTECTED = {"riemannHypothesis", "riemannZeta_eq_zero_re", "LFunction_ne_zero_of_half_lt_re", "LFunction_eq_zero_re",
             "LFunction_eq_zero_re_of_isPrimitive", "Main", "Statements", "ZZ9"}


def main(argv: list[str]) -> int:
    src, dump, consts_path, libatoms_path, libsrc_path, safe_path, out_path = argv[:7]
    minlen = 3
    lib = set()
    for p in (libatoms_path, libsrc_path):
        with open(p, encoding="utf-8") as fh:
            lib.update(fh.read().split("\n"))
    with open(safe_path, encoding="utf-8") as fh:
        safe1 = [c for c in fh.read().strip() if leanlex.is_id_first(c)]
    consts = {}
    with open(consts_path, encoding="utf-8") as fh:
        for line in fh:
            d = json.loads(line)
            if d["m"] != "GolfDump":
                consts[d["n"]] = d
    # the entry's atoms, where they are declared, and declarations with to_additive
    count = collections.Counter()
    bound_atoms = set()              # names bound as local variables somewhere (Lean marks the binding site)
    declared_consts = set()
    additive_atoms = set()
    modules = golflib.module_names(src)
    for name in modules:
        m = golflib.load_module(src, dump, name)
        for c in m.cmds:
            for (a, b, t, path) in golflib.leaves(c["stx"]):
                if t == "i":
                    for comp in leanlex.split_ident(m.text(a, b)):
                        count[comp] += 1
            for i in c["info"]:
                if i[0] == "v" and i[4] == 1 and i[1] >= 0:
                    written = leanlex.split_ident(m.text(i[1], i[2]))
                    if len(written) == 1:
                        bound_atoms.add(written[0])
            for i in c["info"]:
                # a declaration site: Lean marks the name as a binder there. Generated declarations are
                # marked too, at the name they are generated from (`foo_apply` at `foo`), so the text
                # has to be the constant's own name.
                if i[0] == "c" and i[4] == 1 and i[1] >= 0:
                    written = leanlex.split_ident(m.text(i[1], i[2]))
                    if written and written[-1] == i[5].rsplit(".", 1)[-1]:
                        declared_consts.add(i[5])
            if any(n[0] == "Mathlib.Tactic.ToAdditive.to_additive" for n in golflib.nodes(c["stx"])):
                for (a, b, t, path) in golflib.leaves(c["stx"]):
                    if t == "i" and "Lean.Parser.Command.declId" in path:
                        additive_atoms.update(leanlex.split_ident(m.text(a, b)))
    own = {a for a in count if a not in lib and a not in PROTECTED and "«" not in a and a not in modules}
    # which constants have the atom as a component
    comp_consts = collections.defaultdict(list)
    for n, d in consts.items():
        for comp in d["c"]:
            if comp in own:
                comp_consts[comp].append(d)
    # generated names that the source writes out: neither they nor what they are derived from may change
    blocked = set(additive_atoms)
    generated_written = []
    for n, d in consts.items():
        if n in declared_consts or "internal" in d["f"]:
            continue
        last = d["c"][-1]
        if last in own and count[last] > 0:
            # not declared in the source, but written in it: a generated name (simps, mk_iff, ext, to_additive, ...)
            # unless another constant with the same last component is declared (then the atom is an ordinary one)
            if not any(x["n"] in declared_consts for x in comp_consts[last] if x["c"][-1] == last):
                generated_written.append(last)
    # generated names made from one declared name in a known way are renamed along with it:
    # `toFoo` (the projection to a parent structure Foo). Other generated names (`foo_iff`, `foo_assoc`,
    # `foo_apply`) are not followed: `isFoo_iff` can come from the class `IsFoo` while a field `isFoo` exists too.
    declared_atoms = {consts[n]["c"][-1] for n in declared_consts if n in consts}
    derived = {}
    for g in set(generated_written):
        base = rule = None
        if g.startswith("to") and g[2:] in own and g[2:] in declared_atoms:
            base, rule = g[2:], "to{}"
        if base is not None and base not in additive_atoms:
            derived[g] = (base, rule)
            continue
        blocked.add(g)
        gl = g.lower()
        for a in own:
            # `isFoo_iff` comes from `IsFoo` (@[mk_iff]), `foo_bar` from `foo` and field `bar` (@[simps]):
            # whatever the generated name contains, in any case of letters, keeps its name
            if a != g and len(a) >= minlen and a.lower() in gl:
                blocked.add(a)
    blocked |= set(derived)          # they get their names from their base, below
    # Names that are neither a component of a constant nor bound anywhere are made up by Lean or name
    # something by convention: `field_1` (the second hypothesis named after a structure field `field`,
    # from `obtain ⟨⟩`/`cases`), `val_fst` (a projection path in `@[simps val_fst]`). `x_N` follows x;
    # anything else keeps its name, and so does every own name it contains.
    import re as _re
    for g in own:
        if g in comp_consts or g in bound_atoms or g in blocked:
            continue
        mt = _re.fullmatch(r"(.+)_(\d+)", g)
        if mt and mt.group(1) in own:
            derived[g] = (mt.group(1), "{}_" + mt.group(2))
            blocked.add(g)
            continue
        blocked.add(g)
        gl = g.lower()
        for a in own:
            if a != g and len(a) >= minlen and a.lower() in gl:
                blocked.add(a)
    cand = [a for a in own if len(a) >= minlen and a not in blocked]
    # data or proof? (the order of names can matter for data: simp's ordered rewriting compares them)
    def is_data(a: str) -> bool:
        return any("prop" not in d["f"] for d in comp_consts.get(a, []))
    data = sorted(a for a in cand if a in comp_consts and is_data(a))
    proofs = sorted(a for a in cand if a in comp_consts and not is_data(a))
    local = sorted(a for a in cand if a not in comp_consts)
    used = set(count) | lib
    # fresh names
    first = string.ascii_letters
    rest = string.ascii_letters + string.digits + "_'"
    ascii2 = [a + b for a in first for b in rest if a + b not in used]
    special_rest = [c for c in (string.ascii_letters + string.digits + "".join(safe1)) if leanlex.is_id_rest(c)]
    special2 = (a + b for a in safe1 for b in special_rest if a + b not in used)
    mapping = {}
    # Data atoms (definitions, structures, fields): the order of names can decide how a tactic searches
    # (simp's ordered rewriting, grind), so the new names keep the order of the old ones among each
    # other, letter by letter: the atoms with first letter c get, in order, names that begin with c.
    by_first = collections.defaultdict(list)
    for x in ascii2:
        by_first[x[0]].append(x)
    spare = []                                     # names not needed for data atoms
    groups = collections.defaultdict(list)
    for a in data:
        groups[a[0]].append(a)
    tail = string.ascii_letters + string.digits
    for letter, atoms in groups.items():
        atoms.sort()
        pool = sorted(by_first.get(letter, [])) if letter in string.ascii_letters else []
        if len(pool) < len(atoms):
            extra = [letter + x + y for x in tail for y in tail if letter + x + y not in used]
            need = len(atoms) - len(pool)
            step = max(1, len(extra) // (need + 1))
            pool = sorted(pool + extra[step::step][:need])
        if len(pool) < len(atoms):
            pool += [next(special2) for _ in range(len(atoms) - len(pool))]     # no order to keep here
        # an increasing choice of len(atoms) names, spread over the pool
        n, k = len(pool), len(atoms)
        pick = [pool[(i * (n - 1)) // max(1, k - 1)] if k > 1 else pool[0] for i in range(k)]
        chosen = set(pick)
        for a, x in zip(atoms, pick):
            mapping[a] = x
        spare += [x for x in by_first.get(letter, []) if x not in chosen and len(x) == 2]
    for letter, xs in by_first.items():
        if letter not in groups:
            spare += xs
    spare.sort()
    it2 = iter(spare)
    for a in sorted(proofs + local, key=lambda a: (-count[a] * (len(a) - 2), a)):
        mapping[a] = next(it2, None) or next(special2)
    for g, (base, rule) in derived.items():
        if base in mapping:
            mapping[g] = rule.format(mapping[base])
    for a in KEEP:
        mapping.pop(a, None)
    save = sum(count[a] * (len(a) - len(b)) for a, b in mapping.items())
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump({"map": mapping, "data": data, "proofs": proofs, "local": local,
                   "blocked": sorted(blocked & own)}, fh, ensure_ascii=False, indent=0)
    print(f"own atoms: {len(own)}, of length >= {minlen}: {sum(1 for a in own if len(a) >= minlen)}")
    print(f"blocked: {len(blocked & own)} (generated names written in the source: {len(set(generated_written))}, to_additive: {len(additive_atoms & own)})")
    print(f"renamed: {len(mapping)} (data {len(data)}, proofs {len(proofs)}, local {len(local)}), characters saved: {save}")
    print("generated, written:", sorted(set(generated_written))[:40])
    print("examples:", [(a, mapping[a], count[a]) for a in sorted(mapping, key=lambda a: -count[a] * (len(a) - 2))[:25]])
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
