#!/usr/bin/python3.12 -I
"""notate.py SRC DUMP CONSTS LIBCONSTS OUT.json [MINSAVE]: plan one-character notations for library constants.

A token qualifies if it is an identifier that names exactly one library constant (Lean's own
record of what it resolved to), and stands where a term is expected. It is replaced by a token X
declared with `notation "X" => Full.Name`. Excluded: places that need an identifier (after `@`,
with `.{u}`, in `open`, attributes, `-lemma`, grind and aesop parameters, unfold/delta), and,
for a constant that is not a proof, simp/rw lists (there a name asks for unfolding)."""
from __future__ import annotations
import collections, json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import golflib, leanlex


def main(argv):
    src, dump, consts_path, lib_path, out_path, parsers_path = argv[:6]
    minsave = int(argv[6]) if len(argv) > 6 else 40
    ident = len(argv) > 7 and argv[7] == "ident"      # (round 8) characters read as identifiers: no semantic exclusions
    golflib.IDENT_MODE = ident
    golflib.set_parsers(parsers_path)
    entry = set()
    with open(consts_path, encoding="utf-8") as fh:
        for line in fh:
            entry.add(json.loads(line)["n"])
    lib = {}
    with open(lib_path, encoding="utf-8") as fh:
        for line in fh:
            d = json.loads(line)
            lib[d["n"]] = d
    ren = {}
    if ident and len(argv) > 8:
        ren = json.load(open(argv[8], encoding="utf-8"))["map"]

    def rn(text):                      # the identifier as it is written after renaming
        return ".".join(ren.get(p, p) for p in leanlex.split_ident(text)) if ren else text

    def usable(cn):
        if ident:
            # (round 9) the entry's own constants too; not private or internal names
            return not any(p.startswith("_") or not p or not leanlex.is_id_first(p[0]) for p in cn.split(".")) and "«" not in cn
        return cn not in entry and cn in lib

    use = collections.Counter()        # (text, const, ctx) -> count
    for name in golflib.module_names(src):
        m = golflib.load_module(src, dump, name)
        for c in m.cmds:
            for a, b, text, cn, ctx in golflib.const_refs(m, c):
                if not usable(cn):
                    continue
                use[(rn(text), cn, ctx)] += 1
            if ident:
                for a, he, cn in golflib.const_heads(m, c):
                    if usable(cn):
                        use[(rn(m.text(a, he)), cn, "term")] += 1
    plan = collections.defaultdict(lambda: collections.Counter())   # const -> {(text, ctx): n} that will be replaced
    NOLIB = {"k": "entry", "prop": False, "b0": "none", "simp": False}
    for (text, cn, ctx), n in use.items():
        d = lib.get(cn, NOLIB)
        if ctx == "no" or d["k"] == "none":
            continue
        # a notation as the function of an application is elaborated on its own first: that fills
        # default and tactic arguments too early (`Integrable f μ`) and loses `elab_as_elim`
        if not ident:
            if d.get("opt") or d.get("elim") or d["k"] == "rec" or cn.rsplit(".", 1)[-1] in ("rec", "recOn", "casesOn", "brecOn", "ndrec", "ndrecOn"):
                continue
            proof = d["prop"] and d["k"] == "thm"
            if ctx in ("simp", "rw") and not proof:
                continue
            if ctx == "simp" and d["simp"]:
                continue
        plan[cn][(text, ctx)] += n
    rows = []
    for cn, uses in plan.items():
        if "«" in cn or any(not leanlex.is_id_first(part[0]) for part in cn.split(".") if part):
            continue
        save = sum((len(text) - 1) * n for (text, ctx), n in uses.items())
        cost = len('X"Y"=>') + len(cn) + 1 if not ident else len(rn(cn).rsplit(".", 1)[-1]) + 9
        if save - cost >= minsave:
            rows.append((save - cost, cn, dict(("|".join(k), v) for k, v in uses.items())))
    rows.sort(reverse=True)
    tot = sum(r[0] for r in rows)
    byclass = collections.Counter()
    for net, cn, uses in rows:
        d = lib.get(cn, NOLIB)
        cls = ("proof" if d["prop"] and d["k"] == "thm" else "data") + ":" + d["b0"]
        byclass[cls] += net
    print(f"{len(rows)} constants, net saving {tot} characters; by kind and first binder: {dict(byclass)}")
    for net, cn, uses in rows[:60]:
        d = lib.get(cn, NOLIB)
        print(f"{net:7d} {cn}  [{d['k']}{' prop' if d['prop'] else ''} {d['b0']}{' simp' if d['simp'] else ''}]  {uses}")
    json.dump([{"const": cn, "net": net, "uses": uses, "b0": lib.get(cn, NOLIB)["b0"], "proof": bool(lib.get(cn, NOLIB)["prop"] and lib.get(cn, NOLIB)["k"] == "thm"),
                "ctx": sorted({k.rsplit("|", 1)[1] for k in uses})}
               for net, cn, uses in rows], open(out_path, "w", encoding="utf-8"), ensure_ascii=False, indent=0)

if __name__ == "__main__":
    main(sys.argv[1:])
