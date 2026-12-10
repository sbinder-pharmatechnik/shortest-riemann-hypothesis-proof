#!/usr/bin/python3.12 -I
"""brstats.py SRC DUMP PARSERS: how often a keyword is directly followed by its `[` list, and what follows `]`;
how often `.1`/`.2` occur as projections."""
import sys, os, collections, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import golflib, golf
src, dump, ppath = sys.argv[1:4]
P = golf.Parsers(ppath)
proj = collections.Counter()
br = collections.Counter()
foll = collections.Counter()
first = collections.Counter()
for name in golflib.module_names(src):
    m = golflib.load_module(src, dump, name)
    for c in m.cmds:
        lv = golflib.leaves(c["stx"])
        for i, (a, b, t, path) in enumerate(lv):
            if t != "a":
                continue
            tx = m.text(a, b)
            if tx == "." and path and path[-1] == "Lean.Parser.Term.proj" and i + 1 < len(lv):
                n = lv[i + 1]
                if n[3] and n[3][-1] == "fieldIdx":
                    proj[m.text(n[0], n[1])] += 1
            if tx == "[" and i > 0:
                owner, inner = P.owner(path)
                if owner is None or not P.is_descr(owner) or "[" not in P.syms[owner]:
                    continue
                if not all(k in P.inner[owner] for k in inner):
                    continue
                # the keyword(s) directly before: atoms of the same owner
                j = i - 1
                kw = []
                while j >= 0 and lv[j][2] == "a" and P.owner(lv[j][3])[0] == owner and len(kw) < 3:
                    kw.append(m.text(lv[j][0], lv[j][1]))
                    j -= 1
                if not kw:
                    continue
                kw = " ".join(reversed(kw))
                # the matching `]`: next `]` atom with the same path
                depth = 0
                k = i + 1
                while k < len(lv):
                    if lv[k][2] == "a" and lv[k][3] == path:
                        tk = m.text(lv[k][0], lv[k][1])
                        if tk == "]":
                            break
                    k += 1
                if k >= len(lv):
                    continue
                nxt = m.text(lv[k + 1][0], lv[k + 1][1]) if k + 1 < len(lv) else "<END>"
                f1 = m.text(lv[i + 1][0], lv[i + 1][1])
                br[(owner, kw)] += 1
                foll[nxt if not nxt[0].isalnum() or nxt in ("at", "using") else "<word>"] += 1
                if f1 in ("-", "+", "("):
                    first[f1] += 1
print("proj:", proj.most_common(8))
print("lists:", sum(br.values()))
for (o, kw), n in br.most_common(45):
    print(f"{n:7d} {kw!r:28} {o}")
print("after ]:", foll.most_common(30))
print("first item starts with:", first)
