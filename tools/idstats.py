#!/usr/bin/python3.12 -I
"""idstats.py SRC DUMP CONSTS LIBATOMS: what the identifier tokens of the entry refer to, and what they cost."""
import sys, os, json, collections, bisect
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import golflib, leanlex
src, dump, consts_path = sys.argv[1], sys.argv[2], sys.argv[3]
entry_consts = set()
with open(consts_path, encoding="utf-8") as fh:
    for line in fh:
        entry_consts.add(json.loads(line)["n"])
whole = collections.Counter()      # (text, const) for tokens that are exactly one library constant
suffix = collections.Counter()     # (".suffix", const) for the last component(s) of a dotted token resolved to a library constant
cls = collections.Counter()
chars = collections.Counter()
ctx_simp = collections.Counter()
SIMPISH = {"Lean.Parser.Tactic.simpLemma", "Lean.Parser.Tactic.simpErase", "Lean.Parser.Tactic.grindParam", "Lean.Parser.Tactic.grindLemma",
           "Lean.Parser.Tactic.rwRule", "Aesop.Frontend.Parser.rule_expr___"}
for name in golflib.module_names(src):
    m = golflib.load_module(src, dump, name)
    for c in m.cmds:
        infos = collections.defaultdict(list)
        for i in c["info"]:
            infos[(i[1], i[2])].append(i)
        starts = collections.defaultdict(list)
        for (s, e), lst in infos.items():
            starts[s].append((e, lst))
        ends = collections.defaultdict(list)
        for (s, e), lst in infos.items():
            ends[e].append((s, lst))
        for (a, b, t, path) in golflib.leaves(c["stx"]):
            if t != "i":
                continue
            text = m.text(a, b)
            n = len(text)
            lst = infos.get((a, b), [])
            kinds = {(i[0], i[5]) for i in lst if i[0] in ("c", "v", "f")}
            simpish = any(k in SIMPISH for k in path[-3:])
            if any(k == "v" for k, _ in kinds):
                cls["local"] += 1; chars["local"] += n
            elif any(k in ("c", "f") for k, _ in kinds):
                cn = sorted(x for k, x in kinds if k in ("c", "f"))[0]
                if cn in entry_consts:
                    cls["entry const"] += 1; chars["entry const"] += n
                else:
                    cls["lib const"] += 1; chars["lib const"] += n
                    whole[(text, cn)] += 1
                    if simpish:
                        ctx_simp[(text, cn)] += 1
            else:
                # a dotted token: look for a constant on a sub-range ending at the token's end
                subs = [(s, i) for (s, l2) in ends.get(b, []) for i in l2 if s > a and i[0] == "c"]
                if subs:
                    s, i = max(subs, key=lambda x: x[0])
                    suf = m.text(s, b)
                    if i[5] in entry_consts:
                        cls["dotted, entry field"] += 1; chars["dotted, entry field"] += n
                    else:
                        cls["dotted, lib field"] += 1; chars["dotted, lib field"] += n
                        suffix[(suf, i[5])] += 1
                else:
                    cls["other"] += 1; chars["other"] += n
print("identifier tokens by what they are (count, characters):")
for k, v in cls.most_common():
    print(f"  {k:22} {v:8d} {chars[k]:9d}")
print("--- library constants written out in full, by characters beyond 1:")
for (text, cn), n in sorted(whole.items(), key=lambda kv: -(len(kv[0][0]) - 1) * kv[1])[:70]:
    print(f"{(len(text)-1)*n:7d} {n:6d} {ctx_simp.get((text, cn), 0):5d} {text}  -> {cn}")
print("--- library constants reached by dot notation, by characters beyond 1:")
for (suf, cn), n in sorted(suffix.items(), key=lambda kv: -(len(kv[0][0]) - 1) * kv[1])[:60]:
    print(f"{(len(suf)-1)*n:7d} {n:6d} .{suf}  -> {cn}")
tot_w = sum((len(t) - 2) * n for (t, cn), n in whole.items() if (len(t) - 2) * n > 40)
tot_s = sum((len(t) - 1) * n for (t, cn), n in suffix.items() if (len(t) - 1) * n > 40)
print("whole-token total beyond 2 chars (pairs worth >40):", tot_w, " dot-suffix total beyond 1 char:", tot_s)
json.dump({"whole": [[t, cn, n, ctx_simp.get((t, cn), 0)] for (t, cn), n in whole.items()],
           "suffix": [[t, cn, n] for (t, cn), n in suffix.items()]},
          open(sys.argv[4], "w", encoding="utf-8"), ensure_ascii=False)
