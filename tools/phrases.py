#!/usr/bin/python3.12 -I
"""phrases.py SRC DUMP PARSERS TRACE.json [OVERHEAD]: how much would one character for a repeated phrase save?

A phrase is the written text of a complete term or tactic (a node of a syntax kind of that category). TRACE comes
from golf2.py with GOLF_TRACE set. Greedy: the phrase with the largest saving first, occurrences inside an
already replaced phrase no longer count."""
import sys, os, json, collections, heapq
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import golflib, golf
src, dump, ppath, tpath = sys.argv[1:5]
OVER = int(sys.argv[5]) if len(sys.argv) > 5 else 12
P = golf.Parsers(ppath)
cat_of = {}
for k, d in P.info.items():
    cats = d.get("cats") or []
    if "term" in cats:
        cat_of[k] = "term"
    elif "tactic" in cats:
        cat_of[k] = "tactic"
traces = collections.defaultdict(dict)
for mod, pos, piece, tr in json.load(open(tpath, encoding="utf-8")):
    traces[mod][pos] = (piece, tr)
SKIP_KINDS = {"Lean.Parser.Term.dotIdent", "Lean.Parser.Term.namedArgument", "Lean.Parser.Term.ellipsis"}
src_span = {}
occ = collections.defaultdict(list)          # (cat, text) -> [(cmd id, out start, out end)]
ncmd = 0
for name in golflib.module_names(src):
    if name not in traces:
        continue
    m = golflib.load_module(src, dump, name)
    for c in m.cmds:
        t = traces[name].get(c["s"])
        if t is None:
            continue
        piece, tr = t
        ncmd += 1
        by_start = {a: o0 for a, b, o0, o1 in tr}
        by_end = {b: o1 for a, b, o0, o1 in tr}
        cid = (name, c["s"])
        for n in golflib.nodes(c["stx"]):
            cat = cat_of.get(n[0])
            if cat is None:
                continue
            lv = golflib.leaves(n)
            if len(lv) < 2:
                continue
            o0, o1 = by_start.get(lv[0][0]), by_end.get(lv[-1][1])
            if o0 is None or o1 is None or o1 - o0 < 3:
                continue
            text = piece[o0:o1]
            # not: antiquotations; `·` (the enclosing parentheses look for it before notations are expanded);
            # `.name` at the head (needs the expected type of the whole application); tactics (would need a macro)
            if "$" in text or "\n" in text or "·" in text or cat != "term" or n[0] in SKIP_KINDS:
                continue
            occ[(cat, text)].append((cid, o0, o1))
            src_span[(cid, o0, o1)] = (lv[0][0], lv[-1][1])
print(f"commands: {ncmd}; distinct phrases: {len(occ)}; repeated: {sum(1 for v in occ.values() if len(v) > 1)}")
taken = collections.defaultdict(list)        # cmd id -> [(start, end)] replaced


def free(cid, a, b):
    return all(b <= x or y <= a for x, y in taken[cid])


heap = []
for key, v in occ.items():
    if len(v) > 1:
        L = len(key[1])
        heapq.heappush(heap, (-((L - 1) * len(v) - (L + OVER)), key))
total = 0
chosen = []
while heap:
    neg, key = heapq.heappop(heap)
    L = len(key[1])
    live = []
    last = {}
    for cid, a, b in occ[key]:
        if free(cid, a, b) and a >= last.get(cid, -1):
            live.append((cid, a, b))
            last[cid] = b
    gain = (L - 1) * len(live) - (L + OVER)
    if gain <= 0:
        continue
    if heap and -gain > heap[0][0]:
        heapq.heappush(heap, (-gain, key))
        continue
    for cid, a, b in live:
        taken[cid].append((a, b))
    total += gain
    chosen.append((gain, len(live), key))
if len(sys.argv) > 6:
    MIN = int(sys.argv[7]) if len(sys.argv) > 7 else 15
    out = [{"text": text, "gain": g, "n": n} for g, n, (cat, text) in chosen if g >= MIN]
    json.dump(out, open(sys.argv[6], "w", encoding="utf-8"), ensure_ascii=False, indent=0)
    print(f"written: {len(out)} phrases with saving >= {MIN}, {sum(x['gain'] for x in out)} characters")
bycat = collections.Counter()
for g, n, (cat, text) in chosen:
    bycat[cat] += g
print(f"phrases worth a character: {len(chosen)}; net saving {total} characters; by category {dict(bycat)}")
for thr in (200, 100, 50, 20):
    sel = [x for x in chosen if x[0] >= thr]
    print(f"  with saving >= {thr}: {len(sel)} phrases, {sum(x[0] for x in sel)} characters")
for g, n, (cat, text) in chosen[:40]:
    print(f"{g:6d} {n:5d} {cat:6} {text[:70]!r}")
