#!/usr/bin/python3.12 -I
import sys, os, collections
sys.path.insert(0, sys.argv[2]); sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import count_lines, leanlex
res = count_lines.count(sys.argv[1])
kinds = collections.Counter(); ids = collections.Counter(); atoms = collections.Counter()
for m, t in res.stripped.items():
    pos = 0
    for k, a, b in leanlex.tokens(t):
        assert a == pos, (m, a, pos)
        pos = b
        kinds[k] += b - a
        if k == "id":
            ids[t[a:b]] += 1
            for c in leanlex.split_ident(t[a:b]):
                atoms[c] += 1
    assert pos == len(t)
print(kinds)
print("distinct ids", len(ids), "distinct atoms", len(atoms))
odd = [i for i in ids if any(ch in i for ch in "!?")]
print("ids with ! or ?:", collections.Counter({i: ids[i] for i in odd}).most_common(40))
print("quoted:", [i for i in ids if "«" in i][:20])
