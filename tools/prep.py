#!/usr/bin/python3.12 -I
"""prep.py CHALLENGE_SCRIPTS SRC WORK: count an entry and assemble its build workspace exactly as the
challenge's verify.py does (WORK/build, the comment-blanked files under WORK/build/entry), without building.
Prints the score and the modules in an order in which they can be built."""
import sys, os, json
scripts, src, work = sys.argv[1], os.path.abspath(sys.argv[2]), os.path.abspath(sys.argv[3])
sys.path.insert(0, scripts)
import count_lines, verify, flags
res = count_lines.count(src)
os.makedirs(work, exist_ok=True)
count_lines.write_lists(res, work)
verify.assemble(res, os.path.join(work, "build"), "none")
imps = {m: [i for i in count_lines.parse_imports(t) if i in res.stripped] for m, t in res.stripped.items()}
order, seen = [], set()
def visit(m):
    stack = [(m, iter(imps[m]))]
    seen.add(m)
    while stack:
        node, it = stack[-1]
        for x in it:
            if x not in seen:
                seen.add(x); stack.append((x, iter(imps[x]))); break
        else:
            order.append(node); stack.pop()
for m in sorted(imps):
    if m not in seen:
        visit(m)
with open(os.path.join(work, "order.txt"), "w") as fh:
    fh.write("\n".join(order) + "\n")
t = res.totals()
fl = flags.scan(res)
print(json.dumps({"score": t["score"], "files": t["files"], "code_lines": t["code_lines"], "over100": t["lines_over_100"], "flags": len(fl)}))
for f in fl[:8]:
    print("FLAG", f[:160])
