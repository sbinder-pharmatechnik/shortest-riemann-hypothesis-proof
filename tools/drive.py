#!/usr/bin/python3.12 -I
"""drive.py SCRIPTS FANCY PLAIN OUT JOBS: compile every module of an entry once, in parallel, and keep going.

For each module the rewritten text (FANCY) is tried first. If Lean reports errors, they are kept in
OUT/log/<module>.fancy.log and the module is compiled from PLAIN (the original text with only the
new names), so that the modules that import it can still be checked. One run thus finds the
errors of all modules. Run it inside the sandbox (tools/box.sh)."""
import concurrent.futures as cf, hashlib, os, subprocess, sys, threading, time
scripts, fancy, plain, out, jobs = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5])
sys.path.insert(0, scripts)
import count_lines
B = "/path/to/rh-golf"
PK = B + "/dl/challenge/harness/.lake/packages"
LEAN_PATH = ":".join([f"{PK}/{p}/.lake/build/lib/lean" for p in
                      ("Cli", "batteries", "Qq", "aesop", "proofwidgets", "importGraph", "LeanSearchClient", "plausible", "mathlib")]
                     + [B + "/dl/challenge/harness/.lake/build/lib/lean", out + "/lib"])
OPTS = ["--tstack=400000", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3",
        "-Dpp.unicode.fun=true", "-DmaxHeartbeats=4000000"]
for d in ("lib", "log", "stamp"):
    os.makedirs(os.path.join(out, d), exist_ok=True)
res = count_lines.count(fancy)
mods = sorted(res.stripped)
imps = {m: [i for i in count_lines.parse_imports(res.stripped[m]) if i in res.stripped] for m in mods}
users = {m: [] for m in mods}
for m, ds in imps.items():
    for d in ds:
        users[d].append(m)
def text(tree, m):
    with open(os.path.join(tree, m + ".lean"), "rb") as fh:
        return fh.read()
state = {}          # module -> "fancy" | "plain" | "failed" | "blocked" | "cached:<how>"
stamp = {}
lock = threading.Lock()
def run(tree, m, tag):
    src = os.path.join(tree, m + ".lean")
    cmd = ["lean"] + OPTS + [f"--root={tree}", "-o", f"{out}/lib/{m}.olean", "-i", f"{out}/lib/{m}.ilean", src]
    t0 = time.time()
    p = subprocess.run(cmd, capture_output=True, text=True, env={**os.environ, "LEAN_PATH": LEAN_PATH})
    with open(f"{out}/log/{m}.{tag}.log", "w", encoding="utf-8") as fh:
        fh.write(p.stdout + p.stderr)
    return p.returncode == 0 and os.path.exists(f"{out}/lib/{m}.olean"), time.time() - t0
def build(m):
    if any(state[d] in ("failed", "blocked") for d in imps[m]):
        return "blocked", 0.0
    h = hashlib.sha256(text(fancy, m) + b"\0" + text(plain, m) + b"\0" + "".join(sorted(stamp[d] for d in imps[m])).encode()).hexdigest()
    sp = f"{out}/stamp/{m}"
    if os.path.exists(sp) and os.path.exists(f"{out}/lib/{m}.olean"):
        old = open(sp).read().split()
        if len(old) == 2 and old[0] == h:
            stamp[m] = h + old[1]
            return "cached:" + old[1], 0.0
    ok, dt = run(fancy, m, "fancy")
    how = "fancy"
    if not ok:
        ok2, dt2 = run(plain, m, "plain")
        dt += dt2
        how = "plain" if ok2 else "failed"
    if how != "failed":
        with open(sp, "w") as fh:
            fh.write(h + " " + how)
    stamp[m] = h + how
    return how, dt
pending = {m: len(imps[m]) for m in mods}
done = threading.Event()
left = [len(mods)]
t_start = time.time()
ex = cf.ThreadPoolExecutor(max_workers=jobs)
def submit(m):
    ex.submit(work, m)
def work(m):
    try:
        how, dt = build(m)
    except Exception as e:      # keep the others going
        how, dt = "failed", 0.0
        print("driver error", m, repr(e), flush=True)
    with lock:
        state[m] = how
        left[0] -= 1
        if not how.startswith("cached") or how.endswith("plain"):
            print(f"[{len(mods) - left[0]:3d}/{len(mods)}] {m:6} {how:8} {dt:6.0f}s", flush=True)
        ready = []
        for u in users[m]:
            pending[u] -= 1
            if pending[u] == 0:
                ready.append(u)
        if left[0] == 0:
            done.set()
    for u in ready:
        submit(u)
for m in mods:
    if pending[m] == 0:
        submit(m)
done.wait()
ex.shutdown()
import collections
c = collections.Counter(s.split(":")[-1] if s.startswith("cached") else s for s in state.values())
print("summary:", dict(c), f"in {time.time() - t_start:.0f}s")
print("plain:", " ".join(sorted(m for m, s in state.items() if s.endswith("plain"))))
print("failed:", " ".join(sorted(m for m, s in state.items() if s == "failed")), "blocked:", sum(1 for s in state.values() if s == "blocked"))
