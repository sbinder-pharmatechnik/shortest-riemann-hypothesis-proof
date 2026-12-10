#!/usr/bin/python3.12 -I
"""flat.py SCRIPTS SRC OLDLIB OUT JOBS: check every module of SRC on its own, all at once.

Usable when SRC differs from an already built tree only in how the proofs are written (same
declarations): each module is compiled against the existing .olean files of its imports (OLDLIB),
so nothing has to wait for anything. Only the prelude module `b` is compiled first, because it
defines the syntax the others are written in. Logs: OUT/log/<module>.fancy.log (as tools/drive.py)."""
import concurrent.futures as cf, os, subprocess, sys, time
scripts, src, oldlib, out, jobs = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5])
sys.path.insert(0, scripts)
import count_lines
B = "/path/to/rh-golf"
PK = B + "/dl/challenge/harness/.lake/packages"
BASE = [f"{PK}/{p}/.lake/build/lib/lean" for p in
        ("Cli", "batteries", "Qq", "aesop", "proofwidgets", "importGraph", "LeanSearchClient", "plausible", "mathlib")] \
       + [B + "/dl/challenge/harness/.lake/build/lib/lean"]
LEAN_PATH = ":".join(BASE + [out + "/lib", oldlib])
OPTS = ["--tstack=400000", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3",
        "-Dpp.unicode.fun=true", "-DmaxHeartbeats=4000000"]
for d in ("lib", "tmp", "log"):
    os.makedirs(os.path.join(out, d), exist_ok=True)
mods = sorted(count_lines.count(src).stripped)
def run(m, where):
    cmd = ["lean"] + OPTS + [f"--root={src}", "-o", f"{out}/{where}/{m}.olean", os.path.join(src, m + ".lean")]
    t0 = time.time()
    p = subprocess.run(cmd, capture_output=True, text=True, env={**os.environ, "LEAN_PATH": LEAN_PATH})
    with open(f"{out}/log/{m}.fancy.log", "w", encoding="utf-8") as fh:
        fh.write(p.stdout + p.stderr)
    return m, p.returncode, time.time() - t0
only = set(sys.argv[sys.argv.index("--only") + 1].split(",")) if "--only" in sys.argv else None
t0 = time.time()
import hashlib
bsrc = open(os.path.join(src, "b.lean"), "rb").read()
bstamp = os.path.join(out, "lib", "b.stamp")
if not (os.path.exists(bstamp) and open(bstamp).read() == hashlib.sha256(bsrc).hexdigest() and os.path.exists(out + "/lib/b.olean")):
    m, rc, dt = run("b", "lib")
    print(f"b: rc {rc} in {dt:.0f}s", flush=True)
    if rc != 0:
        sys.exit("the prelude module does not compile: see " + out + "/log/b.fancy.log")
    open(bstamp, "w").write(hashlib.sha256(bsrc).hexdigest())
bad = []
todo = [m for m in mods if m != "b" and (only is None or m in only)]
with cf.ThreadPoolExecutor(max_workers=jobs) as ex:
    for m, rc, dt in ex.map(lambda m: run(m, "tmp"), todo):
        if rc != 0:
            bad.append(m)
            print(f"{m}: errors ({dt:.0f}s)", flush=True)
print(f"{len(todo)} modules in {time.time() - t0:.0f}s; with errors: {len(bad)}: {' '.join(bad)}")
