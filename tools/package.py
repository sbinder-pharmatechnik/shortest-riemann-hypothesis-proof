#!/usr/bin/python3.12 -I
"""package.py SRC CFG.json RENAME.json OUT: assemble a folder that could be published as an entry.

OUT/src            the Lean files (SRC without the position map)
OUT/maps           names.tsv, modules.tsv of the entry this one starts from; names2.tsv (names shortened here);
                   keywords.tsv (the one-character tokens and what they stand for)
OUT/tools          the scripts that made and checked it
OUT/LICENSE, NOTICE, ATTRIBUTION.md   from the entry this one starts from, NOTICE with a paragraph added
Nothing is uploaded anywhere."""
import json, os, shutil, sys

B = "/path/to/rh-golf"
src, cfg_path, rename_path, out = sys.argv[1:5]
cfg = json.load(open(cfg_path, encoding="utf-8"))
ren = json.load(open(rename_path, encoding="utf-8"))
os.makedirs(out, exist_ok=True)
dst = os.path.join(out, "src")
if os.path.isdir(dst):
    shutil.rmtree(dst)
os.makedirs(dst)
for f in sorted(os.listdir(src)):
    if f.endswith(".lean"):
        shutil.copy(os.path.join(src, f), os.path.join(dst, f))
maps = os.path.join(out, "maps")
os.makedirs(maps, exist_ok=True)
for f in ("names.tsv", "modules.tsv"):
    shutil.copy(os.path.join(B, "dl/best/maps", f), os.path.join(maps, f))
with open(os.path.join(maps, "names2.tsv"), "w", encoding="utf-8") as fh:
    fh.write("new name\tname in user8485720/grh-golf-entry at 18efe4c\n")
    for old, new in sorted(ren["map"].items(), key=lambda kv: kv[1]):
        fh.write(f"{new}\t{old}\n")
with open(os.path.join(maps, "keywords.tsv"), "w", encoding="utf-8") as fh:
    fh.write("token\tstands for\tkind\n")
    for name, ch in sorted(cfg["chars"].items(), key=lambda kv: kv[1]):
        fh.write(f"{ch}\t{name}\tkeyword or symbol of Lean/Mathlib syntax\n")
    for const, (ch, ctxs) in sorted(cfg.get("notation", {}).items(), key=lambda kv: kv[1][0]):
        shown = ".".join(ren["map"].get(p, p) for p in const.split(".")) if cfg.get("identmode") else const
        fh.write(f"{ch}\t{shown}\t{'identifier of a constant (table iT)' if cfg.get('identmode') else 'notation for a constant'}\n")
    for tac, (ch, _) in sorted(cfg.get("bynote", {}).items(), key=lambda kv: kv[1][0]):
        fh.write(f"{ch}\tby {tac}\tnotation for a term\n")
    for const, atom in sorted(cfg.get("field", {}).items()):
        fh.write(f"{atom}\t{const}\talias of a theorem, used through field notation\n")
    for kind, v in sorted((cfg.get("lists") or {}).items()):
        for form, what in (("open", "[ ... ]"), ("both", "[ ... (no closing bracket)")):
            if v.get(form):
                fh.write(f"{v[form]}\t{v['kw']} {what}\tkeyword of {kind} together with its list\n")
    for kind, v in sorted((cfg.get("byfuse") or {}).items()):
        for form, what in (("plain", ""), ("open", " [ ... ]"), ("both", " [ ... (no closing bracket)")):
            if v.get(form):
                fh.write(f"{v[form]}\tby {v['kw']}{what}\t`by` with the keyword of its only tactic ({kind})\n")
    for idx, ch in sorted((cfg.get("proj") or {}).items()):
        fh.write(f"{ch}\t.{idx}\tprojection\n")
    if cfg.get("hole"):
        fh.write(f"{cfg['hole']}\t_\thole that needs no spaces around it\n")
    if cfg.get("bymax"):
        fh.write(f"{cfg['bymax']}\tby\t`by` at the precedence of an argument\n")
    for comp, ch in sorted((cfg.get("fieldchars") or {}).items(), key=lambda kv: kv[1]):
        fh.write(f"{ch}\t.{ren['map'].get(comp, comp)}\tfield access\n")
tools = os.path.join(out, "tools")
os.makedirs(tools, exist_ok=True)
for f in sorted(os.listdir(os.path.join(B, "tools"))):
    p = os.path.join(B, "tools", f)
    if os.path.isfile(p) and f.endswith((".py", ".lean", ".sh")):
        shutil.copy(p, os.path.join(tools, f))
for f in ("LICENSE", "ATTRIBUTION.md", "lakefile.toml", "lake-manifest.json", "lean-toolchain"):
    shutil.copy(os.path.join(B, "dl/best", f), os.path.join(out, f))
shutil.copy(os.path.join(B, "dl/best/src/Statements.lean"), os.path.join(dst, "Statements.lean"))
extra = sys.argv[5:]                 # optional: plain.json, soft.json ... (commands written less compactly)
for f in extra:
    if os.path.exists(f):
        shutil.copy(f, os.path.join(maps, os.path.basename(f)))
n_note = len(cfg.get("notation", {}))
n_kw = len(cfg["chars"]) + len({c for d in cfg["descr"] for c in d["map"].values()} - set(cfg["chars"].values()))
ident = bool(cfg.get("identmode"))
n_fld = len(cfg.get("fieldchars") or {})
# how the characters for constants work: `notation` (rounds up to 7) or two tables read by parsers (from round 8)
if ident:
    notice_names = (f"two tables in the prelude, read by two parsers: `iT` gives {n_note} characters that are read as\n"
                    f"the identifier of a constant of Lean, Mathlib or this entry, `fT` gives {n_fld} characters that are\n"
                    "read as `.name` (a field access); one-character notations for terms such as `by simp`")
    readme_names = (f"- Two tables in the prelude, `iT` and `fT`, give {n_note} characters that are read as the identifier\n"
                    f"  of a constant and {n_fld} characters that are read as a field access `.name`. A parser puts the\n"
                    "  identifier itself into the syntax tree, so Lean sees the same tree as for the written-out name.\n"
                    "  A few one-character notations stand for terms such as `by simp`.")
else:
    notice_names = (f"one-character notations for {n_note} constants of Lean and\n"
                    f"Mathlib and for terms such as `by simp`; and {len(cfg.get('field', {}))} more aliases (`alias`) of\n"
                    "theorems of Mathlib and Lean that are used through field notation")
    readme_names = "- One-character notations stand for the library constants and for terms such as `by simp`."
with open(os.path.join(B, "dl/best/NOTICE"), encoding="utf-8") as fh:
    notice = fh.read().rstrip("\n")
notice += f"""

Modifications, December 2026 (see the commit author): starting from user8485720/grh-golf-entry at
commit 18efe4c, every file under src/ except Statements.lean was written again by a program
(tools/golf2.py) from the syntax trees that Lean produces for that entry. src/b.lean now begins with
a prelude (namespace ZZ9) that declares: for about {n_kw} keywords and symbols of Lean's and
Mathlib's syntax, a second parser of the same syntax kind in which the keyword is one character
(some for a sequence such as `:= by`, `simp [`, `.1`); a parser for an application whose arguments
are attached without white space; {notice_names}. With these the proofs are
written more compactly; a further {len(ren["map"])} names of the entry's own declarations were
shortened; `f a (g x)` is written `f a <| g x` where that is the same term; and the layout was
redone. No statement, definition or proof step was added or removed. Where the compact form
changed how Lean elaborates a proof, that command keeps its earlier form. maps/keywords.tsv lists
every character with what it stands for, maps/names2.tsv each new name with the name it replaces.
Each modified file says so in its first line. src/Statements.lean, and the names and statements of
the five theorems in src/Main.lean, are unchanged. The scripts under tools/ that made the text are
new (golf2.py, golflib.py, the mkcfg scripts, rename.py, notate.py and the others next to them).
"""
with open(os.path.join(out, "NOTICE"), "w", encoding="utf-8") as fh:
    fh.write(notice)
sys.path.insert(0, os.path.join(B, "dl/challenge/scripts"))
import count_lines  # noqa: E402
score = count_lines.count(dst).score if hasattr(count_lines.count(dst), "score") else None
readme = f"""# GRH golf: keywords, notations and applications written more compactly

An entry for the [Shortest Riemann Hypothesis Proof](https://github.com/open-challenges/shortest-riemann-hypothesis-proof)
challenge (tracks `rh` and `grh`). It is the Lean 4 proof of the Riemann hypothesis and of the
generalized Riemann hypothesis for Dirichlet L-functions by Levent Alpöge (with Claude), in the
compact edition by Luke Sernau, his colleagues at Anthropic and Claude
([lsernau/grh-lean](https://github.com/lsernau/grh-lean)), as shortened further by
[user8485720/grh-golf-entry](https://github.com/user8485720/grh-golf-entry) (commit `18efe4c`,
36,970 lines), and written again here by a program. Nothing about the mathematics is new here.

## What is different

The proofs are the same proof scripts, token for token, apart from how they are spelled:

- `src/b.lean` starts with a prelude (namespace `ZZ9`) that registers, for the keywords and symbols
  the proofs use most (`by`, `:=`, `lemma`, `simp`, `have`, `<|`, `.1`, ...), a second parser of the
  *same syntax kind* in which the keyword is a single character. Lean's elaborators look at the
  syntax kind, not at the spelling, so the text means the same.
- One more parser lets the arguments of an application follow without white space where the tokens
  stay apart anyway (`f(x)`, `f⟨a,b⟩`).
{readme_names}
- `f a (g x)` is written `f a <| g x` where that is the same term.

`maps/keywords.tsv` lists every character with what it stands for, `maps/names.tsv` and
`maps/names2.tsv` every shortened name. The files under `maps/` named `fb*_*.json` list the
commands that are written less compactly because the compact form changed how Lean elaborates them.

## Check it

```bash
git clone https://github.com/open-challenges/shortest-riemann-hypothesis-proof
cd shortest-riemann-hypothesis-proof
python3 scripts/verify.py --src /path/to/this/repository/src
```

This counts the lines, builds the entry, exports its constants and replays every one through Lean's
kernel on top of trusted Mathlib (Lean v4.35.0, Mathlib `56a00585`). The only axioms are `propext`,
`Classical.choice` and `Quot.sound`.

## How it was made

The scripts are in `tools/`. `GolfDump.lean` is a linter that writes the syntax tree of every
command with source positions while the previous entry builds; the `mkcfg*.py` scripts choose the characters
and write the prelude; `golf2.py` writes the text from the syntax trees; `flat.py` and
`escalate.py` find the commands that do not build in the compact form and step them back.

## Licence and credit

Apache License 2.0, see `LICENSE`, `NOTICE` and `ATTRIBUTION.md`. The proof is Levent Alpöge's; the
compact edition is by Luke Sernau, his colleagues at Anthropic and Claude; the previous golfing is
by user8485720 with Claude. This step was made with Claude (Claude Fable 5.2 via Claude Code).
"""
with open(os.path.join(out, "README.md"), "w", encoding="utf-8") as fh:
    fh.write(readme)
print("packaged", len(os.listdir(dst)), "Lean files into", out)
