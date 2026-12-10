# GRH golf: keywords, notations and applications written more compactly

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
- One-character notations stand for the library constants and for terms such as `by simp`.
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
