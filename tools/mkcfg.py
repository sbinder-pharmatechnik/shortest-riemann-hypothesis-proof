#!/usr/bin/python3.12 -I
"""mkcfg.py SRC DUMP PARSERS POOL OUT.json [MINSAVE]: choose the aliases and write the prelude.

Description-based kinds get their aliases from the statistics: every (kind, keyword) pair that saves
at least MINSAVE characters. Builtin parsers (written as functions, not descriptions) are aliased by
the hand-written parsers in HAND below, each tested in work/lintest/T3.lean.
"""
from __future__ import annotations

import collections
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import golf  # noqa: E402
import golflib  # noqa: E402
import leanlex  # noqa: E402

ATTR = {"tactic": "tactic_parser", "term": "term_parser", "command": "command_parser", "attr": "attr_parser",
        "conv": "conv_parser"}
# kinds whose alias is hand-written (or that must not get an automatic one)
NO_AUTO = {"lemma"}

DECL = "Lean.Parser.Command.declaration"
DVS = "Lean.Parser.Command.declValSimple"
# name -> list of keys "owner|inner|text" that are written with that alias
HAND_KEYS = {
    "by": ["Lean.Parser.Term.byTactic||by"],
    "variable": ["Lean.Parser.Command.variable||variable"],
    "def": [f"{DECL}|Lean.Parser.Command.definition|def"],
    "abbrev": [f"{DECL}|Lean.Parser.Command.abbrev|abbrev"],
    "instance": [f"{DECL}|Lean.Parser.Command.instance|instance"],
    "theorem": [f"{DECL}|Lean.Parser.Command.theorem|theorem"],
    "lemma": ["lemma||lemma"],
    ":=": [f"lemma|{DVS}|:="] + [f"{DECL}|Lean.Parser.Command.{k}/{DVS}|:=" for k in ("definition", "abbrev", "instance", "theorem")],
    "section": ["Lean.Parser.Command.section||section"],
    "end": ["Lean.Parser.Command.end||end"],
    "namespace": ["Lean.Parser.Command.namespace||namespace"],
    "open": ["Lean.Parser.Command.open||open"],
    "attribute": ["Lean.Parser.Command.attribute||attribute"],
    "include": ["Lean.Parser.Command.include||include"],
    "in": ["Lean.Parser.Command.in||in"],
    "have": ["Lean.Parser.Term.have||have"],
    "let": ["Lean.Parser.Term.let||let"],
    "Type": ["Lean.Parser.Term.type||Type"],
}
# (key of the first token, key of the token right after it, alias name): the two are written as one character
FUSE = [(k, k.rsplit("|", 1)[0].replace("|", "|", 1) + "", ":=by") for k in []]
FUSE = []
for k in HAND_KEYS[":="]:
    owner, inner, _ = k.split("|")
    FUSE.append((k, f"Lean.Parser.Term.byTactic||by", ":=by"))
FUSE.append(("Lean.Parser.Command.section|Lean.Parser.Command.sectionHeader|noncomputable",
             "Lean.Parser.Command.section||section", "noncomputable section"))

HAND_LEAN = r'''
@[term_parser]def b1:Parser:=leadingNode ``byTactic leadPrec ("{by}">>Tactic.tacticSeqIndentGt)
@[command_parser]def b2:Parser:=leadingNode ``«variable» 1024 ("{variable}">>many1 (checkColGt>>bracketedBinder))
def dV:Parser:=node ``declValSimple ("{:=}">>declBody>>Termination.suffix>>optional whereDecls)<|>node ``declValSimple ("{:=by}">>node ``byTactic (pushNone>>Tactic.tacticSeqIndentGt)>>Termination.suffix>>optional whereDecls)<|>declVal
@[command_parser]def b3:Parser:=leadingNode ``declaration 1024 (declModifiers false>>(node ``definition ("{def}">>declId>>optDeclSig>>dV>>optDefDeriving)<|>node ``«abbrev» ("{abbrev}">>declId>>optDeclSig>>dV)<|>node ``«instance» (attrKind>>"{instance}">>optNamedPrio>>optional declId>>declSig>>dV)<|>node ``«theorem» ("{theorem}">>declId>>declSig>>dV)))
@[command_parser]def b4:Parser:=leadingNode `lemma 1022 (declModifiers false>>node groupKind ("{lemma}">>declId>>declSig>>dV))
@[command_parser]def b5:Parser:=leadingNode ``«section» 1024 (node ``sectionHeader (pushNone>>pushNone>>pushNone>>pushNone)>>"{section}">>optional (checkColGt>>Parser.ident))
@[command_parser]def b6:Parser:=leadingNode ``«section» 1024 (node ``sectionHeader (pushNone>>pushNone>>node nullKind (symbol "{noncomputable section}")>>pushNone)>>pushNone>>optional (checkColGt>>Parser.ident))
@[command_parser]def b7:Parser:=leadingNode ``«end» 1024 ("{end}">>optional (checkColGt>>identWithPartialTrailingDot))
@[command_parser]def b8:Parser:=leadingNode ``«namespace» 1024 ("{namespace}">>checkColGt>>Parser.ident)
@[command_parser]def b9:Parser:=leadingNode ``Lean.Parser.Command.open 1024 (withPosition ("{open}">>openDecl))
@[command_parser]def c1:Parser:=leadingNode ``«attribute» 1024 ("{attribute}">>"[">>withoutPosition (sepBy1 (eraseAttr<|>attrInstance) ", ")>>"]">>many1 Parser.ident)
@[command_parser]def c2:Parser:=leadingNode ``«include» 1024 ("{include}">>many1 (checkColGt>>Parser.ident))
@[command_parser]def c3:TrailingParser:=trailingNode ``Lean.Parser.Command.in 1024 0 (withOpen (withSetOption ("{in}">>commandParser)))
@[term_parser]def c4:Parser:=leadingNode ``Lean.Parser.Term.have leadPrec (withPosition ("{have}">>letConfig>>letDecl)>>optSemicolon termParser)
@[term_parser]def c5:Parser:=leadingNode ``Lean.Parser.Term.let leadPrec (withPosition ("{let}">>letConfig>>letDecl)>>optSemicolon termParser)
@[term_parser]def c6:Parser:=leadingNode ``Lean.Parser.Term.type 1024 ("{Type}">>optional (checkWsBefore "">>checkPrec leadPrec>>checkColGt>>levelParser maxPrec))
'''.strip("\n")

AL = ('def aL(m:List (String×String)):ParserDescr→ParserDescr|.unary n p=>.unary n (aL m p)|.binary n p q=>.binary n (aL m p) (aL m q)'
      '|.node k r p=>.node k r (aL m p)|.trailingNode k r l p=>.trailingNode k r l (aL m p)'
      '|.symbol v=>.symbol ((m.lookup v.trimAscii.toString).getD v)'
      '|.nonReservedSymbol v i=>(m.lookup v.trimAscii.toString).elim (.nonReservedSymbol v i) .symbol'
      '|.nodeWithAntiquot n k p=>.nodeWithAntiquot n k (aL m p)|.sepBy p s q a=>.sepBy (aL m p) s (aL m q) a'
      '|.sepBy1 p s q a=>.sepBy1 (aL m p) s (aL m q) a|d=>d')


import re  # noqa: E402
# the patterns of the challenge's scripts/flags.py: an entry that matches one is not merged automatically
FLAGGED = re.compile(r"\b(?:run_cmd|run_tac|run_elab|run_meta)\b|#eval\b|#exec\b|\b(?:initialize|builtin_initialize)\b"
                     r"|\b(?:macro|macro_rules|elab|elab_rules|command_elab|term_elab|tactic_elab)\b"
                     r"|\b(?:runParserCategory|parseCommand|processCommands|elabCommand\w*|elabTerm\w*|evalConst\w*|evalExpr\w*|Frontend)\b"
                     r"|\b(?:addDecl|addAndCompile|addDeclCore|thmDecl|defnDecl|mkAuxTheorem|mkAuxDefinition)\b"
                     r"|\bIO\.(?:FS|Process|getEnv|readFile|appendFile|currentDir)\b|\binclude_str\b|\breadBinFile\b|\bSystem\.FilePath\b"
                     r"|\bunsafe\b|\bimplemented_by\b|@\[\s*extern\b|\bofReduceBool\b|\bnative_decide\b|\bskipKernelTC\b")


def lean_name(kind: str) -> str:
    out = []
    for c in kind.split("."):
        plain = c and leanlex.is_id_first(c[0]) and all(leanlex.is_id_rest(x) for x in c[1:]) and not c[-1] in "!?"
        out.append(c if plain else "«" + c + "»")
    return ".".join(out)


def lean_str(s: str) -> str:
    return json.dumps(s, ensure_ascii=False)


def main(argv: list[str]) -> int:
    src, dump, ppath, pool_path, out_path = argv[:5]
    minsave = int(argv[5]) if len(argv) > 5 else 150
    parsers = golf.Parsers(ppath)
    with open(pool_path, encoding="utf-8") as fh:
        pool = list(fh.read().strip())
    freq = collections.Counter()
    hand_key = {k: name for name, keys in HAND_KEYS.items() for k in keys}
    hand_count = collections.Counter()
    for name in golflib.module_names(src):
        m = golflib.load_module(src, dump, name)
        for c in m.cmds:
            for (a, b, t, path) in golflib.leaves(c["stx"]):
                if t != "a":
                    continue
                text = m.text(a, b)
                owner, inner = parsers.owner(path)
                if owner is None:
                    continue
                hk = f"{owner}|{'/'.join(inner)}|{text}"
                if hk in hand_key:
                    hand_count[hand_key[hk]] += 1
                elif len(text) >= 2 and owner not in NO_AUTO and parsers.eligible(owner, inner, text):
                    freq[(owner, text)] += 1
    # automatic aliases: by kind
    by_kind = collections.defaultdict(dict)
    skipped = []
    for (owner, text), n in freq.items():
        save = (len(text) - 1) * n
        info = parsers.info[owner]
        cats = info.get("cats") or []
        top = info["walk"][0].split(":")[0]
        cat = cats[0] if cats else None
        if cat not in ATTR:
            if save >= minsave:
                skipped.append((save, owner, text, cat))
            continue
        if save >= minsave:
            by_kind[owner][text] = n
    texts = collections.Counter()
    for owner, mp in by_kind.items():
        for text, n in mp.items():
            texts[text] += (len(text) - 1) * n
    names = list(HAND_KEYS) + ["noncomputable section", ":=by"]
    chars = {}
    it = iter(pool)
    for nme in names:
        chars[nme] = next(it)
    for text, _ in texts.most_common():
        if text not in chars:
            chars[text] = next(it)
    descr = []
    lines = ["namespace ZZ9 open Lean Parser Command Term", AL]
    i = 0
    for owner in sorted(by_kind, key=lambda k: -sum((len(t) - 1) * n for t, n in by_kind[k].items())):
        mp = by_kind[owner]
        info = parsers.info[owner]
        cats = info.get("cats") or []
        top = info["walk"][0].split(":")[0]
        cat = cats[0]
        trailing = top == "tnode"
        pairs = ",".join(f"({lean_str(t)},{lean_str(chars[t])})" for t in sorted(mp))
        ty = ":TrailingParserDescr" if trailing else ""
        line = f"@[{ATTR[cat]}]def q{i}{ty}:=aL [{pairs}] {lean_name(owner)}"
        if FLAGGED.search(line):
            print("not aliased (its name would be flagged by the challenge's scripts/flags.py):", owner)
            continue
        lines.append(line)
        descr.append({"kind": owner, "map": {t: chars[t] for t in mp}})
        i += 1
    hand_lean = HAND_LEAN
    for nme in names:
        hand_lean = hand_lean.replace("{" + nme + "}", chars[nme])
    lines.append(hand_lean)
    lines.append("end ZZ9")
    cfg = {
        "prelude_module": "b",
        "prelude": "\n".join(lines) + "\n",
        "descr": descr,
        "hand": [{"map": {k: chars[name] for name, keys in HAND_KEYS.items() for k in keys}}],
        "fuse": [[a, b, chars[n]] for a, b, n in FUSE],
        # linter findings (module, line, column in the pristine build log) whose suggestion is applied;
        # each was tried: v3 on 10.12.2026 (work/dbg/v9.lean)
        "apply_fixes": [["v3", 2, 9798], ["v3", 2, 9932]],
        "chars": chars,
    }
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(cfg, fh, ensure_ascii=False, indent=1)
    est = sum(texts.values())
    print(f"{len(descr)} description-based kinds aliased, {len(texts)} distinct keywords, about {est} characters saved (without spaces)")
    print("hand-written:", dict(hand_count))
    for s in sorted(skipped, reverse=True)[:20]:
        print("skipped (category):", s)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
