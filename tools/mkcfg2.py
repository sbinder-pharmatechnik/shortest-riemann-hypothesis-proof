#!/usr/bin/python3.12 -I
"""mkcfg2.py SRC DUMP PARSERS POOL OUT.json RENAME.json NOTATE.json [MINSAVE]: aliases, notations, renames; writes the prelude.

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
LETD = "Lean.Parser.Term.letDecl"
LET_OWNERS = ("Lean.Parser.Tactic.tacticHave__", "Lean.Parser.Tactic.tacticLet__", "Lean.Parser.Term.have", "Lean.Parser.Term.let")
# name -> list of keys "owner|inner|text" that are written with that alias
HAND_KEYS = {
    "by": ["Lean.Parser.Term.byTactic||by"],
    "variable": ["Lean.Parser.Command.variable||variable"],
    "def": [f"{DECL}|Lean.Parser.Command.definition|def"],
    "abbrev": [f"{DECL}|Lean.Parser.Command.abbrev|abbrev"],
    "instance": [f"{DECL}|Lean.Parser.Command.instance|instance"],
    "theorem": [f"{DECL}|Lean.Parser.Command.theorem|theorem"],
    "lemma": ["lemma||lemma"],
    ":=": [f"lemma|{DVS}|:="] + [f"{DECL}|Lean.Parser.Command.{k}/{DVS}|:=" for k in ("definition", "abbrev", "instance", "theorem")]
          + [f"{o}|{LETD}/Lean.Parser.Term.{k}|:=" for o in LET_OWNERS for k in ("letIdDecl", "letPatDecl")]
          + ["Lean.Parser.Term.app|Lean.Parser.Term.namedArgument|:="],
    "section": ["Lean.Parser.Command.section||section"],
    "end": ["Lean.Parser.Command.end||end"],
    "namespace": ["Lean.Parser.Command.namespace||namespace"],
    "open": ["Lean.Parser.Command.open||open"],
    "attribute": ["Lean.Parser.Command.attribute||attribute"],
    "include": ["Lean.Parser.Command.include||include"],
    "omit": ["Lean.Parser.Command.omit||omit"],
    "in": ["Lean.Parser.Command.in||in"],
    "have": ["Lean.Parser.Term.have||have", "Lean.Parser.Tactic.tacticHave__||have"],
    "let": ["Lean.Parser.Term.let||let", "Lean.Parser.Tactic.tacticLet__||let"],
    "Type": ["Lean.Parser.Term.type||Type"],
    "..": ["Lean.Parser.Term.app|Lean.Parser.Term.ellipsis|.."],
    "|>.": ["Lean.Parser.Term.pipeProj|||>."],
}
NO_AUTO |= {"Lean.Parser.Tactic.tacticHave__", "Lean.Parser.Tactic.tacticLet__"}
EXTRA_NAMES = ["noncomputable section", ":=by", "attribute[local simp]", "notation"]
# token sequences written as one character: [key, key, ..., alias name]
FUSE = []
for k in HAND_KEYS[":="][:5]:
    FUSE.append([k, "Lean.Parser.Term.byTactic||by", ":=by"])
FUSE.append(["Lean.Parser.Command.section|Lean.Parser.Command.sectionHeader|noncomputable",
             "Lean.Parser.Command.section||section", "noncomputable section"])
FUSE.append(["Lean.Parser.Command.attribute||attribute", "Lean.Parser.Command.attribute||[",
             "Lean.Parser.Command.attribute|Lean.Parser.Term.attrInstance/Lean.Parser.Term.attrKind/Lean.Parser.Term.local|local",
             "Lean.Parser.Attr.simp||simp", "Lean.Parser.Command.attribute||]", "attribute[local simp]"])

# Every parser ends in `>>Parser.skip`: without it Lean files the parser's pretty-printer under the
# syntax kind and it would replace the original one (then a linter hint that prints an original `by` fails).
HAND_LEAN = r"""
@[term_parser]def b1:Parser:=leadingNode ``byTactic leadPrec ("{by}">>Tactic.tacticSeqIndentGt)>>Parser.skip
@[command_parser]def b2:Parser:=leadingNode ``«variable» 1024 ("{variable}">>many1 (checkColGt>>bracketedBinder))>>Parser.skip
def dV:Parser:=node ``declValSimple ("{:=}">>declBody>>Termination.suffix>>optional whereDecls)<|>node ``declValSimple ("{:=by}">>node ``byTactic (pushNone>>Tactic.tacticSeqIndentGt)>>Termination.suffix>>optional whereDecls)<|>declVal
@[command_parser]def b3:Parser:=leadingNode ``declaration 1024 (declModifiers false>>(node ``definition ("{def}">>declId>>optDeclSig>>dV>>optDefDeriving)<|>node ``«abbrev» ("{abbrev}">>declId>>optDeclSig>>dV)<|>node ``«instance» (attrKind>>"{instance}">>optNamedPrio>>optional declId>>declSig>>dV)<|>node ``«theorem» ("{theorem}">>declId>>declSig>>dV)))>>Parser.skip
@[command_parser]def b4:Parser:=leadingNode `lemma 1022 (declModifiers false>>node groupKind ("{lemma}">>declId>>declSig>>dV))>>Parser.skip
@[command_parser]def b5:Parser:=leadingNode ``«section» 1024 (node ``sectionHeader (pushNone>>pushNone>>pushNone>>pushNone)>>"{section}">>optional (checkColGt>>Parser.ident))>>Parser.skip
@[command_parser]def b6:Parser:=leadingNode ``«section» 1024 (node ``sectionHeader (pushNone>>pushNone>>node nullKind (symbol "{noncomputable section}")>>pushNone)>>pushNone>>optional (checkColGt>>Parser.ident))>>Parser.skip
@[command_parser]def b7:Parser:=leadingNode ``«end» 1024 ("{end}">>optional (checkColGt>>identWithPartialTrailingDot))>>Parser.skip
@[command_parser]def b8:Parser:=leadingNode ``«namespace» 1024 ("{namespace}">>checkColGt>>Parser.ident)>>Parser.skip
@[command_parser]def b9:Parser:=leadingNode ``Lean.Parser.Command.open 1024 (withPosition ("{open}">>openDecl))>>Parser.skip
@[command_parser]def c1:Parser:=leadingNode ``«attribute» 1024 ("{attribute}">>"[">>withoutPosition (sepBy1 (eraseAttr<|>attrInstance) ", ")>>"]">>many1 Parser.ident)>>Parser.skip
@[command_parser]def c2:Parser:=leadingNode ``«include» 1024 ("{include}">>many1 (checkColGt>>Parser.ident))>>Parser.skip
@[command_parser]def c3:TrailingParser:=trailingNode ``Lean.Parser.Command.in 1024 0 (withOpen (withSetOption ("{in}">>commandParser)))>>Parser.skip
def lD:Parser:=node ``letDecl (notFollowedBy (nonReservedSymbol "rec") "rec">>(node ``letIdDecl (atomic (letIdLhs>>"{:=}")>>termParser)<|>node ``letPatDecl (atomic (termParser>>pushNone>>optType>>"{:=}")>>termParser)<|>letPatDecl true<|>letIdDecl<|>letPatDecl<|>letEqnsDecl))
@[term_parser]def c4:Parser:=leadingNode ``Lean.Parser.Term.have leadPrec (withPosition ("{have}">>letConfig>>lD)>>optSemicolon termParser)>>Parser.skip
@[term_parser]def c5:Parser:=leadingNode ``Lean.Parser.Term.let leadPrec (withPosition ("{let}">>letConfig>>lD)>>optSemicolon termParser)>>Parser.skip
@[term_parser]def c6:Parser:=leadingNode ``Lean.Parser.Term.type 1024 ("{Type}">>optional (checkWsBefore "">>checkPrec leadPrec>>checkColGt>>levelParser maxPrec))>>Parser.skip
@[tactic_parser]def c7:Parser:=leadingNode ``Lean.Parser.Tactic.tacticHave__ 1022 ("{have}">>letConfig>>lD)>>Parser.skip
@[tactic_parser]def c8:Parser:=leadingNode ``Lean.Parser.Tactic.tacticLet__ 1022 ("{let}">>letConfig>>lD)>>Parser.skip
@[term_parser]def c9:Parser:=leadingNode ``namedArgument maxPrec (atomic ("(">>Parser.ident>>"{:=}")>>withoutPosition termParser>>")")>>Parser.skip
@[term_parser]def d1:Parser:=leadingNode ``ellipsis maxPrec "{..}">>Parser.skip
@[term_parser]def d2:TrailingParser:=trailingNode ``pipeProj minPrec 0 ("{|>.}">>checkNoWsBefore>>(fieldIdx<|>rawIdent)>>optional explicitUnivSuffix>>many argument)>>Parser.skip
@[command_parser]def d3:Parser:=leadingNode ``«omit» 1024 ("{omit}">>many1 (checkColGt>>(Parser.ident<|>instBinder)))>>Parser.skip
@[command_parser]def d4:Parser:=leadingNode ``«attribute» 1024 ("{attribute[local simp]}">>pushNone>>node nullKind (node ``Term.attrInstance (node ``Term.attrKind (node nullKind (node ``Term.local pushNone))>>node ``Lean.Parser.Attr.simp (pushNone>>pushNone>>pushNone>>pushNone)))>>pushNone>>many1 Parser.ident)>>Parser.skip
@[command_parser]def d5:Parser:=leadingNode ``«notation» 1024 (optional docComment>>optional Term.attributes>>Term.attrKind>>"{notation}">>optPrecedence>>optNamedName>>optNamedPrio>>many notationItem>>darrow>>termParser)>>Parser.skip
""".strip("\n")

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
    src, dump, ppath, pool_path, out_path, rename_path, notate_path = argv[:7]
    minsave = int(argv[7]) if len(argv) > 7 else 150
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
    names = list(HAND_KEYS) + EXTRA_NAMES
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
    # notations for library constants, declared with the alias of `notation`
    notation = {}
    with open(notate_path, encoding="utf-8") as fh:
        for r in json.load(fh):
            ch = next(it)
            notation[r["const"]] = [ch, r["ctx"]]
            lines.append(f'{chars["notation"]}"{ch}"=>{r["const"]}')
    # one character for `by T`, T a single tactic written with keywords only
    import re as _re
    bycount = collections.Counter()
    for name in golflib.module_names(src):
        m = golflib.load_module(src, dump, name)
        for c in m.cmds:
            for tac, paren, decl, sp in golflib.simple_by(m, c["stx"]):
                bycount[(tac, "paren" if paren else "decl" if decl else "bare")] += 1
    bynote = {}
    for tac in sorted({t for t, _ in bycount}):
        if not _re.fullmatch(r"[a-z_!?']+( \[ \* \])?", tac):
            continue
        key = tac.split(" ")[0]
        short = len(chars.get(key, key))                   # how long the tactic's keyword is once aliased
        body = short + (3 if tac.endswith("]") else 0)
        decl_ok = 1 + body > 2
        save = bycount[(tac, "paren")] * (2 + body) + bycount[(tac, "bare")] * body + (bycount[(tac, "decl")] * (body - 1) if decl_ok else 0)
        text = tac.replace(" [ * ]", "[*]")
        if save > len(text) + 12 + 20:
            ch = next(it)
            bynote[tac] = [ch, decl_ok]
            lines.append(f'{chars["notation"]}"{ch}"=>by {text}')
    print("by-notations:", {k: v[0] for k, v in bynote.items()})
    # short aliases for library theorems reached through field notation (`h.trans` -> `h.X`, X declared
    # as `alias Eq.X := Eq.trans`): proofs only, and not eliminators (an alias loses `elab_as_elim`)
    field = {}
    if len(argv) > 8:
        import unicodedata
        libatoms_path, libsrc_path, libconsts_path = argv[8:11]
        used = set()
        for pth in (libatoms_path, libsrc_path):
            with open(pth, encoding="utf-8") as fh:
                used.update(fh.read().split("\n"))
        lib = {}
        with open(libconsts_path, encoding="utf-8") as fh:
            for line in fh:
                d = json.loads(line)
                lib[d["n"]] = d
        entry_atoms = set()
        fuse_n = collections.Counter()
        for name in golflib.module_names(src):
            m = golflib.load_module(src, dump, name)
            for c in m.cmds:
                for (a, b, t, path) in golflib.leaves(c["stx"]):
                    if t == "i":
                        entry_atoms.update(leanlex.split_ident(m.text(a, b)))
                for s0, e0, comp, cn in golflib.field_refs(m, c):
                    d = lib.get(cn)
                    if d and d["prop"] and d["k"] == "thm" and not d.get("elim") and "«" not in cn:
                        fuse_n[(comp, cn)] += 1
        taken = used | entry_atoms | set(rename.values()) if False else used | entry_atoms
        letters = [chr(o) for o in list(range(0xC0, 0x180)) + list(range(0x391, 0x3FC)) + list(range(0x1F00, 0x1FFF))
                   + list(range(0x2100, 0x2150)) + list(range(0x1D49C, 0x1D5A0))
                   if leanlex.is_id_first(chr(o)) and unicodedata.category(chr(o)).startswith("L") and chr(o) not in taken]
        with open(rename_path, encoding="utf-8") as fh:
            taken |= set(json.load(fh)["map"].values())
        safe1 = [c for c in "þĂĄĆĈĉĊċĐđĔĕĖėĘĜĞğĠġĢģĤĥĦħĨĩĬĭİĲĳĴĵĶķĸĹĺĻļĽľĿŀŃŅņŇňŉŊŋŎŏŐŔŕŖŗŘŜŝŞşŢţŤťŦŧŨũŬŭŮůŰűŲųŴŵŶŷŸŹźŻžſ"]
        two = (a + b for a in safe1 for b in "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789" if a + b not in taken)
        bysuf = collections.Counter()
        for (comp, cn), n in fuse_n.items():
            bysuf[comp] += n
        atom = {}
        li = iter(letters)
        for comp in sorted(bysuf, key=lambda x: -(len(x) - 1) * bysuf[x]):
            atom[comp] = next(li, None) or next(two)
        fl = []
        for (comp, cn), n in sorted(fuse_n.items(), key=lambda kv: -kv[1]):
            ns = cn[:-len(comp) - 1]
            a = atom[comp]
            if (len(comp) - len(a)) * n - (len(cn) + len(ns) + len(a) + 4) > 5:
                field[cn] = a
                fl.append(f'{chars["alias"]}{ns}.{a}{chars[":="]}{cn}')
        lines.extend(fl)
        print(f"field aliases: {len(field)} (single letters available: {len(letters)})")
    with open(rename_path, encoding="utf-8") as fh:
        rename = json.load(fh)["map"]
    cfg = {
        "field": field,
        "prelude_module": "b",
        "prelude": "\n".join(lines) + "\n",
        "descr": descr,
        "hand": [{"map": {k: chars[name] for name, keys in HAND_KEYS.items() for k in keys}}],
        "fuse": [f[:-1] + [chars[f[-1]]] for f in FUSE],
        # linter findings (module, line, column in the pristine build log) whose suggestion is applied;
        # each was tried: v3 on 10.12.2026 (work/dbg/v9.lean)
        "apply_fixes": [["v3", 2, 9798], ["v3", 2, 9932]],
        "rename": rename,
        "notation": notation,
        "bynote": bynote,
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
