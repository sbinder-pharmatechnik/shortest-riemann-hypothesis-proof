#!/usr/bin/python3.12 -I
"""mkcfg6.py (round 7: as mkcfg5.py, plus the aliases of library theorems gathered by namespace and holes among λ binders; round 6: as mkcfg4.py, plus hole and `?_` as characters that need no spaces, `by` + keyword as one character; round 5: as mkcfg3.py, plus arguments attached without white space, `.1`/`.2`, keyword + `[` lists) SRC DUMP PARSERS POOL OUT.json RENAME.json NOTATE.json [MINSAVE]: aliases, notations, renames; writes the prelude.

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
EXTRA_NAMES = ["noncomputable section", ":=by", "attribute[local simp]", "notation", "λ_↦", "bymax", ".1", ".2", "_", "?_"]
# aliases that begin a term which can be an argument: these characters are Hangul syllables, the parser a1
# (arguments attached without white space) knows them by their code points
TERM_LEAD = {"..", "λ_↦", "Type", "bymax", "_", "?_"}
# token sequences written as one character: [key, key, ..., alias name]
FUSE = []
for k in HAND_KEYS[":="][:5]:
    FUSE.append([k, "Lean.Parser.Term.byTactic||by", ":=by"])
FUSE.append(["Lean.Parser.Command.section|Lean.Parser.Command.sectionHeader|noncomputable",
             "Lean.Parser.Command.section||section", "noncomputable section"])
FUSE.append(["Lean.Parser.Command.attribute||attribute", "Lean.Parser.Command.attribute||[",
             "Lean.Parser.Command.attribute|Lean.Parser.Term.attrInstance/Lean.Parser.Term.attrKind/Lean.Parser.Term.local|local",
             "Lean.Parser.Attr.simp||simp", "Lean.Parser.Command.attribute||]", "attribute[local simp]"])

FUSE.append(["Lean.Parser.Term.fun||λ", "Lean.Parser.Term.hole||_", "Lean.Parser.Term.fun|Lean.Parser.Term.basicFun|↦", "λ_↦"])
FUSE.append(["Lean.Parser.Term.syntheticHole||?", "Lean.Parser.Term.hole||_", "?_"])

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
@[term_parser]def d6:Parser:=leadingNode ``Lean.Parser.Term.fun maxPrec ("{λ_↦}">>node ``basicFun (node nullKind (node ``hole pushNone)>>pushNone>>pushNone>>termParser))>>Parser.skip
@[command_parser]def d5:Parser:=leadingNode ``«notation» 1024 (optional docComment>>optional Term.attributes>>Term.attrKind>>"{notation}">>optPrecedence>>optNamedName>>optNamedPrio>>many notationItem>>darrow>>termParser)>>Parser.skip
""".strip("\n")

AL = ('def aS(m:List (String×String))(v:String)(d:ParserDescr):ParserDescr:=((m.lookup v.trimAscii.toString).map fun w=>if w=="" then .parser ``pushNone else .symbol w).getD d\n'
      'def aL(m:List (String×String)):ParserDescr→ParserDescr|.unary n p=>.unary n (aL m p)|.binary n p q=>.binary n (aL m p) (aL m q)'
      '|.node k r p=>.node k r (aL m p)|.trailingNode k r l p=>.trailingNode k r l (aL m p)'
      '|.symbol v=>aS m v (.symbol v)|.nonReservedSymbol v i=>aS m v (.nonReservedSymbol v i)'
      '|.nodeWithAntiquot n k p=>.nodeWithAntiquot n k (aL m p)|.sepBy p s q a=>.sepBy (aL m p) s (aL m q) a'
      '|.sepBy1 p s q a=>.sepBy1 (aL m p) s (aL m q) a|d=>d')

# Round 5. cF: a parser given by its function (it prints as nothing). a1: an application whose arguments
# need no white space before them if they begin with `(`, `⟨`, `λ`, `·`, `_`, an identifier, a number or one
# of the entry's own term characters; it matches only if at least one argument is attached that way, so
# it never competes with Lean's own parser. p1, p2: `.1` and `.2` as one character. b0: `by` at the
# precedence of an argument. All tested in work/lintest/T6.lean.
# bT (by + keyword as one character): its inner nodes carry precedence 1024, because `.node k p x` first checks
# that the surrounding precedence is at most p (with 0 the parser failed after `<|`, 10.12.2026).
R5 = r"""
def cF(t:List String)(f:ParserFn):Parser:={info:={collectTokens:=fun l=>t++l},fn:=f}
@[combinator_parenthesizer cF]def cF.parenthesizer(_:List String)(_:ParserFn):PrettyPrinter.Parenthesizer:=pure ()
@[combinator_formatter cF]def cF.formatter(_:List String)(_:ParserFn):PrettyPrinter.Formatter:=pure ()
def aC:Parser:=checkColGt>>(namedArgument<|>ellipsis<|>termParser argPrec)
def aV:ParserFn:=fun c s=>match (peekToken c s).2 with|.ok (.ident ..)=>s|.ok (.atom _ v)=>(if v=="("||v=="⟨"||v=="λ"||v=="·"||v=="_"||((v.toList.headD ' ').toNat≥44032&&(v.toList.headD ' ').toNat≤55203) then s else s.mkError "")|.ok (.node _ k _)=>(if k==numLitKind then s else s.mkError "")|_=>s.mkError ""
def aN:ParserFn:=manyAux (checkWsBefore>>aC).fn
def aM:ParserFn:=manyAux ((checkWsBefore<|>cF [] aV)>>aC).fn
@[term_parser]def a1:TrailingParser:=trailingNode ``Lean.Parser.Term.app leadPrec maxPrec (node nullKind (cF [] aN>>checkNoWsBefore>>cF [] aV>>aC>>cF [] aM))>>Parser.skip
def pJ(x i:String):Parser:=cF [x] fun c s=>let s:=symbolFn x c s;if s.hasError then s else let a:=s.stxStack.back;(s.popSyntax.pushSyntax (.atom .none ".")).pushSyntax (.node .none fieldIdxKind #[.atom a.getHeadInfo i])
@[term_parser]def p1:TrailingParser:=trailingNode ``Lean.Parser.Term.proj maxPrec 0 (checkNoWsBefore>>pJ "{.1}" "1")>>Parser.skip
@[term_parser]def p2:TrailingParser:=trailingNode ``Lean.Parser.Term.proj maxPrec 0 (checkNoWsBefore>>pJ "{.2}" "2")>>Parser.skip
@[term_parser]def b0:Parser:=leadingNode ``byTactic maxPrec ("{bymax}">>Tactic.tacticSeqIndentGt)>>Parser.skip
@[term_parser]def h0:Parser:=leadingNode ``hole maxPrec "{_}">>Parser.skip
@[term_parser]def h1:Parser:=leadingNode ``syntheticHole maxPrec ("{?_}">>node ``hole pushNone)>>Parser.skip
def bT(x:String)(d:ParserDescr):ParserDescr:=.node ``byTactic leadPrec (.binary `andthen (.symbol x) (.node ``Tactic.tacticSeq 1024 (.node ``Tactic.tacticSeq1Indented 1024 (.node nullKind 1024 d))))
""".strip("\n")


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


# the first lines of every file (comments are not counted)
NOTICE_LINES = [
    "-- Modified from user8485720/grh-golf-entry (commit 18efe4c), itself modified from lsernau/grh-lean, compact edition (commit 72fead10),"
    " Apache-2.0: keywords, library names and some more of the entry's names are written with the aliases and notations"
    " that b.lean declares; `f (g x)` is written with `<|` where that is the same term; layout redone. See NOTICE.",
    "-- The proof is Levent Alpöge's, with Claude.",
]


def short_name(kind: str) -> str:
    """The kind's constant as written inside `open Lean Parser`: without that prefix where that is unambiguous."""
    n = lean_name(kind)
    return n[len("Lean.Parser."):] if n.startswith("Lean.Parser.Tactic.") or n.startswith("Lean.Parser.Attr.") else n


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
    # automatic aliases: one table of keywords for all kinds. A keyword is in the table if aliasing it
    # everywhere saves more than its entry costs; a kind is aliased if that saves more than its line.
    pairs = collections.defaultdict(dict)        # kind -> {text: count}
    skipped = []
    for (owner, text), n in freq.items():
        info = parsers.info[owner]
        cats = info.get("cats") or []
        cat = cats[0] if cats else None
        if cat not in ATTR:
            continue
        pairs[owner][text] = n
    def kind_line(owner, name):
        return f"{chars['def']}{name}{':TrailingParserDescr' if parsers.info[owner]['walk'][0].startswith('tnode') else ''}{chars[':=']}aL m {short_name(owner)}"
    names = list(HAND_KEYS) + EXTRA_NAMES
    chars = {}
    it = iter([c for c in pool if not 0xAC00 <= ord(c) <= 0xD7A3])
    itN = iter([c for c in pool if 0xAC00 <= ord(c) <= 0xD7A3])
    for nme in names:
        chars[nme] = next(itN) if nme in TERM_LEAD else next(it)
    texts = set(t for mp in pairs.values() for t in mp)
    kinds = set(pairs)
    for _ in range(6):                          # settle: which texts and which kinds pay
        tsave = collections.Counter()
        for k in kinds:
            for t, n in pairs[k].items():
                if t in texts:
                    tsave[t] += (len(t) - 1) * n
        texts = {t for t in texts if tsave[t] > len(t) + 9 or t in chars}
        ksave = {k: sum((len(t) - 1) * n for t, n in pairs[k].items() if t in texts) for k in pairs}
        kinds = {k for k in pairs if ksave[k] > len(short_name(k)) + 18 and not FLAGGED.search(lean_name(k))
                 and parsers.certain(k, texts)}
    for t in sorted(texts, key=lambda t: -tsave[t]):
        if t not in chars:
            chars[t] = next(it)
    descr = [{"kind": k, "map": {t: chars[t] for t in parsers.syms[k] if t in texts}} for k in sorted(kinds)]
    hand_lean = HAND_LEAN + "\n" + R5
    for nme in names:
        hand_lean = hand_lean.replace("{" + nme + "}", chars[nme])
    lines = ["namespace ZZ9 open Lean Parser Command Term", AL, hand_lean]
    table = ",".join(f"({lean_str(t)},{lean_str(chars[t])})" for t in sorted(texts))
    lines.append(f"{chars['def']}m:List (String×String){chars[':=']}[{table}]")
    bycat = collections.defaultdict(list)
    for i, k in enumerate(sorted(kinds, key=lambda k: -ksave[k])):
        lines.append(kind_line(k, f"q{i}"))
        bycat[(parsers.info[k].get("cats") or ["term"])[0]].append(f"q{i}")
    # keyword + `[` as one character, with and without the closing `]`
    lcount = collections.Counter()
    for name in golflib.module_names(src):
        mm = golflib.load_module(src, dump, name)
        for c in mm.cmds:
            for i0, k0, owner0, kw0, safe0 in golflib.list_calls(mm, golflib.leaves(c["stx"]), parsers):
                lcount[(owner0, kw0, safe0)] += 1
    lists = {}
    lines.append(f"{chars['def']}mO(k x:String){chars[':=']}(k,x)::(\"[\",\"\")::m")
    lines.append(f"{chars['def']}mB(k x:String){chars[':=']}(k,x)::(\"[\",\"\")::(\"]\",\"\")::m")
    qi = len(kinds)
    for (owner0, kw0) in sorted({(o, k) for o, k, _ in lcount}, key=lambda x: -(lcount[(x[0], x[1], True)] + lcount[(x[0], x[1], False)])):
        w = parsers.info[owner0].get("walk") or []
        cat = (parsers.info[owner0].get("cats") or ["term"])[0]
        if owner0 not in kinds or cat not in ATTR or [x.split(":", 1)[1].strip() for x in w if x.startswith("sym:")].count("[") != 1:
            continue
        ns, nu = lcount[(owner0, kw0, True)], lcount[(owner0, kw0, False)]
        cost = len(short_name(owner0)) + len(kw0) + 16
        ent = {"kw": kw0}
        if 2 * ns > cost + 10:
            ent["both"] = next(it)
            lines.append(f"{chars['def']}q{qi}{chars[':=']}aL (mB {lean_str(kw0)} {lean_str(ent['both'])}) {short_name(owner0)}")
            bycat[cat].append(f"q{qi}")
            qi += 1
        if nu + (0 if "both" in ent else ns) > cost + 10:
            ent["open"] = next(it)
            lines.append(f"{chars['def']}q{qi}{chars[':=']}aL (mO {lean_str(kw0)} {lean_str(ent['open'])}) {short_name(owner0)}")
            bycat[cat].append(f"q{qi}")
            qi += 1
        if len(ent) > 1:
            lists[owner0] = ent
    # `by` + the keyword of its only tactic (+ `[`) as one character
    bcount = collections.Counter()
    for name in golflib.module_names(src):
        mm = golflib.load_module(src, dump, name)
        for c in mm.cmds:
            one = golflib.single_by(c["stx"])
            if not one:
                continue
            tk = golflib.leaves(c["stx"])
            pos = {x[0]: j for j, x in enumerate(tk)}
            lc = {tk[i0][0]: safe0 for i0, k0, owner0, kw0, safe0 in golflib.list_calls(mm, tk, parsers)}
            for bypos, (kind1, a1) in one.items():
                j = pos.get(a1)
                if j is None or tk[j][2] != "a" or kind1 not in kinds or pos.get(bypos) != j - 1:
                    continue
                kw1 = mm.text(tk[j][0], tk[j][1])
                if kw1 != golflib.first_symbol(parsers, kind1) or parsers.owner(tk[j][3]) != (kind1, ()):
                    continue
                form = ("both" if lc[a1] else "open") if a1 in lc and kind1 in lists else "plain"
                if form != "plain" and form not in lists[kind1]:
                    form = "open" if "open" in lists[kind1] and form == "both" and False else None
                if form is not None:
                    bcount[(kind1, kw1, form)] += 1
    byfuse = {}
    for (kind1, kw1, form), n1 in sorted(bcount.items(), key=lambda kv: -kv[1]):
        cat = (parsers.info[kind1].get("cats") or ["term"])[0]
        if cat != "tactic" or n1 <= len(short_name(kind1)) + len(kw1) + 30:
            continue
        ent = byfuse.setdefault(kind1, {"kw": kw1})
        if ent["kw"] != kw1:
            continue
        ent[form] = next(it)
        table = {"plain": f"(({lean_str(kw1)},\"\")::m)", "open": f"(mO {lean_str(kw1)} \"\")", "both": f"(mB {lean_str(kw1)} \"\")"}[form]
        lines.append(f"{chars['def']}q{qi}{chars[':=']}bT {lean_str(ent[form])} (aL {table} {short_name(kind1)})")
        bycat["term"].append(f"q{qi}")
        qi += 1
    print("by+keyword:", {k.rsplit(".", 1)[-1]: {f: bcount[(k, v["kw"], f)] for f in v if f != "kw"} for k, v in byfuse.items()})
    print("lists:", {k.rsplit(".", 1)[-1]: (lcount[(k, v["kw"], True)], lcount[(k, v["kw"], False)], sorted(v)) for k, v in lists.items()})
    for cat, qs in bycat.items():
        lines.append(f"{chars['attribute']}[{ATTR[cat]}]" + " ".join(qs))
    lines.append("end ZZ9")
    est = sum(ksave[k] for k in kinds)
    print(f"{len(kinds)} description-based kinds aliased, {len(texts)} keywords in the table, about {est} characters saved (without spaces)")
    print("hand-written:", dict(hand_count))
    i = 0
    # notations for library constants, declared with the alias of `notation`
    notation = {}
    protected, allnames = set(), set()
    if len(argv) > 11:
        with open(argv[11], encoding="utf-8") as fh:
            for line in fh:
                flag, nme = line.rstrip("\n").split(" ", 1)
                allnames.add(nme)
                if flag == "p":
                    protected.add(nme)
    with open(os.path.join(os.path.dirname(argv[8]), "tokens.txt"), encoding="utf-8") as fh:
        keywords = set(fh.read().split("\n"))     # a keyword cannot stand alone as a name (`exists`, `forall`)
    groups = collections.defaultdict(list)       # namespace -> [(short name, character)]
    with open(notate_path, encoding="utf-8") as fh:
        for r in json.load(fh):
            ch = next(itN)
            cn = r["const"]
            notation[cn] = [ch, r["ctx"]]
            ns, _, last = cn.rpartition(".")
            # inside `open ns` the last component alone names the constant, unless it is protected
            # or a constant of that name exists at the root
            short = bool(ns) and cn not in protected and last not in allnames and cn in allnames and last not in keywords
            groups[ns if short else ""].append((last if short else cn, ch))
    for ns in sorted(groups):
        items = groups[ns]
        if ns and len(items) < 2:
            groups[""].extend((f"{ns}.{x}", ch) for x, ch in items)
            continue
        if ns:
            lines.append(f'{chars["section"]}{chars["open"]}{ns}')
        for x, ch in (items if ns else []):
            lines.append(f'{chars["notation"]}"{ch}"=>{x}')
        if ns:
            lines.append(chars["end"])
    for x, ch in groups[""]:
        lines.append(f'{chars["notation"]}"{ch}"=>{x}')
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
            ch = next(itN)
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
        byns = collections.defaultdict(list)
        for (comp, cn), n in sorted(fuse_n.items(), key=lambda kv: -kv[1]):
            ns = cn[:-len(comp) - 1]
            a = atom[comp]
            if (len(comp) - len(a)) * n - (len(cn) + len(ns) + len(a) + 4) > 5:
                field[cn] = a
                byns[ns].append((a, comp, cn))
        for ns in sorted(byns):
            # inside `namespace ns` the short names do; a protected theorem needs its full name
            items = byns[ns]
            ok = lambda comp, cn: cn not in protected and cn in allnames and comp not in keywords
            inner = [(a, comp) for a, comp, cn in items if ok(comp, cn)]
            outer = [(a, cn) for a, comp, cn in items if not ok(comp, cn)]
            if len(inner) >= 2:
                lines.append(f'{chars["namespace"]}{ns}')
                lines.extend(f'{chars["alias"]}{a}{chars[":="]}{comp}' for a, comp in inner)
                lines.append(f'{chars["end"]}{ns}')
            else:
                outer += [(a, f"{ns}.{comp}") for a, comp in inner]
            lines.extend(f'{chars["alias"]}{ns}.{a}{chars[":="]}{cn}' for a, cn in outer)
        print(f"field aliases: {len(field)} (single letters available: {len(letters)})")
    with open(rename_path, encoding="utf-8") as fh:
        rename = json.load(fh)["map"]
    # the `alias X := NS.name` commands of the prelude module, by namespace: {target: NS}
    aliasgroups = {}
    if allnames:
        mb = golflib.load_module(src, dump, "b")
        cand = collections.defaultdict(list)
        for c in mb.cmds:
            t = c["stx"]
            if t == 0 or t[0] != "Batteries.Tactic.Alias.alias":
                continue
            lv = golflib.leaves(t)
            if len(lv) != 4:
                continue
            tgt = mb.text(lv[3][0], lv[3][1])
            parts = tgt.split(".")
            if tgt not in allnames or tgt in protected:
                continue
            for j in range(len(parts) - 1, 0, -1):
                nsn, rest = ".".join(parts[:j]), ".".join(parts[j:])
                if rest not in allnames and parts[j] not in keywords and "«" not in tgt:
                    cand[nsn].append(tgt)
                    break
        for nsn, items in cand.items():
            if len(items) * (len(nsn) + 1) > len(nsn) + 8:
                for tgt in items:
                    aliasgroups[tgt] = nsn
        print(f"alias groups: {len(set(aliasgroups.values()))} namespaces, {len(aliasgroups)} aliases")
    cfg = {
        "field": field,
        "prelude_module": "b",
        "prelude": "\n".join(lines) + "\n",
        "descr": descr,
        "hand": [{"map": {k: chars[name] for name, keys in HAND_KEYS.items() for k in keys}}],
        "fuse": [f[:-1] + [chars[f[-1]]] for f in FUSE],
        # linter findings (module, line, column in the pristine build log) whose suggestion is applied;
        # each was tried: v3 on 10.12.2026 (work/dbg/v9.lean)
        "apply_fixes": [],          # (round 6) no argument is removed: the text says so in its NOTICE
        "rename": rename,
        "notation": notation,
        "bynote": bynote,
        "notice": NOTICE_LINES,
        # the alias of `<|`, if its parser is aliased: used to write `f a (g x)` as `f a <| g x`
        "pipe": chars.get("<|") if "term_<|_" in kinds else None,
        "chars": chars,
        "lists": lists,
        "proj": {"1": chars[".1"], "2": chars[".2"]},
        "bymax": chars["bymax"],
        "hole": chars["_"],
        "holebinder": True,
        "aliasgroups": aliasgroups,
        "byfuse": byfuse,
        # the token table of the environment: two tokens are written without a space only if together
        # they do not begin a longer token
        "juxta": os.path.join(os.path.dirname(os.path.abspath(argv[8])), "tokens.txt"),
    }
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(cfg, fh, ensure_ascii=False, indent=1)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
