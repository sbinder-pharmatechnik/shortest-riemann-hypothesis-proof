#!/usr/bin/python3.12 -I
"""golf.py: rewrite the pristine entry with one-character aliases for keywords.

    golf.py stats  SRC DUMP PARSERS            what aliases would save, by (parser kind, keyword)
    golf.py write  SRC DUMP PARSERS CFG OUT    write the rewritten entry to OUT

SRC      the comment-blanked entry as built for the dump (work/ana/entry)
DUMP     the dump linter's output (work/ana/out)
PARSERS  parsers.jsonl: for each syntax kind its parser (tools/mkparsers.py)
CFG      aliases.json: which (kind, keyword) pairs get which character, plus hand-written parsers

How an alias works: for a syntax kind K whose parser is a `ParserDescr`, the prelude declares a
second parser of the same kind in which some keywords are replaced by one-character tokens. Lean's
elaborators and macros dispatch on the kind and never look at a keyword's spelling, so the aliased
syntax means the same. A keyword occurrence in the source is replaced only when the parser that
read it (the nearest enclosing category-level kind, its *owner*) is aliased and the token came from
that parser's own description (not from a term or tactic nested in it).
"""
from __future__ import annotations

import bisect
import collections
import json
import math
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import golflib  # noqa: E402
import leanlex  # noqa: E402

TRANSPARENT = {"null", "group"}


class Parsers:
    def __init__(self, path: str):
        self.info = {}
        with open(path, encoding="utf-8") as fh:
            for line in fh:
                d = json.loads(line)
                self.info[d["kind"]] = d
        self.syms, self.inner, self.level = {}, {}, {}
        for k, d in self.info.items():
            w = d.get("walk") or []
            self.syms[k] = {x.split(":", 1)[1].strip() for x in w if x.startswith(("sym:", "nrsym:"))}
            self.inner[k] = {x.split(":", 1)[1] for x in w if x.startswith(("node:", "anode:", "tnode:"))}
            top = w[0].split(":")[0] if w else ""
            # category-level: registered in a syntax category, or a (scoped) notation that is not active here
            self.level[k] = bool(d.get("cats"))

    def is_descr(self, k: str) -> bool:
        return bool(self.info.get(k, {}).get("walk"))

    def owner(self, path: tuple) -> tuple[str | None, tuple]:
        """(owner kind, kinds strictly between the owner and the token) for a token with this path."""
        if "choice" in path:             # an ambiguous parse: every alternative would have to accept the alias
            return None, ()
        for j in range(len(path) - 1, -1, -1):
            if self.level.get(path[j]):
                return path[j], tuple(k for k in path[j + 1:] if k not in TRANSPARENT)
        return None, ()

    def eligible(self, owner: str, inner: tuple, text: str) -> bool:
        """Did this keyword come from the description of `owner` itself?"""
        return self.is_descr(owner) and text in self.syms[owner] and all(k in self.inner[owner] for k in inner)


def arg_starts(tree) -> set[int]:
    """Start positions of tokens that must keep the white space before them: the arguments of an
    application (`checkWsBefore`) and the universe level after `Type`/`Sort`."""
    out = set()
    for n in golflib.nodes(tree):
        if n[0] == "Lean.Parser.Term.app" and len(n) > 2 and n[2] != 0:
            for arg in n[2][1:]:
                p = golflib.first_leaf(arg)
                if p is not None:
                    out.add(p)
        elif n[0] in ("Lean.Parser.Term.type", "Lean.Parser.Term.sort") and len(n) > 2:
            p = golflib.first_leaf(n[2])
            if p is not None:
                out.add(p)
        elif n[0] == "Lean.Parser.Term.pipeProj" and n[-1] != 0:
            for arg in n[-1][1:]:
                p = golflib.first_leaf(arg)
                if p is not None:
                    out.add(p)
    return out


def stats(src: str, dump: str, parsers: Parsers, limit: int = 250) -> None:
    freq = collections.Counter()
    for name in golflib.module_names(src):
        m = golflib.load_module(src, dump, name)
        for c in m.cmds:
            for (a, b, t, path) in golflib.leaves(c["stx"]):
                if t != "a":
                    continue
                text = m.text(a, b)
                if len(text) < 2:
                    continue
                owner, inner = parsers.owner(path)
                if owner is None:
                    freq[("?", "", text, False)] += 1
                    continue
                freq[(owner, "/".join(inner), text, parsers.eligible(owner, inner, text))] += 1
    rows = sorted(freq.items(), key=lambda kv: -(len(kv[0][2]) - 1) * kv[1])
    tot_e = sum((len(k[2]) - 1) * c for k, c in rows if k[3])
    tot_n = sum((len(k[2]) - 1) * c for k, c in rows if not k[3])
    print(f"characters saved by one-character aliases (not counting spaces): descr-eligible {tot_e}, other {tot_n}")
    for (owner, inner, text, el), c in rows[:limit]:
        print(f"{(len(text)-1)*c:7d} {c:6d} {'D' if el else '-'} {text!r:18} {owner} {('[' + inner + ']') if inner else ''}")


class Incomplete(Exception):
    pass


WARN = re.compile(r"^warning: entry/([^:]+)\.lean:(\d+):(\d+): (This simp argument is unused|`simp` already closes the goal)", re.M)


def parse_log(path: str | None) -> dict:
    """The linter's findings in the build log of the pristine entry: {module: [(line, column, what)]}.
    Both are acted on, because the linter builds its suggestion by pretty-printing the tactic, which
    fails on aliased keywords and then counts as an error."""
    out = collections.defaultdict(list)
    if path:
        with open(path, encoding="utf-8") as fh:
            for mod, line, col, what in WARN.findall(fh.read()):
                out[mod].append((int(line), int(col), "arg" if what.startswith("This") else "simpa"))
    return out


def byte_offset(data: bytes, line: int, col: int) -> int:
    """Byte position of (1-based line, column in code points)."""
    start = 0
    for _ in range(line - 1):
        start = data.index(b"\n", start) + 1
    end = data.find(b"\n", start)
    text = data[start:end if end >= 0 else len(data)].decode("utf-8")
    return start + len(text[:col].encode("utf-8"))


def span(n):
    """(start, end) of the positioned tokens of a subtree."""
    ls = golflib.leaves(n)
    return (ls[0][0], ls[-1][1]) if ls else None


def find_arg(tree, pos: int):
    """The simp argument that starts at pos: (its span, the span of the comma to delete with it)."""
    stack = [tree]
    while stack:
        n = stack.pop()
        if n == 0 or n[0] in ("a", "i"):
            continue
        kids = n[1:]
        for idx, c in enumerate(kids):
            if c != 0 and c[0] in ("Lean.Parser.Tactic.simpLemma", "Lean.Parser.Tactic.simpErase", "Lean.Parser.Tactic.simpStar"):
                sp = span(c)
                if sp and sp[0] == pos:
                    comma = None
                    if idx > 0 and kids[idx - 1] != 0 and kids[idx - 1][0] == "a":
                        comma = (kids[idx - 1][1], kids[idx - 1][2])
                    elif idx + 1 < len(kids) and kids[idx + 1] != 0 and kids[idx + 1][0] == "a":
                        comma = (kids[idx + 1][1], kids[idx + 1][2])
                    return sp, comma
            stack.append(c)
    return None, None


def write(src: str, dump: str, parsers: Parsers, cfg: dict, out: str, log: str | None,
          plain_path: str | None, all_plain: bool, soft_path: str | None = None, softer_path: str | None = None,
          nosimp_path: str | None = None) -> None:
    rules = {}                       # (owner, text) -> alias character, for description-based kinds
    for r in cfg["descr"]:
        for text, ch in r["map"].items():
            rules[(r["kind"], text)] = ch
    hand = {}                        # "owner|inner|text" -> alias character, hand-written parsers
    for r in cfg.get("hand", []):
        hand.update(r["map"])
    fuse = collections.defaultdict(list)      # first key -> [(keys, character)]
    for *keys, ch in cfg.get("fuse", []):
        fuse[keys[0]].append((tuple(keys), ch))
    notation = {k: (v[0], set(v[1])) for k, v in cfg.get("notation", {}).items()}
    bynote = {k: tuple(v) for k, v in cfg.get("bynote", {}).items()}
    plain = set()
    if plain_path and os.path.exists(plain_path):
        with open(plain_path, encoding="utf-8") as fh:
            plain = {(mod, pos) for mod, pos in json.load(fh)}
    soft = set()                     # commands written with keyword aliases only (no notations, `<|`, ...)
    if soft_path and os.path.exists(soft_path):
        with open(soft_path, encoding="utf-8") as fh:
            soft = {(mod, pos) for mod, pos in json.load(fh)}
    softer = set()
    if softer_path and os.path.exists(softer_path):
        with open(softer_path, encoding="utf-8") as fh:
            softer = {(mod, pos) for mod, pos in json.load(fh)}
    soft |= softer
    nosimp = set()
    if nosimp_path and os.path.exists(nosimp_path):
        with open(nosimp_path, encoding="utf-8") as fh:
            nosimp = {(mod, pos) for mod, pos in json.load(fh)}
    alias_chars = (set(rules.values()) | set(hand.values()) | {ch for v in fuse.values() for _, ch in v}
                   | {v[0] for v in notation.values()} | {v[0] for v in bynote.values()} | ({cfg["pipe"]} if cfg.get("pipe") else set()))
    for v in cfg.get("lists", {}).values():
        alias_chars |= {v[k] for k in ("open", "both") if v.get(k)}
    alias_chars |= set((cfg.get("proj") or {}).values()) | ({cfg["bymax"]} if cfg.get("bymax") else set())
    alias_chars |= ({cfg["hole"]} if cfg.get("hole") else set()) | set((cfg.get("fieldchars") or {}).values())
    golflib.IDENT_MODE = bool(cfg.get("identmode"))
    for v in (cfg.get("byfuse") or {}).values():
        alias_chars |= {v[k] for k in ("plain", "open", "both") if v.get(k)}
    tokens = set()
    if cfg.get("juxta"):
        with open(cfg["juxta"], encoding="utf-8") as fh:
            tokens = {x for x in fh.read().split("\n") if len(x) >= 2}
    golflib.set_parsers_from(parsers)
    ctx = {"rules": rules, "hand": hand, "fuse": fuse, "alias_chars": alias_chars, "rename": cfg.get("rename", {}),
           "notation": notation, "bynote": bynote, "field": cfg.get("field", {}), "pipe": cfg.get("pipe"),
           "fieldchars": cfg.get("fieldchars") or {},
           "plain": plain, "soft": soft, "softer": softer, "nosimp": nosimp, "all_plain": all_plain, "lists": cfg.get("lists", {}), "tokens": tokens,
           "used": collections.Counter(), "fixes": parse_log(log), "applied": collections.Counter()}
    trace_path = os.environ.get("GOLF_TRACE")       # analysis only: where every token went (tools/phrases.py)
    ctx["trace"] = {} if trace_path else None
    ctx["phrases"] = cfg.get("phrases") or {}        # text -> [character, rank]
    ctx["phr_trace"] = {}
    ctx["nophrase"] = set()
    if ctx["phrases"]:
        with open(cfg["phrase_trace"], encoding="utf-8") as fh:
            for mod, pos, piece, tr in json.load(fh):
                ctx["phr_trace"][(mod, pos)] = (piece, tr)
        ctx["term_kinds"] = {k for k, d in parsers.info.items() if "term" in (d.get("cats") or [])}
        alias_chars |= {v[0] for v in ctx["phrases"].values()}
        np_path = os.environ.get("GOLF_NOPHRASE")
        if np_path and os.path.exists(np_path):
            ctx["nophrase"] = {(mod, pos) for mod, pos in json.load(open(np_path, encoding="utf-8"))}
    os.makedirs(out, exist_ok=True)
    total_before = total_after = 0
    maps = {}
    for name in golflib.module_names(src):
        m = golflib.load_module(src, dump, name)
        text, entries = rewrite_module(m, parsers, cfg, ctx)
        with open(os.path.join(out, name + ".lean"), "w", encoding="utf-8", newline="\n") as fh:
            fh.write(text)
        maps[name] = entries
        total_before += len(m.data.decode("utf-8"))
        total_after += len(text)
    with open(os.path.join(out, "_map.json"), "w", encoding="utf-8") as fh:
        json.dump(maps, fh)
    if trace_path:
        with open(trace_path, "w", encoding="utf-8") as fh:
            json.dump([[mod, pos, piece, tr] for (mod, pos), (piece, tr) in ctx["trace"].items()], fh, ensure_ascii=False)
    print(f"characters: {total_before} -> {total_after}; plain commands: {ctx['applied']['plain']}, keyword-only commands: {ctx['applied']['soft']}")
    print("linter findings:", {k: v for k, v in ctx["applied"].items() if k not in ("plain", "soft", "attached", "joined")}, "of", sum(len(v) for v in ctx["fixes"].values()))
    print("replacements:", sum(ctx["used"].values()), "with", len(ctx["used"]), "characters; arguments attached:", ctx["applied"]["attached"])


NAMED_ARG = "Lean.Parser.Term.app|Lean.Parser.Term.namedArgument|:="


def named_arg_ok(m, toks, i: int) -> bool:
    """May the `:=` of the named argument at token i be aliased? Not if `.x` or `[` follows its `)` directly."""
    path = toks[i][3]
    j = i + 1
    while j < len(toks) and toks[j][3][:len(path)] == path:
        j += 1                       # j: first token after the named argument
    if j >= len(toks):
        return True
    if m.data[toks[j - 1][1]:toks[j][0]]:
        return True                  # white space follows
    return m.text(toks[j][0], toks[j][1])[0] not in ".["


def wordy(c: str) -> bool:
    return leanlex.is_id_rest(c) or c.isdigit()


def juxta_ok(prev: str, new: str, t: str, path, tokens) -> bool:
    """May the argument `new` follow `prev` without white space? The parser a1 of the prelude takes an
    argument that is attached directly if it begins with `(`, `⟨`, `λ`, `·`, `_`, an identifier, a number
    or one of the entry's own term characters (Hangul). The two must still be two tokens."""
    L, R = prev[-1], new[0]
    if R in "(⟨λ·" or 0xAC00 <= ord(R) <= 0xD7A3:
        pass
    elif t == "i" or (path and path[-1] == "num") or new == "_":
        if wordy(L):
            return False
    else:
        return False
    if (wordy(L) and wordy(R)) or L == ".":
        return False
    for k in range(1, min(len(prev), 6) + 1):
        suf = prev[-k:]
        for j in range(1, min(len(new), 6) + 1):
            if suf + new[:j] in tokens:
                return False
    return True


FUN_BINDER = ("Lean.Parser.Term.fun", "Lean.Parser.Term.basicFun", "null")


def binder_hole_ok(m, toks, i: int) -> bool:
    """A hole among the binders of a λ is worth its own character if a space stands next to it."""
    a, b = toks[i][0], toks[i][1]
    return (i > 0 and toks[i - 1][1] < a) or (i + 1 < len(toks) and toks[i + 1][0] > b)


LIST_KINDS = {"Lean.Parser.Tactic.simp", "Lean.Parser.Tactic.simpArgs", "Lean.Parser.Tactic.simpAll", "Lean.Parser.Tactic.dsimp",
              "Lean.Parser.Tactic.rwRuleSeq", "Lean.Parser.Tactic.grind", "Lean.Parser.Term.anonymousCtor", "Lean.Parser.Term.tuple"}


def list_break_free(m, toks, i: int) -> bool:
    """Is the line break before toks[i] one that can go? Yes if it follows the comma of a bracketed list
    (inside the brackets Lean checks no columns) and the rest of that list stands on one line. Kept, the
    break can spoil the columns: what follows the list on that line moves left with the shorter text, and
    a tactic after `;` must not stand left of the first tactic of its block (10.12.2026, module c)."""
    a0, b0, t0, path0 = toks[i - 1]
    kinds = [k for k in path0 if k != "null"]
    if t0 != "a" or m.data[a0:b0] != b"," or not path0 or path0[-1] != "null" or not kinds or kinds[-1] not in LIST_KINDS:
        return False
    n = len(path0)
    k = i
    while k < len(toks) and toks[k][3][:n] == path0:
        if k > i and b"\n" in m.data[toks[k - 1][1]:toks[k][0]]:
            return False
        k += 1
    return k < len(toks) and b"\n" not in m.data[toks[k - 1][1]:toks[k][0]]


def by_fusable(m, toks, i: int, kind: str, byfuse: dict, lists: dict, rules: dict, parsers, noalias) -> bool:
    """Is `by` at toks[i], followed by the keyword of its only tactic, written as one character?"""
    v = byfuse.get(kind)
    if v is None:
        return False
    a1, b1, t1, path1 = toks[i + 1]
    if t1 != "a" or m.text(a1, b1) != v["kw"] or any(x <= a1 < y or x <= toks[i][0] < y for x, y in noalias):
        return False
    if m.data[toks[i][1]:a1].strip() or b"\n" in m.data[toks[i][1]:a1]:
        return False
    if a1 in lists:
        return ("both" if lists[a1][2] is not None else "open") in v
    owner, inner = parsers.owner(path1)
    return "plain" in v and owner == kind and not inner and (kind, v["kw"]) in rules


def rename_ident(text: str, ren: dict, a: int = 0, fld: dict | None = None, fch: dict | None = None, head=None) -> str:
    """The identifier with its components renamed; fld maps the byte range of a component (the
    token starts at byte a) to the alias of the theorem that field notation resolved it to; fch maps
    it to the character that stands for `.component` (round 8)."""
    if not ren and not fld and not fch and head is None:
        return text
    parts = leanlex.split_ident(text)
    out, pos = "", a
    for j, p in enumerate(parts):
        end = pos + len(p.encode("utf-8"))
        if head is not None and pos < head[0]:
            # (round 9) the part that names a constant: its character, once
            if j == 0:
                out += head[1]
        elif fch and j > 0 and (pos, end) in fch:
            out += fch[(pos, end)]
        else:
            out += ("." if j > 0 else "") + (fld[(pos, end)] if fld and (pos, end) in fld else ren.get(p, p))
        pos = end + 1
    return out


def rewrite_module(m, parsers: Parsers, cfg: dict, ctx: dict):
    if not m.cmds:
        raise Incomplete("no dump")
    rules, hand, fuse, ren, notation = ctx["rules"], ctx["hand"], ctx["fuse"], ctx["rename"], ctx["notation"]
    fix_at = {}
    for line, col, what in ctx["fixes"].get(m.name, []):
        fix_at[byte_offset(m.data, line, col)] = what
    apply_at = {byte_offset(m.data, line, col) for mod, line, col in cfg.get("apply_fixes", []) if mod == m.name}
    header = m.data[:m.cmds[0]["s"]].decode("utf-8")
    pieces, adjacent, starts, origin = [], [], [], []
    agroups = cfg.get("aliasgroups") or {} if m.name == cfg.get("prelude_module") else {}
    grouped = {}                     # index in pieces -> (namespace, text with the short target)
    prev_end_dropped = False
    pos = m.cmds[0]["s"]
    for c in m.cmds:
        gap0 = m.data[pos:c["s"]]
        if gap0.strip():
            raise Incomplete(f"text between commands at {pos}")
        toks = golflib.leaves(c["stx"])
        is_plain = ctx["all_plain"] or (m.name, c["s"]) in ctx["plain"]
        buf = []
        p = c["s"]
        end_dropped = False
        if is_plain:
            # the command as it was, but for the new names
            if not ctx["all_plain"]:
                ctx["applied"]["plain"] += 1
            for (a, b, t, path) in toks:
                gap = m.data[p:a]
                if gap.strip():
                    raise Incomplete(f"text between tokens at {p}")
                text = m.text(a, b)
                if buf and gap:
                    buf.append("\n" + " " * (len(gap) - gap.rfind(b"\n") - 1) if b"\n" in gap else " ")
                buf.append(rename_ident(text, ren) if t == "i" else text)
                p = b
        else:
            keep_ws = arg_starts(c["stx"])
            drop, noalias = [], []
            for (a, b, t, path) in toks:
                if a in apply_at:
                    # a linter finding whose suggestion was tried and found to work: the argument is left out
                    sp, comma = find_arg(c["stx"], a)
                    if sp is None:
                        raise Incomplete(f"no simp argument at {a}")
                    drop.append(sp)
                    if comma:
                        drop.append(comma)
                    ctx["applied"]["removed"] += 1
                elif a in fix_at:
                    # any other finding: the tactic it is about is written without aliases, so that the
                    # linter can print its suggestion (it pretty-prints the tactic). The suggestion is not
                    # applied: the linter calls an argument unused that a simproc still needs (k0).
                    best = None
                    for n in golflib.nodes(c["stx"]):
                        if parsers.level.get(n[0]) and "tactic" in (parsers.info[n[0]].get("cats") or []):
                            sp = span(n)
                            if sp and sp[0] <= a < sp[1] and (best is None or sp[1] - sp[0] < best[1] - best[0]):
                                best = sp
                    if best is None:
                        raise Incomplete(f"no tactic around the linter finding at {a}")
                    noalias.append(best)
                    ctx["applied"][fix_at[a]] += 1
            keys = []
            for (a, b, t, path) in toks:
                if t != "a":
                    keys.append(None)
                    continue
                owner, inner = parsers.owner(path)
                keys.append(None if owner is None else f"{owner}|{'/'.join(inner)}|{m.text(a, b)}")
            is_soft = (m.name, c["s"]) in ctx["soft"]
            if is_soft:
                ctx["applied"]["soft"] += 1
            fld = {}
            if ctx["field"] and not is_soft:
                for s0, e0, comp, cn in golflib.field_refs(m, c):
                    al = ctx["field"].get(cn)
                    if al is not None:
                        fld[(s0, e0)] = al
            fch = {}
            if ctx["fieldchars"] and not ((m.name, c["s"]) in ctx.get("softer", ())):
                for s0, e0, comp in golflib.field_uses(m, c, toks):
                    ch1 = ctx["fieldchars"].get(comp)
                    if ch1 is not None and not any(x <= s0 < y for x, y in noalias):
                        fch[(s0, e0)] = ch1
            heads = {}
            if fch and notation and cfg.get("identmode"):
                for a0, he0, cn0 in golflib.const_heads(m, c, toks):
                    nt = notation.get(cn0)
                    if nt is not None and "term" in nt[1] and (he0 + 1, ) and not any(x <= a0 < y for x, y in noalias):
                        heads[a0] = (he0, nt[0])
            note = {}
            if notation and (not is_soft or (cfg.get("identmode") and (m.name, c["s"]) not in ctx.get("softer", ()))):
                # in a simp or rw list a notation is not the same as the name (a name is looked up as a
                # simp lemma, a term is elaborated): `--nosimp` lists commands that keep the names there
                term_only = (m.name, c["s"]) in ctx.get("nosimp", ())
                for a, b, text, cn, where in golflib.const_refs(m, c):
                    nt = notation.get(cn)
                    if nt is not None and where in nt[1] and not (term_only and where != "term"):
                        note[a] = nt[0]
            # `(by simp)`, `by aesop`, ...: one character each (a notation for the term `by T`)
            whole = {}
            if ctx["bynote"] and not is_soft:
                for tac, paren, decl, sp in golflib.simple_by(m, c["stx"]):
                    bn = ctx["bynote"].get(tac)
                    if bn is None or (decl and not bn[1]) or any(x < sp[1] and sp[0] < y for x, y in noalias + drop):
                        continue
                    if not paren:
                        # `λ _ ↦ by simp_all h` is `(λ _ ↦ by simp_all) h`: a `by` block ends where no tactic
                        # can go on, a notation would take `h` as its argument. So only before a delimiter.
                        nxt = next((m.text(x[0], x[1]) for x in toks if x[0] >= sp[1]), None)
                        if nxt is not None and nxt not in (")", "]", "⟩", ",", ";", "}", "<;>", "|"):
                            continue
                    whole[sp[0]] = (sp[1], bn[0])
            # (round 11) a repeated phrase (a complete term) as one character: a `notation` of the prelude.
            # Which text a node gets is known from a first run without phrases (its trace, cfg["phrase_trace"]).
            if ctx.get("phrases") and not is_soft and (m.name, c["s"]) not in ctx.get("nophrase", ()):
                t0 = ctx["phr_trace"].get((m.name, c["s"]))
                if t0 is not None:
                    piece0, tr0 = t0
                    by_start = {a: o0 for a, b, o0, o1 in tr0}
                    by_end = {b: o1 for a, b, o0, o1 in tr0}
                    cands = []
                    for nd in golflib.nodes(c["stx"]):
                        if nd[0] not in ctx["term_kinds"]:
                            continue
                        lv = golflib.leaves(nd)
                        if len(lv) < 2:
                            continue
                        o0, o1 = by_start.get(lv[0][0]), by_end.get(lv[-1][1])
                        if o0 is None or o1 is None:
                            continue
                        ph = ctx["phrases"].get(piece0[o0:o1])
                        if ph is not None:
                            cands.append((ph[1], lv[0][0], lv[-1][1], ph[0]))
                    cands.sort()
                    spans = [(x, y[0]) for x, y in whole.items()] + noalias + drop
                    for rank, a0, b0, ch0 in cands:
                        if any(x < b0 and a0 < y for x, y in spans):
                            continue
                        whole[a0] = (b0, ch0)
                        spans.append((a0, b0))
            # `f a (g x)` at the end of a delimited term is written `f a <| g x` (with the alias of `<|`)
            pipe_open, pipe_close = set(), set()
            if ctx["pipe"] and not is_soft:
                cands = golflib.pipe_parens(c["stx"])
                closing = {pc for _, pc in cands}
                starts_of = [x[0] for x in toks]
                for po, pc in cands:
                    if po in whole or any(x <= po < y or x <= pc < y for x, y in noalias + drop):
                        continue
                    if b"\xc2\xb7" in m.data[po:pc] or b"\n" in m.data[po:pc + 1]:
                        continue         # `(· + 1)`: the parentheses delimit the `·`; line breaks stay untouched
                    if cfg.get("juxta") and any(x[2] == "a" and po < x[0] < pc and m.data[x[0]:x[1]] == b"by" for x in toks):
                        # (round 5) without its `)` a `by` block inside runs on over `;`, `<;>`, `at` ...:
                        # only where a closing bracket or a comma follows (10.12.2026: `let x := f (by simp); b`)
                        j = bisect.bisect_right(starts_of, pc)
                        while j < len(toks) and toks[j][0] in closing:
                            j += 1
                        if j < len(toks) and m.text(toks[j][0], toks[j][1]) not in (")", "]", "}", "⟩", ","):
                            continue
                    pipe_open.add(po)
                    pipe_close.add(pc)
            # (round 5) what only changes how the same syntax tree is written stays on in a "soft" command;
            # `--softer` lists the commands that are written with keyword aliases alone
            hard_soft = is_soft and (m.name, c["s"]) in ctx.get("softer", ())
            juxta = bool(cfg.get("juxta")) and not hard_soft
            app_args = golflib.app_arg_starts(c["stx"]) if juxta else set()
            projc = (cfg.get("proj") or {}) if not hard_soft else {}
            bymax = cfg.get("bymax") if juxta else None
            lists, skip = {}, set()
            if ctx["lists"] and not hard_soft:
                for i0, k0, owner0, kw0, safe0 in golflib.list_calls(m, toks, parsers, pipe_close):
                    v = ctx["lists"].get(owner0)
                    if v is None or v["kw"] != kw0:
                        continue
                    ch0 = v.get("both") if safe0 else None
                    close = ch0 is not None
                    if ch0 is None:
                        ch0 = v.get("open")
                    if ch0 is None:
                        continue
                    if any(x <= toks[j][0] < y for x, y in noalias + drop for j in (i0, i0 + 1, k0)):
                        continue
                    if m.data[toks[i0][1]:toks[i0 + 1][0]].strip():
                        continue
                    lists[toks[i0][0]] = (ch0, toks[i0 + 1][0], toks[k0][0] if close else None)
            holec = cfg.get("hole") if juxta else None
            byfuse = cfg.get("byfuse") or {}
            oneby = golflib.single_by(c["stx"]) if byfuse and not hard_soft else {}
            trace = [] if ctx.get("trace") is not None else None
            prev_alias = False
            prev_text = prev_new = ""
            dropped = nl = False
            i = 0
            while i < len(toks):
                a, b, t, path = toks[i]
                gap = m.data[p:a]
                if gap.strip():
                    raise Incomplete(f"text between tokens at {p}: {gap[:40]!r}")
                if b"\n" in gap and cfg.get("joinlists") and i > 0 and list_break_free(m, toks, i):
                    gap = b""            # a line break after the comma of a bracketed list means nothing
                    ctx["applied"]["joined"] += 1
                nl = nl or b"\n" in gap
                if any(s <= a < e for s, e in drop) or a in pipe_close or a in skip:
                    dropped = True
                    end_dropped = True
                    p = b
                    i += 1
                    continue
                end_dropped = False
                text = m.text(a, b)
                new = text
                is_alias = tail_alias = False
                if a in pipe_open:
                    if buf and nl:
                        buf.append("\n" + " " * (len(gap) - gap.rfind(b"\n") - 1))
                    nx = toks[i + 1] if i + 1 < len(toks) else None
                    special = None
                    if nx is not None and juxta and buf and not nl and nx[2] == "a" and not m.data[b:nx[0]].strip() \
                            and not any(x <= nx[0] < y for x, y in noalias) and nx[0] not in whole \
                            and juxta_ok(prev_new, "\uac00", "a", (), ctx["tokens"]):
                        ntext = m.text(nx[0], nx[1])
                        if ntext == "by" and bymax and nx[3] == path + ("Lean.Parser.Term.byTactic",):
                            special = "by"
                        elif ntext == "λ" and nx[3] == path + ("Lean.Parser.Term.fun",) and juxta_ok(prev_new, "λ", "a", (), ctx["tokens"]):
                            special = "fun"
                    if special == "by":
                        # `f a (by tac)` at the end: the block as an argument, with the `by` that may stand there
                        buf.append(bymax)
                        ctx["used"][bymax] += 1
                        prev_alias, prev_text, prev_new = True, "by", bymax
                        dropped = nl = False
                        p = nx[1]
                        i += 2
                        continue
                    if special == "fun":
                        # `f a (λ x ↦ b)` at the end: `f aλx↦b`
                        dropped = nl = False
                        p = b
                        i += 1
                        continue
                    buf.append(ctx["pipe"])
                    ctx["used"][ctx["pipe"]] += 1
                    prev_alias, prev_text, prev_new = True, "(", ctx["pipe"]
                    dropped = nl = False
                    p = b
                    i += 1
                    continue
                if a in whole:
                    end, new = whole[a]
                    is_alias = True
                    while i + 1 < len(toks) and toks[i + 1][0] < end:
                        i += 1
                    b = toks[i][1]
                    text = text[0] + m.text(toks[i][0], b)[-1]      # first and last character, for the spacing rule
                elif any(x <= a < y for x, y in noalias):
                    if t == "i":
                        new = rename_ident(text, ren, a, fld)
                elif t == "i":
                    if a in note:
                        new, is_alias = note[a], True
                    else:
                        new = rename_ident(text, ren, a, fld, fch, heads.get(a))
                        if a in heads:
                            is_alias = True          # begins with the character of a constant
                            ctx["used"][heads[a][1]] += 1
                        if fch and not wordy(new[-1]):
                            tail_alias = True        # ends in a field character: no space needed after it
                elif fch and t == "a" and text == "." and i + 1 < len(toks) and toks[i + 1][2] == "i" and toks[i + 1][0] == b \
                        and (toks[i + 1][0], toks[i + 1][1]) in fch and path[-1:] == ("Lean.Parser.Term.proj",):
                    # `(e).f`: the dot and the field as one character
                    new, is_alias = fch[(toks[i + 1][0], toks[i + 1][1])], True
                    text = "." + m.text(toks[i + 1][0], toks[i + 1][1])
                    b = toks[i + 1][1]
                    i += 1
                elif t == "a" and holec and text == "_" and path[-1:] == ("Lean.Parser.Term.hole",) and (
                        a in app_args or (cfg.get("holebinder") and path[-4:-1] == FUN_BINDER and binder_hole_ok(m, toks, i))):
                    new, is_alias = holec, True      # `f _ x` -> `f가x`, `λ _ x ↦` -> `λ가x↦`: a hole that needs no spaces
                elif a in oneby and text == "by" and i + 1 < len(toks) and toks[i + 1][0] == oneby[a][1] \
                        and a not in whole and by_fusable(m, toks, i, oneby[a][0], byfuse, lists, rules, parsers, noalias):
                    kind1 = oneby[a][0]
                    a1 = toks[i + 1][0]
                    if a1 in lists:
                        _, op, cl = lists[a1]
                        new = byfuse[kind1]["both" if cl is not None else "open"]
                        skip.add(op)
                        if cl is not None:
                            skip.add(cl)
                    else:
                        new = byfuse[kind1]["plain"]
                    is_alias = True
                    b = toks[i + 1][1]
                    text = "b" + m.text(toks[i + 1][0], b)[-1]
                    i += 1
                elif a in lists:
                    new, op, cl = lists[a]
                    is_alias = True
                    skip.add(op)
                    if cl is not None:
                        skip.add(cl)
                elif keys[i] is not None and text == "." and projc and path[-1] == "Lean.Parser.Term.proj" and i + 1 < len(toks) \
                        and toks[i + 1][0] == b and toks[i + 1][3][-1:] == ("fieldIdx",) and m.text(toks[i + 1][0], toks[i + 1][1]) in projc:
                    idx = m.text(toks[i + 1][0], toks[i + 1][1])
                    new, is_alias = projc[idx], True
                    b = toks[i + 1][1]
                    i += 1
                    text = "." + idx
                elif keys[i] is not None:
                    hk = keys[i]
                    done = False
                    for seq, ch in fuse.get(hk, ()):
                        n = len(seq)
                        if i + n > len(toks) or any(keys[i + j] != seq[j] for j in range(1, n)):
                            continue
                        if any(m.data[toks[i + j - 1][1]:toks[i + j][0]].strip() or any(s <= toks[i + j][0] < e for s, e in noalias)
                               for j in range(1, n)):
                            continue
                        if seq[-1].endswith("|by") and (toks[i + n - 1][3] != path + ("Lean.Parser.Term.byTactic",) or toks[i + n - 1][0] in whole):
                            continue
                        new, is_alias = ch, True
                        b = toks[i + n - 1][1]
                        if cfg.get("juxta"):         # (round 5) the spacing rule looks at the last fused token
                            text = text[0] + m.text(toks[i + n - 1][0], b)[-1]
                        i += n - 1
                        done = True
                        break
                    if not done and hk == NAMED_ARG and not named_arg_ok(m, toks, i):
                        done = True      # `f (x := v).g` is `(f (x := v)).g`; as a term the argument would take the `.g`
                    if not done:
                        if hk in hand:
                            new, is_alias = hand[hk], True
                        else:
                            owner, inner, _ = hk.split("|", 2)
                            ch = rules.get((owner, text))
                            if ch is not None and parsers.eligible(owner, tuple(x for x in inner.split("/") if x), text):
                                new, is_alias = ch, True
                if is_alias:
                    ctx["used"][new] += 1
                if buf:
                    if nl:
                        # a line break inside a command can separate (fields after `where`, tactics) and the
                        # column of what follows can matter: both stay exactly as they were
                        buf.append("\n" + " " * (len(gap) - gap.rfind(b"\n") - 1))
                    elif dropped:
                        if wordy(prev_new[-1]) and (wordy(new[0]) or new[0] == "@"):
                            buf.append(" ")
                    elif gap:
                        # The original has a space only where it is needed. Next to an alias character it is
                        # no longer needed if it stood between two words (`by simp`, `lemma x`); if it stood
                        # next to a symbol, the parser wants it (`| constructor`: `|x` would begin `|x|`),
                        # and so it does before an argument of an application.
                        lexical = wordy(prev_text[-1]) and wordy(text[0])
                        if a in app_args and juxta_ok(prev_new, new, t, path, ctx["tokens"]):
                            ctx["applied"]["attached"] += 1
                        elif not ((prev_alias or is_alias) and lexical and a not in keep_ws):
                            buf.append(" ")
                if trace is not None:
                    o0 = sum(len(x) for x in buf)
                    trace.append((a, b, o0, o0 + len(new)))
                buf.append(new)
                prev_alias, prev_text, prev_new = is_alias or tail_alias, text, new
                dropped = nl = False
                p = b
                i += 1
        if p != c["e"] and m.data[p:c["e"]].strip():
            raise Incomplete(f"command at {c['s']} ends at {c['e']}, tokens end at {p}")
        piece = "".join(buf)
        if ctx.get("trace") is not None and not is_plain and "\n" not in piece:
            ctx["trace"][(m.name, c["s"])] = (piece, trace)
        if (not is_plain and agroups and c["stx"] != 0 and c["stx"][0] == "Batteries.Tactic.Alias.alias" and len(toks) == 4
                and m.text(toks[3][0], toks[3][1]) in agroups and "\n" not in piece):
            tgt = m.text(toks[3][0], toks[3][1])
            ns = agroups[tgt]
            if piece.endswith(tgt) and tgt.startswith(ns + "."):
                grouped[len(pieces)] = (ns, piece[:-len(tgt)] + tgt[len(ns) + 1:])
        if not piece:
            if m.data[c["s"]:c["e"]].strip():
                raise Incomplete(f"command at {c['s']} has no tokens")
            continue
        st = None
        if "\n" in piece:
            before = m.data[m.data.rfind(b"\n", 0, c["s"]) + 1:c["s"]]
            st = len(before) if not before.strip() else -1
            if st > 0:
                piece = " " * st + piece
        pieces.append(piece)
        starts.append(st)
        origin.append(c["s"])
        # glued to the command before it only if it was so and that command did not lose its last token
        adjacent.append(len(pieces) > 1 and not gap0 and not prev_end_dropped)
        prev_end_dropped = (not is_plain) and end_dropped
        pos = c["e"]
    if m.data[pos:].strip():
        raise Incomplete("text after the last command")
    if grouped:
        # (round 7) aliases of library theorems, gathered by namespace: inside `section open NS ... end`
        # the target needs no `NS.` (an alias can stand anywhere before its first use)
        first = min(grouped)
        byns = collections.defaultdict(list)
        for k in sorted(grouped):
            byns[grouped[k][0]].append(k)
        ch = cfg["chars"]
        np, na, ns_, no = [], [], [], []
        for k in range(len(pieces)):
            if k == first:
                for ns in sorted(byns):
                    np += [ch["section"], ch["open"] + ns] + [grouped[j][1] for j in byns[ns]] + [ch["end"]]
                    na += [False] * (len(byns[ns]) + 3)
                    ns_ += [None] * (len(byns[ns]) + 3)
                    no += [-1, -1] + [origin[j] for j in byns[ns]] + [-1]
            if k in grouped:
                continue
            np.append(pieces[k]); na.append(adjacent[k] and (k - 1) not in grouped); ns_.append(starts[k]); no.append(origin[k])
        pieces, adjacent, starts, origin = np, na, ns_, no
    if m.name == cfg.get("prelude_module"):
        pre = [x for x in cfg["prelude"].split("\n") if x.strip()]
        pieces = pre + pieces
        adjacent = [False] * len(pre) + adjacent
        starts = [None] * len(pre) + starts
        origin = [-1] * len(pre) + origin
    # the header: comment lines (blank in the pristine text, whose comments are stripped) and the imports
    if cfg.get("notice"):
        hl = header.rstrip("\n").split("\n")
        header = "\n".join(cfg["notice"] + hl[-1:]) + "\n"
    text, spans = layout(header, pieces, adjacent, starts, ctx["alias_chars"])
    return text, [[o] + list(sp) for o, sp in zip(origin, spans)]


def cost(n: int) -> int:
    return math.ceil(n / 100)


def layout(header: str, pieces: list[str], adjacent: list[bool], starts: list, alias_chars: set[str]):
    """The header lines as they are, then the commands on lines chosen to cost the fewest
    ⌈width/100⌉. A line break may stand wherever two commands meet; on one line, two commands are
    written without a space if they were so in the original or an alias character stands between.
    Line breaks inside a command stay where they are."""
    head_lines = header.rstrip("\n").split("\n") if header.strip() else []
    first = head_lines[-1].rstrip() if head_lines else ""       # the import line; commands continue on it
    n = len(pieces)
    sep = [0] * (n + 1)              # sep[i] = 1 if a space is needed between piece i-1 and piece i
    for i in range(1, n):
        glued = adjacent[i] or pieces[i - 1][-1] in alias_chars or pieces[i][0] in alias_chars
        sep[i] = 0 if glued else 1
    segs = [x.split("\n") for x in pieces]
    INF = 10 ** 9
    f = [INF] * (n + 1)              # f[j] = least cost of pieces[:j], with a line break after piece j-1
    back = [0] * (n + 1)
    f[0] = 0
    # a command with line breaks inside begins a line exactly if it did so in the original (its columns
    # can matter); if it did not, it must not begin one now
    must = [st is not None and st >= 0 for st in starts]
    never = [st == -1 for st in starts]
    if first and must and must[0]:
        raise Incomplete("the first command has to begin a line, but follows the imports")
    for j in range(1, n + 1):
        first_len = 0                # width of the line that starts at piece i (it can still grow to the left)
        rest = 0                     # cost of the lines after it, up to the end of piece j-1
        for i in range(j - 1, -1, -1):
            sg = segs[i]
            glue = sep[i + 1] if i + 1 < j else 0
            if len(sg) == 1:
                first_len += len(sg[0]) + glue
            else:
                rest += cost(len(sg[-1]) + glue + first_len) + sum(cost(len(x)) for x in sg[1:-1])
                first_len = len(sg[0])
            if not (never[i] and not (i == 0 and first)):
                w = first_len + (len(first) + 1 if i == 0 and first else 0)
                c = f[i] + cost(w) + rest
                if c < f[j] or (c == f[j] and i < back[j]):
                    f[j], back[j] = c, i
            if must[i] or j - i > 3000:
                break
    groups = []
    j = n
    while j > 0:
        groups.append((back[j], j))
        j = back[j]
    groups.reverse()
    out = head_lines[:-1] if head_lines else []
    lines, spans = [], []
    line_no = len(out) + 1           # 1-based number of the line being written
    for gi, (i, j) in enumerate(groups):
        parts = []
        col = 0
        if gi == 0 and first:
            parts.append(first + " ")
            col = len(first) + 1
        for k in range(i, j):
            if k > i and sep[k]:
                parts.append(" ")
                col += 1
            l0, c0 = line_no, col
            piece = pieces[k]
            if "\n" in piece:
                line_no += piece.count("\n")
                col = len(piece) - piece.rfind("\n") - 1
            else:
                col += len(piece)
            spans.append((l0, c0, line_no, col))
            parts.append(piece)
        lines.append("".join(parts))
        line_no += 1
    if not groups and first:
        lines = [first]
    return "\n".join(out + lines) + "\n", spans


def main(argv: list[str]) -> int:
    """golf2.py write SRC DUMP PARSERS CFG OUT [--log BUILDLOG] [--plain plain.json] [--all-plain]"""
    cmd = argv[0]
    parsers = Parsers(argv[3])
    if cmd == "stats":
        stats(argv[1], argv[2], parsers, int(argv[4]) if len(argv) > 4 else 250)
        return 0
    with open(argv[4], encoding="utf-8") as fh:
        cfg = json.load(fh)
    opts = argv[6:]
    log = opts[opts.index("--log") + 1] if "--log" in opts else None
    plain = opts[opts.index("--plain") + 1] if "--plain" in opts else None
    soft = opts[opts.index("--soft") + 1] if "--soft" in opts else None
    softer = opts[opts.index("--softer") + 1] if "--softer" in opts else None
    nosimp = opts[opts.index("--nosimp") + 1] if "--nosimp" in opts else None
    write(argv[1], argv[2], parsers, cfg, argv[5], log, plain, "--all-plain" in opts, soft, softer, nosimp)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
