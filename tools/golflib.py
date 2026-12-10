"""Shared code of the golf tools: loading the pristine entry and the syntax dumps.

A *leaf* is a token of the syntax tree: (start, end, type, path) with byte positions into the UTF-8
text of the module, type 'a' (atom: keyword, symbol, literal) or 'i' (identifier), and path the
tuple of node kinds from the command root down to the token's parent.
"""
from __future__ import annotations

import json
import os

B_SHIFT = len("import GolfDump\n")      # the analysis copy of module b has this line in front


class Module:
    def __init__(self, name: str, data: bytes, cmds: list[dict]):
        self.name = name
        self.data = data                # UTF-8 bytes of the pristine (comment-blanked) text
        self.cmds = cmds                # dumps of its commands, by start position

    def text(self, a: int, b: int) -> str:
        return self.data[a:b].decode("utf-8")


def shift_tree(n, d: int):
    if n == 0:
        return 0
    if n[0] in ("a", "i"):
        return [n[0], n[1] - d, n[2] - d] if n[1] >= 0 else n
    return [n[0]] + [shift_tree(c, d) for c in n[1:]]


def load_module(src_dir: str, out_dir: str, name: str) -> Module:
    with open(os.path.join(src_dir, name + ".lean"), "rb") as fh:
        data = fh.read()
    shift = 0
    if name == "b" and data.startswith(b"import GolfDump\n"):
        data = data[B_SHIFT:]
        shift = B_SHIFT
    cmds = []
    d = os.path.join(out_dir, name)
    if os.path.isdir(d):
        for f in os.listdir(d):
            with open(os.path.join(d, f), encoding="utf-8") as fh:
                c = json.load(fh)
            if shift:
                c["s"] -= shift
                c["e"] -= shift
                c["stx"] = shift_tree(c["stx"], shift)
                c["info"] = [[i[0], i[1] - shift, i[2] - shift] + i[3:] for i in c["info"]]
            cmds.append(c)
    cmds.sort(key=lambda c: c["s"])
    return Module(name, data, cmds)


def leaves(tree, path=()):
    """All tokens of a syntax tree in source order: (start, end, type, path)."""
    out = []
    stack = [(tree, path)]
    while stack:
        n, p = stack.pop()
        if n == 0:
            continue
        if n[0] in ("a", "i"):
            if n[1] >= 0:
                out.append((n[1], n[2], n[0], p))
        elif n[0] == "hygieneInfo":
            continue                    # a zero-width synthetic identifier
        elif n[0] == "choice":
            # an ambiguous parse: every alternative spans the same tokens, the first one stands for all
            stack.append((n[1], p + ("choice",)))
        else:
            q = p + (n[0],)
            for c in reversed(n[1:]):
                stack.append((c, q))
    return out


def first_leaf(n):
    """Start position of the leftmost positioned token of a subtree, or None."""
    stack = [n]
    while stack:
        x = stack.pop()
        if x == 0:
            continue
        if x[0] in ("a", "i"):
            if x[1] >= 0:
                return x[1]
        else:
            for c in reversed(x[1:]):
                stack.append(c)
    return None


def nodes(tree):
    """Every inner node of a tree (pre-order)."""
    stack = [tree]
    while stack:
        n = stack.pop()
        if n == 0 or n[0] in ("a", "i"):
            continue
        yield n
        for c in reversed(n[1:]):
            stack.append(c)


def module_names(src_dir: str) -> list[str]:
    return sorted(f[:-5] for f in os.listdir(src_dir) if f.endswith(".lean") and f != "GolfDump.lean")


# ---- which identifier tokens name a library constant, and where a notation may stand for it ----

IDENT_ONLY = {"Lean.Parser.Tactic.simpErase", "Lean.Parser.Term.explicit", "Lean.Parser.Term.explicitUniv",
              "Lean.Parser.Tactic.unfold", "Lean.Parser.Tactic.delta", "Lean.Parser.Term.dotIdent", "Lean.Parser.Term.pipeProj",
              "Lean.Parser.Term.structInstLVal", "Lean.Parser.Term.namedArgument", "Lean.Parser.Command.declId",
              "Lean.Parser.Term.attrInstance", "Lean.Parser.Command.attribute", "Lean.Parser.Command.open",
              "Lean.Parser.Command.openSimple", "Lean.Parser.Command.export", "Lean.Parser.Tactic.withUnfoldingAll",
              "Lean.Parser.Term.proj", "Mathlib.Tactic.ToAdditive.to_additive", "Lean.Parser.Command.deriving",
              "Lean.Parser.Tactic.induction", "Lean.Parser.Tactic.cases", "Lean.Parser.Tactic.rcases"}
LISTS = {"Lean.Parser.Tactic.simpLemma": "simp", "Lean.Parser.Tactic.rwRule": "rw"}
TERM_TACTICS = {"Lean.Parser.Tactic.exact", "Lean.Parser.Tactic.refine", "Lean.Parser.Tactic.apply"}


NONTERM_LEVEL: set[str] = set()     # category-level kinds outside the term category; set by the caller from parsers.jsonl


def set_parsers(path: str) -> None:
    with open(path, encoding="utf-8") as fh:
        for line in fh:
            d = json.loads(line)
            cats = d.get("cats") or []
            if cats and "term" not in cats:
                NONTERM_LEVEL.add(d["kind"])


def set_parsers_from(parsers) -> None:
    for k, d in parsers.info.items():
        cats = d.get("cats") or []
        if cats and "term" not in cats:
            NONTERM_LEVEL.add(k)


def context(path) -> str:
    """Where an identifier token stands: 'term', 'simp' (argument of a simp-like tactic), 'rw', or
    'no' (a place that needs an identifier, or one this tool does not vouch for)."""
    parent = [k for k in path if k != "null"]
    if not parent or "choice" in path or "Lean.Parser.Term.matchAlt" in path:
        return "no"
    last = parent[-1]
    if last in IDENT_ONLY or last.endswith("ConfigItem"):
        return "no"
    if last in NONTERM_LEVEL and last not in TERM_TACTICS:
        return "no"            # directly an argument of a tactic, command or attribute (`seal f`, `fun_prop [f]`)
    if any(("grind" in k or "esop" in k) for k in parent[-3:]):
        return "no"
    if last in LISTS:
        return LISTS[last]
    if last.startswith(("Lean.Parser.Command.", "Lean.Parser.Tactic.", "Mathlib.Tactic.", "Batteries.Tactic.")) and last not in TERM_TACTICS:
        return "no"            # an identifier that is an argument of a tactic or command
    return "term"


def head_blocked(tree) -> set[int]:
    """Identifier tokens that are the function of an application with a named or `..` argument:
    there a notation in place of the identifier elaborates differently (tried: work/lintest/T5.lean)."""
    out = set()
    for n in nodes(tree):
        if n[0] == "Lean.Parser.Term.app" and len(n) > 2 and n[1] != 0 and n[1][0] == "i" and n[2] != 0:
            if any(a != 0 and a[0] in ("Lean.Parser.Term.namedArgument", "Lean.Parser.Term.ellipsis") for a in n[2][1:]):
                out.add(n[1][1])
    return out


def suffix_ok(text: str, const: str) -> bool:
    """Is the written identifier the constant's name or an end of it (`card` for `Fintype.card`)?"""
    if text.startswith("_root_."):
        text = text[7:]
    return const == text or const.endswith("." + text)


# (round 8) True: the characters for constants are read as identifiers (a parser of the prelude puts
# the identifier into the syntax tree), so they may stand wherever a term is parsed, also where Lean
# looks at the name: `@c`, `simp [c]` for a definition, `-c`, `grind [c]`, `c ..`.
IDENT_MODE = False


def const_refs(m: Module, c: dict):
    """(start, end, text, constant, context) for each identifier token of command c that Lean
    resolved to exactly one constant (and that is not a binder)."""
    infos = {}
    for i in c["info"]:
        if i[0] == "c" and i[4] == 0 and i[3] == 1:
            infos.setdefault((i[1], i[2]), set()).add(i[5])
    if not infos:
        return
    blocked = set() if IDENT_MODE else head_blocked(c["stx"])
    prev = None
    for (a, b, t, path) in leaves(c["stx"]):
        before, prev = prev, (a, b)
        if t != "i":
            continue
        cs = infos.get((a, b))
        if not cs or len(cs) != 1:
            continue
        cn = next(iter(cs))
        text = m.text(a, b)
        if not suffix_ok(text, cn):
            continue
        where = "no" if a in blocked else context(path)
        if before is not None and m.data[before[0]:before[1]] == b"$":
            yield a, b, text, cn, "no"       # `$c` in `congr(... $c ...)`: an antiquotation takes an identifier
            continue
        # `simp [← foo]`: given the lemma's own name, simp also drops the forward direction; given a
        # term it does not, and loops (seen with mul_assoc). Those keep the name.
        if not IDENT_MODE and where == "simp" and before is not None and m.text(*before) in ("←", "<-"):
            where = "no"
        if IDENT_MODE and where == "no" and "choice" not in path and "Lean.Parser.Term.matchAlt" not in path:
            parent = [k for k in path if k != "null"]
            last = parent[-1] if parent else ""
            bt = m.text(*before) if before is not None else ""
            if last in ("Lean.Parser.Tactic.simpErase", "Lean.Parser.Term.explicit", "Lean.Parser.Tactic.grindLemma",
                        "Lean.Parser.Tactic.grindLemmaMin"):
                where = "term"
            elif last == "Lean.Parser.Term.proj" and bt != ".":
                where = "term"
            elif last == "Lean.Parser.Term.namedArgument" and bt == ":=":
                where = "term"
        yield a, b, text, cn, where


# ---- `by` blocks made of a single tactic that is written with keywords only (`by simp`, `(by aesop)`) ----

def simple_by(m: Module, tree):
    """Yields (tactic text, parenthesised?, body of a declaration?, span to replace) for every
    `by T` where T is one tactic without arguments. The span is that of `(by T)` if the block is
    the whole content of a pair of parentheses, else that of `by T`."""
    stack = [(tree, None)]
    while stack:
        n, parent = stack.pop()
        if n == 0 or n[0] in ("a", "i"):
            continue
        if n[0] == "choice":
            continue
        if n[0] == "Lean.Parser.Term.byTactic" and len(n) == 3 and n[1] != 0 and n[1][0] == "a":
            seq = n[2]
            ok = (seq != 0 and seq[0] == "Lean.Parser.Tactic.tacticSeq" and len(seq) == 2
                  and seq[1][0] == "Lean.Parser.Tactic.tacticSeq1Indented" and len(seq[1]) == 2
                  and seq[1][1][0] == "null" and len(seq[1][1]) == 2)
            if ok:
                tac = seq[1][1][1]
                ls = leaves(tac)
                if ls and all(t == "a" for (_, _, t, _) in ls) and not any(b"\n" in m.data[x[1]:y[0]] for x, y in zip(ls, ls[1:])):
                    text = " ".join(m.text(a, b) for (a, b, _, _) in ls)
                    by_leaf = (n[1][1], n[1][2])
                    sp = (by_leaf[0], ls[-1][1])
                    paren = decl = False
                    if parent is not None and parent[0] == "Lean.Parser.Term.paren" and len(parent) == 4:
                        pl = leaves(parent)
                        if pl[0][1] == by_leaf[0] and pl[-1][0] == ls[-1][1] and m.text(*pl[0][:2]) == "(" and m.text(*pl[-1][:2]) == ")":
                            paren, sp = True, (pl[0][0], pl[-1][1])
                    elif parent is not None and parent[0] == "Lean.Parser.Command.declValSimple":
                        decl = True
                    yield text, paren, decl, sp
                    continue
        for c in n[1:]:
            stack.append((c, n))


# ---- constants reached through field notation: `h.trans`, `(e).symm`, `x |>.foo`, `.mono` ----

def field_refs(m: Module, c: dict):
    """(start, end, component text, constant) for every identifier component that field notation
    resolved to a constant whose name ends in that component. For a dotted token `h.symm.trans`
    these are `symm` and `trans` (not `h`); for `(e).trans` the identifier after the dot."""
    infos = {}
    for i in c["info"]:
        if i[0] == "c" and i[4] == 0:
            infos.setdefault((i[1], i[2]), set()).add(i[5])
    if not infos:
        return
    for (a, b, t, path) in leaves(c["stx"]):
        if t != "i" or "choice" in path:
            continue
        text = m.text(a, b)
        parent = [k for k in path if k != "null"]
        last = parent[-1] if parent else ""
        if "." not in text:
            if last in ("Lean.Parser.Term.proj", "Lean.Parser.Term.pipeProj", "Lean.Parser.Term.dotIdent"):
                cs = infos.get((a, b))
                if cs and len(cs) == 1:
                    cn = next(iter(cs))
                    if cn.endswith("." + text):
                        yield a, b, text, cn
            continue
        # a dotted token: its components after the first, by their byte ranges
        pos = a
        first = True
        for comp in leanlex_split(text):
            end = pos + len(comp.encode("utf-8"))
            if not first:
                cs = infos.get((pos, end))
                if cs and len(cs) == 1:
                    cn = next(iter(cs))
                    if cn.endswith("." + comp):
                        yield pos, end, comp, cn
            first = False
            pos = end + 1


def leanlex_split(text: str):
    import leanlex
    return leanlex.split_ident(text)


# ---- `f a (g x)` at the end of a delimited term can be written `f a <| g x` ----

PIPE_PARENTS = {"Lean.Parser.Term.paren", "Lean.Parser.Term.anonymousCtor", "Lean.Parser.Command.declValSimple",
                "Lean.Parser.Tactic.exact", "Lean.Parser.Tactic.refine", "Lean.Parser.Tactic.apply",
                "Lean.Parser.Tactic.simpLemma", "Lean.Parser.Tactic.rwRule", "Lean.Parser.Term.letIdDecl",
                "Lean.Parser.Term.letPatDecl", "Lean.Parser.Term.structInstFieldDef", "Lean.Parser.Term.basicFun",
                "term_<|_", "Lean.Parser.Term.typeAscription", "Lean.Parser.Term.tuple"}


def pipe_parens(tree):
    """(start of `(`, start of `)`) for each parenthesised last argument of an application that is
    the last thing in a delimited place: there `f a (g x)` and `f a <| g x` are the same term
    (`<|` is a macro for application and binds weakest)."""
    out = []
    stack = [(tree, None, -1, None)]
    while stack:
        n, parent, idx, grand = stack.pop()
        if n == 0 or n[0] in ("a", "i") or n[0] == "choice":
            continue
        kids = n[1:]
        for i, c in enumerate(kids):
            stack.append((c, n, i, parent))
        if n[0] != "Lean.Parser.Term.app" or len(n) < 3 or n[2] == 0 or parent is None:
            continue
        args = [a for a in n[2][1:] if a != 0]
        if not args:
            continue
        last = args[-1]
        if last[0] != "Lean.Parser.Term.paren" or len(last) != 4:
            continue
        # the application has to be the last child of its parent slot
        p, pi = parent, idx
        while p is not None and p[0] == "null":
            # climb through list nodes: only if we are their last element or followed by a separator
            break
        if p is None:
            continue
        pk = p[0]
        ok = False
        if pk == "null":
            # an element of a comma-separated list: `⟨a, f (g x), b⟩`, `(a, f (g x))`
            if grand is None or grand[0] not in ("Lean.Parser.Term.anonymousCtor", "Lean.Parser.Term.tuple"):
                continue
            ok = True
        if pk in ("Lean.Parser.Term.paren", "Lean.Parser.Term.typeAscription", "Lean.Parser.Term.tuple"):
            ok = pi == 1             # (app), (app : T), (app, ...)
        elif pk in ("Lean.Parser.Command.declValSimple",):
            ok = pi == 1
        elif pk in ("Lean.Parser.Tactic.exact", "Lean.Parser.Tactic.refine", "Lean.Parser.Tactic.apply"):
            ok = pi == 1
        elif pk in ("Lean.Parser.Tactic.simpLemma", "Lean.Parser.Tactic.rwRule", "Lean.Parser.Term.letIdDecl",
                    "Lean.Parser.Term.letPatDecl", "Lean.Parser.Term.structInstFieldDef", "Lean.Parser.Term.basicFun", "term_<|_"):
            ok = pi == len(p) - 2    # the last child
        if not ok:
            continue
        ls = leaves(last)
        if len(ls) >= 3:
            out.append((ls[0][0], ls[-1][0]))
    return out


# ---- round 5: arguments attached without white space, keyword + `[` lists ----

def app_arg_starts(tree) -> set[int]:
    """Start positions of the arguments of applications (`Term.app`)."""
    out = set()
    for n in nodes(tree):
        if n[0] == "Lean.Parser.Term.app" and len(n) > 2 and n[2] != 0:
            for arg in n[2][1:]:
                p = first_leaf(arg)
                if p is not None:
                    out.add(p)
    return out


SAFE_AFTER = {";", ")", "}", "⟩", "<;>", "at", "using", "using!"}
_FIRST_SYM = {}


def first_symbol(parsers, kind: str):
    if kind not in _FIRST_SYM:
        w = parsers.info.get(kind, {}).get("walk") or []
        _FIRST_SYM[kind] = next((x.split(":", 1)[1].strip() for x in w if x.startswith(("sym:", "nrsym:"))), None)
    return _FIRST_SYM[kind]


def list_calls(m: Module, toks, parsers, gone=frozenset()):
    """(index of the keyword, index of `]`, kind, keyword, safe) for every tactic keyword directly followed
    by its `[` list. safe: the list can be written without its `]`, because what follows ends every term
    (and no `by` block inside could run on). gone: start positions of tokens that will not be written
    (closing parentheses that `<|` makes superfluous): what follows is judged without them."""
    out = []
    n = len(toks)
    for i in range(n - 2):
        a, b, t, path = toks[i]
        if t != "a":
            continue
        a2, b2, t2, path2 = toks[i + 1]
        if t2 != "a" or m.data[a2:b2] != b"[":
            continue
        owner, inner = parsers.owner(path)
        if owner is None or inner or not parsers.is_descr(owner):
            continue
        w = parsers.info[owner]["walk"]
        # a leading keyword and a comma-separated list (not `t <;> [t1; t2]`, whose list holds tactics)
        if not w[0].startswith("node:") or not any(x.startswith("sepBy") and x.split(":", 1)[1].strip() == "," for x in w):
            continue
        o2, inner2 = parsers.owner(path2)
        if o2 != owner or path2[:len(path)] != path or not parsers.eligible(owner, inner2, "["):
            continue
        kw = m.text(a, b)
        if kw != first_symbol(parsers, owner) or "]" not in parsers.syms[owner]:
            continue
        k = i + 2
        has_by = False
        while k < n and not (toks[k][2] == "a" and toks[k][3] == path2 and m.data[toks[k][0]:toks[k][1]] == b"]"):
            if toks[k][2] == "a" and m.data[toks[k][0]:toks[k][1]] == b"by":
                has_by = True
            k += 1
        if k >= n or k == i + 2:
            continue
        first = m.text(toks[i + 2][0], toks[i + 2][1])
        if first in ("-", "+"):
            continue                 # would be read as a configuration item (`simp -foo`)
        j = k + 1
        while j < n and toks[j][0] in gone:
            j += 1
        nxt = m.text(toks[j][0], toks[j][1]) if j < n else None
        safe = (nxt is None or nxt in SAFE_AFTER) and not has_by
        out.append((i, k, owner, kw, safe))
    return out


def single_by(tree):
    """{start of `by`: (kind of the tactic, start of its first token)} for every `by` block that holds
    exactly one tactic and is not the body of a declaration (there `:=by` is one character already)."""
    out = {}
    stack = [(tree, None)]
    while stack:
        n, parent = stack.pop()
        if n == 0 or n[0] in ("a", "i") or n[0] == "choice":
            continue
        for c in n[1:]:
            stack.append((c, n))
        if n[0] != "Lean.Parser.Term.byTactic" or len(n) != 3 or n[1] == 0 or n[1][0] != "a":
            continue
        if parent is not None and parent[0] == "Lean.Parser.Command.declValSimple":
            continue
        seq = n[2]
        if not (seq != 0 and seq[0] == "Lean.Parser.Tactic.tacticSeq" and len(seq) == 2 and seq[1] != 0
                and seq[1][0] == "Lean.Parser.Tactic.tacticSeq1Indented" and len(seq[1]) == 2
                and seq[1][1] != 0 and seq[1][1][0] == "null" and len(seq[1][1]) == 2):
            continue
        tac = seq[1][1][1]
        if tac == 0 or tac[0] in ("a", "i"):
            continue
        fl = first_leaf(tac)
        if fl is not None:
            out[n[1][1]] = (tac[0], fl)
    return out


# True: an identifier that begins with a constant keeps its fields spelled out. It was set while a failure
# was looked into that turned out to have another cause (the missing `_root_.`); `c.f` and `(c).f` take
# the same path in Lean's elaborator (elabAppFn with the field as an lval), so it is off.
CONST_HEAD_PLAIN = False


def field_uses(m: Module, c: dict, toks=None):
    """(start, end, component) for the field accesses that can be written with a field character:
    a component after the first of a dotted identifier, or the identifier after the dot of `e.f`;
    not after `@` (`@(e).f` is not Lean) or `$` (an antiquotation takes the whole identifier), not in
    `e |>.f` or `.f`."""
    if toks is None:
        toks = leaves(c["stx"])
    const_starts = {i[1] for i in c["info"] if i[0] == "c" and i[4] == 0}
    starts = [x[0] for x in toks]
    import bisect
    for s0, e0, comp, cn in field_refs(m, c):
        j = bisect.bisect_right(starts, s0) - 1
        if j < 0:
            continue
        a, b, t, path = toks[j]
        parent = [k for k in path if k != "null"]
        last = parent[-1] if parent else ""
        if last in ("Lean.Parser.Term.pipeProj", "Lean.Parser.Term.dotIdent") or "«" in comp:
            continue
        if any("esop" in k for k in path):
            continue                 # `aesop (add simp h.symm)`: Aesop reads an identifier there, not a term
        prev = m.text(toks[j - 1][0], toks[j - 1][1]) if j > 0 else ""
        if s0 == a:
            # the identifier after the dot of a projection
            if last != "Lean.Parser.Term.proj" or prev != "." or toks[j - 1][1] != a or e0 != b:
                continue
        elif prev in ("@", "$") or (CONST_HEAD_PLAIN and a in const_starts):
            continue
        yield s0, e0, comp


def const_heads(m: Module, c: dict, toks=None):
    """(token start, end of the head, constant) for every dotted identifier whose components from some
    point on are field accesses (field_uses) and whose part before them names a constant: `foo.bar.symm`
    with the constant `foo.bar`. The head can be written with the character of that constant."""
    if toks is None:
        toks = leaves(c["stx"])
    infos = {}
    for i in c["info"]:
        if i[0] == "c" and i[4] == 0:
            infos.setdefault((i[1], i[2]), set()).add(i[5])
    first = {}
    import bisect
    starts = [x[0] for x in toks]
    for s0, e0, comp in field_uses(m, c, toks):
        j = bisect.bisect_right(starts, s0) - 1
        a = toks[j][0]
        if a < s0:
            first[a] = min(first.get(a, s0), s0)
    for a, s0 in first.items():
        cs = infos.get((a, s0 - 1))
        if cs and len(cs) == 1:
            cn = next(iter(cs))
            if suffix_ok(m.text(a, s0 - 1), cn):
                j = bisect.bisect_right(starts, a) - 1
                if context(toks[j][3]) != "no":
                    yield a, s0 - 1, cn
