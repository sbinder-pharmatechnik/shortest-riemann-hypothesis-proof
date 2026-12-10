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

    PASS = {"atomic", "group", "withPosition", "withoutPosition", "ppGroup", "ppIndent", "ppDedent", "ppRealFill",
            "ppRealGroup", "patternIgnore", "many1", "sepBy1IndentSemicolon", "withoutForbidden", "ppDedentIfGrouped"}

    def certain(self, k: str, changed) -> bool:
        """With the symbols in `changed` rewritten, can the alias parser of kind k no longer accept any text
        that the original accepts? Otherwise both parsers match the same text and Lean reports an
        ambiguous term (10.12.2026: `∑ x ∈ s with p, f` with only `with` rewritten)."""
        w = self.info[k].get("walk") or []
        pos = 0

        def go() -> bool:
            nonlocal pos
            x = w[pos]
            pos += 1
            head, _, rest = x.partition(":")
            if head in ("sym", "nrsym"):
                return rest.strip() in changed
            if head in ("node", "anode", "tnode"):
                return go()
            if head == "unary":
                r = go()
                return r and rest in self.PASS
            if head == "binary":
                a = go()
                b = go()
                return (a or b) if rest == "andthen" else (a and b) if rest == "orelse" else False
            if head in ("sepBy", "sepBy1"):
                a = go()
                go()
                return a and head == "sepBy1"
            return False                           # cat, const, parser, usym

        r = go()
        assert pos == len(w), (k, pos, len(w))
        return r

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


def write(src: str, dump: str, parsers: Parsers, cfg: dict, out: str, log: str | None) -> None:
    rules = {}                       # (owner, text) -> alias character, for description-based kinds
    for r in cfg["descr"]:
        for text, ch in r["map"].items():
            rules[(r["kind"], text)] = ch
    hand = {}                        # "owner|inner|text" -> alias character, hand-written parsers
    for r in cfg.get("hand", []):
        hand.update(r["map"])
    fuse = {(a, b): ch for a, b, ch in cfg.get("fuse", [])}
    ctx = {"rules": rules, "hand": hand, "fuse": fuse, "fuse_first": {a for a, _ in fuse},
           "alias_chars": set(rules.values()) | set(hand.values()) | set(fuse.values()),
           "used": collections.Counter(), "fixes": parse_log(log), "applied": collections.Counter()}
    os.makedirs(out, exist_ok=True)
    total_before = total_after = 0
    for name in golflib.module_names(src):
        m = golflib.load_module(src, dump, name)
        try:
            text = rewrite_module(m, parsers, cfg, ctx)
        except Incomplete as e:
            print(f"WARNING {name}: {e}; written unchanged")
            text = m.data.decode("utf-8")
        with open(os.path.join(out, name + ".lean"), "w", encoding="utf-8", newline="\n") as fh:
            fh.write(text)
        total_before += len(m.data.decode("utf-8"))
        total_after += len(text)
    print(f"characters: {total_before} -> {total_after}")
    print("linter findings applied:", dict(ctx["applied"]), "of", sum(len(v) for v in ctx["fixes"].values()))
    print("aliases used:", " ".join(f"{ch}{n}" for ch, n in ctx["used"].most_common()))


def wordy(c: str) -> bool:
    return leanlex.is_id_rest(c) or c.isdigit()


def rewrite_module(m, parsers: Parsers, cfg: dict, ctx: dict) -> str:
    if not m.cmds:
        raise Incomplete("no dump")
    rules, hand, fuse, fuse_first = ctx["rules"], ctx["hand"], ctx["fuse"], ctx["fuse_first"]
    fix_at = {}
    for line, col, what in ctx["fixes"].get(m.name, []):
        fix_at[byte_offset(m.data, line, col)] = what
    apply_at = {byte_offset(m.data, line, col) for mod, line, col in cfg.get("apply_fixes", []) if mod == m.name}
    header = m.data[:m.cmds[0]["s"]].decode("utf-8")
    pieces, adjacent = [], []        # one string per command; was it glued to the command before it?
    starts = []                      # None, or for a command with line breaks inside: its indentation if it began a line, -1 if not
    pos = m.cmds[0]["s"]
    for c in m.cmds:
        gap0 = m.data[pos:c["s"]]
        if gap0.strip():
            raise Incomplete(f"text between commands at {pos}")
        keep_ws = arg_starts(c["stx"])
        toks = golflib.leaves(c["stx"])
        # linter findings inside this command: the tactic they are about is written without aliases,
        # so that the linter can print its suggestion (it pretty-prints the tactic; that fails on an
        # aliased keyword and would count as an error). The suggestion itself is not applied: the
        # linter calls an argument unused that a simproc still needs (k0: `simp [(h ..).1.ne', field, ...]`).
        drop = []
        simpa_to_simp = set()
        noalias = []
        for (a, b, t, path) in toks:
            if a in apply_at:
                # a finding whose suggestion was tried and found to work: the argument is left out
                sp, comma = find_arg(c["stx"], a)
                if sp is None:
                    raise Incomplete(f"no simp argument at {a}")
                drop.append(sp)
                if comma:
                    drop.append(comma)
                ctx["applied"]["removed"] += 1
            elif a in fix_at:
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
            keys.append(None if owner is None else (owner, inner, m.text(a, b)))
        buf = []
        p = c["s"]
        prev_alias = False
        prev_text = prev_new = ""
        dropped = False              # were tokens left out since the last one written?
        nl = False                   # ... and was there a line break among the gaps?
        i = 0
        while i < len(toks):
            a, b, t, path = toks[i]
            gap = m.data[p:a]
            if gap.strip():
                raise Incomplete(f"text between tokens at {p}: {gap[:40]!r}")
            nl = nl or b"\n" in gap
            if any(s <= a < e for s, e in drop):
                dropped = True
                p = b
                i += 1
                continue
            text = m.text(a, b)
            new = text
            k = keys[i]
            if any(x <= a < y for x, y in noalias):
                pass
            elif k is not None:
                owner, inner, _ = k
                hk = f"{owner}|{'/'.join(inner)}|{text}"
                nk = keys[i + 1] if i + 1 < len(toks) else None
                fused = None
                if hk in fuse_first and nk is not None and not m.data[b:toks[i + 1][0]].strip():
                    hk2 = f"{nk[0]}|{'/'.join(nk[1])}|{nk[2]}"
                    ch = fuse.get((hk, hk2))
                    if ch is not None and (nk[2] != "by" or toks[i + 1][3] == path + ("Lean.Parser.Term.byTactic",)):
                        fused = ch
                if fused is not None:
                    new = fused
                    b = toks[i + 1][1]
                    i += 1
                elif hk in hand:
                    new = hand[hk]
                else:
                    ch = rules.get((owner, text))
                    if ch is not None and parsers.eligible(owner, inner, text):
                        new = ch
            is_alias = new != text and len(new) == 1 and new in ctx["alias_chars"]
            if is_alias:
                ctx["used"][new] += 1
            if buf:
                if nl:
                    # a line break inside a command can separate (fields after `where`, tactics) and the
                    # column of what follows can matter: both stay exactly as they were
                    buf.append("\n" + " " * (len(gap) - gap.rfind(b"\n") - 1))
                elif dropped:
                    if wordy(prev_new[-1]) and wordy(new[0]):
                        buf.append(" ")
                elif gap:
                    # The original has a space only where it is needed. Next to an alias character it is
                    # no longer needed if it stood between two words (`by simp`, `lemma x`); if it stood
                    # next to a symbol, the parser wants it (`| constructor`: `|x` would begin `|x|`),
                    # and so it does before an argument of an application.
                    lexical = wordy(prev_text[-1]) and wordy(text[0])
                    if not ((prev_alias or is_alias) and lexical and a not in keep_ws):
                        buf.append(" ")
            buf.append(new)
            prev_alias, prev_text, prev_new = is_alias, text, new
            dropped = nl = False
            p = b
            i += 1
        if p != c["e"] and m.data[p:c["e"]].strip():
            raise Incomplete(f"command at {c['s']} ends at {c['e']}, tokens end at {p}")
        if not "".join(buf):
            if m.data[c["s"]:c["e"]].strip():
                raise Incomplete(f"command at {c['s']} has no tokens")
            continue
        piece = "".join(buf)
        st = None
        if "\n" in piece:
            before = m.data[m.data.rfind(b"\n", 0, c["s"]) + 1:c["s"]]
            st = len(before) if not before.strip() else -1
            if st > 0:
                piece = " " * st + piece
        pieces.append(piece)
        starts.append(st)
        adjacent.append(len(pieces) > 1 and not gap0)
        pos = c["e"]
    if m.data[pos:].strip():
        raise Incomplete("text after the last command")
    if m.name == cfg.get("prelude_module"):
        pre = [x for x in cfg["prelude"].split("\n") if x.strip()]
        pieces = pre + pieces
        adjacent = [False] * len(pre) + adjacent
        starts = [None] * len(pre) + starts
    return layout(header, pieces, adjacent, starts, ctx["alias_chars"])


def cost(n: int) -> int:
    return math.ceil(n / 100)


def layout(header: str, pieces: list[str], adjacent: list[bool], starts: list, alias_chars: set[str]) -> str:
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
    lines = []
    j = n
    while j > 0:
        i = back[j]
        parts = []
        for k in range(i, j):
            if k > i and sep[k]:
                parts.append(" ")
            parts.append(pieces[k])
        lines.append("".join(parts))
        j = i
    lines.reverse()
    out = head_lines[:-1] if head_lines else []
    if first:
        if lines:
            lines[0] = first + " " + lines[0]
        else:
            lines = [first]
    return "\n".join(out + lines) + "\n"


def main(argv: list[str]) -> int:
    cmd = argv[0]
    parsers = Parsers(argv[3])
    if cmd == "stats":
        stats(argv[1], argv[2], parsers, int(argv[4]) if len(argv) > 4 else 250)
    elif cmd == "write":
        with open(argv[4], encoding="utf-8") as fh:
            cfg = json.load(fh)
        write(argv[1], argv[2], parsers, cfg, argv[5], argv[6] if len(argv) > 6 else None)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
