"""A small Lean 4 lexer for the golf tools: good enough to find identifiers exactly.

tokens(text) yields (kind, start, end) over comment-free text, covering every character:
  'id'   identifier, possibly dotted (a.b.c), components may be «quoted»
  'num'  numeric literal
  'str'  string, char or raw string literal
  'ws'   whitespace
  'sym'  any other single character
"""
from __future__ import annotations

SUBSCRIPT = set(range(0x2080, 0x208A)) | set(range(0x2090, 0x209D)) | set(range(0x1D62, 0x1D6B)) | {0x2C7C}


def is_letter_like(o: int) -> bool:
    return ((0x3B1 <= o <= 0x3C9 and o != 0x3BB) or (0x391 <= o <= 0x3A9 and o not in (0x3A0, 0x3A3))
            or 0x3CA <= o <= 0x3FB or 0x1F00 <= o <= 0x1FFE or 0x2100 <= o <= 0x214F
            or 0x1D49C <= o <= 0x1D59F or (0xC0 <= o <= 0xFF and o not in (0xD7, 0xF7)) or 0x100 <= o <= 0x17F)


def is_id_first(c: str) -> bool:
    o = ord(c)
    return (c.isascii() and (c.isalpha() or c == "_")) or is_letter_like(o)


def is_id_rest(c: str) -> bool:
    o = ord(c)
    return (c.isascii() and (c.isalnum() or c in "_'!?")) or is_letter_like(o) or o in SUBSCRIPT


def _atom_end(t: str, i: int) -> int:
    """End of one identifier component starting at i (i is an id-first char or «), else i."""
    n = len(t)
    if i < n and t[i] == "«":
        j = t.find("»", i + 1)
        return n if j < 0 else j + 1
    if i < n and is_id_first(t[i]):
        j = i + 1
        while j < n and is_id_rest(t[j]):
            j += 1
        return j
    return i


def tokens(t: str):
    n, i = len(t), 0
    prev_id_char = False            # was the previous character part of an identifier or number?
    while i < n:
        c = t[i]
        if c.isspace():
            j = i + 1
            while j < n and t[j].isspace():
                j += 1
            yield ("ws", i, j)
            i, prev_id_char = j, False
        elif c == '"':
            j = i + 1
            while j < n and t[j] != '"':
                j += 2 if t[j] == "\\" else 1
            yield ("str", i, min(j + 1, n))
            i, prev_id_char = min(j + 1, n), False
        elif c == "'" and not prev_id_char and i + 2 < n and (
                (t[i + 1] != "\\" and t[i + 2] == "'") or t[i + 1] == "\\"):
            j = i + 1
            if t[j] == "\\":
                j += 2
                while j < n and t[j] != "'":
                    j += 1
            else:
                j += 1
            yield ("str", i, min(j + 1, n))
            i, prev_id_char = min(j + 1, n), False
        elif c.isdigit():
            j = i + 1
            if c == "0" and j < n and t[j] in "xXbBoO":
                j += 1
                while j < n and (t[j].isalnum() or t[j] == "_"):
                    j += 1
            else:
                while j < n and (t[j].isdigit() or t[j] == "_"):
                    j += 1
                # a fraction only if this number is not itself a field index (x.1.2)
                if j + 1 < n and t[j] == "." and t[j + 1].isdigit() and not (i > 0 and t[i - 1] == "."):
                    j += 1
                    while j < n and t[j].isdigit():
                        j += 1
                if j < n and t[j] in "eE" and j + 1 < n and (t[j + 1].isdigit() or (t[j + 1] in "+-" and j + 2 < n and t[j + 2].isdigit())):
                    j += 2
                    while j < n and t[j].isdigit():
                        j += 1
            yield ("num", i, j)
            i, prev_id_char = j, True
        elif c == "«" or is_id_first(c):
            j = _atom_end(t, i)
            while j + 1 < n and t[j] == "." and (t[j + 1] == "«" or is_id_first(t[j + 1])):
                j = _atom_end(t, j + 1)
            yield ("id", i, j)
            i, prev_id_char = j, True
        else:
            yield ("sym", i, i + 1)
            i, prev_id_char = i + 1, c in ")]}⟩"
    return


def split_ident(s: str) -> list[str]:
    """Components of a dotted identifier ('a.«b.c».d' -> ['a', '«b.c»', 'd'])."""
    out, i, n = [], 0, len(s)
    while i < n:
        j = _atom_end(s, i)
        if j == i:       # should not happen on a well-formed identifier
            j = i + 1
        out.append(s[i:j])
        i = j + 1 if j < n and s[j] == "." else j
    return out
