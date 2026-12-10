#!/usr/bin/python3.12 -I
"""addphrases.py CFG_IN.json PHRASES.json TRACE.json POOL CFG_OUT.json: one character for each repeated phrase.

Every phrase gets a `notation` at the end of the prelude, declared with `set_option hygiene false`, so that the
names in it mean what they mean where the character is written (as in the text it replaces)."""
import json, sys
cfg = json.load(open(sys.argv[1], encoding="utf-8"))
phr = json.load(open(sys.argv[2], encoding="utf-8"))
pool = open(sys.argv[4], encoding="utf-8").read().strip()
used = set(cfg["chars"].values()) | {c for d in cfg["descr"] for c in d["map"].values()}
used |= {v[0] for v in cfg.get("notation", {}).values()} | {v[0] for v in cfg.get("bynote", {}).values()}
used |= set((cfg.get("fieldchars") or {}).values()) | set((cfg.get("proj") or {}).values())
for v in list((cfg.get("lists") or {}).values()) + list((cfg.get("byfuse") or {}).values()):
    used |= {v[k] for k in ("plain", "open", "both") if v.get(k)}
used |= {cfg.get("hole"), cfg.get("bymax"), cfg.get("pipe")}
free = iter(c for c in pool if 0xAC00 <= ord(c) <= 0xD7A3 and c not in used)
ch = cfg["chars"]
lines = [ch["section"], "set_option hygiene false"]
table = {}
for rank, p in enumerate(phr):
    c = next(free)
    table[p["text"]] = [c, rank]
    lines.append(f'{ch["notation"]}"{c}"=>{p["text"]}')
lines.append(ch["end"])
cfg["prelude"] = cfg["prelude"].rstrip("\n") + "\n" + "\n".join(lines) + "\n"
cfg["phrases"] = table
cfg["phrase_trace"] = sys.argv[3]
json.dump(cfg, open(sys.argv[5], "w", encoding="utf-8"), ensure_ascii=False, indent=1)
print(f"{len(table)} phrases, prelude now {len(cfg['prelude'])} characters")
