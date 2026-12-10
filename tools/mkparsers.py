#!/usr/bin/python3.12 -I
"""mkparsers.py IMPORT KINDSFILE > Parsers.lean : a Lean script that prints, for each syntax kind, what its parser is."""
import sys, json
imp, kinds = sys.argv[1], [l.strip() for l in open(sys.argv[2], encoding="utf-8") if l.strip()]
def namelit(k):
    return "(" + " ".join(["Name.anonymous"] if False else []) + "[" + ",".join(json.dumps(c, ensure_ascii=False) for c in k.split(".")) + "].foldl (fun n s => Name.str n s) Name.anonymous)"
print(f"import {imp}")
print(r'''
open Lean Parser
partial def walk (d : ParserDescr) (acc : Array String) : Array String :=
  match d with
  | .const n => acc.push ("const:" ++ n.toString)
  | .unary n p => walk p (acc.push ("unary:" ++ n.toString))
  | .binary n p q => walk q (walk p (acc.push ("binary:" ++ n.toString)))
  | .node k _ p => walk p (acc.push ("node:" ++ k.toString (escape := false)))
  | .trailingNode k _ _ p => walk p (acc.push ("tnode:" ++ k.toString (escape := false)))
  | .symbol v => acc.push ("sym:" ++ v)
  | .nonReservedSymbol v _ => acc.push ("nrsym:" ++ v)
  | .cat c r => acc.push ("cat:" ++ c.toString ++ ":" ++ toString r)
  | .parser n => acc.push ("parser:" ++ n.toString (escape := false))
  | .nodeWithAntiquot _ k p => walk p (acc.push ("anode:" ++ k.toString (escape := false)))
  | .sepBy p s ps _ => walk ps (walk p (acc.push ("sepBy:" ++ s)))
  | .sepBy1 p s ps _ => walk ps (walk p (acc.push ("sepBy1:" ++ s)))
  | .unicodeSymbol v a _ => acc.push ("usym:" ++ v ++ "|" ++ a)
unsafe def descrOf (n : Name) : CoreM (Option ParserDescr) := do
  try
    let d ← evalConstCheck ParserDescr ``ParserDescr n
    return some d
  catch _ =>
    try
      let d ← evalConstCheck ParserDescr ``TrailingParserDescr n
      return some d
    catch _ => return none
unsafe def report (kinds : List Name) : CoreM Unit := do
  let env ← getEnv
  let cats := (parserExtension.getState env).categories
  -- scoped syntax: the category of a parser that is only active when its namespace is open
  let mut scp : Std.HashMap Name Name := {}
  for (_, arr) in (parserExtension.ext.getState env).scopedEntries.map.toList do
    for e in arr do
      match e with
      | .parser cat decl _ _ _ => scp := scp.insert decl cat
      | _ => pure ()
  for k in kinds do
    let mut cs := cats.foldl (init := #[]) fun acc c pc => if pc.kinds.contains k then acc.push (Json.str c.toString) else acc
    if cs.isEmpty then
      if let some c := scp[k]? then cs := cs.push (Json.str c.toString)
    match env.find? k with
    | none => IO.println (Json.compress (Json.mkObj [("kind", k.toString (escape := false)), ("type", "none"), ("cats", Json.arr cs)]))
    | some ci =>
      let ty := toString ci.type
      let d ← descrOf k
      let w := match d with | some d => walk d #[] | none => #[]
      IO.println (Json.compress (Json.mkObj [("kind", k.toString (escape := false)), ("type", ty), ("cats", Json.arr cs), ("walk", Json.arr (w.map Json.str))]))
''')
print("#eval show CoreM Unit from unsafe report [" + ",\n  ".join(namelit(k) for k in kinds) + "]")
