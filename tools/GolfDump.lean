import Lean
/-! Analysis only, never part of an entry: a linter that writes, for every command of every file
    that imports this module, the syntax tree (with byte positions of all tokens) and what each
    identifier resolved to. Output: $RHGOLF_OUT/<module>/<startbyte>.json, one file per command. -/
open Lean Elab Command

namespace GolfDump

def q (s : String) : String := (Json.str s).compress

/-- Syntax tree as nested JSON arrays: node = [kind, child...], atom = ["a", start, end],
    identifier = ["i", start, end], missing = 0. Tokens without a source position get -1. -/
partial def stxJson (stx : Syntax) : String :=
  match stx with
  | .missing => "0"
  | .atom info _ =>
    let s := (info.getPos?.map (·.byteIdx)).getD 0
    let e := (info.getTailPos?.map (·.byteIdx)).getD 0
    if info.getPos?.isNone then "[\"a\",-1,-1]" else s!"[\"a\",{s},{e}]"
  | .ident info _ _ _ =>
    let s := (info.getPos?.map (·.byteIdx)).getD 0
    let e := (info.getTailPos?.map (·.byteIdx)).getD 0
    if info.getPos?.isNone then "[\"i\",-1,-1]" else s!"[\"i\",{s},{e}]"
  | .node _ kind args =>
    "[" ++ q (kind.toString (escape := false)) ++ (args.foldl (fun acc a => acc ++ "," ++ stxJson a) "") ++ "]"

def rangeOf (stx : Syntax) : Option (Nat × Nat) := do
  let s ← stx.getPos?
  let e ← stx.getTailPos?
  pure (s.byteIdx, e.byteIdx)

def isOriginal (stx : Syntax) : Bool :=
  match stx.getHeadInfo with
  | .original .. => true
  | _ => false

def infoLine (i : Info) : Option String :=
  match i with
  | .ofTermInfo ti =>
    match rangeOf ti.stx with
    | none => none
    | some (s, e) =>
      let o := if isOriginal ti.stx then 1 else 0
      let b := if ti.isBinder then 1 else 0
      match ti.expr.consumeMData with
      | .const n _ => some s!"[\"c\",{s},{e},{o},{b},{q (n.toString (escape := false))}]"
      | .fvar id => some s!"[\"v\",{s},{e},{o},{b},{q (id.name.toString (escape := false))}]"
      | .app .. =>
        match ti.expr.getAppFn.consumeMData with
        | .const n _ => some s!"[\"C\",{s},{e},{o},{b},{q (n.toString (escape := false))}]"
        | _ => none
      | _ => none
  | .ofFieldInfo fi =>
    match rangeOf fi.stx with
    | none => none
    | some (s, e) => some s!"[\"f\",{s},{e},{if isOriginal fi.stx then 1 else 0},0,{q (fi.projName.toString (escape := false))}]"
  | _ => none

def dumpLinter : Linter where
  run := fun stx => do
    let some out ← IO.getEnv "RHGOLF_OUT" | return
    let some (s, e) := rangeOf stx | return
    let mod := (← getMainModule).toString (escape := false)
    let trees ← getInfoTrees
    let mut infos : Array String := #[]
    for t in trees do
      infos := t.foldInfo (init := infos) fun _ i acc =>
        match infoLine i with
        | some l => acc.push l
        | none => acc
    let ns := (← getCurrNamespace).toString (escape := false)
    let opens := (← getOpenDecls).map fun d => match d with
      | .simple n ex => "s:" ++ n.toString (escape := false) ++ (if ex.isEmpty then "" else " hiding " ++ toString ex)
      | .explicit id decl => "e:" ++ id.toString (escape := false) ++ "=" ++ decl.toString (escape := false)
    let dir := out ++ "/" ++ mod
    IO.FS.createDirAll dir
    IO.FS.writeFile (dir ++ "/" ++ toString s ++ ".json")
      ("{\"s\":" ++ toString s ++ ",\"e\":" ++ toString e ++ ",\"ns\":" ++ q ns
        ++ ",\"open\":[" ++ ",".intercalate (opens.map q) ++ "]"
        ++ ",\"stx\":" ++ stxJson stx ++ ",\"info\":[" ++ ",".intercalate infos.toList ++ "]}\n")

initialize addLinter dumpLinter

end GolfDump
