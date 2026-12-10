import IMPORT_MODULE
/-! Dump of the entry's constants for the golf tools (not part of any entry).
    Run inside the build workspace:  RHGOLF_OUT=dir lake env lean Dump.lean
    Writes  consts.jsonl  (one entry constant per line),  libatoms.txt  (every component of every
    constant name outside the entry)  and  tokens.txt  (the active token table). -/
open Lean Meta

def libRoots : List Name := [`Init, `Std, `Lean, `Lake, `Mathlib, `Batteries, `Aesop, `Qq, `ProofWidgets,
  `Plausible, `LeanSearchClient, `ImportGraph, `LeanChecker, `LeanExport, `LeanIR, `Leanc, LIBEXTRA]

def nm (n : Name) : String := n.toString (escape := false)

def comps (n : Name) : List String :=
  (n.components.map fun c => match c with
    | .str _ s => s
    | .num _ k => "#" ++ toString k
    | .anonymous => "")

def jarr (xs : List String) : String := "[" ++ ",".intercalate (xs.map fun s => (Json.str s).compress) ++ "]"

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "thm" | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot" | .inductInfo _ => "induct" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

set_option maxHeartbeats 0 in
run_cmd Elab.Command.liftTermElabM do
  let env ← getEnv
  let out := (← IO.getEnv "RHGOLF_OUT").getD "."
  let mods := env.header.moduleNames
  let isEntry (c : Name) : Bool := match env.getModuleIdxFor? c with
    | some i => !(libRoots.contains mods[i.toNat]!.getRoot)
    | none => false
  let h ← IO.FS.Handle.mk (out ++ "/consts.jsonl") .write
  let simpThms ← getSimpTheorems
  let mut atoms : Std.HashSet String := {}
  let mut n := 0
  for (c, ci) in env.constants.map₁.toList do
    if isEntry c then
      n := n + 1
      let mut deps : NameSet := ci.type.getUsedConstantsAsSet
      if let some v := ci.value? (allowOpaque := true) then
        deps := v.getUsedConstantsAsSet.foldl (init := deps) fun s x => s.insert x
      let tdeps := ci.type.getUsedConstantsAsSet
      match ci with
      | .inductInfo v => for x in v.ctors do deps := deps.insert x
      | .ctorInfo v => deps := deps.insert v.induct
      | .recInfo v => for x in v.all do deps := deps.insert x
      | _ => pure ()
      let rng ← findDeclarationRanges? c
      let r := match rng with
        | some r => s!"[{r.range.pos.line},{r.range.pos.column},{r.range.endPos.line},{r.range.endPos.column},{r.selectionRange.pos.line},{r.selectionRange.pos.column},{r.selectionRange.endPos.line},{r.selectionRange.endPos.column}]"
        | none => "null"
      let mut flags : List String := []
      if c.isInternalDetail then flags := "internal" :: flags
      if isAuxRecursor env c then flags := "auxrec" :: flags
      if isNoConfusion env c then flags := "noconf" :: flags
      if (env.getProjectionFnInfo? c).isSome then flags := "proj" :: flags
      if isStructure env c then flags := "struct" :: flags
      if isClass env c then flags := "class" :: flags
      if (← isInstance c) then flags := "inst" :: flags
      if simpThms.isLemma (.decl c) then flags := "simp" :: flags
      if simpThms.isDeclToUnfold c then flags := "simpunfold" :: flags
      if (← isProp ci.type) then flags := "prop" :: flags
      if isPrivateName c then flags := "private" :: flags
      match ← getReducibilityStatus c with
      | .reducible => flags := "reducible" :: flags
      | .irreducible => flags := "irreducible" :: flags
      | _ => pure ()
      let m := mods[(env.getModuleIdxFor? c).get!.toNat]!
      h.putStrLn ("{\"n\":" ++ (Json.str (nm c)).compress ++ ",\"c\":" ++ jarr (comps c)
        ++ ",\"m\":" ++ (Json.str (nm m)).compress ++ ",\"k\":\"" ++ kindOf ci ++ "\",\"r\":" ++ r
        ++ ",\"f\":" ++ jarr flags ++ ",\"d\":" ++ jarr (deps.toList.map nm)
        ++ ",\"t\":" ++ jarr (tdeps.toList.map nm) ++ "}")
    else
      for a in comps c do atoms := atoms.insert a
  h.flush
  IO.FS.writeFile (out ++ "/libatoms.txt") ("\n".intercalate atoms.toList ++ "\n")
  let toks := (Parser.getTokenTable env).findPrefix ""
  IO.FS.writeFile (out ++ "/tokens.txt") ("\n".intercalate toks.toList ++ "\n")
  IO.println s!"entry constants: {n}, library atoms: {atoms.size}, tokens: {toks.size}"
