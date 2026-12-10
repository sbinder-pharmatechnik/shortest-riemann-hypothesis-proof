#!/usr/bin/python3.12 -I
"""mkconstq.py IDSTATS.json > ConstQ.lean: a Lean script that prints kind, prop-ness and simp membership of library constants."""
import sys, json
d = json.load(open(sys.argv[1], encoding="utf-8"))
names = sorted({cn for t, cn, n, s in d["whole"]} | {cn for t, cn, n in d["suffix"]})
def namelit(k):
    return "[" + ",".join(json.dumps(c, ensure_ascii=False) for c in k.split(".")) + "].foldl (fun n s => Name.str n s) Name.anonymous"
print("import Mathlib\nopen Lean Meta")
print('''def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "thm" | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot" | .inductInfo _ => "induct" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"
def report (names : List Name) : MetaM Unit := do
  let env ← getEnv
  let st ← getSimpTheorems
  for n in names do
    match env.find? n with
    | none => IO.println (Json.compress (Json.mkObj [("n", n.toString (escape := false)), ("k", "none")]))
    | some ci =>
      let prop ← try isProp ci.type catch _ => pure false
      let simp := st.isLemma (.decl n) || st.isLemma (.decl n (post := false))
      let inst ← isInstance n
      let cls := isClass env n
      let red ← getReducibilityStatus n
      let r := match red with | .reducible => "reducible" | .irreducible => "irreducible" | _ => "semireducible"
      let b0 := match ci.type with
        | .forallE _ _ _ bi => match bi with | .default => "default" | .implicit => "implicit" | .instImplicit => "inst" | .strictImplicit => "strict"
        | _ => "none"
      let used := ci.type.getUsedConstantsAsSet
      let opt := used.contains ``optParam || used.contains ``autoParam
      let elim := Lean.Elab.Term.elabAsElim.hasTag env n
      IO.println (Json.compress (Json.mkObj [("n", n.toString (escape := false)), ("k", kindOf ci), ("prop", prop), ("simp", simp), ("b0", b0),
        ("opt", opt), ("elim", elim),
        ("inst", inst), ("class", cls), ("struct", isStructure env n), ("red", r), ("unfold", st.isDeclToUnfold n)]))
''')
for i in range(0, len(names), 150):
    print("set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\n#eval report [" + ",\n  ".join("(" + namelit(k) + ")" for k in names[i:i + 150]) + "]")
