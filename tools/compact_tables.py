#!/usr/bin/python3.12 -I
"""compact_tables.py IN.json OUT.json: the same configuration with the two name tables of the prelude written
as one string per entry ("가sum_comm": the first character is the key) instead of a pair of strings.

Only the prelude text changes, so every other module keeps its text. (mkcfg8.py is not deterministic where two
keywords save the same amount: it iterates over a set. Running it again would relabel some keyword characters.)"""
import json, re, sys
cfg = json.load(open(sys.argv[1], encoding="utf-8"))
D, E = cfg["chars"]["def"], cfg["chars"][":="]
out = []
PAIR = re.compile(r'\("(.)","([^"\\]*)"\)')
seen = {"iT": 0, "fT": 0}
for line in cfg["prelude"].split("\n"):
    if re.match(re.escape(D) + r"iT\d+:List \(String×List \(String×String\)\)", line):
        n = len(PAIR.findall(line))
        line = PAIR.sub(lambda m: '"' + m.group(1) + m.group(2) + '"', line).replace(
            ":List (String×List (String×String))", ":List (String×List String)", 1)
        seen["iT"] += n
        if seen["iT"] == n:          # before the first table part: the function that splits an entry
            out.append('def aK(x:String):String×String:=match x.toList with|c::r=>(String.singleton c,String.ofList r)|[]=>("","")')
    elif re.match(re.escape(D) + r"fT\d+:List \(String×String\)", line):
        seen["fT"] += len(PAIR.findall(line))
        line = PAIR.sub(lambda m: '"' + m.group(1) + m.group(2) + '"', line).replace(":List (String×String)", ":List String", 1)
    elif line == f"{D}iC{E}iT.flatMap fun (_,l)=>l.map (·.1)":
        line = f"{D}iC{E}iT.flatMap fun (_,l)=>l.map fun x=>(aK x).1"
    elif line.startswith(f"{D}iH:Std.HashMap String Name{E}"):
        line = (f'{D}iH:Std.HashMap String Name{E}.ofList (iT.flatMap fun (n,l)=>l.map fun x=>((aK x).1,'
                '("_root_."++(if n=="" then (aK x).2 else n++"."++(aK x).2)).toName))')
    elif line == f"{D}fC{E}fT.map (·.1)":
        line = f"{D}fC{E}fT.map fun x=>(aK x).1"
    elif line == f"{D}fH:Std.HashMap String String{E}.ofList fT":
        line = f"{D}fH:Std.HashMap String String{E}.ofList (fT.map aK)"
    out.append(line)
assert seen["iT"] == len(cfg["notation"]) and seen["fT"] == len(cfg["fieldchars"]), (seen, len(cfg["notation"]), len(cfg["fieldchars"]))
new = "\n".join(out)
assert "(aK x).2" in new and "fT.map aK" in new and "iT.flatMap fun (_,l)=>l.map fun x" in new
cfg["prelude"] = new
json.dump(cfg, open(sys.argv[2], "w", encoding="utf-8"), ensure_ascii=False, indent=1)
print(f"entries rewritten: {seen}; prelude {len(new)} characters")
