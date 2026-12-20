"""Compare the Challenge with the proved development and check axioms. Standard library only."""
import json, pathlib, re, subprocess, tempfile
cfg = json.loads(pathlib.Path("comparator.json").read_text())
read = lambda p: pathlib.Path(p).read_text()
challenge, solution, defs = read("Challenge.lean"), read("Solution.lean"), read("MatchedAnts/Defs.lean")
cut = "/-! ### The five compared statements -/"
assert challenge.split(cut)[0] == defs[:defs.rindex("end MatchedAnts")], "definitions differ"
heads = lambda s: re.findall(r"/--(?:(?!-/).)*-/\ntheorem .*?:= by\n", s, re.S)
a, b = heads(challenge), heads(solution)
# Nothing else may stand beside the statements, since a local notation could change their meaning.
assert challenge.split(cut)[1].strip() == "\n".join(h + "  sorry\n" for h in a) + "\nend MatchedAnts", "extra Challenge text"
preamble = """module

public import MatchedAnts.Main

@[expose] public section
set_option autoImplicit false

/-! The five compared theorems. Their statements match Challenge.lean. -/
namespace MatchedAnts
open Turn Dir

"""
assert solution.startswith(preamble), "Solution preamble changed"
rest = solution[len(preamble):]
for h in b: rest = rest.replace(h, "", 1)
assert all(not l or l.startswith("  ") or l == "end MatchedAnts" for l in rest.split("\n")), "extra Solution text"
assert a == b and len(a) == len(cfg["theorem_names"]) == challenge.count("  sorry\n"), "targets differ"
print("Challenge definitions and the five statements match the proofs.")
files = [p for p in pathlib.Path(".").rglob("*.lean") if ".lake" not in p.parts]
for p in files:
    s = p.read_text()
    assert s.startswith("module\n") and s.count("\n") <= 10000, p
    assert p.name == "Runs.lean" or '"' not in s, f"{p}: string literal could hide text"
    code = re.sub(r"/-.*?-/|--[^\n]*", "", s, flags=re.S)
    if p.name != "Challenge.lean":
        assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b", code), p
    assert not re.search(r"\b(notation3?|macro|macro_rules|syntax|elab|elab_rules|infixl?|infixr|prefix|postfix)\b", code), p
print(f"All {len(files)} Lean files use the module system. No forbidden terms outside the Challenge holes.")
with tempfile.TemporaryDirectory() as t:
    f = pathlib.Path(t) / "Axioms.lean"
    f.write_text("import Solution\n" + "".join(f"#print axioms {n}\n" for n in cfg["theorem_names"]))
    log = subprocess.check_output(["lean", str(f)], text=True)
print(log, end="")
found = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
assert [n for n, _ in found] == cfg["theorem_names"], "missing axiom report"
for n, used in found:
    assert {x.strip() for x in used.split(",")} <= set(cfg["permitted_axioms"]), n
