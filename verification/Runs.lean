module

public import Solution
meta import Solution

/-! Sample runs, compared with scripts/model.py. They use the words, marks and `Pose.move`,
with a separate loop in place of `step`. No theorem uses them. -/
open MatchedAnts

meta def showDir : Dir → String
  | .N => "N" | .E => "E" | .S => "S" | .W => "W"

meta def poses (w : List Turn) (times : List Nat) : List String := Id.run do
  let n := w.length
  let mut seen : List ((Int × Int) × Nat) := []
  let mut q : Pose Int Int := home
  let mut out := []
  for t in List.range (times.foldl max 0 + 1) do
    if times.contains t then out := out ++ [s!"{t}:{q.x},{q.y},{showDir q.dir}"]
    let c := (seen.lookup q.site).getD 0
    seen := (q.site, c+1) :: seen.filter (·.1 != q.site)
    q := q.move (w.getD (c % n) .L)
  return out

meta def homes (w : List Turn) (T : Nat) : List Nat := Id.run do
  let n := w.length
  let mut seen : List ((Int × Int) × Nat) := []
  let mut q : Pose Int Int := home
  let mut out := []
  for t in List.range (T+1) do
    if q = home then out := out ++ [t]
    let c := (seen.lookup q.site).getD 0
    seen := (q.site, c+1) :: seen.filter (·.1 != q.site)
    q := q.move (w.getD (c % n) .L)
  return out

#eval IO.println s!"F(4,20) poses {poses (wordF 4 20) [1, 2, 3, 93, 111, 1000]}"
#eval IO.println s!"F(4,20) homes to 1000 {homes (wordF 4 20) 1000}"
#eval IO.println s!"G(4,20) homes to 1000 {homes (wordG 4 20) 1000}"
#eval IO.println s!"marks F(4,20) {(List.finRange 20).filter (fun i => marked (F 4 20) i)}"
#eval IO.println s!"marks G(4,20) {(List.finRange 20).filter (fun i => marked (G 4 20) i)}"
#eval IO.println s!"RRLRRL poses {poses [.R,.R,.L,.R,.R,.L] [93, 111, 1000]}"
#eval IO.println s!"slow word poses {poses [.L,.L,.R,.R,.R,.L,.R,.L,.R,.R,.R,.R,.R,.R,.R] [506, 544, 2000]}"
