module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Field.Rat

@[expose] public section
set_option autoImplicit false

/-! Definitions. East is positive x and south is positive y.
A pose is recorded on arrival, before the turn at its site. -/

namespace MatchedAnts

/-- A quarter turn, left or right. -/
inductive Turn where
  | L | R
  deriving DecidableEq

/-- The four compass headings. -/
inductive Dir where
  | N | E | S | W
  deriving DecidableEq
open Turn Dir

/-- The heading after a quarter turn. -/
def Dir.turn : Dir → Turn → Dir
  | N, R | S, L => E
  | E, R | W, L => S
  | S, R | N, L => W
  | W, R | E, L => N

/-- The coordinates lie in ℤ on the plane and in `ZMod a`, `ZMod b` on a torus. -/
structure Pose (α β : Type) where
  x : α
  y : β
  dir : Dir
  deriving DecidableEq

section Motion
variable {α β : Type} [CommRing α] [CommRing β]

/-- The position of a pose. -/
def Pose.site (q : Pose α β) : α × β := (q.x, q.y)

/-- Turn, then advance one unit in the new heading. -/
def Pose.move (q : Pose α β) (t : Turn) : Pose α β :=
  match q.dir.turn t with
  | N => ⟨q.x, q.y - 1, N⟩
  | E => ⟨q.x + 1, q.y, E⟩
  | S => ⟨q.x, q.y + 1, S⟩
  | W => ⟨q.x - 1, q.y, W⟩

/-- Northwest corner of the unit square on the right of the incoming step. -/
def Pose.rightFace (q : Pose α β) : α × β :=
  match q.dir with
  | N => (q.x, q.y)
  | E => (q.x - 1, q.y)
  | S => (q.x - 1, q.y - 1)
  | W => (q.x, q.y - 1)

/-- The origin, entered heading north. -/
def home : Pose α β := ⟨0, 0, N⟩
end Motion

/-- A phase at every site, and the incoming pose. -/
structure State (α β : Type) (n : ℕ) where
  phase : α × β → Fin n
  pose : Pose α β

section Step
variable {α β : Type} [CommRing α] [CommRing β] [DecidableEq α] [DecidableEq β]
  {n : ℕ} [NeZero n]

/-- Read the letter at the current phase, advance that phase cyclically, turn and move. -/
def step (w : Fin n → Turn) (s : State α β n) : State α β n where
  phase := Function.update s.phase s.pose.site (s.phase s.pose.site + 1)
  pose := s.pose.move (w (s.phase s.pose.site))

/-- The state after t moves. -/
def run (w : Fin n → Turn) (t : ℕ) (s : State α β n) : State α β n := (step w)^[t] s

/-- Phase zero everywhere, at the origin, heading north. -/
def blank : State α β n := ⟨fun _ => 0, home⟩
end Step

/-! ### The two words -/

/-- LL R LL R L^(2m-4) R^(n-2m-2) -/
def wordF (m n : ℕ) : List Turn :=
  [L, L, R, L, L, R] ++ List.replicate (2*m-4) L ++ List.replicate (n-2*m-2) R

/-- L^(2m) R^(n-2m) -/
def wordG (m n : ℕ) : List Turn :=
  List.replicate (2*m) L ++ List.replicate (n-2*m) R

/-- The cyclic program whose letters are those of a list of length n. -/
def program (n : ℕ) (l : List Turn) (i : Fin n) : Turn := l.getD i L

/-- The escaping program. -/
def F (m n : ℕ) : Fin n → Turn := program n (wordF m n)
/-- The returning program. -/
def G (m n : ℕ) : Fin n → Turn := program n (wordG m n)

/-- The parameters of the family. -/
def Admissible (m n : ℕ) : Prop := 3 ≤ m ∧ Even n ∧ 2*m+4 ≤ n

/-- Not a power of a shorter word. -/
def Primitive (l : List Turn) : Prop :=
  l ≠ [] ∧ ∀ (u : List Turn) (k : ℕ), (List.replicate k u).flatten = l → k = 1

/-! ### Marks, the charge sector and visible laws -/

section Marks
variable {n : ℕ}

/-- The number of Ls strictly before position k. -/
def leftsBefore (w : Fin n → Turn) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin n => j.val < k ∧ w j = L).card

/-- A phase is marked when an odd number of Ls come strictly before it. -/
def marked (w : Fin n → Turn) (i : Fin n) : Bool := decide (Odd (leftsBefore w i))

/-- The number of marked phases. -/
def markCount (w : Fin n → Turn) : ℕ := (Finset.univ.filter fun i => marked w i = true).card
end Marks

section Torus
variable {a b n : ℕ}

/-- Sites of the a by b torus. -/
abbrev Site (a b : ℕ) := ZMod a × ZMod b

/-- The marks, the face on the right of the incoming step, and which of its corners the ant
occupies, given by the heading. -/
abbrev Visible (a b : ℕ) := (Site a b → Bool) × Site a b × Dir

/-- The visible part of a state. -/
def visible (w : Fin n → Turn) (s : State (ZMod a) (ZMod b) n) : Visible a b :=
  (fun p => marked w (s.phase p), s.pose.rightFace, s.pose.dir)

/-- Even coordinate sum. This is well defined on the torus when both sides are even. -/
def EvenSite (p : Site a b) : Prop := Even (p.1.val + p.2.val)

/-- Vertical arrivals occur exactly at sites with even coordinate sum. -/
def Arrival (q : Pose (ZMod a) (ZMod b)) : Prop :=
  (q.dir = N ∨ q.dir = S) ↔ EvenSite q.site

/-- Marked sites among the four corners of the face with northwest corner v. -/
def markDegree (A : Site a b → Bool) (v : Site a b) : ℕ :=
  (A v).toNat + (A (v.1+1, v.2)).toNat + (A (v.1, v.2+1)).toNat + (A (v.1+1, v.2+1)).toNat

/-- The single charge: on the even faces, the odd-degree set of the marks is
the symmetric difference of the home face and the current right face. -/
def Charge (A : Site a b → Bool) (h : Site a b) : Prop :=
  ∀ v : Site a b, EvenSite v → (Odd (markDegree A v) ↔ ¬ (v = (0,0) ↔ v = h))

/-- Only the arrival class and the single charge are fixed. -/
def sector (w : Fin n → Turn) : Set (State (ZMod a) (ZMod b) n) :=
  {s | Arrival s.pose ∧ Charge (fun p => marked w (s.phase p)) s.pose.rightFace}

/-- Probability of the visible history x₀,…,x_T under uniform counting in the sector. -/
noncomputable def law (a b : ℕ) [NeZero n] (w : Fin n → Turn) (T : ℕ)
    (x : Fin (T+1) → Visible a b) : ℚ :=
  ({s | s ∈ sector w ∧ ∀ i : Fin (T+1), visible w (run w i s) = x i} :
      Set (State (ZMod a) (ZMod b) n)).ncard /
    (sector w : Set (State (ZMod a) (ZMod b) n)).ncard
end Torus

/-! ### Plane behaviour -/

/-- The pose of the blank plane ant after t moves. -/
def blankPose {n : ℕ} [NeZero n] (w : Fin n → Turn) (t : ℕ) : Pose ℤ ℤ :=
  (run w t (blank : State ℤ ℤ n)).pose

/-- From blank the ant has pose p at time t. From then on, every q further moves translate
its position by d and keep its heading. Its coordinate in the direction d tends to infinity. -/
def HighwayFrom {n : ℕ} [NeZero n] (w : Fin n → Turn) (t q : ℕ) (p : Pose ℤ ℤ)
    (d : ℤ × ℤ) : Prop :=
  blankPose w t = p ∧
  (∀ s, t ≤ s → blankPose w (s+q) =
    ⟨(blankPose w s).x + d.1, (blankPose w s).y + d.2, (blankPose w s).dir⟩) ∧
  ∀ B : ℤ, ∃ T, ∀ s, T ≤ s → B ≤ (blankPose w s).x * d.1 + (blankPose w s).y * d.2

/-- The blank ant has its starting position and heading at arbitrarily late times.
The board need not be blank again. -/
def ReturnsForever {n : ℕ} [NeZero n] (w : Fin n → Turn) : Prop :=
  ∀ T, ∃ t, T < t ∧ blankPose w t = home

/-! ### The five compared statements -/

/-- **Matched statistics, opposite fates.** Let m ≥ 3 and let n ≥ 2m+4 be even. Both words are
primitive, have length n and have m marked phases. On every torus with even sides at least four,
each program permutes its finite nonempty charge sector. Under uniform counting there the two
laws of the visible history agree through four moves and differ at five. From a blank plane F travels forever
while G returns to its starting position and heading infinitely often. -/
theorem matched_pair (m n : ℕ) [NeZero n] (h : Admissible m n) :
    (((wordF m n).length = n ∧ Primitive (wordF m n) ∧ markCount (F m n) = m) ∧
      ((wordG m n).length = n ∧ Primitive (wordG m n) ∧ markCount (G m n) = m)) ∧
    (∀ a b : ℕ, 4 ≤ a → Even a → 4 ≤ b → Even b →
      (∀ w ∈ [F m n, G m n],
        (sector w : Set (State (ZMod a) (ZMod b) n)).Finite ∧
        (sector w : Set (State (ZMod a) (ZMod b) n)).Nonempty ∧
        Set.BijOn (step w) (sector w : Set (State (ZMod a) (ZMod b) n)) (sector w)) ∧
      law a b (F m n) 4 = law a b (G m n) 4 ∧
      law a b (F m n) 5 ≠ law a b (G m n) 5) ∧
    HighwayFrom (F m n) 93 18 ⟨-1, 4, W⟩ (-1, 1) ∧
    ReturnsForever (G m n) := by
  sorry

/-- Every rational weight w strictly between zero and one is m/(n-m) for an allowed pair. -/
theorem every_weight (w : ℚ) (h0 : 0 < w) (h1 : w < 1) :
    ∃ m n : ℕ, Admissible m n ∧ w = (m : ℚ) / ((n : ℚ) - m) := by
  sorry

/-- **Even pairs return.** If the length is even and letters 2i and 2i+1 always agree, the blank
ant returns to its starting position and heading infinitely often. -/
theorem paired_return {n : ℕ} [NeZero n] (w : Fin n → Turn) (hn : Even n)
    (hw : ∀ i j : Fin n, i.val % 2 = 0 → j.val = i.val + 1 → w j = w i) :
    ReturnsForever w := by
  sorry

/-- Every cyclic word starting LLRLLR, and every one starting with its mirror RRLRRL, has a
period 18 highway from time 93. The rest of the word is never read. -/
theorem prefix_highway (l : List Turn) [NeZero l.length] :
    ([L, L, R, L, L, R] <+: l →
      HighwayFrom (program l.length l) 93 18 ⟨-1, 4, W⟩ (-1, 1)) ∧
    ([R, R, L, R, R, L] <+: l →
      HighwayFrom (program l.length l) 93 18 ⟨1, 4, E⟩ (1, 1)) := by
  sorry

/-- The 15-letter word LLRRRLRLRRRRRRR has a period 38 highway from time 506. -/
theorem slow_highway :
    HighwayFrom (program 15 [L, L, R, R, R, L, R, L, R, R, R, R, R, R, R])
      506 38 ⟨7, -9, N⟩ (1, -1) := by
  sorry

end MatchedAnts
