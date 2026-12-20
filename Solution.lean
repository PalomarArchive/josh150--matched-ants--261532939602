module

public import MatchedAnts.Main

@[expose] public section
set_option autoImplicit false

/-! The five compared theorems. Their statements match Challenge.lean. -/
namespace MatchedAnts
open Turn Dir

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
  refine ⟨words h, ?_, highway_F h, returns_G h⟩
  intro a b ha ha' hb hb'
  refine ⟨?_, laws h ha hb⟩
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact stationary _ (even_F h) ha ha' hb hb'
  · exact stationary _ (even_G h) ha ha' hb hb'

/-- Every rational weight w strictly between zero and one is m/(n-m) for an allowed pair. -/
theorem every_weight (w : ℚ) (h0 : 0 < w) (h1 : w < 1) :
    ∃ m n : ℕ, Admissible m n ∧ w = (m : ℚ) / ((n : ℚ) - m) := by
  exact weights w h0 h1

/-- **Even pairs return.** If the length is even and letters 2i and 2i+1 always agree, the blank
ant returns to its starting position and heading infinitely often. -/
theorem paired_return {n : ℕ} [NeZero n] (w : Fin n → Turn) (hn : Even n)
    (hw : ∀ i j : Fin n, i.val % 2 = 0 → j.val = i.val + 1 → w j = w i) :
    ReturnsForever w := by
  exact returns w hn hw

/-- Every cyclic word starting LLRLLR, and every one starting with its mirror RRLRRL, has a
period 18 highway from time 93. The rest of the word is never read. -/
theorem prefix_highway (l : List Turn) [NeZero l.length] :
    ([L, L, R, L, L, R] <+: l →
      HighwayFrom (program l.length l) 93 18 ⟨-1, 4, W⟩ (-1, 1)) ∧
    ([R, R, L, R, R, L] <+: l →
      HighwayFrom (program l.length l) 93 18 ⟨1, 4, E⟩ (1, 1)) := by
  exact ⟨Escape.west_highway l, Escape.east_highway l⟩

/-- The 15-letter word LLRRRLRLRRRRRRR has a period 38 highway from time 506. -/
theorem slow_highway :
    HighwayFrom (program 15 [L, L, R, R, R, L, R, L, R, R, R, R, R, R, R])
      506 38 ⟨7, -9, N⟩ (1, -1) := by
  exact Escape.long_highway

end MatchedAnts
