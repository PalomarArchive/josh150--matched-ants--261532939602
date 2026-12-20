module

public import MatchedAnts.Defs

@[expose] public section
set_option autoImplicit false

/-! Prefix counts and the update of the mark bit. -/
namespace MatchedAnts
open Turn

theorem leftsBefore_zero {n : ℕ} (w : Fin n → Turn) : leftsBefore w 0 = 0 := by
  simp [leftsBefore]

theorem leftsBefore_succ {n : ℕ} (w : Fin n → Turn) (i : Fin n) :
    leftsBefore w (i.val+1) = leftsBefore w i.val + if w i = L then 1 else 0 := by
  unfold leftsBefore
  by_cases h : w i = L
  · have : (Finset.univ.filter fun j : Fin n => j.val < i.val+1 ∧ w j = L) =
        insert i (Finset.univ.filter fun j : Fin n => j.val < i.val ∧ w j = L) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨a, b⟩
        by_cases c : j = i
        · exact Or.inl c
        · exact Or.inr ⟨by have := Fin.val_ne_of_ne c; omega, b⟩
      · rintro (rfl | ⟨a, b⟩)
        · exact ⟨by omega, h⟩
        · exact ⟨by omega, b⟩
    rw [this, Finset.card_insert_of_notMem (by simp), ite_eq_left h]
  · simp only [h, ite_false, Nat.add_zero]
    refine congrArg Finset.card (Finset.ext fun j => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, b⟩
      have c : j ≠ i := by rintro rfl; exact h b
      exact ⟨by have := Fin.val_ne_of_ne c; omega, b⟩
    · rintro ⟨a, b⟩; exact ⟨by omega, b⟩

theorem succ_val {n : ℕ} [NeZero n] (i : Fin n) :
    (i+1).val = if i.val+1 = n then 0 else i.val+1 := by
  have e : (i+1).val = (i.val+1) % n := by simp [Fin.val_add]
  rw [e]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by have := i.isLt; omega)

/-- With an even number of Ls the mark toggles exactly on L, also across the wrap. -/
theorem marked_succ {n : ℕ} [NeZero n] (w : Fin n → Turn) (hw : Even (leftsBefore w n))
    (i : Fin n) : marked w (i+1) = (marked w i ^^ decide (w i = L)) := by
  have e := leftsBefore_succ w i
  have k : (Odd (leftsBefore w (i+1).val) ↔ Odd (leftsBefore w (i.val+1))) := by
    rw [succ_val]
    split_ifs with h
    · rw [h, leftsBefore_zero, Nat.odd_iff, Nat.odd_iff]
      rw [Nat.even_iff] at hw; omega
    · rfl
  simp only [marked, k, e, Nat.odd_iff]
  by_cases c : w i = L
  · by_cases d : leftsBefore w i.val % 2 = 1
    · simp [c, d, Nat.add_mod]
    · have d' : leftsBefore w i.val % 2 = 0 := by omega
      simp [c, d', Nat.add_mod]
  · simp [c]

theorem marked_zero {n : ℕ} [NeZero n] (w : Fin n → Turn) : marked w 0 = false := by
  simp [marked, leftsBefore_zero]

end MatchedAnts
