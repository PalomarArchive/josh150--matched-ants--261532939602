module

public import MatchedAnts.Marks
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section
set_option autoImplicit false

/-! Lengths, letters, marks, primitivity and the weight for the two words. -/
namespace MatchedAnts
open Turn

theorem getD_left {l k : List Turn} {i : ℕ} (h : i < l.length) :
    (l ++ k).getD i L = l.getD i L := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_right {l k : List Turn} {i : ℕ} (h : l.length ≤ i) :
    (l ++ k).getD i L = k.getD (i - l.length) L := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem getD_rep (t : Turn) (k i : ℕ) :
    (List.replicate k t).getD i L = if i < k then t else L := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl

theorem getD_get {l : List Turn} {i : ℕ} (h : i < l.length) : l.getD i L = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

theorem length_F {m n : ℕ} (h : Admissible m n) : (wordF m n).length = n := by
  obtain ⟨h1, _, h3⟩ := h
  simp only [wordF, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

theorem length_G {m n : ℕ} (h : Admissible m n) : (wordG m n).length = n := by
  obtain ⟨h1, _, h3⟩ := h
  simp only [wordG, List.length_append, List.length_replicate]
  omega

/-- Closed form of the letters of F. -/
theorem letter_F {m n k : ℕ} (h : Admissible m n) (hk : k < n) :
    (wordF m n).getD k L = if k = 2 ∨ k = 5 ∨ 2*m+2 ≤ k then R else L := by
  obtain ⟨h1, _, h3⟩ := h
  by_cases a : k < 6
  · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wordF] <;> omega
  · by_cases b : k < 2*m+2
    · rw [ite_eq_right (by omega)]
      rw [wordF, getD_left (by simp; omega),
        getD_right (by simp; omega)]
      rw [getD_rep, ite_self]
    · rw [ite_eq_left (by omega)]
      rw [wordF, getD_right (by simp; omega)]
      rw [getD_rep]
      simp; omega

/-- Closed form of the letters of G. -/
theorem letter_G {m n k : ℕ} (hk : k < n) :
    (wordG m n).getD k L = if 2*m ≤ k then R else L := by
  by_cases b : k < 2*m
  · rw [ite_eq_right (by omega), wordG, getD_left (by simpa using b)]
    rw [getD_rep, ite_self]
  · rw [ite_eq_left (by omega), wordG, getD_right (by simp; omega)]
    rw [getD_rep]
    simp; omega

theorem F_apply {m n : ℕ} (h : Admissible m n) (i : Fin n) :
    F m n i = if i.val = 2 ∨ i.val = 5 ∨ 2*m+2 ≤ i.val then R else L := letter_F h i.isLt

theorem G_apply {m n : ℕ} (i : Fin n) :
    G m n i = if 2*m ≤ i.val then R else L := letter_G i.isLt

/-! ### Marks -/

theorem lefts_F {m n : ℕ} (h : Admissible m n) (k : ℕ) (hk : k ≤ n) :
    leftsBefore (F m n) k =
      if k ≤ 2 then k else if k ≤ 5 then k-1 else if k ≤ 2*m+2 then k-2 else 2*m := by
  have hh := h
  obtain ⟨h1, _, h3⟩ := hh
  induction k with
  | zero => simp [leftsBefore_zero]
  | succ k ih =>
    have e := leftsBefore_succ (F m n) ⟨k, hk⟩
    simp only [F_apply h] at e
    rw [e, ih (by omega)]
    by_cases c : k = 2 ∨ k = 5 ∨ 2*m+2 ≤ k
    · simp only [c, ite_true, reduceCtorEq, ite_false]
      split_ifs <;> omega
    · simp only [c, ite_false, ite_true]
      split_ifs <;> omega

theorem lefts_G {m n : ℕ} (k : ℕ) (hk : k ≤ n) :
    leftsBefore (G m n) k = min k (2*m) := by
  induction k with
  | zero => simp [leftsBefore_zero]
  | succ k ih =>
    have e := leftsBefore_succ (G m n) ⟨k, hk⟩
    simp only [G_apply] at e
    rw [e, ih (by omega)]
    by_cases c : 2*m ≤ k
    · simp only [c, ite_true, reduceCtorEq, ite_false]; omega
    · simp only [c, ite_false, ite_true]; omega

theorem marked_G {m n : ℕ} (i : Fin n) :
    marked (G m n) i = decide (i.val < 2*m ∧ i.val % 2 = 1) := by
  rw [marked, lefts_G _ i.isLt.le, decide_eq_decide, Nat.odd_iff]
  omega

theorem marked_F {m n : ℕ} (h : Admissible m n) (i : Fin n) :
    marked (F m n) i = decide (i.val = 1 ∨ i.val = 4 ∨
      (6 ≤ i.val ∧ i.val < 2*m+2 ∧ i.val % 2 = 1)) := by
  rw [marked, lefts_F h _ i.isLt.le, decide_eq_decide, Nat.odd_iff]
  have := h.1
  split_ifs <;> omega

/-! ### The relabelling of phases -/

def toG (m i : ℕ) : ℕ :=
  if i ≤ 1 then i else if i = 2 then 2*m else if i ≤ 4 then i-1 else
  if i = 5 then 2*m+1 else if i < 2*m+2 then i-2 else i

def toF (m i : ℕ) : ℕ :=
  if i ≤ 1 then i else if i ≤ 3 then i+1 else if i < 2*m then i+2 else
  if i = 2*m then 2 else if i = 2*m+1 then 5 else i

theorem toG_spec {m i : ℕ} :
    (i ≤ 1 ∧ toG m i = i) ∨ (i = 2 ∧ toG m i = 2*m) ∨ (3 ≤ i ∧ i ≤ 4 ∧ toG m i = i-1) ∨
    (i = 5 ∧ toG m i = 2*m+1) ∨ (6 ≤ i ∧ i < 2*m+2 ∧ toG m i = i-2) ∨
    (6 ≤ i ∧ 2*m+2 ≤ i ∧ toG m i = i) := by
  unfold toG; split_ifs <;> omega

theorem toF_spec {m i : ℕ} :
    (i ≤ 1 ∧ toF m i = i) ∨ (2 ≤ i ∧ i ≤ 3 ∧ toF m i = i+1) ∨
    (4 ≤ i ∧ i < 2*m ∧ toF m i = i+2) ∨ (4 ≤ i ∧ i = 2*m ∧ toF m i = 2) ∨
    (4 ≤ i ∧ i = 2*m+1 ∧ toF m i = 5) ∨ (4 ≤ i ∧ 2*m+2 ≤ i ∧ toF m i = i) := by
  unfold toF; split_ifs <;> omega

/-- Sends each phase of F to one of G with the same letter and the same mark. -/
def sigma (m n : ℕ) (h : Admissible m n) : Fin n ≃ Fin n where
  toFun i := ⟨toG m i, by
    have := h.1; have := h.2.2; have := i.isLt; have := @toG_spec m i; omega⟩
  invFun i := ⟨toF m i, by
    have := h.1; have := h.2.2; have := i.isLt; have := @toF_spec m i; omega⟩
  left_inv i := by
    have := h.1
    have a := @toG_spec m i
    have b := @toF_spec m (toG m i)
    exact Fin.ext (by change toF m (toG m i) = i; omega)
  right_inv i := by
    have := h.1
    have a := @toF_spec m i
    have b := @toG_spec m (toF m i)
    exact Fin.ext (by change toG m (toF m i) = i; omega)

theorem sigma_val {m n : ℕ} (h : Admissible m n) (i : Fin n) :
    (sigma m n h i).val = toG m i := rfl

theorem sigma_letter {m n : ℕ} (h : Admissible m n) (i : Fin n) :
    G m n (sigma m n h i) = F m n i := by
  have := h.1
  have a := @toG_spec m i
  rw [G_apply, F_apply h, sigma_val]
  congr 1
  exact propext (by omega)

theorem sigma_marked {m n : ℕ} (h : Admissible m n) (i : Fin n) :
    marked (G m n) (sigma m n h i) = marked (F m n) i := by
  have := h.1
  have a := @toG_spec m i
  rw [marked_G, marked_F h, decide_eq_decide, sigma_val]
  omega

theorem markCount_G {m n : ℕ} (h : 2*m ≤ n) : markCount (G m n) = m := by
  have : (Finset.univ : Finset (Fin m)).card = markCount (G m n) := by
    refine Finset.card_bij (fun j _ => (⟨2*j.val+1, by omega⟩ : Fin n)) ?_ ?_ ?_
    · intro j _
      rw [Finset.mem_filter, marked_G, decide_eq_true_eq]
      exact ⟨Finset.mem_univ _, by change 2*j.val+1 < 2*m ∧ (2*j.val+1) % 2 = 1; omega⟩
    · intro i _ j _ e
      have : 2*i.val+1 = 2*j.val+1 := congrArg Fin.val e
      exact Fin.ext (by omega)
    · intro i hi
      rw [Finset.mem_filter, marked_G, decide_eq_true_eq] at hi
      exact ⟨⟨i.val/2, by omega⟩, Finset.mem_univ _,
        Fin.ext (by change 2*(i.val/2)+1 = i.val; omega)⟩
  rw [← this, Finset.card_univ, Fintype.card_fin]

theorem markCount_F {m n : ℕ} (h : Admissible m n) : markCount (F m n) = m := by
  refine Eq.trans (b := markCount (G m n)) ?_ (markCount_G (by have := h.2.2; omega))
  refine Finset.card_bij (fun i _ => sigma m n h i) ?_ ?_ ?_
  · intro i hi
    simpa [sigma_marked] using hi
  · intro i _ j _ e
    exact (sigma m n h).injective e
  · intro i hi
    refine ⟨(sigma m n h).symm i, ?_, by simp⟩
    have := sigma_marked h ((sigma m n h).symm i)
    simp only [Equiv.apply_symm_apply] at this
    simpa [← this] using hi

/-! ### Primitivity -/

/-- A power is fixed by rotation through the length of its base. -/
theorem power_rotate (u : List Turn) (k : ℕ) :
    ((List.replicate k u).flatten).rotate u.length = (List.replicate k u).flatten := by
  cases k with
  | zero => simp
  | succ k =>
    conv_lhs => rw [List.replicate_succ, List.flatten_cons, List.rotate_append_length_eq]
    rw [List.replicate_succ', List.flatten_append]
    simp

/-- A word containing the cyclic pattern RRL exactly once is primitive. -/
theorem primitive_of_pattern {l : List Turn} (hl : 3 ≤ l.length)
    (h0 : l.getD 0 L = L) (h1 : l.getD (l.length-1) L = R) (h2 : l.getD (l.length-2) L = R)
    (hu : ∀ d, 2 ≤ d → d < l.length →
      l.getD (d-2) L = R → l.getD (d-1) L = R → l.getD d L = R) : Primitive l := by
  refine ⟨by rintro rfl; simp at hl, ?_⟩
  intro u k e
  by_contra hk
  have len : k * u.length = l.length := by rw [← e]; simp
  have k2 : 2 ≤ k := by
    rcases k with _ | _ | k
    · simp at len; omega
    · exact absurd rfl hk
    · omega
  have dpos : 0 < u.length := by
    rcases Nat.eq_zero_or_pos u.length with a | a
    · rw [a] at len; omega
    · exact a
  have dlt : u.length < l.length := by nlinarith
  have rot : l.rotate u.length = l := by rw [← e]; exact power_rotate u k
  generalize u.length = d at dpos dlt rot
  have rd : ∀ i, i < l.length → l.getD ((i+d) % l.length) L = l.getD i L := by
    intro i hi
    have a : (l.rotate d).getD i L = l.getD i L := by rw [rot]
    rw [← a, getD_get (Nat.mod_lt _ (by omega)),
      getD_get (by simpa using hi), List.getElem_rotate]
  have r0 := rd 0 (by omega)
  have r1 := rd (l.length-1) (by omega)
  have r2 := rd (l.length-2) (by omega)
  rw [Nat.zero_add, Nat.mod_eq_of_lt dlt, h0] at r0
  rw [h1, show l.length-1+d = (d-1) + l.length by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)] at r1
  by_cases one : d = 1
  · subst one
    rw [show 1-1 = 0 by rfl, h0] at r1
    exact absurd r1 (by decide)
  · rw [h2, show l.length-2+d = (d-2) + l.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at r2
    rw [hu d (by omega) dlt r2 r1] at r0
    exact absurd r0 (by decide)

theorem primitive_F {m n : ℕ} (h : Admissible m n) : Primitive (wordF m n) := by
  have l := length_F h
  have := h.1; have := h.2.2
  apply primitive_of_pattern
  · omega
  · rw [letter_F h (by omega)]; simp
  · rw [l, letter_F h (by omega), ite_eq_left (by omega)]
  · rw [l, letter_F h (by omega), ite_eq_left (by omega)]
  · intro d h2 hd
    rw [l] at hd
    rw [letter_F h (by omega), letter_F h (by omega), letter_F h hd]
    intro a b
    simp only [ite_eq_left_iff, reduceCtorEq, imp_false, not_not] at a b ⊢
    omega

theorem primitive_G {m n : ℕ} (h : Admissible m n) : Primitive (wordG m n) := by
  have l := length_G h
  have := h.1; have := h.2.2
  apply primitive_of_pattern
  · omega
  · rw [letter_G (by omega), ite_eq_right (by omega)]
  · rw [l, letter_G (by omega), ite_eq_left (by omega)]
  · rw [l, letter_G (by omega), ite_eq_left (by omega)]
  · intro d h2 hd
    rw [l] at hd
    rw [letter_G (by omega), letter_G (by omega), letter_G hd]
    intro a b
    simp only [ite_eq_left_iff, reduceCtorEq, imp_false, not_not] at a b ⊢
    omega

/-! ### The weight -/

theorem weights (w : ℚ) (h0 : 0 < w) (h1 : w < 1) :
    ∃ m n : ℕ, Admissible m n ∧ w = (m : ℚ) / ((n : ℚ) - m) := by
  have hp : 0 < w.num := Rat.num_pos.mpr h0
  have hd : (0 : ℚ) < w.den := by exact_mod_cast w.den_pos
  have hw : (w.num : ℚ) / w.den = w := Rat.num_div_den w
  have hlt : w.num < w.den := by
    have : (w.num : ℚ) < w.den := by
      rw [← hw, div_lt_one hd] at h1; exact h1
    exact_mod_cast this
  obtain ⟨a, ha⟩ : ∃ a : ℕ, w.num = a := ⟨w.num.toNat, by omega⟩
  set b := w.den with hb
  have a0 : 0 < a := by omega
  have ab : a < b := by omega
  refine ⟨4*a, 4*(a+b), ⟨by omega, ⟨2*(a+b), by ring⟩, by omega⟩, ?_⟩
  rw [← hw, ha]
  push_cast
  have : (4*((a:ℚ)+b) - 4*a) = 4*b := by ring
  rw [this, mul_div_mul_left _ _ (by norm_num : (4:ℚ) ≠ 0)]

end MatchedAnts
