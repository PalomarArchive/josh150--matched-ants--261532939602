module

public import MatchedAnts.Return
public import MatchedAnts.Escape
public import MatchedAnts.Words
public import MatchedAnts.Torus

@[expose] public section
set_option autoImplicit false

/-! The results assembled from the plane theorems, the word arithmetic and the torus laws. -/
namespace MatchedAnts
open Turn Dir

theorem even_F {m n : ℕ} (h : Admissible m n) : Even (leftsBefore (F m n) n) := by
  have := h.1; have := h.2.2
  rw [lefts_F h n le_rfl, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]
  exact even_two_mul m

theorem even_G {m n : ℕ} (h : Admissible m n) : Even (leftsBefore (G m n) n) := by
  have := h.2.2
  rw [lefts_G n le_rfl, Nat.min_eq_right (by omega)]
  exact even_two_mul m

/-! ### The laws on a torus -/
section Laws
variable {a b m n : ℕ} [NeZero n]

/-- States in the sector with a given visible history. -/
def event (w : Fin n → Turn) (T : ℕ) (x : Fin (T+1) → Visible a b) :
    Set (State (ZMod a) (ZMod b) n) :=
  {s | s ∈ sector w ∧ ∀ i : Fin (T+1), visible w (run w i s) = x i}

omit [NeZero n] in
theorem sector_ncard (h : Admissible m n) :
    (sector (F m n) : Set (State (ZMod a) (ZMod b) n)).ncard =
      (sector (G m n) : Set (State (ZMod a) (ZMod b) n)).ncard := by
  have e : (sector (G m n) : Set (State (ZMod a) (ZMod b) n)) =
      relabel (sigma m n h) '' sector (F m n) := by
    ext s
    constructor
    · intro hs
      refine ⟨(relabel (sigma m n h)).symm s, ?_, Equiv.apply_symm_apply _ _⟩
      rw [← sector_relabel (sigma_marked h), Equiv.apply_symm_apply]; exact hs
    · rintro ⟨s, hs, rfl⟩
      exact (sector_relabel (sigma_marked h) s).mpr hs
  rw [e, Set.ncard_image_of_injective _ (relabel (sigma m n h)).injective]

variable [Nontrivial (ZMod a)] [Nontrivial (ZMod b)]

theorem law_four (h : Admissible m n) : law a b (F m n) 4 = law a b (G m n) 4 := by
  funext x
  have e : event (G m n) 4 x = relabel (sigma m n h) '' event (F m n) 4 x := by
    ext s
    constructor
    · rintro ⟨hs, hx⟩
      refine ⟨(relabel (sigma m n h)).symm s, ⟨?_, fun i => ?_⟩, Equiv.apply_symm_apply _ _⟩
      · rw [← sector_relabel (sigma_marked h), Equiv.apply_symm_apply]; exact hs
      · rw [four (even_F h) (even_G h) (sigma_letter h) (sigma_marked h) _ _ (by omega),
          Equiv.apply_symm_apply]
        exact hx i
    · rintro ⟨s, ⟨hs, hx⟩, rfl⟩
      refine ⟨(sector_relabel (sigma_marked h) s).mpr hs, fun i => ?_⟩
      rw [← four (even_F h) (even_G h) (sigma_letter h) (sigma_marked h) _ _ (by omega)]
      exact hx i
  change ((event (F m n) 4 x).ncard : ℚ) / _ = ((event (G m n) 4 x).ncard : ℚ) / _
  rw [e, Set.ncard_image_of_injective _ (relabel (sigma m n h)).injective, sector_ncard h]

/-- Home phase 2, an R followed by L in F, and the last R everywhere else. -/
def probe (m n : ℕ) (h : Admissible m n) : State (ZMod a) (ZMod b) n where
  phase p := if p = (0,0) then ⟨2, by have := h.1; have := h.2.2; omega⟩
    else ⟨n-1, by have := h.1; have := h.2.2; omega⟩
  pose := home

omit [Nontrivial (ZMod a)] [Nontrivial (ZMod b)] [NeZero n] in
theorem probe_letter (h : Admissible m n) (p : Site a b) :
    F m n ((probe m n h : State (ZMod a) (ZMod b) n).phase p) = R := by
  have := h.1; have := h.2.2
  rw [F_apply h]
  apply ite_eq_left
  simp only [probe]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (by change 2*m+2 ≤ n-1; omega))

omit [Nontrivial (ZMod a)] [Nontrivial (ZMod b)] [NeZero n] in
theorem probe_mem (h : Admissible m n) :
    (probe m n h : State (ZMod a) (ZMod b) n) ∈ sector (F m n) := by
  apply unmarked_mem rfl
  intro p
  have := h.1; have := h.2.2
  rw [marked_F h, decide_eq_false_iff_not]
  simp only [probe]
  split_ifs <;> simp only <;> omega

/-- Reading R at the first four fresh sites brings the ant back to its starting pose. -/
theorem four_back (w : Fin n → Turn) (s : State (ZMod a) (ZMod b) n)
    (h : ∀ i ≤ 3, w (s.phase (run w i s).pose.site) = R) : (run w 4 s).pose = s.pose := by
  have st : ∀ i ≤ 3, (run w (i+1) s).pose = (run w i s).pose.move R := by
    intro i hi
    rw [run_pose, phase_fresh w s hi, h i hi]
  rw [st 3 (by omega), st 2 (by omega), st 1 (by omega), st 0 (by omega)]
  exact four_rights _

theorem probe_four (h : Admissible m n) :
    (run (F m n) 4 (probe m n h : State (ZMod a) (ZMod b) n)).pose = home :=
  four_back _ _ fun _ _ => probe_letter h _

theorem probe_fifth (h : Admissible m n) :
    let s := run (F m n) 4 (probe m n h : State (ZMod a) (ZMod b) n)
    F m n (s.phase s.pose.site) = L := by
  intro s
  have := h.1; have := h.2.2
  have e := phase_four (F m n) (probe m n h : State (ZMod a) (ZMod b) n)
    (by rw [probe_four h]; rfl)
  change F m n (s.phase s.pose.site) = L
  rw [e, F_apply h, succ_val]
  have v : ((probe m n h : State (ZMod a) (ZMod b) n).phase
      (probe m n h : State (ZMod a) (ZMod b) n).pose.site).val = 2 := by
    simp [probe, home, Pose.site]
  rw [v, ite_eq_right (by omega : ¬ 2+1 = n), ite_eq_right (by omega)]

/-- The visible history of the probe. -/
def probeHistory (m n : ℕ) [NeZero n] (h : Admissible m n) (i : Fin (5+1)) : Visible a b :=
  visible (F m n) (run (F m n) i (probe m n h))

/-- In G this history forces the home phase to be the last one. -/
theorem last_phase (h : Admissible m n) {s : State (ZMod a) (ZMod b) n}
    (hs : s ∈ event (G m n) 5 (probeHistory m n h)) :
    s.pose = home ∧ (s.phase (0,0)).val = n-1 ∧
      G m n ((run (G m n) 4 s).phase (run (G m n) 4 s).pose.site) = L := by
  have := h.2.2
  obtain ⟨_, hx⟩ := hs
  have ps : ∀ i ≤ 5, (run (G m n) i s).pose = (run (F m n) i (probe m n h)).pose :=
    fun i hi => visible_pose (hx ⟨i, by omega⟩)
  have p0 : s.pose = home := ps 0 (by omega)
  have p4 : (run (G m n) 4 s).pose = home := by rw [ps 4 (by omega), probe_four h]
  have l0 : G m n (s.phase (0,0)) = R := by
    have k := ps 1 (by omega)
    rw [run_pose (G m n) 0 s, run_pose (F m n) 0, ps 0 (by omega)] at k
    have e := move_turn k
    change G m n (s.phase (probe m n h : State (ZMod a) (ZMod b) n).pose.site) =
      F m n ((probe m n h : State (ZMod a) (ZMod b) n).phase _) at e
    rw [probe_letter h] at e
    exact e
  have l4 : G m n ((run (G m n) 4 s).phase (run (G m n) 4 s).pose.site) = L := by
    have k := ps 5 (by omega)
    rw [run_pose (G m n) 4 s, run_pose (F m n) 4, ps 4 (by omega)] at k
    have e := move_turn k
    rw [probe_fifth h] at e
    rw [ps 4 (by omega)]; exact e
  refine ⟨p0, ?_, l4⟩
  have e := phase_four (G m n) s (by rw [p4, p0])
  rw [e, p0] at l4
  change G m n (s.phase (0,0) + 1) = L at l4
  rw [G_apply, succ_val] at l4
  rw [G_apply] at l0
  have lt := (s.phase (0,0)).isLt
  by_contra c
  rw [ite_eq_right (by omega : ¬ (s.phase (0,0)).val + 1 = n)] at l4
  have a0 : 2*m ≤ (s.phase (0,0)).val := by
    by_contra d; rw [ite_eq_right d] at l0; exact absurd l0 (by decide)
  rw [ite_eq_left (by omega)] at l4
  exact absurd l4 (by decide)

theorem law_five [NeZero a] [NeZero b] (h : Admissible m n) :
    law a b (F m n) 5 ≠ law a b (G m n) 5 := by
  have h1 := h.1; have h3 := h.2.2
  set e := (relabel (sigma m n h) : State (ZMod a) (ZMod b) n ≃ _) with he
  set x : Fin (5+1) → Visible a b := probeHistory m n h with hxdef
  have mem : (probe m n h : State (ZMod a) (ZMod b) n) ∈ event (F m n) 5 x :=
    ⟨probe_mem h, fun _ => rfl⟩
  have sub : e.symm '' event (G m n) 5 x ⊆ event (F m n) 5 x := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨p0, last, l4⟩ := last_phase h hs
    obtain ⟨hsec, hx⟩ := hs
    have hfour : ∀ i ≤ 4, visible (F m n) (run (F m n) i (e.symm s)) =
        visible (G m n) (run (G m n) i s) := by
      intro i hi
      have k := four (even_F h) (even_G h) (sigma_letter h) (sigma_marked h) (e.symm s) i hi
      rw [← he, Equiv.apply_symm_apply] at k
      exact k
    refine ⟨?_, ?_⟩
    · rw [← sector_relabel (sigma_marked h), ← he, Equiv.apply_symm_apply]; exact hsec
    · intro i
      rw [← hx i]
      by_cases hi : i.val ≤ 4
      · exact hfour i hi
      · have i5 : i.val = 4+1 := by omega
        rw [i5, run_succ, run_succ]
        apply visible_step (even_F h) (even_G h) (hfour 4 le_rfl)
        rw [l4]
        have p4 : (run (G m n) 4 s).pose = home :=
          (visible_pose (hx ⟨4, by omega⟩)).trans (probe_four h)
        have q0 : (e.symm s).pose = home := p0
        have q4 : (run (F m n) 4 (e.symm s)).pose = home :=
          (visible_pose (hfour 4 le_rfl)).trans p4
        rw [phase_four (F m n) (e.symm s) (by rw [q4, q0]), q0]
        have v : ((e.symm s).phase (home : Pose (ZMod a) (ZMod b)).site).val = n-1 := by
          change toF m (s.phase (0,0)).val = n-1
          rw [last]
          have := @toF_spec m (n-1)
          omega
        rw [F_apply h, succ_val, v, ite_eq_left (by omega : n-1+1 = n), ite_eq_right (by omega)]
  have notin : (probe m n h : State (ZMod a) (ZMod b) n) ∉ e.symm '' event (G m n) 5 x := by
    rintro ⟨s, hs, hse⟩
    obtain ⟨_, last, _⟩ := last_phase h hs
    have v : toF m (s.phase (0,0)).val = 2 := by
      have k := congrArg (fun z : State (ZMod a) (ZMod b) n => (z.phase (0,0)).val) hse
      have r : ((probe m n h : State (ZMod a) (ZMod b) n).phase (0,0)).val = 2 := by
        simp [probe]
      exact k.trans r
    rw [last] at v
    have := @toF_spec m (n-1)
    omega
  have lt : (event (G m n) 5 x).ncard < (event (F m n) 5 x).ncard := by
    rw [← Set.ncard_image_of_injective (event (G m n) 5 x) e.symm.injective]
    exact Set.ncard_lt_ncard ⟨sub, fun k => notin (k mem)⟩ (Set.toFinite _)
  have pos : 0 < (sector (F m n) : Set (State (ZMod a) (ZMod b) n)).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, probe_mem h⟩
  intro eq
  have k := congrFun eq x
  change ((event (F m n) 5 x).ncard : ℚ) / _ = ((event (G m n) 5 x).ncard : ℚ) / _ at k
  rw [← sector_ncard h] at k
  have k' := (div_left_inj₀ (by exact_mod_cast pos.ne')).mp k
  have : (event (F m n) 5 x).ncard = (event (G m n) 5 x).ncard := by exact_mod_cast k'
  omega
end Laws

theorem words {m n : ℕ} (h : Admissible m n) :
    ((wordF m n).length = n ∧ Primitive (wordF m n) ∧ markCount (F m n) = m) ∧
    ((wordG m n).length = n ∧ Primitive (wordG m n) ∧ markCount (G m n) = m) :=
  ⟨⟨length_F h, primitive_F h, markCount_F h⟩,
   ⟨length_G h, primitive_G h, markCount_G (by have := h.2.2; omega)⟩⟩

theorem stationary {a b n : ℕ} [NeZero n] (w : Fin n → Turn) (hw : Even (leftsBefore w n))
    (ha : 4 ≤ a) (ha' : Even a) (hb : 4 ≤ b) (hb' : Even b) :
    (sector w : Set (State (ZMod a) (ZMod b) n)).Finite ∧
    (sector w : Set (State (ZMod a) (ZMod b) n)).Nonempty ∧
    Set.BijOn (step w) (sector w : Set (State (ZMod a) (ZMod b) n)) (sector w) := by
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  exact ⟨Set.toFinite _, ⟨blank, unmarked_mem rfl fun _ => marked_zero w⟩,
    sector_bijOn ha'.two_dvd hb'.two_dvd hw⟩

theorem laws {m n a b : ℕ} [NeZero n] (h : Admissible m n) (ha : 4 ≤ a) (hb : 4 ≤ b) :
    law a b (F m n) 4 = law a b (G m n) 4 ∧ law a b (F m n) 5 ≠ law a b (G m n) 5 := by
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  have : Fact (1 < a) := ⟨by omega⟩
  have : Fact (1 < b) := ⟨by omega⟩
  exact ⟨law_four h, law_five h⟩

theorem highway_F {m n : ℕ} [NeZero n] (h : Admissible m n) :
    HighwayFrom (F m n) 93 18 ⟨-1, 4, W⟩ (-1, 1) := by
  refine Escape.highway _ (by decide) (by decide) Escape.west_cert ?_ (by decide +kernel)
  intro k hk
  have e := Escape.prefix_reads (u := Escape.west) (l := wordF m n) rfl
    ⟨List.replicate (2*m-4) L ++ List.replicate (n-2*m-2) R, by
      simp [Escape.west, wordF]⟩ k hk
  rw [← e, Escape.cyclic, length_F h]; rfl

theorem returns_G {m n : ℕ} [NeZero n] (h : Admissible m n) : ReturnsForever (G m n) := by
  apply returns _ h.2.1
  intro i j hi hj
  rw [G_apply, G_apply]
  congr 1
  exact propext (by omega)

end MatchedAnts
