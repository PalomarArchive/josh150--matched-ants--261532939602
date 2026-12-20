module

public import MatchedAnts.Plane
public import MatchedAnts.Marks
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Ring

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! Visible histories, fresh sites and stationarity of the charge sector on even tori. -/
namespace MatchedAnts
open Turn Dir

instance : Fintype Dir := ⟨{N, E, S, W}, by intro x; cases x <;> simp⟩

section General
variable {α β : Type} [CommRing α] [CommRing β] [Nontrivial α] [Nontrivial β]

omit [CommRing β] [Nontrivial β] in
theorem ne_sub_one (x : α) : x ≠ x - 1 := fun h => one_ne_zero (sub_eq_self.mp h.symm)

theorem site_ne_one (q : Pose α β) (t : Turn) : q.site ≠ (q.move t).site := by
  rcases q with ⟨x, y, d⟩
  cases d <;> cases t <;> simp [Pose.move, Dir.turn, Pose.site, ne_sub_one]

theorem site_ne_two (q : Pose α β) (t u : Turn) : q.site ≠ ((q.move t).move u).site := by
  rcases q with ⟨x, y, d⟩
  cases d <;> cases t <;> cases u <;> simp [Pose.move, Dir.turn, Pose.site, ne_sub_one]

theorem site_ne_three (q : Pose α β) (t u v : Turn) :
    q.site ≠ (((q.move t).move u).move v).site := by
  rcases q with ⟨x, y, d⟩
  cases d <;> cases t <;> cases u <;> cases v <;>
    simp [Pose.move, Dir.turn, Pose.site, ne_sub_one]

omit [Nontrivial α] [Nontrivial β] in
theorem four_rights (q : Pose α β) : (((q.move R).move R).move R).move R = q := by
  rcases q with ⟨x, y, d⟩
  cases d <;> simp [Pose.move, Dir.turn]

omit [Nontrivial α] [Nontrivial β] in
theorem move_turn {q : Pose α β} {t u : Turn} (h : q.move t = q.move u) : t = u := by
  have e := congrArg Pose.dir h
  rcases q with ⟨x, y, d⟩
  revert e
  cases d <;> cases t <;> cases u <;> simp [Pose.move, Dir.turn]

omit [Nontrivial α] [Nontrivial β] in
theorem move_back {p q : Pose α β} {t u : Turn} (h : p.move t = q.move u) :
    p.site = q.site := by
  rcases p with ⟨x, y, d⟩
  rcases q with ⟨x', y', d'⟩
  revert h
  cases d <;> cases d' <;> cases t <;> cases u <;> simp [Pose.move, Dir.turn, Pose.site]

omit [Nontrivial α] [Nontrivial β] in
theorem move_pose {p q : Pose α β} {t : Turn} (h : p.move t = q.move t) : p = q := by
  rcases p with ⟨x, y, d⟩
  rcases q with ⟨x', y', d'⟩
  revert h
  cases d <;> cases d' <;> cases t <;> simp [Pose.move, Dir.turn]

variable [DecidableEq α] [DecidableEq β] {n : ℕ} [NeZero n]

omit [Nontrivial α] [Nontrivial β] in
theorem run_pose (w : Fin n → Turn) (i : ℕ) (s : State α β n) :
    (run w (i+1) s).pose =
      (run w i s).pose.move (w ((run w i s).phase (run w i s).pose.site)) := by
  rw [run_succ]; rfl

omit [Nontrivial α] [Nontrivial β] in
theorem phase_run (w : Fin n → Turn) (s : State α β n) (p : α × β) (i : ℕ)
    (h : ∀ j < i, (run w j s).pose.site ≠ p) : (run w i s).phase p = s.phase p := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run_succ, step]
    simp only
    rw [Function.update_of_ne (h i (by omega)).symm, ih fun j hj => h j (by omega)]

/-- The first four departure sites are distinct. -/
theorem fresh (w : Fin n → Turn) (s : State α β n) {i j : ℕ} (hi : i ≤ 3) (hj : j < i) :
    (run w j s).pose.site ≠ (run w i s).pose.site := by
  have : i = j+1 ∨ i = j+2 ∨ i = j+3 := by omega
  rcases this with rfl | rfl | rfl
  · rw [run_pose]; exact site_ne_one _ _
  · rw [run_pose, run_pose]; exact site_ne_two _ _ _
  · rw [run_pose, run_pose, run_pose]; exact site_ne_three _ _ _ _

theorem phase_fresh (w : Fin n → Turn) (s : State α β n) {i : ℕ} (hi : i ≤ 3) :
    (run w i s).phase (run w i s).pose.site = s.phase (run w i s).pose.site :=
  phase_run w s _ i fun _ hj => fresh w s hi hj

/-- If the fifth departure is from the first site, it reads the next phase there. -/
theorem phase_four (w : Fin n → Turn) (s : State α β n)
    (h : (run w 4 s).pose.site = s.pose.site) :
    (run w 4 s).phase (run w 4 s).pose.site = s.phase s.pose.site + 1 := by
  rw [h]
  have e : run w 4 s = run w 3 (step w s) := Function.iterate_succ_apply _ _ _
  rw [e, phase_run w (step w s) s.pose.site 3]
  · simp [step]
  · intro j hj
    have e' : run w j (step w s) = run w (j+1) s := (Function.iterate_succ_apply _ _ _).symm
    rw [e']
    exact (fresh w s (i := j+1) (j := 0) (by omega) (by omega)).symm

omit [Nontrivial α] [Nontrivial β] in
theorem step_injective (w : Fin n → Turn) :
    Function.Injective (step w : State α β n → State α β n) := by
  rintro ⟨f, p⟩ ⟨g, q⟩ h
  simp only [step, State.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hs := move_back h2
  have hf : f = g := by
    funext z
    have k := congrFun h1 z
    by_cases c : z = q.site
    · subst c
      rw [hs, Function.update_self, Function.update_self] at k
      exact add_right_cancel k
    · rwa [Function.update_of_ne (by rw [hs]; exact c), Function.update_of_ne c] at k
  subst hf
  rw [hs] at h2
  rw [move_pose h2]
end General

section Torus
variable {a b n : ℕ} [NeZero n]

instance [NeZero a] [NeZero b] : Finite (State (ZMod a) (ZMod b) n) :=
  Finite.of_injective (fun s => (s.phase, s.pose.x, s.pose.y, s.pose.dir)) (by
    rintro ⟨f, ⟨x, y, d⟩⟩ ⟨f', ⟨x', y', d'⟩⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl)

omit [NeZero n] in
theorem visible_pose {w w' : Fin n → Turn} {s s' : State (ZMod a) (ZMod b) n}
    (h : visible w s = visible w' s') : s.pose = s'.pose := by
  simp only [visible, Prod.mk.injEq] at h
  obtain ⟨_, h1, h2⟩ := h
  rcases s with ⟨f, ⟨x, y, d⟩⟩
  rcases s' with ⟨f', ⟨x', y', d'⟩⟩
  simp only at h2
  subst h2
  revert h1
  cases d <;> simp [Pose.rightFace]

theorem marks_step (w : Fin n → Turn) (hw : Even (leftsBefore w n))
    (s : State (ZMod a) (ZMod b) n) (p : Site a b) :
    marked w ((step w s).phase p) =
      (marked w (s.phase p) ^^ (decide (w (s.phase s.pose.site) = L) && decide (p = s.pose.site))) := by
  by_cases h : p = s.pose.site
  · subst h; simp [step, marked_succ w hw]
  · simp [step, h]

/-- Equal visible states and equal letters give equal visible successors. -/
theorem visible_step {w w' : Fin n → Turn} (hw : Even (leftsBefore w n))
    (hw' : Even (leftsBefore w' n)) {s s' : State (ZMod a) (ZMod b) n}
    (h : visible w s = visible w' s')
    (l : w (s.phase s.pose.site) = w' (s'.phase s'.pose.site)) :
    visible w (step w s) = visible w' (step w' s') := by
  have hp := visible_pose h
  have hm : ∀ p, marked w (s.phase p) = marked w' (s'.phase p) := by
    simp only [visible, Prod.mk.injEq] at h
    exact congrFun h.1
  have e : (step w s).pose = (step w' s').pose := by simp only [step, hp, ← l]
  simp only [visible, e, Prod.mk.injEq, and_true]
  funext p
  rw [marks_step w hw, marks_step w' hw', hm, l, hp]

/-! ### Relabelling -/

def relabel (σ : Fin n ≃ Fin n) : State (ZMod a) (ZMod b) n ≃ State (ZMod a) (ZMod b) n where
  toFun s := ⟨fun p => σ (s.phase p), s.pose⟩
  invFun s := ⟨fun p => σ.symm (s.phase p), s.pose⟩
  left_inv s := by simp
  right_inv s := by simp

variable {w w' : Fin n → Turn} {σ : Fin n ≃ Fin n}

omit [NeZero n] in
theorem visible_relabel (hm : ∀ i, marked w' (σ i) = marked w i)
    (s : State (ZMod a) (ZMod b) n) : visible w' (relabel σ s) = visible w s := by
  simp [visible, relabel, hm]

omit [NeZero n] in
theorem sector_relabel (hm : ∀ i, marked w' (σ i) = marked w i)
    (s : State (ZMod a) (ZMod b) n) : relabel σ s ∈ sector w' ↔ s ∈ sector w := by
  simp [sector, relabel, hm]

/-- Four moves read four fresh sites, so a label-preserving bijection preserves them. -/
theorem four [Nontrivial (ZMod a)] [Nontrivial (ZMod b)]
    (hw : Even (leftsBefore w n)) (hw' : Even (leftsBefore w' n))
    (hl : ∀ i, w' (σ i) = w i) (hm : ∀ i, marked w' (σ i) = marked w i)
    (s : State (ZMod a) (ZMod b) n) (i : ℕ) (hi : i ≤ 4) :
    visible w (run w i s) = visible w' (run w' i (relabel σ s)) := by
  induction i with
  | zero => exact (visible_relabel hm s).symm
  | succ i ih =>
    have v := ih (by omega)
    rw [run_succ, run_succ]
    apply visible_step hw hw' v
    rw [phase_fresh w s (by omega), phase_fresh w' _ (by omega), ← visible_pose v]
    exact (hl _).symm

/-! ### The charge is conserved -/

section Parity
variable [NeZero a] [NeZero b]

omit [NeZero n] in
theorem evenSite_iff (ha : 2 ∣ a) (hb : 2 ∣ b) (p : Site a b) :
    EvenSite p ↔ ZMod.castHom ha (ZMod 2) p.1 + ZMod.castHom hb (ZMod 2) p.2 = 0 := by
  rw [EvenSite, even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]
  push_cast
  simp only [ZMod.natCast_val, ZMod.castHom_apply]

omit [NeZero n] in
theorem even_x (ha : 2 ∣ a) (hb : 2 ∣ b) (x : ZMod a) (y : ZMod b) :
    EvenSite ((x+1, y) : Site a b) ↔ ¬ EvenSite ((x, y) : Site a b) := by
  rw [evenSite_iff ha hb, evenSite_iff ha hb]
  simp only [map_add, map_one]
  generalize ZMod.castHom ha (ZMod 2) x = u
  generalize ZMod.castHom hb (ZMod 2) y = v
  revert u v; decide

omit [NeZero n] in
theorem even_y (ha : 2 ∣ a) (hb : 2 ∣ b) (x : ZMod a) (y : ZMod b) :
    EvenSite ((x, y+1) : Site a b) ↔ ¬ EvenSite ((x, y) : Site a b) := by
  rw [evenSite_iff ha hb, evenSite_iff ha hb]
  simp only [map_add, map_one]
  generalize ZMod.castHom ha (ZMod 2) x = u
  generalize ZMod.castHom hb (ZMod 2) y = v
  revert u v; decide

omit [NeZero n] in
theorem arrival_move (ha : 2 ∣ a) (hb : 2 ∣ b) {q : Pose (ZMod a) (ZMod b)}
    (h : Arrival q) (t : Turn) : Arrival (q.move t) := by
  rcases q with ⟨x, y, d⟩
  have x1 := even_x ha hb x y
  have x2 := even_x ha hb (x-1) y
  have y1 := even_y ha hb x y
  have y2 := even_y ha hb x (y-1)
  rw [sub_add_cancel] at x2 y2
  revert h
  cases d <;> cases t <;> simp [Arrival, Pose.move, Dir.turn, Pose.site] <;> tauto

omit [NeZero n] [NeZero a] [NeZero b] in
theorem odd_degree (A : Site a b → Bool) (v : Site a b) :
    Odd (markDegree A v) ↔
      (A v ^^ A (v.1+1, v.2) ^^ A (v.1, v.2+1) ^^ A (v.1+1, v.2+1)) = true := by
  unfold markDegree
  generalize A v = p
  generalize A (v.1+1, v.2) = q
  generalize A (v.1, v.2+1) = r
  generalize A (v.1+1, v.2+1) = s
  cases p <;> cases q <;> cases r <;> cases s <;> decide

omit [NeZero n] in
/-- An L departure changes the degrees exactly at the old and the new right face. -/
theorem corners (ha : 2 ∣ a) (hb : 2 ∣ b) {q : Pose (ZMod a) (ZMod b)} (hq : Arrival q)
    {v : Site a b} (hv : EvenSite v) :
    (decide (v = q.site) ^^ decide ((v.1+1, v.2) = q.site) ^^ decide ((v.1, v.2+1) = q.site) ^^
      decide ((v.1+1, v.2+1) = q.site)) =
    (decide (v = q.rightFace) ^^ decide (v = (q.move L).rightFace)) := by
  rcases q with ⟨x, y, d⟩
  rcases v with ⟨p, r⟩
  have px := even_x ha hb p r
  have py := even_y ha hb p r
  have pxy := even_x ha hb p (r+1)
  have ex : ∀ (c d : ZMod a), c + 1 = d ↔ c = d - 1 := fun c d => eq_sub_iff_add_eq.symm
  have ey : ∀ (c d : ZMod b), c + 1 = d ↔ c = d - 1 := fun c d => eq_sub_iff_add_eq.symm
  by_cases e : EvenSite ((x, y) : Site a b)
  · have n1 : ((p+1, r) : Site a b) ≠ (x, y) := by
      intro h; rw [h] at px; exact (px.mp e) hv
    have n2 : ((p, r+1) : Site a b) ≠ (x, y) := by
      intro h; rw [h] at py; exact (py.mp e) hv
    simp only [ne_eq, Prod.mk.injEq, ex, ey] at n1 n2
    cases d <;> simp only [Arrival, Pose.site, e, iff_true, reduceCtorEq, or_false, false_or,
      or_self, or_true, true_or, not_true_eq_false] at hq <;>
      simp only [Pose.site, Pose.move, Dir.turn, Pose.rightFace, Prod.mk.injEq, ex, ey,
        add_sub_cancel_right, n1, n2, decide_false, Bool.xor_false, Bool.false_xor] <;>
      first | rfl | exact Bool.xor_comm _ _
  · have n1 : ((p, r) : Site a b) ≠ (x, y) := by
      intro h; rw [h] at hv; exact e hv
    have n2 : ((p+1, r+1) : Site a b) ≠ (x, y) := by
      intro h; rw [h] at pxy; exact e (pxy.mpr (fun k => (py.mp k) hv))
    simp only [ne_eq, Prod.mk.injEq, ex, ey] at n1 n2
    cases d <;> simp only [Arrival, Pose.site, e, iff_false, reduceCtorEq, or_false, false_or,
      or_self, or_true, true_or, not_true_eq_false] at hq <;>
      simp only [Pose.site, Pose.move, Dir.turn, Pose.rightFace, Prod.mk.injEq, ex, ey,
        add_sub_cancel_right, n1, n2, decide_false, Bool.xor_false, Bool.false_xor] <;>
      first | rfl | exact Bool.xor_comm _ _

omit [NeZero n] [NeZero a] [NeZero b] in
theorem rightFace_R (q : Pose (ZMod a) (ZMod b)) : (q.move R).rightFace = q.rightFace := by
  rcases q with ⟨x, y, d⟩
  cases d <;> simp [Pose.move, Dir.turn, Pose.rightFace]

omit [NeZero n] [NeZero a] [NeZero b] in
theorem flip_parity (P Q Q' : Prop) [Decidable Q] [Decidable Q'] (a1 a2 a3 a4 b1 b2 b3 b4 : Bool)
    (old : (a1 ^^ a2 ^^ a3 ^^ a4) = true ↔ ¬ (P ↔ Q))
    (c : (b1 ^^ b2 ^^ b3 ^^ b4) = (decide Q ^^ decide Q')) :
    ((a1 ^^ b1) ^^ (a2 ^^ b2) ^^ (a3 ^^ b3) ^^ (a4 ^^ b4)) = true ↔ ¬ (P ↔ Q') := by
  have e : ((a1 ^^ b1) ^^ (a2 ^^ b2) ^^ (a3 ^^ b3) ^^ (a4 ^^ b4)) =
      ((a1 ^^ a2 ^^ a3 ^^ a4) ^^ (b1 ^^ b2 ^^ b3 ^^ b4)) := by
    clear old c; revert a1 a2 a3 a4 b1 b2 b3 b4; decide
  rw [e, c]
  generalize (a1 ^^ a2 ^^ a3 ^^ a4) = u at old
  by_cases p : P <;> by_cases q : Q <;> by_cases q' : Q' <;> cases u <;> simp_all

theorem sector_step (ha : 2 ∣ a) (hb : 2 ∣ b) (hw : Even (leftsBefore w n))
    {s : State (ZMod a) (ZMod b) n} (hs : s ∈ sector w) : step w s ∈ sector w := by
  obtain ⟨h1, h2⟩ := hs
  refine ⟨arrival_move ha hb h1 _, ?_⟩
  intro v hv
  have old := h2 v hv
  rw [odd_degree] at old ⊢
  simp only [marks_step w hw]
  change _ ↔ ¬ (v = (0,0) ↔ v = (s.pose.move (w (s.phase s.pose.site))).rightFace)
  cases hl : w (s.phase s.pose.site) with
  | R =>
    rw [rightFace_R]
    simpa using old
  | L =>
    have c := corners ha hb h1 hv
    simp only [decide_true, Bool.true_and]
    revert old c
    generalize marked w (s.phase v) = a1
    generalize marked w (s.phase (v.1+1, v.2)) = a2
    generalize marked w (s.phase (v.1, v.2+1)) = a3
    generalize marked w (s.phase (v.1+1, v.2+1)) = a4
    generalize decide (v = s.pose.site) = b1
    generalize decide ((v.1+1, v.2) = s.pose.site) = b2
    generalize decide ((v.1, v.2+1) = s.pose.site) = b3
    generalize decide ((v.1+1, v.2+1) = s.pose.site) = b4
    intro old c
    exact flip_parity _ _ _ a1 a2 a3 a4 b1 b2 b3 b4 old c

/-- Uniform counting in the sector is stationary. -/
theorem sector_bijOn (ha : 2 ∣ a) (hb : 2 ∣ b) (hw : Even (leftsBefore w n)) :
    Set.BijOn (step w) (sector w : Set (State (ZMod a) (ZMod b) n)) (sector w) := by
  have sub : step w '' sector w ⊆ (sector w : Set (State (ZMod a) (ZMod b) n)) := by
    rintro _ ⟨s, hs, rfl⟩; exact sector_step ha hb hw hs
  have eq := Set.eq_of_subset_of_ncard_le sub
    (Set.ncard_image_of_injective _ (step_injective w)).ge (Set.toFinite _)
  exact ⟨fun s hs => sector_step ha hb hw hs, (step_injective w).injOn, eq.ge⟩

omit [NeZero n] [NeZero a] [NeZero b] in
/-- A state at home with no marks is in the sector. -/
theorem unmarked_mem {s : State (ZMod a) (ZMod b) n} (hp : s.pose = home)
    (hm : ∀ p, marked w (s.phase p) = false) : s ∈ sector w := by
  refine ⟨?_, ?_⟩
  · rw [hp]; simp [Arrival, home, EvenSite, Pose.site]
  · intro v _
    simp [hm, hp, markDegree, home, Pose.rightFace]
end Parity
end Torus
end MatchedAnts
