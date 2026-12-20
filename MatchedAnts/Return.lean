module

public import MatchedAnts.Plane
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Ring

@[expose] public section
set_option autoImplicit false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

/-! Infinite returns for words made of aligned equal pairs.

Planar separation is replaced by a parity potential. For a turn letter τ, `pot τ t v` counts
the earlier departures by τ from sites on the diagonal ray leaving the face v. At a time when
the ant is home, its parity jumps across exactly the sites in the second half of a ττ pair.
The frozen contour never crosses such a jump, and its two passages through such a site would
see opposite parities, so it uses at most one of them. -/
namespace MatchedAnts
open Turn Dir

def ind (p : Prop) [Decidable p] : ℕ := if p then 1 else 0

theorem ind_cases (p : Prop) [Decidable p] : (p ∧ ind p = 1) ∨ (¬p ∧ ind p = 0) := by
  by_cases h : p <;> simp [ind, h]

/-- The face left in place by a τ turn, and the one moved by it. -/
def face (τ : Turn) (q : Pose ℤ ℤ) : ℤ × ℤ :=
  match τ, q.dir with
  | L, N => (q.x-1, q.y)   | L, E => (q.x-1, q.y-1) | L, S => (q.x, q.y-1) | L, W => (q.x, q.y)
  | R, N => (q.x, q.y)     | R, E => (q.x-1, q.y)   | R, S => (q.x-1, q.y-1) | R, W => (q.x, q.y-1)

def other : Turn → Turn
  | L => R
  | R => L

theorem face_right (q : Pose ℤ ℤ) : face R q = q.rightFace := by
  rcases q with ⟨x, y, d⟩; cases d <;> rfl

/-- Vertical arrivals occur at even sites. -/
def Par (q : Pose ℤ ℤ) : Prop :=
  match q.dir with
  | N | S => (q.x + q.y) % 2 = 0
  | E | W => (q.x + q.y) % 2 = 1

/-- The colour class of the faces `face τ q`. -/
def Col (τ : Turn) (a b : ℤ) : Prop :=
  match τ with
  | L => (a + b) % 2 = 1
  | R => (a + b) % 2 = 0

theorem par_move {q : Pose ℤ ℤ} (h : Par q) (σ : Turn) : Par (q.move σ) := by
  rcases q with ⟨x, y, d⟩
  cases d <;> cases σ <;> simp only [Par, Pose.move, Dir.turn] at * <;> omega

theorem face_move (τ : Turn) (q : Pose ℤ ℤ) : face τ (q.move τ) = face τ q := by
  rcases q with ⟨x, y, d⟩
  cases d <;> cases τ <;> simp [face, Pose.move, Dir.turn]

def Ray (a b : ℤ) (p : ℤ × ℤ) : Prop := p.1 - a = p.2 - b ∧ a < p.1
def Strip (a b : ℤ) (p : ℤ × ℤ) : Prop := p.1 - a = p.2 - b + 1 ∧ a < p.1
instance (a b p) : Decidable (Ray a b p) := by unfold Ray; infer_instance
instance (a b p) : Decidable (Strip a b p) := by unfold Strip; infer_instance

section
variable (r : ℕ → Turn)

def letter (t : ℕ) : Turn := r ((rrun r t).cnt (rrun r t).pose.site)

/-- Departures by τ before time t from p. -/
def dep (τ : Turn) : ℕ → ℤ × ℤ → ℕ
  | 0, _ => 0
  | t+1, p => dep τ t p + ind (letter r t = τ ∧ (rrun r t).pose.site = p)

/-- Departures by τ before time t from the diagonal ray of the face (a,b). -/
def pot (τ : Turn) : ℕ → ℤ → ℤ → ℕ
  | 0, _, _ => 0
  | t+1, a, b => pot τ t a b + ind (letter r t = τ ∧ Ray a b (rrun r t).pose.site)

theorem rrun_pose (t : ℕ) : (rrun r (t+1)).pose = (rrun r t).pose.move (letter r t) := rfl

theorem par_run (t : ℕ) : Par (rrun r t).pose := by
  induction t with
  | zero => simp [rrun, home, Par]
  | succ t ih => rw [rrun_pose]; exact par_move ih _

theorem jump_main (τ : Turn) (t : ℕ) (a b : ℤ) :
    pot r τ t a b = pot r τ t (a+1) (b+1) + dep r τ t (a+1, b+1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [pot, dep, ih]
    have : ind (letter r t = τ ∧ Ray a b (rrun r t).pose.site) =
        ind (letter r t = τ ∧ Ray (a+1) (b+1) (rrun r t).pose.site) +
        ind (letter r t = τ ∧ (rrun r t).pose.site = (a+1, b+1)) := by
      generalize (rrun r t).pose.site = p
      rcases p with ⟨x, y⟩
      by_cases h : letter r t = τ <;> simp only [h, true_and, false_and, ind, Ray, Prod.mk.injEq]
      · split_ifs <;> omega
      · simp
    omega

theorem cross {q : Pose ℤ ℤ} (hq : Par q) (τ : Turn) {a b : ℤ} (hv : Col τ a b) :
    (ind (Ray a b q.site) + ind (Ray (a+1) (b-1) q.site) + ind (q.site = (a+1, b)) +
      ind (Strip a b (face (other τ) q)) +
      ind (Strip a b (face (other τ) (q.move τ)))) % 2 = 0 := by
  rcases q with ⟨x, y, d⟩
  have h1 := ind_cases (Ray a b (Pose.site ⟨x, y, d⟩))
  have h2 := ind_cases (Ray (a+1) (b-1) (Pose.site ⟨x, y, d⟩))
  have h3 := ind_cases (Pose.site ⟨x, y, d⟩ = (a+1, b))
  have h4 := ind_cases (Strip a b (face (other τ) ⟨x, y, d⟩))
  have h5 := ind_cases (Strip a b (face (other τ) (Pose.move ⟨x, y, d⟩ τ)))
  revert h1 h2 h3 h4 h5
  generalize ind (Ray a b (Pose.site ⟨x, y, d⟩)) = n1
  generalize ind (Ray (a+1) (b-1) (Pose.site ⟨x, y, d⟩)) = n2
  generalize ind (Pose.site ⟨x, y, d⟩ = (a+1, b)) = n3
  generalize ind (Strip a b (face (other τ) ⟨x, y, d⟩)) = n4
  generalize ind (Strip a b (face (other τ) (Pose.move ⟨x, y, d⟩ τ))) = n5
  cases d <;> cases τ <;>
    simp only [Par, Col, Pose.site, Ray, Strip, face, other, Pose.move, Dir.turn,
      Prod.mk.injEq] at hq hv ⊢ <;> intro h1 h2 h3 h4 h5 <;>
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5 <;> omega

theorem jump_anti (τ : Turn) (t : ℕ) {a b : ℤ} (hv : Col τ a b) :
    (pot r τ t a b + pot r τ t (a+1) (b-1) + dep r τ t (a+1, b) +
      ind (Strip a b (face (other τ) home)) +
      ind (Strip a b (face (other τ) (rrun r t).pose))) % 2 = 0 := by
  induction t with
  | zero =>
    have z : ∀ k : ℕ, (0+0+0+k+k) % 2 = 0 := by intro k; omega
    exact z _
  | succ t ih =>
    rw [rrun_pose]
    simp only [pot, dep]
    by_cases h : letter r t = τ
    · have c := cross (par_run r t) τ hv
      simp only [h, true_and]
      omega
    · have e : letter r t = other τ := by
        revert h; cases letter r t <;> cases τ <;> simp [other]
      have f : face (other τ) ((rrun r t).pose.move (letter r t)) =
          face (other τ) (rrun r t).pose := by rw [e, face_move]
      rw [f]
      simp only [h, false_and, ind, ite_false, Nat.add_zero] at ih ⊢
      exact ih

variable (pairs : ∀ k, k % 2 = 0 → r (k+1) = r k)
include pairs

/-- A site has odd τ parity exactly when it is in the second half of a ττ pair. -/
theorem dep_odd (τ : Turn) (t : ℕ) (p : ℤ × ℤ) :
    dep r τ t p % 2 = 1 ↔ (rrun r t).cnt p % 2 = 1 ∧ r ((rrun r t).cnt p) = τ := by
  induction t with
  | zero => simp [dep, rrun]
  | succ t ih =>
    by_cases h : (rrun r t).pose.site = p
    · have e : (rrun r (t+1)).cnt p = (rrun r t).cnt p + 1 := by
        subst h; simp [rrun, rstep]
      have l : letter r t = r ((rrun r t).cnt p) := by rw [← h]; rfl
      simp only [dep, h, and_true, l, e]
      rcases Nat.mod_two_eq_zero_or_one ((rrun r t).cnt p) with c | c
      · rw [pairs _ c]
        by_cases k : r ((rrun r t).cnt p) = τ <;> simp only [k, ind, and_true, and_false,
          ite_true, ite_false, iff_false] at ih ⊢ <;> omega
      · by_cases k : r ((rrun r t).cnt p) = τ <;> simp only [k, ind, and_true, and_false,
          ite_true, ite_false, iff_false] at ih ⊢
        · omega
        · constructor
          · omega
          · intro x; omega
    · have e : (rrun r (t+1)).cnt p = (rrun r t).cnt p := by
        simp only [rrun, rstep]; exact Function.update_of_ne (Ne.symm h) _ _
      simp only [dep, h, and_false, e, ind, ite_false, Nat.add_zero, ih]

omit pairs in
/-- At home both parity boundaries vanish, so the potential jumps exactly by `dep`. -/
theorem jump_home {T : ℕ} (hT : (rrun r T).pose = home) (τ : Turn) (x y : ℤ) :
    (pot r τ T (x-1) (y-1) + pot r τ T x y + dep r τ T (x,y)) % 2 = 0 ∧
    (Col τ (x-1) y → (pot r τ T (x-1) y + pot r τ T x (y-1) + dep r τ T (x,y)) % 2 = 0) := by
  constructor
  · have h := jump_main r τ T (x-1) (y-1)
    rw [show x-1+1 = x by ring, show y-1+1 = y by ring] at h
    omega
  · intro c
    have h := jump_anti r τ T c
    rw [hT, show x-1+1 = x by ring] at h
    omega

/-- The frozen rule at time T. -/
def frozen (T : ℕ) (q : Pose ℤ ℤ) : Pose ℤ ℤ := q.move (r ((rrun r T).cnt q.site))
def orb (T j : ℕ) : Pose ℤ ℤ := (frozen r T)^[j] home

omit pairs in
theorem orb_succ (T j : ℕ) : orb r T (j+1) = frozen r T (orb r T j) :=
  Function.iterate_succ_apply' _ _ _

omit pairs in
theorem par_orb (T j : ℕ) : Par (orb r T j) := by
  induction j with
  | zero => simp [orb, home, Par]
  | succ j ih => rw [orb_succ]; exact par_move ih _

/-- The potential is constant modulo two along the frozen contour. -/
theorem pot_frozen {T : ℕ} (hT : (rrun r T).pose = home) (τ : Turn) {q : Pose ℤ ℤ}
    (hq : Par q) :
    pot r τ T (face τ (frozen r T q)).1 (face τ (frozen r T q)).2 % 2 =
      pot r τ T (face τ q).1 (face τ q).2 % 2 := by
  by_cases h : r ((rrun r T).cnt q.site) = τ
  · simp only [frozen, h, face_move]
  · have d : dep r τ T q.site % 2 = 0 := by
      have := (not_congr (dep_odd r pairs τ T q.site)).mpr (fun k => h k.2)
      omega
    have e : r ((rrun r T).cnt q.site) = other τ := by
      revert h; cases r ((rrun r T).cnt q.site) <;> cases τ <;> simp [other]
    obtain ⟨j1, j2⟩ := jump_home r hT τ q.x q.y
    simp only [frozen, e]
    rcases q with ⟨x, y, dir⟩
    cases dir <;> cases τ <;>
      simp only [Par, Col, Pose.site, face, other, Pose.move, Dir.turn,
        add_sub_cancel_right] at * <;>
      first
        | omega
        | (have := j2 (by omega); omega)

theorem pot_orb {T : ℕ} (hT : (rrun r T).pose = home) (τ : Turn) (j : ℕ) :
    pot r τ T (face τ (orb r T j)).1 (face τ (orb r T j)).2 % 2 =
      pot r τ T (face τ home).1 (face τ home).2 % 2 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [orb_succ, pot_frozen r pairs hT τ (par_orb r T j), ih]

/-- A site met twice by the contour has even count. -/
theorem even_of_double {T i j : ℕ} (hT : (rrun r T).pose = home)
    (hs : (orb r T i).site = (orb r T j).site) (hne : orb r T i ≠ orb r T j) :
    (rrun r T).cnt (orb r T j).site % 2 = 0 := by
  by_contra h
  set τ := r ((rrun r T).cnt (orb r T j).site) with hτ
  have d : dep r τ T (orb r T j).site % 2 = 1 :=
    (dep_odd r pairs τ T _).mpr ⟨by omega, hτ.symm⟩
  have e : pot r τ T (face τ (orb r T i)).1 (face τ (orb r T i)).2 % 2 =
      pot r τ T (face τ (orb r T j)).1 (face τ (orb r T j)).2 % 2 := by
    rw [pot_orb r pairs hT, pot_orb r pairs hT]
  have pi := par_orb r T i
  have pj := par_orb r T j
  clear_value τ
  clear hτ h
  revert hs hne d e pi pj
  generalize orb r T i = p
  generalize orb r T j = q
  rcases p with ⟨x, y, dp⟩
  rcases q with ⟨x', y', dq⟩
  intro hs hne d e pi pj
  simp only [Pose.site, Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  obtain ⟨j1, j2⟩ := jump_home r hT τ x y
  cases dp <;> cases dq <;> first
    | exact absurd rfl hne
    | (simp only [Par] at pi pj; omega)
    | (cases τ <;> simp only [Par, Col, Pose.site, face] at * <;>
        first
          | omega
          | (have := j2 (by omega); omega))

/-- Until it first repeats, the frozen contour is the true path of the ant. -/
theorem follow {T : ℕ} (hT : (rrun r T).pose = home) (j : ℕ)
    (hd : ∀ i k, i < k → k < j → orb r T i ≠ orb r T k) :
    (rrun r (T+j)).pose = orb r T j ∧
    ∀ p, (rrun r (T+j)).cnt p = (rrun r T).cnt p +
      ((Finset.range j).filter fun i => (orb r T i).site = p).card := by
  induction j with
  | zero => exact ⟨hT, by simp⟩
  | succ j ih =>
    obtain ⟨hp, hc⟩ := ih (fun i k a b => hd i k a (by omega))
    have same : r ((rrun r (T+j)).cnt (orb r T j).site) =
        r ((rrun r T).cnt (orb r T j).site) := by
      rw [hc]
      set A := (Finset.range j).filter fun i => (orb r T i).site = (orb r T j).site with hA
      rcases Finset.eq_empty_or_nonempty A with h | ⟨i, hi⟩
      · simp [h]
      · have mem : ∀ k ∈ A, k < j ∧ (orb r T k).site = (orb r T j).site := by
          intro k hk; simpa [hA] using hk
        have one : A = {i} := by
          apply Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, _⟩
          intro k hk
          obtain ⟨i1, i2⟩ := mem i hi
          obtain ⟨k1, k2⟩ := mem k hk
          by_contra hik
          have n1 := hd i j i1 (by omega)
          have n2 := hd k j k1 (by omega)
          have n3 : orb r T i ≠ orb r T k := by
            rcases Nat.lt_or_gt_of_ne hik with a | a
            · exact (hd k i a (by omega)).symm
            · exact hd i k a (by omega)
          have p1 := par_orb r T i
          have p2 := par_orb r T j
          have p3 := par_orb r T k
          revert i2 k2 n1 n2 n3 p1 p2 p3
          generalize orb r T i = u
          generalize orb r T j = v
          generalize orb r T k = w
          rcases u with ⟨x, y, du⟩
          rcases v with ⟨x', y', dv⟩
          rcases w with ⟨x'', y'', dw⟩
          intro i2 k2
          simp only [Pose.site, Prod.mk.injEq] at i2 k2
          obtain ⟨rfl, rfl⟩ := i2
          obtain ⟨rfl, rfl⟩ := k2
          cases du <;> cases dv <;> cases dw <;> simp [Par] <;> omega
        obtain ⟨i1, i2⟩ := mem i hi
        rw [one, Finset.card_singleton]
        exact pairs _ (even_of_double r pairs hT i2 (hd i j i1 (by omega)))
    constructor
    · rw [← Nat.add_assoc, rrun_pose, orb_succ, letter, hp, same]; rfl
    · intro p
      rw [← Nat.add_assoc, Finset.range_add_one, Finset.filter_insert]
      simp only [rrun, rstep, hp]
      by_cases h : (orb r T j).site = p
      · subst h
        rw [Function.update_self, ite_eq_left rfl, Finset.card_insert_of_notMem (by simp), hc]
        omega
      · rw [Function.update_of_ne (Ne.symm h), ite_eq_right h, hc]

omit pairs in
theorem frozen_inj (T : ℕ) : Function.Injective (frozen r T) := by
  intro p q h
  have s : p.site = q.site := by
    rcases p with ⟨x, y, d⟩
    rcases q with ⟨x', y', d'⟩
    simp only [frozen] at h
    revert h
    generalize r ((rrun r T).cnt (Pose.site ⟨x, y, d⟩)) = u
    generalize r ((rrun r T).cnt (Pose.site ⟨x', y', d'⟩)) = v
    cases d <;> cases d' <;> cases u <;> cases v <;>
      simp [Pose.move, Dir.turn, Pose.site] <;> omega
  simp only [frozen, s] at h
  revert h s
  generalize r ((rrun r T).cnt q.site) = u
  rcases p with ⟨x, y, d⟩
  rcases q with ⟨x', y', d'⟩
  cases d <;> cases d' <;> cases u <;> simp [Pose.move, Dir.turn, Pose.site]

omit pairs in
theorem orb_add (T i j : ℕ) : orb r T (i+j) = (frozen r T)^[i] (orb r T j) :=
  Function.iterate_add_apply _ _ _ _

omit pairs in
/-- Only finitely many sites have been visited. -/
theorem support (t : ℕ) : {p | (rrun r t).cnt p ≠ 0}.Finite := by
  induction t with
  | zero => simp [rrun]
  | succ t ih =>
    apply (ih.insert (rrun r t).pose.site).subset
    intro p hp
    by_cases h : p = (rrun r t).pose.site
    · exact Or.inl h
    · right
      simpa [rrun, rstep, Function.update_of_ne h] using hp

omit pairs in
/-- Away from the visited sites the contour is a circle of four arcs, so it always closes. -/
theorem closes (T : ℕ) : ∃ J, 0 < J ∧ orb r T J = home := by
  by_contra hno
  have inj : Function.Injective (orb r T) := by
    have key : ∀ i d, orb r T i = orb r T (i+(d+1)) → False := by
      intro i d h
      rw [orb_add] at h
      exact hno ⟨d+1, by omega, ((frozen_inj r T).iterate i h).symm⟩
    intro i j h
    rcases Nat.lt_trichotomy i j with l | l | l
    · exact (key i (j-i-1) (by rw [show i+(j-i-1+1) = j by omega]; exact h)).elim
    · exact l
    · exact (key j (i-j-1) (by rw [show j+(i-j-1+1) = i by omega]; exact h.symm)).elim
  have fin : {j | (rrun r T).cnt (orb r T j).site ≠ 0}.Finite := by
    have big : {q : Pose ℤ ℤ | (rrun r T).cnt q.site ≠ 0}.Finite := by
      apply (((support r T).prod (Set.toFinite ({N, E, S, W} : Set Dir))).image
        (fun z => (⟨z.1.1, z.1.2, z.2⟩ : Pose ℤ ℤ))).subset
      rintro ⟨x, y, d⟩ h
      exact ⟨((x, y), d), ⟨h, by cases d <;> simp⟩, rfl⟩
    exact big.preimage inj.injOn
  obtain ⟨B, hB⟩ := fin.bddAbove
  have z : ∀ j, B < j → orb r T (j+1) = (orb r T j).move (r 0) := by
    intro j hj
    have : (rrun r T).cnt (orb r T j).site = 0 := by
      by_contra h
      exact absurd (hB h) (by omega)
    rw [orb_succ, frozen, this]
  have four : orb r T (B+1+4) = orb r T (B+1) := by
    rw [show B+1+4 = B+4+1 by omega, z _ (by omega), show B+4 = B+3+1 by omega, z _ (by omega),
      show B+3 = B+2+1 by omega, z _ (by omega), show B+2 = B+1+1 by omega, z _ (by omega)]
    generalize orb r T (B+1) = q
    rcases q with ⟨x, y, d⟩
    cases d <;> cases r 0 <;> simp [Pose.move, Dir.turn]
  have := inj four
  omega

/-- From one visit home the ant always makes another. -/
theorem again {T : ℕ} (hT : (rrun r T).pose = home) :
    ∃ J, 0 < J ∧ (rrun r (T+J)).pose = home := by
  classical
  have ex := closes r T
  obtain ⟨h0, h1⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex, h0, ?_⟩
  rw [(follow r pairs hT (Nat.find ex) ?_).1, h1]
  intro i k ik kJ h
  have e : orb r T (i+(k-i)) = (frozen r T)^[i] (orb r T (k-i)) := orb_add r T i (k-i)
  rw [show i+(k-i) = k by omega, ← h] at e
  have hh : home = orb r T (k-i) := (frozen_inj r T).iterate i e
  exact Nat.find_min ex (show k-i < Nat.find ex by omega) ⟨by omega, hh.symm⟩

/-- Every instruction stream made of aligned equal pairs brings the ant home infinitely often. -/
theorem infinitely_often (T : ℕ) : ∃ t, T < t ∧ (rrun r t).pose = home := by
  induction T with
  | zero =>
    obtain ⟨J, h, k⟩ := again r pairs (T := 0) rfl
    exact ⟨0+J, by omega, k⟩
  | succ T ih =>
    obtain ⟨t, h, k⟩ := ih
    obtain ⟨J, h', k'⟩ := again r pairs k
    exact ⟨t+J, by omega, k'⟩
end

/-- The same theorem for a cyclic program of even length. -/
theorem returns {n : ℕ} [NeZero n] (w : Fin n → Turn) (hn : Even n)
    (hw : ∀ i j : Fin n, i.val % 2 = 0 → j.val = i.val + 1 → w j = w i) :
    ReturnsForever w := by
  intro T
  have pairs : ∀ k, k % 2 = 0 → stream w (k+1) = stream w k := by
    intro k hk
    have pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    obtain ⟨c, rfl⟩ := hn
    have lt := Nat.mod_lt k pos
    have e1 : k % (c+c) % 2 = 0 := by
      rw [Nat.mod_mod_of_dvd _ ⟨c, by ring⟩]; exact hk
    have e2 : (k+1) % (c+c) = k % (c+c) + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (a := 1) (by omega), Nat.mod_eq_of_lt (by omega)]
    exact hw _ _ e1 e2
  obtain ⟨t, h, k⟩ := infinitely_often (stream w) pairs T
  exact ⟨t, h, by rw [blankPose_raw]; exact k⟩

end MatchedAnts
