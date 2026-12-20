module

public import MatchedAnts.Plane

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

/-! Highways from a finite certificate. If two fronts q moves apart agree on a forward
half-plane and the block stays inside it, the block repeats forever. -/
namespace MatchedAnts.Escape
open Turn Dir

abbrev Point := Int × Int
def shift (d p : Point) : Point := (p.1+d.1, p.2+d.2)
def back (d p : Point) : Point := (p.1-d.1, p.2-d.2)

def unit : Dir → Point
  | N => (0,-1)
  | E => (1,0)
  | S => (0,1)
  | W => (-1,0)

/-- `past` records all departures, newest first. -/
structure Hist where
  pos : Point
  dir : Dir
  past : List Point

/-- Equality of sites, written so the kernel reduces it to equality of number literals. -/
def same (p q : Point) : Bool := Int.beq' p.1 q.1 && Int.beq' p.2 q.2

theorem same_iff (p q : Point) : same p q = true ↔ p = q := by
  rw [same, Bool.and_eq_true, Int.beq'_eq, Int.beq'_eq, Prod.ext_iff]

/-- The number of departures from p in a recorded history. -/
def visits (p : Point) : List Point → Nat
  | [] => 0
  | a :: l => bif same p a then Nat.succ (visits p l) else visits p l

theorem visits_cons (p a : Point) (l : List Point) :
    visits p (a :: l) = if p = a then visits p l + 1 else visits p l := by
  by_cases h : p = a
  · rw [visits, (same_iff p a).mpr h, ite_eq_left h]; rfl
  · have e : same p a = false := Bool.eq_false_iff.mpr fun k => h ((same_iff p a).mp k)
    rw [visits, e, ite_eq_right h]; rfl

def hstep (r : Nat → Turn) (s : Hist) : Hist :=
  let h := s.dir.turn (r (visits s.pos s.past))
  ⟨shift (unit h) s.pos, h, s.pos :: s.past⟩

def hrun (r : Nat → Turn) : Nat → Hist
  | 0 => ⟨(0,0), N, []⟩
  | t+1 => hstep r (hrun r t)

def score (d p : Point) := p.1*d.1 + p.2*d.2

def Ahead (d : Point) (r : Int) (a b : Hist) : Prop :=
  b.pos = shift d a.pos ∧ b.dir = a.dir ∧
  ∀ p, r ≤ score d p → visits (shift d p) b.past = visits p a.past

theorem forward (d p : Point) : score d p ≤ score d (shift d p) := by
  have h1 := mul_self_nonneg d.1
  have h2 := mul_self_nonneg d.2
  simp only [score, shift, Int.add_mul]
  omega

theorem advance {d : Point} {r : Int} {a b : Hist}
    (w : Nat → Turn) (h : Ahead d r a b) (safe : r ≤ score d a.pos) :
    Ahead d r (hstep w a) (hstep w b) := by
  obtain ⟨pos, dir, c⟩ := h
  simp only [Ahead, hstep, pos, dir, c _ safe]
  refine ⟨?_, trivial, ?_⟩
  · apply Prod.ext <;> simp only [shift] <;> omega
  · intro p hp
    have inj : shift d p = shift d a.pos ↔ p = a.pos := by
      simp only [shift, Prod.ext_iff]
      omega
    simp only [visits_cons, inj, c p hp]

def checkFront (d : Point) (r : Int) (a b : Hist) : Bool :=
  decide (b.pos = shift d a.pos) && decide (b.dir = a.dir) &&
  (a.past ++ b.past.map (back d)).all fun p =>
    if r ≤ score d p then decide (visits (shift d p) b.past = visits p a.past)
    else true

/-- Besides the two fronts, every departure in the block is ahead of the threshold. -/
def checkBlock (w : Nat → Turn) (t q : Nat) (d : Point) (r : Int) : Bool :=
  checkFront d r (hrun w t) (hrun w (t+q)) &&
  ((hrun w (t+q)).past.take q).all (fun p => decide (r ≤ score d p))

/-- The last q recorded departures are the positions at times t, ..., t+q-1. -/
theorem recent (w : Nat → Turn) (t : Nat) {q j : Nat} (h : j < q) :
    (hrun w (t+j)).pos ∈ (hrun w (t+q)).past.take q := by
  induction q with
  | zero => omega
  | succ q ih =>
    change _ ∈ (hrun w (t+q)).pos :: (hrun w (t+q)).past.take q
    by_cases e : j = q
    · subst e; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by omega))

theorem absent {p : Point} {l : List Point} (h : p ∉ l) : visits p l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mem_cons, not_or] at h
    simp [visits_cons, h.1, ih h.2]

theorem front_sound {d : Point} {r : Int} {a b : Hist}
    (h : checkFront d r a b = true) : Ahead d r a b := by
  simp only [checkFront, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1.1, h.1.2, ?_⟩
  intro p hp
  by_cases mem : p ∈ a.past ++ b.past.map (back d)
  · simpa [hp] using h.2 p mem
  · simp only [List.mem_append, not_or] at mem
    have hn : shift d p ∉ b.past := by
      intro hb
      apply mem.2
      exact List.mem_map.mpr ⟨shift d p, hb, by simp [back, shift]⟩
    rw [absent hn, absent mem.1]

theorem perpetual {w : Nat → Turn} {t q : Nat} {d : Point} {r : Int}
    (hq : 0 < q) (ok : checkBlock w t q d r = true) (j : Nat) :
    Ahead d r (hrun w (t+j)) (hrun w (t+j+q)) ∧ r ≤ score d (hrun w (t+j)).pos := by
  obtain ⟨hf, hb⟩ := Bool.and_eq_true_iff.mp ok
  have base := front_sound hf
  have block : ∀ j, j < q → r ≤ score d (hrun w (t+j)).pos := by
    intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp hb _ (recent w t hj))
  induction j using Nat.strongRecOn with
  | ind j ih =>
    constructor
    · cases j with
      | zero => exact base
      | succ i =>
        have prev := ih i (by omega)
        rw [show t+i.succ+q = (t+i+q)+1 by omega]
        exact advance w prev.1 prev.2
    · by_cases small : j < q
      · exact block j small
      · have prev := ih (j-q) (by omega)
        rw [show t+j = t+(j-q)+q by omega, prev.1.1]
        exact Int.le_trans prev.2 (forward d _)

/-- The finite-history ant is the raw-count ant. -/
theorem bridge (r : Nat → Turn) (t : Nat) :
    (rrun r t).pose = ⟨(hrun r t).pos.1, (hrun r t).pos.2, (hrun r t).dir⟩ ∧
    ∀ p, (rrun r t).cnt p = visits p (hrun r t).past := by
  induction t with
  | zero => exact ⟨rfl, fun _ => rfl⟩
  | succ t ih =>
    obtain ⟨hp, hc⟩ := ih
    have site : (rrun r t).pose.site = (hrun r t).pos := by rw [hp]; rfl
    constructor
    · simp only [rrun, rstep, hrun, hstep, site, hc]
      rw [hp]
      simp only [Pose.move]
      cases (hrun r t).dir.turn (r (visits (hrun r t).pos (hrun r t).past)) <;>
        simp [unit, shift, sub_eq_add_neg]
    · intro p
      simp only [rrun, rstep, hrun, hstep, visits_cons, site]
      by_cases h : p = (hrun r t).pos
      · rw [h, Function.update_self, ite_eq_left rfl, hc]
      · rw [Function.update_of_ne h, ite_eq_right h, hc]

/-- Every count read along a recorded history is at most b. One pass suffices. -/
def readsWithin (b : Nat) : List Point → Bool
  | [] => true
  | a :: l => decide (visits a l ≤ b) && readsWithin b l

theorem readsWithin_sound (v : Nat → Turn) (b T : Nat)
    (h : readsWithin b (hrun v T).past = true) (s : Nat) (hs : s < T) :
    visits (hrun v s).pos (hrun v s).past ≤ b := by
  induction T with
  | zero => omega
  | succ T ih =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    by_cases e : s = T
    · subst e; exact of_decide_eq_true h1
    · exact ih h2 (by omega)

/-- A finite certificate. The last field bounds the counts read before the first repetition. -/
structure Certificate (v : Nat → Turn) (t q : Nat) (d : Point) (r : Int) (b : Nat) : Prop where
  block : checkBlock v t q d r = true
  early : readsWithin b (hrun v (t+q)).past = true

section
variable {v : Nat → Turn} {t q : Nat} {d : Point} {r : Int} {b : Nat}

/-- Every count ever read is within the certified bound. -/
theorem reads (hq : 0 < q) (c : Certificate v t q d r b) (s : Nat) :
    visits (hrun v s).pos (hrun v s).past ≤ b := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases h : s < t+q
    · exact readsWithin_sound v b _ c.early s h
    · obtain ⟨⟨p, _, k⟩, safe⟩ := perpetual hq c.block (s-q-t)
      rw [show t+(s-q-t)+q = s by omega] at p k
      rw [p, k _ safe]
      exact ih _ (by omega)

/-- A stream with the same letters up to the bound has the same timed path. -/
theorem agree (hq : 0 < q) (c : Certificate v t q d r b) (u : Nat → Turn)
    (hu : ∀ k ≤ b, u k = v k) (s : Nat) : hrun u s = hrun v s := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [hrun, ih, hstep, hu _ (reads hq c s)]

theorem far (hq : 0 < q) (c : Certificate v t q d r b) (hd : 0 < score d d) (j : Nat) :
    r + ((j/q : Nat) : Int) ≤ score d (hrun v (t+j)).pos := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h : j < q
    · have := (perpetual hq c.block j).2
      rw [Nat.div_eq_of_lt h]; simpa using this
    · have p := (perpetual hq c.block (j-q)).1.1
      have i := ih (j-q) (by omega)
      rw [show t+(j-q)+q = t+j by omega] at p
      have e : j/q = (j-q)/q + 1 := Nat.div_eq_sub_div hq (by omega)
      rw [p, e]
      have sum : score d (shift d (hrun v (t+(j-q))).pos) =
          score d (hrun v (t+(j-q))).pos + score d d := by
        simp only [score, shift, Int.add_mul]; omega
      rw [sum]
      push_cast
      omega

/-- A certificate gives a highway for every program whose stream agrees up to the bound. -/
theorem highway {n : Nat} [NeZero n] (w : Fin n → Turn) (hq : 0 < q) (hd : 0 < score d d)
    (c : Certificate v t q d r b) (hw : ∀ k ≤ b, stream w k = v k) {p : Pose Int Int}
    (hp : (hrun v t).pos = p.site ∧ (hrun v t).dir = p.dir) : HighwayFrom w t q p d := by
  have e : ∀ s, blankPose w s = ⟨(hrun v s).pos.1, (hrun v s).pos.2, (hrun v s).dir⟩ := by
    intro s
    rw [blankPose_raw, (bridge _ s).1, agree hq c _ hw]
  refine ⟨?_, ?_, ?_⟩
  · rw [e, hp.1, hp.2]; rfl
  · intro s hs
    obtain ⟨k1, k2, _⟩ := (perpetual hq c.block (s-t)).1
    rw [show t+(s-t) = s by omega] at k1 k2
    rw [e, e, k1, k2]; rfl
  · intro B
    refine ⟨t + q*(B-r).toNat, ?_⟩
    intro s hs
    have f := far hq c hd (s-t)
    rw [show t+(s-t) = s by omega] at f
    have g : (B-r).toNat ≤ (s-t)/q := (Nat.le_div_iff_mul_le hq).mpr (by
      rw [Nat.mul_comm]; omega)
    rw [e]
    change B ≤ score d (hrun v s).pos
    omega
end

/-! ### Three certificates -/

def cyclic (l : List Turn) (k : Nat) : Turn := l.getD (k % l.length) L
def west : List Turn := [L,L,R,L,L,R]
def east : List Turn := [R,R,L,R,R,L]
def long : List Turn := [L,L,R,R,R,L,R,L,R,R,R,R,R,R,R]

theorem west_cert : Certificate (cyclic west) 93 18 (-1,1) 5 5 :=
  ⟨by decide +kernel, by decide +kernel⟩
theorem east_cert : Certificate (cyclic east) 93 18 (1,1) 5 5 :=
  ⟨by decide +kernel, by decide +kernel⟩
theorem long_cert : Certificate (cyclic long) 506 38 (1,-1) 16 17 :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- The stream of a program given by a list. -/
theorem stream_program (l : List Turn) [NeZero l.length] (k : Nat) :
    stream (program l.length l) k = cyclic l k := rfl

/-- The first six letters of a longer word decide the reads up to count five. -/
theorem prefix_reads {u l : List Turn} (hu : u.length = 6) (h : u <+: l) (k : Nat)
    (hk : k ≤ 5) : cyclic l k = cyclic u k := by
  obtain ⟨s, rfl⟩ := h
  have a : k % (u ++ s).length = k := Nat.mod_eq_of_lt (by simp; omega)
  have b : k % u.length = k := Nat.mod_eq_of_lt (by omega)
  rw [cyclic, cyclic, a, b]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : k < u.length)]

theorem west_highway (l : List Turn) [NeZero l.length] (h : west <+: l) :
    HighwayFrom (program l.length l) 93 18 ⟨-1, 4, W⟩ (-1,1) :=
  highway _ (by decide) (by decide) west_cert
    (fun k hk => (stream_program l k).trans (prefix_reads rfl h k hk)) (by decide +kernel)

theorem east_highway (l : List Turn) [NeZero l.length] (h : east <+: l) :
    HighwayFrom (program l.length l) 93 18 ⟨1, 4, E⟩ (1,1) :=
  highway _ (by decide) (by decide) east_cert
    (fun k hk => (stream_program l k).trans (prefix_reads rfl h k hk)) (by decide +kernel)

theorem long_highway : HighwayFrom (program 15 long) 506 38 ⟨7, -9, N⟩ (1,-1) :=
  highway _ (by decide) (by decide) long_cert (fun _ _ => rfl) (by decide +kernel)

end MatchedAnts.Escape
