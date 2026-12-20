module

public import MatchedAnts.Defs

@[expose] public section
set_option autoImplicit false

/-! The plane ant with raw visit counts and an arbitrary instruction stream. -/
namespace MatchedAnts
open Turn Dir

structure Raw where
  cnt : ℤ × ℤ → ℕ
  pose : Pose ℤ ℤ

def rstep (r : ℕ → Turn) (s : Raw) : Raw where
  cnt := Function.update s.cnt s.pose.site (s.cnt s.pose.site + 1)
  pose := s.pose.move (r (s.cnt s.pose.site))

def rrun (r : ℕ → Turn) : ℕ → Raw
  | 0 => ⟨fun _ => 0, home⟩
  | t+1 => rstep r (rrun r t)

/-- The cyclic reading of a program. -/
def stream {n : ℕ} [NeZero n] (w : Fin n → Turn) (k : ℕ) : Turn := w (Fin.ofNat n k)

theorem run_succ {α β : Type} [CommRing α] [CommRing β] [DecidableEq α] [DecidableEq β]
    {n : ℕ} [NeZero n] (w : Fin n → Turn) (t : ℕ) (s : State α β n) :
    run w (t+1) s = step w (run w t s) := Function.iterate_succ_apply' _ _ _

/-- The cyclic grid ant is the raw-count ant with counts reduced modulo n. -/
theorem run_raw {n : ℕ} [NeZero n] (w : Fin n → Turn) (t : ℕ) :
    run w t (blank : State ℤ ℤ n) =
      ⟨fun p => Fin.ofNat n ((rrun (stream w) t).cnt p), (rrun (stream w) t).pose⟩ := by
  induction t with
  | zero => simp [run, rrun, blank]
  | succ t ih =>
    rw [run_succ, ih]
    simp only [step, rrun, rstep, stream, State.mk.injEq, and_true]
    funext p
    by_cases h : p = (rrun (stream w) t).pose.site
    · subst h
      simp only [Function.update_self]
      apply Fin.ext
      simp [Fin.val_add]
    · simp only [Function.update_of_ne h]

theorem pose_raw {n : ℕ} [NeZero n] (w : Fin n → Turn) (t : ℕ) :
    (run w t (blank : State ℤ ℤ n)).pose = (rrun (stream w) t).pose := by rw [run_raw]

theorem blankPose_raw {n : ℕ} [NeZero n] (w : Fin n → Turn) (t : ℕ) :
    blankPose w t = (rrun (stream w) t).pose := pose_raw w t

end MatchedAnts
