module

public import PrimeVariance.SharpTwists
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A smooth logarithmic cutoff with exact values at the integers -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.DensityProof
@[expose] public section

open MeasureTheory Mixed
open scoped Moebius
variable {X Y Z K T A B D M R L a b t x y u v τ β η δ ε θ ν : ℝ}
variable {s : ℂ} {g : ℝ → ℝ} {f : ℝ → ℂ}
variable {i j k l m n q : ℕ}

def edgeAt (j : ℕ) := Real.log ((j:ℝ)+1/2)

def edgeUp (X a t : ℝ) := Real.smoothTransition (8*X*(t-a))

def sharpCut (X : ℝ) (j : ℕ) (t : ℝ) := edgeUp X (edgeAt 1) t - edgeUp X (edgeAt j) t

def sharpTest (X : ℝ) (j : ℕ) (t : ℝ) : ℂ := ↑(Real.exp (t/2) * sharpCut X j t)

theorem edge_mono : Monotone edgeAt :=
  fun i j h => Real.log_le_log (by positivity) (by gcongr)

theorem edge_pos : 0 < edgeAt 1 := Real.log_pos (by norm_num)

theorem edge_left (hx : 0 ≤ X) (ht : t ≤ a) : edgeUp X a t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ht))

theorem edge_right (hx : 0 < X) (ht : a+1/(8*X) ≤ t) : edgeUp X a t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity : 0 < 8*X)).mp (by linarith)

theorem lower_log_diff (ha : 0 < a) (hb : 0 < b) :
    (b-a)/b ≤ Real.log b - Real.log a := by
  have hh := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne',inv_div] at hh
  exact le_trans (le_of_eq (by field_simp : (b-a)/b = 1-a/b)) hh

theorem edge_next (hx : 1 ≤ X) (hj : (j:ℝ) ≤ 2*X) :
    edgeAt j + 1/(8*X) ≤ Real.log ((j:ℝ)+1) := by
  have ha : 0 < (j:ℝ)+1/2 := by positivity
  have hb : 0 < (j:ℝ)+1 := by positivity
  rw [edgeAt,← le_sub_iff_add_le']
  refine le_trans ?_ (lower_log_diff ha hb)
  rw [div_le_div_iff₀ (by positivity) hb]
  linarith

theorem edge_sample (hx : 1 ≤ X) (hj : (j:ℝ) ≤ 2*X) (hn : 0 < n) :
    edgeUp X (edgeAt j) (Real.log n) = if j < n then 1 else 0 := by
  split
  · rename_i h
    apply edge_right (by linarith)
    exact (edge_next hx hj).trans (Real.log_le_log (by positivity)
      (by exact_mod_cast h : (j:ℝ)+1 ≤ n))
  · rename_i h
    apply edge_left (by linarith)
    exact Real.log_le_log (by positivity) ((Nat.cast_le.mpr (le_of_not_gt h)).trans
      (le_add_of_nonneg_right (by norm_num)))

theorem sharp_sample (hx : 1 ≤ X) (hj : (j:ℝ) ≤ 2*X) (hn : 2 ≤ n) :
    sharpCut X j (Real.log n) = if n ≤ j then 1 else 0 := by
  have hp : 0 < n := by omega
  rw [sharpCut,edge_sample hx (by push_cast; linarith) hp,edge_sample hx hj hp,
    ite_eq_left (by omega : 1 < n)]
  by_cases h : j < n
  · simp [h,not_le.mpr h]
  · simp [h,le_of_not_gt h]

theorem sharp_bound (X : ℝ) (j : ℕ) (t : ℝ) : |sharpCut X j t| ≤ 1 := by
  have hh (a : ℝ) : 0 ≤ edgeUp X a t ∧ edgeUp X a t ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  unfold sharpCut
  rw [abs_le]
  constructor <;> linarith [(hh (edgeAt 1)).1,(hh (edgeAt 1)).2,(hh (edgeAt j)).1,(hh (edgeAt j)).2]

theorem sharp_vanish (hx : 0 ≤ X) (hj : 1 ≤ j) (ht : t ≤ 0) : sharpCut X j t = 0 := by
  have he := ht.trans edge_pos.le
  rw [sharpCut,edge_left hx he,edge_left hx (he.trans (edge_mono hj)),sub_zero]

theorem sharp_right (hx : 1 ≤ X) (hj : (j:ℝ) ≤ 2*X) (ht : Real.log (4*X) ≤ t) :
    edgeUp X (edgeAt j) t = 1 :=
  edge_right (by linarith) ((edge_next hx hj).trans
    ((Real.log_le_log (by positivity) (by linarith : (j:ℝ)+1 ≤ 4*X)).trans ht))

theorem sharp_support (hx : 1 ≤ X) (hj : 1 ≤ j) (hu : (j:ℝ) ≤ 2*X) :
    Function.support (sharpCut X j) ⊆ Set.Icc 0 (Real.log (4*X)) := by
  intro t ht
  change sharpCut X j t ≠ 0 at ht
  refine ⟨le_of_not_gt fun h => ht (sharp_vanish (by linarith) hj h.le),le_of_not_gt fun h => ht ?_⟩
  rw [sharpCut,sharp_right hx (by push_cast; linarith) h.le,sharp_right hx hu h.le,sub_self]

theorem sharp_compact (hx : 1 ≤ X) (hj : 1 ≤ j) (hu : (j:ℝ) ≤ 2*X) :
    HasCompactSupport (sharpCut X j) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (sharp_support hx hj hu)

theorem sharpTest_compact (hx : 1 ≤ X) (hj : 1 ≤ j) (hu : (j:ℝ) ≤ 2*X) :
    HasCompactSupport (sharpTest X j) := by
  refine HasCompactSupport.of_support_subset_isCompact isCompact_Icc (Set.Subset.trans ?_
    (sharp_support hx hj hu))
  intro t ht h
  change sharpCut X j t = 0 at h
  apply ht
  simp [sharpTest,h]

theorem edge_smooth (X a : ℝ) : ContDiff ℝ 2 (edgeUp X a) := by
  exact (Real.smoothTransition.contDiff (n := 2)).comp
    (by fun_prop : ContDiff ℝ 2 (fun t => 8*X*(t-a)))

theorem sharp_smooth (X : ℝ) (j : ℕ) : ContDiff ℝ 2 (sharpCut X j) :=
  (edge_smooth X _).sub (edge_smooth X _)

theorem sharpTest_smooth (X : ℝ) (j : ℕ) : ContDiff ℝ 2 (sharpTest X j) := by
  exact Complex.ofRealCLM.contDiff.comp
    ((by fun_prop : ContDiff ℝ 2 (fun t : ℝ => Real.exp (t/2))).mul (sharp_smooth X j))
end
end PrimeVariance.DensityProof
