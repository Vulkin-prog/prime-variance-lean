module

public import ProofNotes.SharpLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # First and second derivative bounds for a single transition -/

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

def step₁ := ∫ t : ℝ, ‖deriv Real.smoothTransition t‖
def step₂ := ∫ t : ℝ, ‖deriv (deriv Real.smoothTransition) t‖

theorem step₁_nn : 0 ≤ step₁ := integral_nonneg fun _ => norm_nonneg _
theorem step₂_nn : 0 ≤ step₂ := integral_nonneg fun _ => norm_nonneg _

theorem edge_deriv_compact (hx : 0 < X) (a : ℝ) : HasCompactSupport (deriv (edgeUp X a)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := a) (b := a+1/(8*X))) ?_
  intro t ht
  change deriv (edgeUp X a) t ≠ 0 at ht
  constructor
  · by_contra! h
    have hh : edgeUp X a =ᶠ[𝓝 t] (fun _ => 0) := by
      filter_upwards [gt_mem_nhds h] with y hy
      exact edge_left hx.le (le_of_lt hy)
    exact ht (hh.deriv_eq.trans (deriv_const _ _))
  · by_contra! h
    have hh : edgeUp X a =ᶠ[𝓝 t] (fun _ => 1) := by
      filter_upwards [lt_mem_nhds h] with y hy
      exact edge_right hx (le_of_lt hy)
    exact ht (hh.deriv_eq.trans (deriv_const _ _))

theorem edge_formula (hg : Differentiable ℝ g) (X a t : ℝ) :
    HasDerivAt (fun x => g (8*X*(x-a))) (8*X*deriv g (8*X*(t-a))) t := by
  rw [mul_comm (8*X)]
  exact (hg _).hasDerivAt.comp t (by
    simpa using (((hasDerivAt_id' t).sub_const a).const_mul (8*X)))

theorem smooth_once {g : ℝ → ℝ} (h : ContDiff ℝ 2 g) : ContDiff ℝ 1 (deriv g) :=
  (show ContDiff ℝ (1+1) g by rw [one_add_one_eq_two]; exact h).deriv'

theorem edge_first (X a : ℝ) : deriv (edgeUp X a) =
    fun t => 8*X*deriv Real.smoothTransition (8*X*(t-a)) := by
  have hc : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff (n := 2)
  exact funext fun t => (edge_formula (hc.differentiable (by norm_num)) X a t).deriv

theorem edge_second (X a : ℝ) : deriv (deriv (edgeUp X a)) =
    fun t => (8*X)^2*deriv (deriv Real.smoothTransition) (8*X*(t-a)) := by
  have hc : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff (n := 2)
  rw [edge_first]
  ext t
  rw [sq,mul_assoc]
  exact ((edge_formula ((smooth_once hc).differentiable one_ne_zero) X a t).const_mul (8*X)).deriv

theorem edge_change (g : ℝ → ℝ) (hx : 0 < X) (a : ℝ) (hb : 0 ≤ B) :
    (∫ t : ℝ, ‖B*g (8*X*(t-a))‖) = B/(8*X) * ∫ t, ‖g t‖ := by
  simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg hb]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun t => |g (8*X*t)|) a,
    Measure.integral_comp_mul_left (fun t => |g t|) (8*X),
    smul_eq_mul,abs_of_pos (by positivity : 0 < (8*X)⁻¹)]
  ring

theorem edge_integral (hx : 0 < X) (a : ℝ) :
    (∫ t : ℝ, ‖deriv (edgeUp X a) t‖) = step₁ := by
  rw [edge_first,edge_change _ hx _ (by positivity),div_self (by positivity),one_mul]
  rfl

theorem edge_integral₂ (hx : 0 < X) (a : ℝ) :
    (∫ t : ℝ, ‖deriv (deriv (edgeUp X a)) t‖) = (8*X)*step₂ := by
  rw [edge_second,edge_change _ hx _ (by positivity),sq, mul_div_cancel_right₀ _ (by positivity)]
  rfl
end
end PrimeVariance.DensityProof
