module

public import PrimeVariance.WaveBound
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The derivative of the transformed coefficient after removing its phase -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Height

open Mixed
open scoped Real SchwartzMap FourierTransform Topology

variable {ι κ : Type*} {F : Finset ι} {G : Finset κ} {s t u v I : Finset ℕ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G₀ V δ ε η ξ θ β a₀ b₀ x y z : ℝ}
variable {d q r e a n m j k p i l o J b₁ b₂ l₁ l₂ r₁ r₂ : ℕ} {χ : DC q} {σ c : Sign}
variable {f g b : ℕ → ℂ} {ω : ι → ℕ → ℂ} {w : ι → ℝ} {Λ₀ : ℕ → ℝ}
variable {W Φ : 𝓢(ℝ, ℂ)} {φ ψ : ℝ → ℂ}
variable {A₀ B₀ C₀ D₀ : ArithmeticFunction ℝ}
variable {E Δ : ℝ} {v₁ τ ρ ν ℓ₀ α : ℝ} {w₁ w₂ : ι → ℂ}
variable {W₀ : ℝ} {a₁ a₂ a₃ : ι → ℂ} {t₀ i₀ j₀ : ℤ}

open MeasureTheory

def liftPhase (τ x : ℝ) := phase (τ * Real.log x)

def factorOut (φ : ℝ → ℂ) (τ y : ℝ) := liftPhase τ y * oscillation φ τ y

def rise (φ : ℝ → ℂ) (x : ℝ) : ℂ := φ x + x * deriv φ x

theorem liftPhase_deriv (τ : ℝ) (hy : y ≠ 0) :
    HasDerivAt (liftPhase τ) (liftPhase τ y * (↑(τ/y)*spin)) y := by
  rw [div_eq_mul_inv]
  exact (((Real.hasDerivAt_log hy).const_mul τ).ofReal_comp.mul_const spin).cexp

theorem wave_y (τ y x : ℝ) :
    HasDerivAt (fun z => wave τ z x) (-(x:ℂ)*spin * wave τ y x) y := by
  have hh := ((((hasDerivAt_id' y).mul_const x).const_sub (τ*Real.log x)).ofReal_comp.mul_const spin).cexp
  rw [one_mul,Complex.ofReal_neg,mul_comm (Complex.exp _)] at hh
  exact hh

def moment₁ (φ : ℝ → ℂ) (x : ℝ) := φ x * (-(x:ℂ)*spin)

theorem oscillation_int (hc : ContinuousOn φ arcSet) (τ y : ℝ) :
    IntervalIntegrable (fun x => φ x * wave τ y x) volume (1/2) 2 :=
  arc_integrable (hc.mul (wave_continuous τ y))

theorem oscillation_deriv (ha : Amplitude φ C) (τ y : ℝ) :
    HasDerivAt (oscillation φ τ) (oscillation (moment₁ φ) τ y) y := by
  have hm : Continuous (moment₁ φ) := ha.diff.continuous.mul
    (Complex.continuous_ofReal.neg.mul continuous_const)
  have he (z : ℝ) := oscillation_int ha.diff.continuous.continuousOn τ z
  have hi := oscillation_int hm.continuousOn τ y
  have hb (x : ℝ) (hx : x ∈ Set.uIoc (1/2:ℝ) 2) (z : ℝ) (_ : z ∈ Set.univ) :
      ‖moment₁ φ x * wave τ z x‖ ≤ C*(2*‖spin‖) := by
    have hh := arc_mem (Set.uIoc_subset_uIcc hx)
    simp only [moment₁,norm_mul,wave_norm,mul_one,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (arc_pos hh)]
    exact mul_le_mul (ha.size _ hh) (mul_le_mul_of_nonneg_right hh.2 (norm_nonneg _))
      (mul_nonneg (arc_pos hh).le (norm_nonneg _)) ha.nn
  have hd (x : ℝ) (_ : x ∈ Set.uIoc (1/2:ℝ) 2) (z : ℝ) (_ : z ∈ Set.univ) :
      HasDerivAt (fun t => φ x * wave τ t x) (moment₁ φ x * wave τ z x) z := by
    rw [moment₁,mul_assoc]
    exact (wave_y τ z x).const_mul _
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z x => φ x * wave τ z x) (F' := fun z x => moment₁ φ x * wave τ z x)
    (bound := fun _ => C*(2*‖spin‖)) Filter.univ_mem
    (Eventually.of_forall fun z => (intervalIntegrable_iff.mp (he z)).aestronglyMeasurable)
    (he y) (intervalIntegrable_iff.mp hi).aestronglyMeasurable
    (Eventually.of_forall hb) intervalIntegrable_const (Eventually.of_forall hd)).2

theorem dilation (ha : Amplitude φ C) (τ y : ℝ) :
    oscillation (rise φ) τ y + ↑τ*spin*oscillation φ τ y +
      ↑y*oscillation (moment₁ φ) τ y = 0 := by
  have hd (x : ℝ) (_ : x ∈ arcSet) :
      HasDerivAt (fun x : ℝ => (x:ℂ) * φ x) (rise φ x) x := by
    simpa only [rise,Complex.ofReal_one,one_mul] using!
      (hasDerivAt_id' x).ofReal_comp.mul (ha.diff x).hasDerivAt
  have hr : Continuous (rise φ) := ha.diff.continuous.add
    (Complex.continuous_ofReal.mul ha.prime)
  have he := wave_parts hd hr.continuousOn (by rw [ha.lo,mul_zero])
    (by rw [ha.hi,mul_zero]) τ y
  have hm : Continuous (moment₁ φ) := ha.diff.continuous.mul
    (Complex.continuous_ofReal.neg.mul continuous_const)
  have h₁ := oscillation_int hr.continuousOn τ y
  have h₂ := (oscillation_int ha.diff.continuous.continuousOn τ y).const_mul ((τ:ℂ)*spin)
  have h₃ := (oscillation_int hm.continuousOn τ y).const_mul (y:ℂ)
  unfold oscillation
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul (y:ℂ),
    ← intervalIntegral.integral_add h₁ h₂,← intervalIntegral.integral_add (h₁.add h₂) h₃]
  refine Eq.trans (intervalIntegral.integral_congr ?_) he
  intro x hx
  have hx' := arc_pos (arc_mem hx)
  unfold speed moment₁
  push_cast
  field_simp
  ring

theorem factorOut_deriv (ha : Amplitude φ C) (τ : ℝ) (hy : y ≠ 0) :
    HasDerivAt (factorOut φ τ) (-factorOut (rise φ) τ y / y) y := by
  have he := (liftPhase_deriv τ hy).mul (oscillation_deriv ha τ y)
  unfold factorOut
  convert he using 1
  push_cast
  field_simp
  linear_combination -(liftPhase τ y) * dilation ha τ y


/-- Rapid enough decay for the infinite tail of the Poisson formula.
Only a first-order estimate is used, applied to two related weights. -/
theorem wave_tail (ha : Amplitude ψ C) (hr : Amplitude (rise ψ) C)
    (he : ∀ x ∈ arcSet, φ x = x*ψ x) (hy : y ≠ 0) (ht : 4*|τ| ≤ |y|) :
    ‖oscillation φ τ y‖ ≤ 512*C*(1+|τ|)/|y|^2 := by
  have hh := dilation ha τ y
  have hm : oscillation (moment₁ ψ) τ y = -spin*oscillation φ τ y := by
    unfold oscillation
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [he x (arc_mem hx),moment₁]
    ring
  rw [hm,show (y:ℂ)*(-spin*oscillation φ τ y) = -((y:ℂ)*spin*oscillation φ τ y) by ring,
    ← sub_eq_add_neg,sub_eq_zero] at hh
  have hl := norm_add_le (oscillation (rise ψ) τ y) ((τ:ℂ)*spin*oscillation ψ τ y)
  rw [hh] at hl
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs] at hl
  have hc := ha.nn
  have h₀ : 0 < ‖spin‖ := zero_lt_one.trans_le spin_one
  apply le_of_mul_le_mul_left _ (show 0 < |y| * ‖spin‖ by positivity)
  have he' := (hr.far hy ht).trans (le_mul_of_one_le_left (by positivity) spin_one)
  have h₁ := mul_le_mul_of_nonneg_left (ha.far hy ht) (by positivity : 0 ≤ |τ| * ‖spin‖)
  exact (hl.trans (add_le_add he' h₁)).trans_eq (by field_simp)

end Height

end
end PrimeVariance
