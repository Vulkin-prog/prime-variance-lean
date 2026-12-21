module

public import PrimeVariance.Damped
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cancellation in the logarithmically twisted Fourier integral -/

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

def arcSet : Set ℝ := Set.Icc (1/2) 2

theorem arc_mem (hx : x ∈ Set.uIcc (1/2:ℝ) 2) : x ∈ arcSet := by
  rwa [Set.uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 2)] at hx

theorem arc_pos (hx : x ∈ arcSet) : 0 < x := lt_of_lt_of_le (by norm_num) hx.1

theorem arc_integrable {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (h : ContinuousOn f arcSet) : IntervalIntegrable f volume (1/2) 2 :=
  ContinuousOn.intervalIntegrable (h.mono fun _ hx => arc_mem hx)

def spin : ℂ := 2*π*Complex.I

theorem spin_norm : ‖spin‖ = 2*π := by
  simp [spin,abs_of_pos Real.pi_pos]

theorem spin_one : 1 ≤ ‖spin‖ := by rw [spin_norm]; linarith [Real.pi_gt_three]

def wave (τ y x : ℝ) := phase (τ*Real.log x-y*x)

theorem wave_norm (τ y x : ℝ) : ‖wave τ y x‖ = 1 := phase_norm _

def speed (τ y x : ℝ) := (↑((τ-y*x)/x):ℂ)*spin

theorem wave_hasDeriv (τ y : ℝ) (hx : 0 < x) :
    HasDerivAt (wave τ y) (speed τ y x * wave τ y x) x := by
  have hh := ((Real.hasDerivAt_log hx.ne').const_mul τ).sub ((hasDerivAt_id' x).const_mul y)
  have he := (hh.ofReal_comp.mul_const spin).cexp
  change HasDerivAt (wave τ y) (wave τ y x * (↑(τ*x⁻¹-y*1) * spin)) x at he
  rw [show τ*x⁻¹-y*1 = (τ-y*x)/x by field_simp, mul_comm] at he
  exact he

theorem speed_continuous (τ y : ℝ) : ContinuousOn (speed τ y) arcSet := by
  have h : ∀ x ∈ arcSet, x ≠ 0 := fun _ hx => (arc_pos hx).ne'
  unfold speed
  fun_prop (disch := assumption)

theorem wave_continuous (τ y : ℝ) : ContinuousOn (wave τ y) arcSet :=
  fun _ hx => (wave_hasDeriv τ y (arc_pos hx)).continuousAt.continuousWithinAt

def oscillation (φ : ℝ → ℂ) (τ y : ℝ) :=
  ∫ x in (1/2:ℝ)..2, φ x * wave τ y x

structure Amplitude (φ : ℝ → ℂ) (C : ℝ) : Prop where
  nn : 0 ≤ C
  lo : φ (1/2) = 0
  hi : φ 2 = 0
  diff : Differentiable ℝ φ
  prime : Continuous (deriv φ)
  size : ∀ x ∈ arcSet, ‖φ x‖ ≤ C
  variation : ∀ x ∈ arcSet, ‖deriv φ x‖ ≤ C

theorem wave_parts (h : ∀ x ∈ arcSet, HasDerivAt φ (ψ x) x)
    (hc : ContinuousOn ψ arcSet) (h₁ : φ (1/2) = 0) (h₂ : φ 2 = 0) (τ y : ℝ) :
    (∫ x in (1/2:ℝ)..2, (ψ x + φ x * speed τ y x) * wave τ y x) = 0 := by
  have hp : ContinuousOn φ arcSet := fun _ hx => (h _ hx).continuousAt.continuousWithinAt
  have hw := wave_continuous τ y
  have hd (x : ℝ) (hx : x ∈ Set.uIcc (1/2:ℝ) 2) :
      HasDerivAt (fun x => φ x * wave τ y x) ((ψ x + φ x * speed τ y x) * wave τ y x) x := by
    have hh := arc_mem hx
    rw [add_mul,mul_assoc]
    exact (h x hh).mul (wave_hasDeriv τ y (arc_pos hh))
  have hi := arc_integrable ((hc.add (hp.mul (speed_continuous τ y))).mul hw)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp only [h₁,h₂,zero_mul,sub_zero]

def remainderAt (φ : ℝ → ℂ) (τ y x : ℝ) : ℂ :=
  spin * φ x * remnant τ y x -
    (deriv φ x * multiplier τ y x + φ x * slope τ y x)

theorem cancellation (ha : Amplitude φ C) (τ : ℝ) (hy : y ≠ 0) :
    spin * oscillation φ τ y = oscillation (remainderAt φ τ y) τ y := by
  let f := fun x => φ x * multiplier τ y x
  let g := fun x => deriv φ x * multiplier τ y x + φ x * slope τ y x
  have hd (x : ℝ) (_ : x ∈ arcSet) : HasDerivAt f (g x) x :=
    (ha.diff x).hasDerivAt.mul (multiplier_deriv τ x hy).ofReal_comp
  have hm : Continuous (multiplier τ y) := continuous_iff_continuousAt.mpr
    fun x => (multiplier_deriv τ x hy).continuousAt
  have hc : Continuous g := (ha.prime.mul hm.ofReal).add
    (ha.diff.continuous.mul (slope_continuous τ hy).ofReal)
  have hf : Continuous f := ha.diff.continuous.mul hm.ofReal
  have he := wave_parts hd hc.continuousOn (by simp only [f,ha.lo,zero_mul]) (by simp [f,ha.hi]) τ y
  have hw := wave_continuous τ y
  have hi := arc_integrable (((continuous_const.mul ha.diff.continuous).continuousOn).mul hw)
    (f := fun x => spin * φ x * wave τ y x)
  have hj := arc_integrable (f := fun x => (g x + f x * speed τ y x) * wave τ y x)
    ((hc.continuousOn.add (hf.continuousOn.mul (speed_continuous τ y))).mul hw)
  unfold oscillation
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [← mul_assoc spin]
  rw [← sub_zero (∫ x in (1/2:ℝ)..2, spin * φ x * wave τ y x), ← he,
    ← intervalIntegral.integral_sub hi hj]
  refine intervalIntegral.integral_congr fun x hx => ?_
  have hh : (↑(multiplier τ y x):ℂ) * ↑((τ-y*x)/x) = 1-remnant τ y x := by
    exact_mod_cast multiplier_identity τ hy (arc_pos (arc_mem hx)).ne'
  unfold f g speed remainderAt
  linear_combination -(spin * φ x * wave τ y x) * hh

end Height


end
end PrimeVariance
