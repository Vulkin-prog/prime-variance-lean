module

public import PrimeVariance.HybridSieve
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A regularized integration factor at a logarithmic stationary point -/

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

def remnant (τ y x : ℝ) : ℝ := |y| / ((τ-y*x)^2 + |y|)

def multiplier (τ y x : ℝ) : ℝ := x*((τ-y*x) / ((τ-y*x)^2+|y|))

def slope (τ y x : ℝ) : ℝ :=
  (τ-y*x)/((τ-y*x)^2+|y|) + x*(y*((τ-y*x)^2-|y|)/((τ-y*x)^2+|y|)^2)

theorem remnant_nn (τ y x : ℝ) : 0 ≤ remnant τ y x := by unfold remnant; positivity

theorem remnant_continuous (τ : ℝ) (hy : y ≠ 0) : Continuous (remnant τ y) := by
  unfold remnant
  fun_prop (disch := intros; positivity)

theorem slope_continuous (τ : ℝ) (hy : y ≠ 0) : Continuous (slope τ y) := by
  unfold slope
  fun_prop (disch := intros; positivity)

theorem multiplier_deriv (τ x : ℝ) (hy : y ≠ 0) :
    HasDerivAt (multiplier τ y) (slope τ y x) x := by
  have hd := ((hasDerivAt_id' x).const_mul y).const_sub τ
  have ha := hd.div ((hd.pow 2).add_const |y|) (by dsimp; positivity)
  have he := (hasDerivAt_id' x).mul ha
  unfold multiplier slope
  convert he using 1
  simp only [Pi.pow_apply,Pi.div_apply]
  ring

theorem multiplier_identity (τ : ℝ) (hy : y ≠ 0) (hx : x ≠ 0) :
    multiplier τ y x * ((τ-y*x)/x) = 1 - remnant τ y x := by
  unfold multiplier remnant
  field_simp
  ring

theorem coefficient_bound (τ x : ℝ) (hy : y ≠ 0) :
    |(τ-y*x)/((τ-y*x)^2+|y|)| ≤ 1/√|y| := by
  have hh : 0 < (τ-y*x)^2+|y| := by positivity
  rw [abs_div,abs_of_pos hh,div_le_div_iff₀ hh (by positivity)]
  nlinarith only [sq_nonneg (|τ-y*x| - √|y|),sq_abs (τ-y*x),Real.sq_sqrt (abs_nonneg y),
    sq_nonneg (τ-y*x),abs_nonneg y]

theorem far_gap (hx : x ∈ Set.Icc (1/2:ℝ) 2) (hy : 4*|τ| ≤ |y|) :
    |y| ≤ 4*|τ-y*x| := by
  have hh := abs_sub_abs_le_abs_sub (y*x) τ
  rw [abs_sub_comm (y*x) τ,abs_mul,abs_of_nonneg (by linarith [hx.1] : 0 ≤ x)] at hh
  linarith [mul_le_mul_of_nonneg_left hx.1 (abs_nonneg y)]

theorem far_coefficient (hx : x ∈ Set.Icc (1/2:ℝ) 2) (hy : y ≠ 0) (ht : 4*|τ| ≤ |y|) :
    |(τ-y*x)/((τ-y*x)^2+|y|)| ≤ 4/|y| := by
  have hh : 0 < (τ-y*x)^2+|y| := by positivity
  rw [abs_div,abs_of_pos hh,div_le_div_iff₀ hh (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left (far_gap hx ht) (abs_nonneg (τ-y*x)),
    sq_abs (τ-y*x),abs_nonneg y]

theorem far_remnant (hx : x ∈ Set.Icc (1/2:ℝ) 2) (hy : y ≠ 0) (ht : 4*|τ| ≤ |y|) :
    remnant τ y x ≤ 16/|y| := by
  unfold remnant
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [pow_le_pow_left₀ (abs_nonneg y) (far_gap hx ht) 2,
    sq_abs (τ-y*x),abs_nonneg y]

theorem slope_le (hx : x ∈ Set.Icc (1/2:ℝ) 2) (hy : y ≠ 0)
    (hu : |(τ-y*x)/((τ-y*x)^2+|y|)| ≤ E) :
    |multiplier τ y x| ≤ 2*E ∧ |slope τ y x| ≤ E+2*remnant τ y x := by
  let d := τ-y*x
  have hh : 0 < d^2+|y| := by positivity
  have h₀ : |x| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1],hx.2⟩
  have hl : |y*(d^2-|y|)/(d^2+|y|)^2| ≤ remnant τ y x := by
    rw [abs_div,abs_of_pos (pow_pos hh 2),abs_mul]
    have he : abs (d^2 - |y|) ≤ d^2+|y| := abs_le.mpr ⟨by nlinarith,by linarith [abs_nonneg y]⟩
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he
      (abs_nonneg _)) (sq_nonneg _)).trans_eq ?_
    change _ = |y|/(d^2+|y|)
    field_simp
  constructor
  · rw [multiplier,abs_mul]
    exact mul_le_mul h₀ hu (abs_nonneg _) (by norm_num)
  unfold slope
  refine (abs_add_le _ _).trans (add_le_add hu ?_)
  rw [abs_mul]
  exact mul_le_mul h₀ hl (abs_nonneg _) (by norm_num)


def arc (τ y x : ℝ) := -√|y|/y * Real.arctan ((τ-y*x)/√|y|)

theorem arc_deriv (τ x : ℝ) (hy : y ≠ 0) :
    HasDerivAt (arc τ y) (remnant τ y x) x := by
  have ha := ((((hasDerivAt_id' x).const_mul y).const_sub τ).div_const √|y|).arctan
  have hh := ha.const_mul (-√|y|/y)
  have he : 1 + ((τ-y*x)/√|y|)^2 = ((τ-y*x)^2+|y|)/|y| := by
    rw [div_pow,Real.sq_sqrt (abs_nonneg _),add_div,div_self (by positivity),add_comm]
  unfold arc remnant
  convert hh using 1
  rw [he]
  field_simp

theorem arc_bound (τ x : ℝ) (hy : y ≠ 0) :
    |arc τ y x| ≤ (π/2) / √|y| := by
  have ha : |Real.arctan ((τ-y*x)/√|y|)| ≤ π/2 :=
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le,(Real.arctan_lt_pi_div_two _).le⟩
  rw [arc,abs_mul,abs_div,abs_neg,abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ √|y|/|y|)).trans_eq ?_
  field_simp
  rw [Real.sq_sqrt (abs_nonneg _)]

theorem remnant_integral (τ : ℝ) (hy : y ≠ 0) :
    (∫ x in (1/2:ℝ)..2, remnant τ y x) ≤ π/√|y| := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => arc_deriv τ x hy)
    ((remnant_continuous τ hy).intervalIntegrable _ _)]
  rw [show π/√|y| = 2*((π/2)/√|y|) by ring]
  linarith only [(abs_le.mp (arc_bound τ 2 hy)).2,(abs_le.mp (arc_bound τ (1/2) hy)).1]

theorem far_integral (hy : y ≠ 0) (ht : 4*|τ| ≤ |y|) :
    (∫ x in (1/2:ℝ)..2, remnant τ y x) ≤ 24/|y| := by
  refine (intervalIntegral.integral_mono_on (by norm_num)
    ((remnant_continuous τ hy).intervalIntegrable _ _) intervalIntegrable_const
    (fun x hx => far_remnant hx hy ht)).trans_eq ?_
  rw [intervalIntegral.integral_const,smul_eq_mul]
  ring

end Height

end
end PrimeVariance
