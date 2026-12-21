module

public import PrimeVariance.ExceptionalRange
public import PrimeVariance.DirectLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparing a piecewise linear exponent with the density exponent -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Sift

open Mixed Exc
open scoped Real SchwartzMap FourierTransform Topology

variable {ι : Type*} {F : Finset ι} {s t u v I : Finset ℕ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G V δ ε η ξ θ β a₀ b₀ x y z : ℝ}
variable {d q r e a n m j k p i l o : ℕ} {χ : DC q} {σ c : Sign}
variable {f g b : ℕ → ℂ} {ω : ι → ℕ → ℂ} {w : ι → ℝ} {J : ι → ℕ → ℕ → ℂ}
variable {W Φ : 𝓢(ℝ, ℂ)}
variable {A₀ B₀ : ArithmeticFunction ℝ}
variable {E Δ : ℝ}
variable {v₁ τ ρ ν ℓ₀ α : ℝ} {Λ₀ : ℕ → ℝ} {w₁ w₂ : ι → ℂ}

/-- Exponent suggested by three products and a fourth moment. -/
def linearPower (v : ℝ) := max (2*v-1/2) (4*v-6/5)

theorem twice_le_tau (hl : 1/3 ≤ v₁) (hu : v₁ ≤ 2/5) (ht : TauEq v₁ τ) : 2*v₁ ≤ τ := by
  have hh : 0 < 2-τ := by linarith [ht.1.2]
  have he := ht.2
  field_simp at he
  by_contra! h
  have hp : 0 < 2*(2*v₁+τ)-6+11*v₁ := by linarith [ht.1.1]
  have hn := mul_pos (sub_pos.mpr h) hp
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

theorem linear_le (hl : 1/3 ≤ v₁) (hu : v₁ ≤ 2/5) (ht : TauEq v₁ τ) :
    linearPower v₁ ≤ exponent v₁ τ := by
  have hh := twice_le_tau hl hu ht
  unfold linearPower exponent
  exact max_le (by linarith) (by linarith)

theorem linear_lt (hl : 1/3 < v₁) (hu : v₁ < 2/5) (ht : TauEq v₁ τ) :
    linearPower v₁ < exponent v₁ τ := by
  have hh := twice_le_tau hl.le hu.le ht
  unfold linearPower exponent
  exact max_lt (by linarith) (by linarith)

/-- V bounds the varying conductor factor and W is the desired exception
count before arbitrary small power losses. -/
structure Capacity (T V W : ℝ) : Prop where
  height : 1 ≤ T
  pos : 1 ≤ V
  one : 1 ≤ W
  cube : T ≤ V^3
  flat : V^6 ≤ T^2*W
  four : V^2 ≤ √T*W
  five : V^4 * T^((4:ℝ)/5) ≤ T^2*W

theorem capacity_power (ht : 1 ≤ T) (hl : 1/3 ≤ v₁) (hu : v₁ ≤ 2/5) :
    Capacity T (T^v₁) (T^linearPower v₁) := by
  have ht' := zero_lt_one.trans_le ht
  have h₁ : 2*v₁-1/2 ≤ linearPower v₁ := le_max_left _ _
  have h₂ : 4*v₁-6/5 ≤ linearPower v₁ := le_max_right _ _
  have he : T^2 * T^linearPower v₁ = T^(2+linearPower v₁) := by
    rw [Real.rpow_add ht', Real.rpow_two]
  refine ⟨ht,Real.one_le_rpow ht (by linarith),Real.one_le_rpow ht (by linarith),?_,?_,?_,?_⟩
  · rw [← Real.rpow_mul_natCast ht'.le]
    exact Real.self_le_rpow_of_one_le ht (by norm_num; linarith)
  · rw [he,← Real.rpow_mul_natCast ht'.le]
    exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num; linarith)
  · rw [Real.sqrt_eq_rpow,← Real.rpow_add ht',← Real.rpow_mul_natCast ht'.le]
    exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num; linarith)
  · rw [he,← Real.rpow_mul_natCast ht'.le,← Real.rpow_add ht']
    exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num; linarith)

end Sift


end
end PrimeVariance
