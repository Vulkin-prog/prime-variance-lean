module

public import PrimeVariance.SharpTwists
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cost of passing from a sharp contour estimate to a uniform estimate -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

/-- Analytic input from an integrated sum differenced over a unit interval. -/
def ContourTwists : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} [NeZero m] (χ : DC m) (j : ℕ), 1 ≤ j →
    ∀ η : ℝ, 0 < η → η ≤ 1/2 →
      ‖∑ n ∈ Icc 1 j, centred χ n‖ ≤ 1 +
        C / η ^ 2 * (j+1 : ℝ) ^ (1 / 2 + η) *
          Real.log (4*m*(j+6 : ℝ)) * Real.log (j+6 : ℝ)

variable {X C K t η m : ℝ}

theorem log_cost (hX : 16 ≤ X) (hm : 1 ≤ m) (h₁ : m ≤ (2*X)^2)
    (ht : 1 ≤ t) (h₂ : t ≤ 2*X) :
    Real.log (4*m*(t+6)) ≤ 5*Real.log X ∧ Real.log (t+6) ≤ 2*Real.log X := by
  have hx : 0 < X := by linarith
  have hm' : 0 < m := by linarith
  have ht' : 0 < t := by linarith
  have h₃ : t+6 ≤ X^2 := by nlinarith
  have h₄ : 4*m ≤ X^3 := by
    apply (show 4*m ≤ 16*X^2 by linarith).trans
    exact (mul_le_mul_of_nonneg_right hX (sq_nonneg _)).trans_eq (by ring)
  have h₅ : 4*m*(t+6) ≤ X^5 := by
    rw [show X^5 = X^3*X^2 by ring]
    gcongr
  constructor
  · simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by positivity) h₅
  · simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by positivity) h₃

theorem power_cost (hX : 16 ≤ X) (ht : 1 ≤ t) (h₂ : t ≤ 2*X)
    (hη : 0 < η) (hη' : η ≤ 1/2) :
    (t+1)^(1/2+η) ≤ 4 * (Real.sqrt X * X^η) := by
  have hx : 0 < X := by linarith
  have ht' : 0 < t := by linarith
  calc
    _ ≤ (4*X)^(1/2+η) := by gcongr; linarith
    _ = (4:ℝ)^(1/2+η) * (Real.sqrt X * X^η) := by
      rw [Real.mul_rpow (by norm_num) hx.le,Real.rpow_add hx,Real.sqrt_eq_rpow]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
        (by linarith : 1/2+η ≤ 1)).trans_eq (Real.rpow_one _)

theorem contour_cost (hX : 16 ≤ X) (hm : 1 ≤ m) (h₁ : m ≤ (2*X)^2)
    (ht : 1 ≤ t) (h₂ : t ≤ 2*X) (hC : 0 < C)
    (hη : 0 < η) (hη' : η ≤ 1/2) (hk : X^η ≤ K)
    (hl : Real.log X ≤ K) (hK : 1+40*C/η^2 ≤ K) :
    1 + C / η ^ 2 * (t+1) ^ (1 / 2 + η) *
      Real.log (4*m*(t+6)) * Real.log (t+6) ≤ Real.sqrt X * K^4 := by
  have hx : 1 ≤ X := by linarith
  have hx' := zero_lt_one.trans_le hx
  have hK₁ : 1 ≤ K := (le_add_of_nonneg_right (by positivity)).trans hK
  have hk' := zero_lt_one.trans_le hK₁
  have h₃ : 0 ≤ Real.log (t+6) := Real.log_nonneg (by linarith)
  have h₄ : 0 ≤ Real.log (4*m*(t+6)) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
  obtain ⟨hl₁,hl₂⟩ := log_cost hX hm h₁ ht h₂
  have hp := power_cost hX ht h₂ hη hη'
  have hl₃ : Real.log (4*m*(t+6)) ≤ 5*K :=
    hl₁.trans (mul_le_mul_of_nonneg_left hl (by norm_num))
  have hl₄ : Real.log (t+6) ≤ 2*K := hl₂.trans (by gcongr)
  have h₅ : 1 ≤ Real.sqrt X * K^3 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hx) (one_le_pow₀ hK₁)
  calc
    _ ≤ Real.sqrt X*K^3 + C/η^2 * (4 * (Real.sqrt X * K)) * (5*K) * (2*K) := by
      have h₆ := hp.trans (show 4 * (Real.sqrt X * X^η) ≤ 4 * (Real.sqrt X * K) by gcongr)
      gcongr
    _ = (1+40*C/η^2) * (Real.sqrt X*K^3) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hK (by positivity :
      0 ≤ Real.sqrt X*K^3)).trans_eq (by ring)


theorem ContourTwists.uniform (hc : ContourTwists) : UniformTwists := by
  obtain ⟨C,hC,hc⟩ := hc
  intro δ hδ
  let η := min (δ/4) (1/2)
  have he : 0 < η := lt_min (by positivity) (by norm_num)
  have hd : 0 < δ/4 := by positivity
  filter_upwards [eventually_ge_atTop (16 : ℝ),bounds_range hd,
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop (1+40*C/η^2))] with X hX h hK
  have hx := h.Xpos
  refine ⟨by positivity,?_⟩
  intro m hm hm' χ j hj
  by_cases hj₁ : 1 ≤ j
  · have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.pos m
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj₁
    have hl := Real.rpow_le_rpow_of_exponent_le h.scale (min_le_left (δ/4) (1/2))
    have ht := contour_cost hX hm₁ hm' hj' hj hC he (min_le_right _ _) hl h.log hK
    refine ((hc χ j hj₁ η he (min_le_right _ _)).trans ht).trans_eq ?_
    rw [← Real.rpow_mul_natCast hx.le, show δ/4 * (↑(4 : ℕ) : ℝ) = δ by norm_num]
  · have hj₀ : j = 0 := by omega
    rw [hj₀,Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1),sum_empty,norm_zero]
    positivity
end Mixed

end
end PrimeVariance
