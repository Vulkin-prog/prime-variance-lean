module

public import PrimeVariance.FirstInterpolation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exponent four thirds on a dyadic block -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Fractional

open Mixed
open scoped Real Topology
variable {ι : Type*} {k q n : ℕ} {σ : Sign} {X Y H J P P₀ L C U Z K α δ ε η ρ a b c x y r : ℝ}
variable {f : ℝ → ℂ} {w W Φ : 𝓢(ℝ, ℂ)} {s t : Finset ℕ}
variable {ζ : ℝ}
variable {Q D M N A B : ℝ} {d p : ℕ}
variable {v : ι → ℝ} {S T : Finset ι}

theorem exponent_two : exponent 2 = (4:ℝ)/3 := by norm_num [exponent]

theorem height_two (hx : 1 < X) (hq : X^((2:ℝ)/3+δ) ≤ (q:ℝ)) :
    3*δ/4 ≤ height 2 q X := by
  have he := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hu := Real.log_le_log (by positivity) hq
  rw [Real.log_rpow he] at hu
  have h := height_eq (k := 2) (q := q) hx
  push_cast at h
  apply le_of_mul_le_mul_right _ hl
  linarith

theorem norm_sum (hx : 0 ≤ x) (h : x ≤ primeNorm 2 q σ X f) :
    (family q σ).card*x^((4:ℝ)/3) ≤ ∑ χ ∈ family q σ, ‖primeSum f 0 X 2 χ‖^((4:ℝ)/3) := by
  by_cases hm : 0 < (family q σ).card
  · rw [mul_comm,← le_div_iff₀ (by positivity)]
    rw [primeNorm,normAt,exponent_two,one_div ((4:ℝ)/3)] at h
    have hu := Real.rpow_le_rpow hx h (by norm_num : (0:ℝ) ≤ 4/3)
    rw [Real.rpow_inv_rpow (mean_nonneg (fun _ _ => by positivity)) (by norm_num)] at hu
    exact hu
  · simp [card_eq_zero.mp (Nat.eq_zero_of_not_pos hm)]

theorem fourthirds (h : Lower 2 f) (hf : 0 < energyOn 2 f) (hd : 0 < δ) :
    ∃ b : ℝ, 0 < b ∧
      ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ}, X^((2:ℝ)/3+δ) ≤ (q:ℝ) → (q:ℝ) ≤ X → ∀ σ,
        ((family q σ).card:ℝ)*(b*√(X*Real.log X))^((4:ℝ)/3) ≤
          ∑ χ ∈ family q σ, ‖primeSum f 0 X 2 χ‖^((4:ℝ)/3) := by
  let b := √(3*δ/4) / factorialRoot 2 * √(energyOn 2 f) / 2
  have hp := factorialRoot_pos 2
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b,hb,?_⟩
  filter_upwards [h (3*δ/4) b (by positivity) hb,eventually_gt_atTop 1] with X he hx q hq hu σ
  have ht := height_two hx hq
  by_cases h4 : q % 4 = 2
  · have h₀ : 0 < X := zero_lt_one.trans hx
    have hq' := (show 0 < X^((2:ℝ)/3+δ) by positivity).trans_le hq
    have : NeZero q := ⟨(Nat.cast_pos.mp hq').ne'⟩
    simp [family,primitive_empty h4]
  apply norm_sum (by positivity)
  refine le_trans ?_ (he hu h4 ht σ)
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have hc := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ht) hp.le) (Real.sqrt_nonneg (energyOn 2 f))
  unfold b
  linarith


theorem squared_block (hx : 1 ≤ X) (hd : 0 < δ) (hQ : X^((2:ℝ)/3+δ) ≤ Q) :
    X ≤ Q^2 := by
  apply (Real.sqrt_le_iff).mp _ |>.2
  rw [Real.sqrt_eq_rpow]
  exact (Real.rpow_le_rpow_of_exponent_le hx (by linarith : (1:ℝ)/2 ≤ 2/3+δ)).trans hQ

theorem fourthirds_block (h : Lower 2 f) (hf : 0 < energyOn 2 f) (hd : 0 < δ) :
    ∃ D : ℝ, 0 < D ∧
      ∀ᶠ X : ℝ in atTop, ∀ {Q : ℝ}, X^((2:ℝ)/3+δ) ≤ Q → Q ≤ X/2 → ∀ σ,
        D*Q^2*√(X*Real.log X)^((4:ℝ)/3) ≤ ∑ i ∈ points Q σ, value f X i^((4:ℝ)/3) := by
  obtain ⟨b,hb,hb'⟩ := fourthirds h hf hd
  have ht := tendsto_rpow_atTop (by positivity : 0 < (2:ℝ)/3+δ)
  have hc := density_pos
  refine ⟨density*b^((4:ℝ)/3),by positivity,?_⟩
  filter_upwards [hb',ht.eventually (eventually_ge_atTop 8),
    ht.eventually (eventually_ge_atTop (4*densityThreshold^4))] with X he hx hy Q hQ hu σ
  have hp := hx.trans hQ
  have hn : 0 ≤ Q := by linarith
  calc
    _ = density*Q^2*(b*√(X*Real.log X))^((4:ℝ)/3) := by
      rw [Real.mul_rpow hb.le (Real.sqrt_nonneg _)]
      ring
    _ ≤ blockSize Q σ*(b*√(X*Real.log X))^((4:ℝ)/3) :=
      mul_le_mul_of_nonneg_right (size_lower hp (hy.trans hQ) σ) (by positivity)
    _ ≤ _ := by
      rw [blockSize,sum_mul,points,sum_sigma]
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hl,hr⟩ := (mem_block hn q).mp hq
      exact he (hQ.trans hl.le) (by linarith) σ

end Fractional

end
end PrimeVariance
