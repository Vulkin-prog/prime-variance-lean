module

public import PrimeVariance.FourthThird
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # First moments and large values over dyadic blocks -/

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

/-- Corollary 12.2, including both sides of the comparison. A point is a
pair of a conductor and a primitive character of the indicated sign. -/
def FirstMoment (f : ℝ → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ X : ℝ in atTop, ∀ {Q : ℝ}, X^((2:ℝ)/3+δ) ≤ Q → Q ≤ X/2 → ∀ σ : Sign,
      let L := √(X * Real.log X)
      let total := ∑ q ∈ interval Q Q, ∑ χ ∈ family q σ, ‖primeSum f 0 X 2 χ‖
      c * L ≤ total / Q^2 ∧ total / Q^2 ≤ C * L ∧
        c * Q^2 ≤ (((points Q σ).filter (fun i => c * L ≤ value f X i)).card:ℝ)

theorem firstMoment (h : Lower 2 f) (hf : BoundedVariationOn f (Set.Icc 0 2))
    (hf' : 0 < energyOn 2 f) : FirstMoment f := by
  intro δ hd
  obtain ⟨D,hD,he⟩ := fourthirds_block h hf' hd
  let C := cost f
  let a := √(D^3/C)
  let c := min (a/8) (a^2/(4*C))
  have hC : 0 < C := cost_pos _
  have ha : 0 < a := by unfold a; positivity
  have hc : 0 < c := by unfold c; positivity
  have hca : c ≤ a/8 := min_le_left _ _
  have hc' : c ≤ a^2/(4*C) := min_le_right _ _
  refine ⟨c,2*√C,hc,by positivity,?_⟩
  filter_upwards [he,eventually_ge_atTop (2:ℝ)] with X hu hx Q hQ hQ' σ
  let N := √(X*Real.log X)
  let S := points Q σ
  let v := value f X
  have hx' : 1 < X := by linarith
  have hx₀ := zero_lt_one.trans hx'
  have hl := Real.log_pos hx'
  have hn : 0 < N := by unfold N; positivity
  have hp := (show 0 < X^((2:ℝ)/3+δ) by positivity).trans_le hQ
  have hm : 0 < Q^2 := by positivity
  have hs : (S.card:ℝ) ≤ 4*Q^2 := (points_size Q σ).le.trans (size_upper hp.le σ)
  have hv : ∀ i ∈ S, 0 ≤ v i := fun i _ => value_nonneg _ _ i
  have h₂ : ∑ i ∈ S, v i^2 ≤ C*Q^2*N^2 := by
    unfold N
    rw [Real.sq_sqrt (by positivity)]
    exact value_second hf hx hp.le (squared_block hx'.le hd hQ) σ
  have h₁ : a*Q^2*N ≤ ∑ i ∈ S, v i :=
    interpolate_lower hv hm hn hD hC (hu hQ hQ' σ) h₂
  have ht : (∑ q ∈ interval Q Q, ∑ χ ∈ family q σ, ‖primeSum f 0 X 2 χ‖) = ∑ i ∈ S, v i := by
    rw [show S = (interval Q Q).sigma (family · σ) by rfl,sum_sigma]
    rfl
  dsimp only
  rw [ht,le_div_iff₀ hm,div_le_iff₀ hm]
  refine ⟨le_trans ?_ h₁,(cauchy_upper hm hn hC hs h₂).trans_eq ?_,?_⟩
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hm.le) hn.le
  · unfold N
    ring
  · exact (mul_le_mul_of_nonneg_right hc' hm.le).trans (large_values hm hn hC hs ha hc hca h₁ h₂)

end Fractional


end
end PrimeVariance
