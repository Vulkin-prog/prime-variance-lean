module

public import ProofNotes.SliceMajorant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recover both slice inequalities, with an explicit exponent loss -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.DensityProof
@[expose] public section

open MeasureTheory Mixed
variable {X Y Z K T A B D M R L a b t x y u v τ β η δ ε θ ν : ℝ}
variable {s : ℂ} {g : ℝ → ℝ} {f : ℝ → ℂ}
variable {i j k l m n q : ℕ}
open Zeta23 Zeta23.ThmE
variable {κ : ℕ} {C : ℝ}
variable {U : ℝ} {χ : DC q}

theorem size_majorant (he : 0 < ε) (he' : ε ≤ 1) (hb : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X : ℝ}, 1 ≤ X → ∀ {β : ℝ}, β ∈ grid ε →
      ∀ (q : ℕ) (χ : DC q), majorant X ε B β q χ ≤ C * X^(β+5*ε) := by
  obtain ⟨A,hA,h⟩ := individual_cost he
  have hc := transformCost_pos he
  refine ⟨4*transformCost ε*(2*A)+B,by positivity,?_⟩
  intro X hx β hβ q χ
  have hp := zero_lt_one.trans_le hx
  unfold majorant
  split
  · rename_i hq
    have hg : (q:ℝ)^(ε/2) ≤ 2*X^ε := by
      have hh : (q:ℝ) ≤ (2*X)^2 := hq.trans_eq (by ring)
      refine (Real.rpow_le_rpow (by positivity) hh (half_pos he).le).trans ?_
      rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ 2*X)]
      push_cast
      rw [show 2*(ε/2)=ε by ring,Real.mul_rpow (by norm_num) hp.le]
      exact mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) he').trans_eq
          (Real.rpow_one _)) (by positivity)
    rw [add_mul]
    refine add_le_add ?_ ?_
    · unfold spectralCost
      have hh := (h χ (leftEdge β)).2.trans (mul_le_mul_of_nonneg_left hg hA)
      calc
        _ ≤ 4*transformCost ε*X^(β+3*ε)*(A*(2*X^ε)) :=
          mul_le_mul_of_nonneg_left hh (by positivity)
        _ = 4*transformCost ε*(2*A)*X^(β+4*ε) := by
          rw [show β+4*ε = β+3*ε+ε by ring,Real.rpow_add hp (β+3*ε)]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
          (by linarith)) (by positivity)
    · unfold extra
      split
      · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
          (by linarith [(grid_range he hβ).1])) hb
      · positivity
  · positivity

theorem first_level (hx : 1 ≤ X) (hu : 2 ≤ M) (hc : 0 ≤ C)
    (h : ∀ (q : ℕ) (χ : DC q), majorant X ε B (1/2) q χ ≤ C * X^(1/2+5*ε)) :
    ∑ m ∈ initial M, ∑ χ ∈ primitive m, majorant X ε B (1/2) m χ ≤
      C * X^(1/2+5*ε) * M^(2*ingham (1/2)) := by
  have hm : 0 ≤ M := by linarith
  have hp := zero_lt_one.trans_le hx
  rw [show 2*ingham (1/2) = (↑(2:ℕ):ℝ) by norm_num [ingham], Real.rpow_natCast]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (primitive_total hm) (by positivity :
    0 ≤ C*X^(1/2+5*ε)))
  rw [mul_sum]
  refine sum_le_sum fun m _ => ?_
  exact (sum_le_card_nsmul _ _ _ (fun χ _ => h m χ)).trans_eq (by rw [nsmul_eq_mul,mul_comm])

theorem upper_levels (gd : GrandDensity) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X : ℝ}, 1 ≤ X → ∀ {β : ℝ}, β ∈ grid ε → β ≠ 1/2 →
      ∀ {M : ℝ}, 2 ≤ M → M ≤ 4*X^2 →
      ∑ m ∈ initial M, ∑ χ ∈ primitive m, majorant X ε B β m χ ≤
        C * X^(β+5*ε) * M^(2*ingham β) := by
  obtain ⟨A,hA,h⟩ := grand_cost gd he
  have hc := transformCost_pos he
  refine ⟨16*transformCost ε*A,by positivity,?_⟩
  intro X hx β hβ hh M hm hu
  have hp := zero_lt_one.trans_le hx
  have hm' : 0 < M := by linarith
  have hv : M^ε ≤ 4*X^(2*ε) := by
    refine (Real.rpow_le_rpow hm'.le hu he.le).trans ?_
    have hi := four_rpow (one_le_pow₀ (n := 2) hx) he'
    rwa [← Real.rpow_natCast_mul hp.le,Nat.cast_ofNat] at hi
  have hs : (∑ m ∈ initial M, ∑ χ ∈ primitive m, majorant X ε B β m χ) =
      4*transformCost ε*X^(β+3*ε) *
        ∑ m ∈ initial M, ∑ χ ∈ primitive m, weightedZeros ε β χ := by
    rw [mul_sum]
    refine sum_congr rfl fun m h₁ => ?_
    have ht := (within_initial _ _ h₁).2.trans hu
    simp only [majorant,ht,ite_true,extra,ite_eq_right hh,add_zero,spectralCost,
      leftEdge,mul_sum]
  rw [hs]
  have hz := h (grid_range he hβ) hm
  rw [Real.rpow_add hm'] at hz
  have hr := hz.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv
    (by positivity : 0 ≤ M^(2*ingham β))) hA)
  refine (mul_le_mul_of_nonneg_left hr (by positivity :
    0 ≤ 4*transformCost ε*X^(β+3*ε))).trans_eq ?_
  rw [show β+5*ε = β+3*ε+2*ε by ring,Real.rpow_add hp (β+3*ε)]
  ring
end
end PrimeVariance.DensityProof
