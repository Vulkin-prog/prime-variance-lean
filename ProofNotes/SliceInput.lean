module

public import ProofNotes.SliceCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From the classical grand density estimate to both estimates in (9.2) -/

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

variable {z : ℝ}

open Exc
open scoped SchwartzMap
variable {F₀ : ℝ → ℂ} {Φ : 𝓢(ℝ,ℂ)}

theorem absorb_slice (hx : 1 ≤ X)
    (hc : C ≤ X^(z-5*ε)) (β : ℝ) :
    C * X^(β+5*ε) ≤ X^z * X^β := by
  have hp := zero_lt_one.trans_le hx
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ X^(β+5*ε))).trans_eq ?_
  rw [← Real.rpow_add hp,← Real.rpow_add hp,show z-5*ε+(β+5*ε) = z+β by ring]

/-- Every arithmetic input downstream of the density argument is
uniform in the choice of prefix. No condition on zeros close to the
origin or on simplicity of the zeros is imposed. -/
theorem slices_of_density (gd : GrandDensity) : HasSlices := by
  intro z hz
  let ε := min 1 (z/6)
  have he : 0 < ε := lt_min zero_lt_one (by linarith)
  have he' : ε ≤ 1 := min_le_left _ _
  have hs : 5*ε < z := by linarith [show ε ≤ z/6 from min_le_right _ _]
  obtain ⟨B,hB,ha⟩ := both_arch he he'
  obtain ⟨C,hC,hp⟩ := size_majorant he he' hB
  obtain ⟨D,_,hu⟩ := upper_levels (B := B) gd he he'
  have hl := tendsto_rpow_atTop (sub_pos.mpr hs)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hz).eventually (eventually_ge_atTop ((grid ε).card:ℝ)),
    hl.eventually (eventually_ge_atTop C),hl.eventually (eventually_ge_atTop D)]
    with X hx hsize hc hd
  refine ⟨⟨grid ε,hsize,fun _ => grid_range he,majorant X ε B,
    fun β _ => majorant_nn (zero_lt_one.trans_le hx) he hB β,?_,?_,?_⟩⟩
  · intro β hβ q χ _
    exact (hp hx hβ q χ).trans (absorb_slice hx hc _)
  · intro β hβ M hm hM
    have hm' : 0 < M := by linarith
    by_cases h : β = 1/2
    · subst β
      exact (first_level hx hm hC (hp hx hβ)).trans
        (mul_le_mul_of_nonneg_right (absorb_slice hx hc _) (by positivity))
    exact (hu hx hβ h hm hM).trans
      (mul_le_mul_of_nonneg_right (absorb_slice hx hd _) (by positivity))
  · intro m hm hm' χ hχ j hj
    exact majorize hx he he' hB ha hm hm' χ hχ hj

/-- Proposition 8.1, second count, with (9.1) as the sole analytic
input still displayed in this formulation of the implication. -/
theorem density_route (gd : GrandDensity) (hf : BoundedVariationOn F₀ (Set.Icc 0 2))
    (hΦ : Cutoff Φ 2) (ht : 0 < θ) (hn : 0 < ν) :
    0 < loss θ ν ∧
    ∀ᶠ X : ℝ in atTop, ∀ {δ Q P v τ : ℝ}, θ ≤ δ → Exc.Scales X Q P δ →
      1/3 ≤ v → v ≤ 2/5 → P ≤ X^v → TauEq v τ →
      ∀ {I : Finset ℕ} {b : ℕ → ℂ}, Support I b (X/Q * X^θ) P ((Real.log X)^3) →
      ∃ E : Finset ℕ, (E.card:ℝ) ≤ X^(exponent v τ + ν) ∧
        ∀ {q : ℕ}, Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E → ∀ σ,
          ‖(∑ χ ∈ family q σ, primeSum F₀ 0 X 2 χ * conj (test I b Φ X χ)) / q -
            (((family q σ).card : ℂ) / q) * diagonal F₀ 0 X 2 I b Φ‖ ≤ X ^ (1-loss θ ν) := by
  exact density_from_slices (slices_of_density gd) hf hΦ ht hn

end
end PrimeVariance.DensityProof
