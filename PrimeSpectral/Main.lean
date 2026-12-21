module

public import PrimeSpectral.Transfer
public import PrimeSpectral.Archimedean
import Zeta23.ThmE.MainChi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The parity-resolved lower bound for zeros in equation (7.3) -/

open Finset Filter MeasureTheory
open scoped Classical Real ComplexConjugate ArithmeticFunction Topology
noncomputable section
namespace PrimeVariance.Spectral
@[expose] public section

open Complex (I)
open Zeta23
variable {F k : ℝ → ℂ} {X C a b u δ ε : ℝ} {q n : ℕ}

open ThmE Mixed

variable [NeZero q] {χ : DC q}

/-- Sum over distinct nontrivial zeros with the order of vanishing as multiplicity. -/
def term (F : ℝ → ℂ) (X : ℝ) (χ : DC q) (ρ : {z : ℂ // IsNontrivialZeroL χ z}) : ℂ :=
  (zeroMultL χ ρ : ℂ) * (mellin F ρ * (X:ℂ)^((ρ:ℂ)-1/2))

def zeroSum (F : ℝ → ℂ) (X : ℝ) (χ : DC q) : ℂ :=
  ∑' ρ, term F X χ ρ

/-- The arithmetic and spectral tests have the same normalisation. -/
theorem explicit (hf : ContDiff ℝ 2 F) (hc : HasCompactSupport F)
    (hp : tsupport F ⊆ Set.Ioi 0) (hx : 0 < X) (hq : 1 < q) (hχ : χ.IsPrimitive) :
    Summable (term F X χ) ∧
    zeroSum F X χ = literatureRHSchi (parity χ) q (coeff χ) (move (profile F) (Real.log X)) := by
  have he := EF_lit_chi_L hq hχ (move (profile F) (Real.log X))
    (move_C2 (profile_C2 hf) _) (move_compact (profile_compact hc hp) _)
  simp_rw [paperFT_scaled F hx] at he
  exact he

theorem error (hb : Bounds F a C) (hf : ContDiff ℝ 2 F) (hc : HasCompactSupport F)
    (hp : tsupport F ⊆ Set.Ioi 0) (hq : 1 < q) (hx : 0 < X) (hax : 1 < a*X)
    (χ : DC q) (hχ : χ.IsPrimitive) :
    ‖zeroSum F X χ + (↑(√X) : ℂ)⁻¹ * primeSum (shrink F C) 0 (C*X) 2 χ‖ ≤ cost F := by
  rw [(explicit hf hc hp hx hq hχ).2,literatureRHSchi,gamma_term_chi hq.le,
    ← hb.primePair_sum hx hax χ]
  change ‖- (∑' n, primePair χ (move (profile F) (Real.log X)) n) + _ +
    (∑' n, primePair χ (move (profile F) (Real.log X)) n)‖ ≤ _
  rw [neg_add_cancel_comm]
  exact arch_le_cost hb hf hc hp hx hax χ

/-- Equation (7.3) for both primitive parity families. The implied error is
uniform in u and comes from a fixed bound for the archimedean contribution. -/
theorem lower (hf : ContDiff ℝ 2 F) (hc : HasCompactSupport F)
    (hp : tsupport F ⊆ Set.Ioi 0) (hd : 0 < δ) (hd' : δ < 1/2) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ [NeZero q], q%4 ≠ 2 → ∀ u : ℝ, 1 ≤ u → u ≤ 3/2-δ →
    (∀ χ : DC q, χ.IsPrimitive → Summable (term F ((q:ℝ)^u) χ)) ∧
    ∀ σ : Sign, ((3/2-u)*(∫ t : ℝ, ‖F t‖^2)-ε)*Real.log q ≤
      mean q σ (fun χ => ‖zeroSum F ((q:ℝ)^u) χ‖^2) := by
  obtain ⟨a,C,hb⟩ := bounds_of_compact hc hp
  have ht := transfer (B := cost F) hb hf (fun X χ => zeroSum F X χ)
    (by
      intro r hr hr₁ x hx hax χ hχ
      exact error hb hf hc hp hr₁ hx hax χ hχ) hd hd'.le he
  filter_upwards [ht,eventually_gt_atTop 1] with q h hq hq' h4 u hu hu'
  exact ⟨fun χ hχ => (explicit hf hc hp (by positivity) hq hχ).1,h h4 u hu hu'⟩

end
end PrimeVariance.Spectral
