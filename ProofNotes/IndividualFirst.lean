module

public import ProofNotes.FirstConstants
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common first moment and simultaneous large values at individual moduli -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.AtOne
@[expose] public section

open Mixed Fractional Unweighted
variable {q d k n : ℕ} {σ : Sign} {X Y K H T R L C M D E b c a u v t y Z ρ η δ ε κ : ℝ}
variable {f : ℝ → ℂ}

open Endpoints
variable {F : Finset (DC q)} {G : Sums}

/-- Lower and upper estimates are for the minimum and maximum of the
three moduli taken separately for each character. Only the prime-count
statistic has been multiplied by log X. -/
def laws (X a ε t c : ℝ) (q : ℕ) (F : Finset (DC q)) (M : ℝ) : Prop :=
  0 < M ∧ (F.card:ℝ) ≤ M ∧
  a*M*normalizer X ≤ ∑ χ ∈ F, smallest X q χ ∧
  (∑ χ ∈ F, largest X q χ) ≤ (1+ε)*M*normalizer X ∧
  c*M ≤ ((F.filter fun χ => t * normalizer X ≤ smallest X q χ).card:ℝ)

theorem individual_first (hd : 0 < ρ) (ha : a < limit^2) (he : 0 < ε)
    (ht : 0 ≤ t) (ht' : t < limit) (hc : c < fraction t) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q],
      X ≤ q*(Real.log X)^(1-ρ) → (q:ℝ) ≤ X → ∀ {F : Finset (DC q)} {M}, selection q X ρ F M →
      laws X a ε t c q F M := by
  obtain ⟨b,η,hb,hb',hb'',hη,h₁,h₂,h₃⟩ := parameters ha he ht' hc
  filter_upwards [joint_control hd hb hb'' hη,eventually_gt_atTop 1] with X hu hx q hq hl hq' F M hF
  have hn := normalizer_pos hx
  obtain ⟨hm,hs,hh,hv,hr⟩ := hu hl hq' hF
  have hw : (∑ χ ∈ F, smallest X q χ^2) ≤ (1+η)*M*normalizer X^2 :=
    (sum_le_sum (s := F) (fun χ _ => pow_le_pow_left₀ (min_nonneg X q χ)
      (min_le_left _ _) 2)).trans hv
  refine ⟨hm,hs,?_,?_,?_⟩
  · have hh' : b^((4:ℝ)/3)*M*normalizer X^((4:ℝ)/3) ≤ ∑ χ ∈ F, smallest X q χ^((4:ℝ)/3) := by
      rw [Real.mul_rpow hb.le hn.le] at hh
      exact (le_of_eq (by ring)).trans hh
    have hi := interpolate_lower (fun _ _ => min_nonneg _ _ _) hm hn
      (by positivity) (by positivity) hh' hw
    rw [power_four hb.le] at hi
    exact le_trans (by gcongr) hi
  · have i₁ := first_upper hm hn hs (by positivity) hv
    have i₂ := first_upper hm hn hs (sq_nonneg _) hr
    rw [Real.sqrt_sq hη.le] at i₂
    apply (sum_le_sum (s := F) (fun χ _ => max_gap X q χ)).trans
    rw [sum_add_distrib]
    apply (add_le_add i₁ i₂).trans
    rw [← add_mul,← add_mul]
    gcongr
  · exact (mul_le_mul_of_nonneg_right h₃ hm.le).trans
      (mass_above (fun _ _ => min_nonneg _ _ _) hm hn hs (by positivity) ht hb'.le hh hw)

theorem numerical_first (hd : 0 < ρ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q], X/(Real.log X)^(1-ρ) ≤ (q:ℝ) → (q:ℝ) ≤ X →
      ∀ σ, laws X (1/6) ε (1/8) (1/64) q (part q σ) (halfMass q) ∧
        (X*Endpoints.multiplicity q ≤ q*(Real.log X)^(1-ρ) → q%4 ≠ 2 →
          laws X (1/6) ε (1/8) (1/64) q (family q σ) (family q σ).card) := by
  filter_upwards [individual_first hd sixth he (by norm_num) eighth sixty_fourth,
    eventually_gt_atTop 1] with X ht hx q hq hl hu σ
  have hp := Real.log_pos hx
  have hl' : X ≤ q*(Real.log X)^(1-ρ) := (div_le_iff₀ (by positivity)).mp hl
  exact ⟨ht hl' hu ⟨σ,Or.inl ⟨rfl,rfl⟩⟩,fun h h4 =>
    ht hl' hu ⟨σ,Or.inr ⟨rfl,rfl,h4,h⟩⟩⟩

/-- The excluded set depends only on X and β. Its size, also on an
initial subinterval, is bounded by Endpoints.local_count. -/
theorem typical_first {β γ : ℝ} (hb : Real.log 2 < β) (hg : β+γ < 1)
    (ha : a < limit^2) (he : 0 < ε) (ht : 0 ≤ t) (ht' : t < limit) (hc : c < fraction t) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q],
      X/(Real.log X)^γ ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ exceptional X β → q%4 ≠ 2 → ∀ σ,
        laws X a ε t c q (family q σ) (family q σ).card := by
  have hd : 0 < 1-β-γ := by linarith
  filter_upwards [individual_first hd ha he ht ht' hc,eventually_gt_atTop 1,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))]
    with X hx h hL q hq hl hu ho h4 σ
  have hp := Real.log_pos h
  have hl' := (div_le_iff₀ (by positivity)).mp hl
  have hh := Real.rpow_le_rpow_of_exponent_le hL
    (by linarith [Real.log_pos (by norm_num : (1:ℝ) < 2)] : γ ≤ 1-(1-β-γ))
  exact hx (hl'.trans (mul_le_mul_of_nonneg_left hh (by positivity))) hu
    ⟨σ,Or.inr ⟨rfl,rfl,h4,on_subset h hl' hu (NeZero.pos _) ho⟩⟩

end
end PrimeVariance.AtOne
