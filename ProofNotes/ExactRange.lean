module

public import ProofNotes.ExactMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Explicit constants for the full ball of perturbations -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.ConductorSieve
@[expose] public section

open Pairs BandOverlap
variable {q d e p n m i j : ℕ} {u s t v w : Finset ℕ}
variable {X Y Z R T C D H L B E M N a b c r ρ κ δ ε η : ℝ} {σ : Sign}

open Endpoints Mixed Unweighted
variable {x : ℝ} {a₁ a₂ z : ℕ → ℂ} {g h : ℕ → ℝ} {S : Finset ℕ}

open AtOne MeasureTheory
variable {F : Finset (DC q)} {t₀ α β : ℝ} {f : ℝ → ℂ} {G : Finset (ℕ → ℝ)}

theorem root_slope (ρ : ℝ) : √(4/ρ) = 2/√ρ := by
  rw [Real.sqrt_div (by norm_num)]
  rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]

theorem admissible_constant
    (ha : a*(2/√ρ) < limit^2) (hc : c*(4/ρ)^2 < fraction t₀) (hε : 0 < ε) :
    ∃ C : ℝ, 4/ρ < C ∧ a*√C < limit^2 ∧ c*C^2 < fraction t₀ ∧ √C + ε/2 ≤ 2/√ρ + ε := by
  have ha' : a*√(4/ρ) < limit^2 := by rw [root_slope ρ]; exact ha
  have hi : √(4/ρ) + ε/2 < 2/√ρ + ε := by rw [root_slope ρ]; linarith
  have hl : ContinuousAt (fun D : ℝ => a*√D) (4/ρ) := by fun_prop
  have ht : ContinuousAt (fun D : ℝ => c*D^2) (4/ρ) := by fun_prop
  have hu : ContinuousAt (fun D : ℝ => √D+ε/2) (4/ρ) := by fun_prop
  have h : ∀ᶠ D in 𝓝 (4/ρ),
      a*√D < limit^2 ∧ c*D^2 < fraction t₀ ∧ √D + ε/2 ≤ 2/√ρ + ε := by
    filter_upwards [hl.tendsto.eventually (eventually_lt_nhds ha'),
      ht.tendsto.eventually (eventually_lt_nhds hc),
      hu.tendsto.eventually (eventually_lt_nhds hi)] with D h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃.le⟩
  have he : ∀ᶠ D in 𝓝[>] (4/ρ), 4/ρ < D := eventually_mem_nhdsWithin
  exact (he.and (h.filter_mono nhdsWithin_le_nhds)).exists

def explicitBounds (f : ℝ → ℂ) (X a t c A : ℝ) (G : Finset (ℕ → ℝ)) (F : Finset (DC q)) :=
  let M := (F.card:ℝ)
  let N := scale f X
  0 < M ∧ (∀ r : DC q → (ℕ → ℝ) → ℂ, (∀ χ ∈ F, ∑ g ∈ G, ‖r χ g‖^2 ≤ 1) →
    let S := ∑ χ ∈ F, ‖ballTwist f X G (r χ) χ‖
    a*M*N ≤ S ∧ S ≤ A*M*N) ∧ c*M ≤ ((F.filter (successful f X t G)).card:ℝ)

theorem explicate (hC : 0 < C) (hA : √C + ε/2 ≤ 2/√ρ + ε)
    (hb : conclusions f X (a*√C) t₀ (c*C^2) C (ε/2) G F)
    (hc : (c*C^2/C^2)*F.card ≤ ((F.filter (successful f X t₀ G)).card:ℝ)) :
    explicitBounds f X a t₀ c (2/√ρ+ε) G F := by
  obtain ⟨hm,_,hl,hu,_⟩ := hb
  rw [mul_div_cancel_right₀ _ (by positivity)] at hc
  rw [mul_div_cancel_right₀ _ (by positivity)] at hl
  refine ⟨hm,?_,hc⟩
  intro r hr
  have he := fun χ hχ => mixture_bounds (hr χ hχ) f X χ
  have hn : 0 ≤ scale f X := by unfold scale normalizer; positivity
  exact ⟨hl.trans (sum_le_sum fun χ hχ => (he χ hχ).1),
    (sum_le_sum fun χ hχ => (he χ hχ).2).trans (hu.trans (by gcongr))⟩

theorem explicit_range (hr : 0 < ρ) (hr' : ρ ≤ 1) (hf : BoundedVariationOn f (Set.Icc 0 2))
    (he : 0 < energyOn 2 f) (ha : a*(2/√ρ) < limit^2) (ht : 0 ≤ t₀) (ht' : t₀ < limit)
    (hc : c*(4/ρ)^2 < fraction t₀) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q],
      X/(Real.log X)^(1-ρ) ≤ (q:ℝ) → (q:ℝ) ≤ X → q%4 ≠ 2 → ∀ σ, ∀ {G},
        squareList G X δ → explicitBounds f X a t₀ c (2/√ρ+ε) G (family q σ) := by
  obtain ⟨C,hC,ha',hc',hA⟩ := admissible_constant ha hc hε
  obtain ⟨δ,hδ,h⟩ := whole_ball_linear hr hr' hC hf he ha' ht ht' hc' (half_pos hε)
  have hp : 0 < C := lt_trans (by positivity) hC
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h] with X hh q hq hl hu h4 σ G hG
  obtain ⟨hb,hi⟩ := hh hl hu h4 σ hG
  exact explicate hp hA hb hi

/-- The first moment is between √ρ/12 and 3/√ρ in normalized units.
At least a fraction ρ²/1024 works simultaneously at the threshold 1/8
for all complex perturbations with coefficient norm at most one. -/
theorem explicit_ball (hr : 0 < ρ) (hr' : ρ ≤ 1) (hf : BoundedVariationOn f (Set.Icc 0 2))
    (he : 0 < energyOn 2 f) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q],
      X/(Real.log X)^(1-ρ) ≤ (q:ℝ) → (q:ℝ) ≤ X → q%4 ≠ 2 → ∀ σ, ∀ {G},
        squareList G X δ →
          explicitBounds f X (√ρ/12) (1/8) (ρ^2/1024) (3/√ρ) G (family q σ) := by
  have ha : √ρ/12 * (2/√ρ) < limit^2 := by
    exact lt_of_eq_of_lt (by field_simp; norm_num) sixth
  have hc : ρ^2/1024 * (4/ρ)^2 < fraction (1/8) := by
    exact lt_of_eq_of_lt (by field_simp; norm_num) sixty_fourth
  have hh : 3/√ρ = 2/√ρ + 1/√ρ := by ring
  rw [hh]
  exact explicit_range hr hr' hf he ha (by norm_num) eighth hc (by positivity)

end
end PrimeVariance.ConductorSieve
