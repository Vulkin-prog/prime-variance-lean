module

public import ProofNotes.ConductorGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # All primitive families in the logarithmic range, without exclusions -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.ConductorSieve
@[expose] public section

open Pairs BandOverlap
variable {q d e p n m i j : ℕ} {u s t v w : Finset ℕ}
variable {X Y Z R T C D H L B E M N a b c r ρ κ δ ε η : ℝ} {σ : Sign}

open DirichletCharacter

open Endpoints
variable {x : ℝ} {a₁ a₂ z : ℕ → ℂ} {g h : ℕ → ℝ} {S : Finset ℕ}

theorem level_cost (hr : 0 < ρ) (hc : 0 < C) (he : 0 < ε) :
    ∀ᶠ Z : ℝ in atTop, ∀ {q : ℕ} [NeZero q], Z ≤ q*(Real.log Z)^(1-ρ) →
      ∀ B : ℝ, 5*C^2*((Real.log Z)^(ρ/2)*(B^2*Cdiff*Z^2))/q ≤
        ε*B^2*(Z*Real.log Z) := by
  have ht : ρ/2+(1-ρ) < 1 := by linarith
  filter_upwards [Real.tendsto_log_atTop.eventually
      (Unweighted.small_power (B := 5*C^2*Cdiff) ht he),eventually_gt_atTop 1]
    with Z hk hz q hq hl B
  have hp := Real.log_pos hz
  have hq' := NeZero.pos q
  have h₀ := zero_lt_one.trans hz
  have := Cdiff_nonneg
  rw [div_le_iff₀ (by positivity)]
  have hi := mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ 5*C^2*Cdiff*(Real.log Z)^(ρ/2)*B^2*Z)
  rw [Real.rpow_add hp] at hk
  linarith only [hi,mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ B^2*Z*q)]

theorem short_cost (C : ℝ) (he : 0 < ε) :
    ∀ᶠ Z : ℝ in atTop, ∀ B : ℝ, 5*C*(258*Z*B^2) ≤ ε*B^2*(Z*Real.log Z) := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (5*C*258/ε)),
    eventually_gt_atTop 0] with Z hl hz B
  have hi := (div_le_iff₀ he).mp hl
  linarith only [mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ Z*B^2)]

def primeMean (q : ℕ) (σ : Sign) (S : Finset ℕ) (g : ℕ → ℝ) (z : ℕ → ℂ) :=
  mean q σ (fun χ => ‖evalSum S (modulate g z) χ‖^2)

def gapMean (q : ℕ) (σ : Sign) (S : Finset ℕ) (g h : ℕ → ℝ) (z : ℕ → ℂ) :=
  mean q σ (fun χ => ‖evalSum S (modulate g z) χ - evalSum S (modulate h z) χ‖^2)

/-- A fixed constant in the upper bound suffices to obtain a vanishing
relative mean square for differences of weights. The two sets of
weights may even depend on the modulus and sign. -/
theorem uniform_control (hr : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ}, 0 < ε →
      ∀ᶠ Z : ℝ in atTop, ∀ {x B : ℝ} {g h : ℕ → ℝ} {z : ℕ → ℂ},
        Window x Z → PrimeWeights x Z g → PrimeWeights x Z h → (∀ n ∈ interval x Z, ‖z n‖ ≤ B) →
        ∀ {q : ℕ} [NeZero q], Z ≤ q*(Real.log Z)^(1-ρ) → (q:ℝ) ≤ Z → q%4 ≠ 2 → ∀ σ,
          0 < (family q σ).card ∧
          primeMean q σ (interval x Z) g z ≤ C*reference x Z z + ε*B^2*(Z*Real.log Z) ∧
          gapMean q σ (interval x Z) g h z ≤ ε*B^2*(Z*Real.log Z) := by
  obtain ⟨C,hC,h⟩ := energy_bound (half_pos hr)
  refine ⟨5*C,by positivity,?_⟩
  intro ε he
  filter_upwards [h,uniform_diagonal,diagonal_gap,large_moduli hr,
    level_cost hr hC (half_pos he),short_cost C (half_pos he)]
    with Z hu hd hd' hs hl hk x B g g' z t hg hh hz q hq hlo hhi h4 σ
  have hm := hs hlo h4 σ
  have h₁ := (hu t hg.bound (modulate_bound hg hz) q hhi σ hm).trans
    (add_le_add le_rfl (hl hlo B))
  have h₂ := (hu t (adm_difference hg hh) (sub_bound hz g g') q hhi σ hm).trans
    (add_le_add le_rfl (hl hlo B))
  have h₃ := (abs_le.mp (hd t hg hz q hhi)).2
  have h₄ := hd' t hg hh hz q hhi
  refine ⟨hm,h₁.trans ?_,?_⟩
  · have := zero_lt_one.trans t.lt
    linarith only [mul_le_mul_of_nonneg_left h₃ hC.le,hk B,
      show 0 ≤ C*Z*B^2 by positivity]
  · simp only [sub_eval] at h₂
    exact h₂.trans (by linarith only [mul_le_mul_of_nonneg_left h₄ hC.le,hk B])

end
end PrimeVariance.ConductorSieve
