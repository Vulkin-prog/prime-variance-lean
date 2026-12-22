module

public import ProofNotes.ConductorEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common error bound for all the prime weights in a given window -/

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

def difference (g h : ℕ → ℝ) (n : ℕ) := |g n - h n|

theorem adm_difference (hg : PrimeWeights x Z g) (hh : PrimeWeights x Z h) :
    allowed (x+Z) (interval x Z) (difference g h) := by
  refine ⟨hg.bound.1,fun n hn => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hg.bound.2 n hn
  obtain ⟨h₄,h₅,h₆⟩ := hh.bound.2 n hn
  rw [difference]
  refine ⟨abs_nonneg _,abs_le.mpr ⟨by linarith, by linarith⟩,fun h => ?_⟩
  exact abs_le.mpr ⟨by linarith [h₆ h],by linarith [h₃ h]⟩

theorem two_square (ha : 0 ≤ a) (hb : 0 ≤ b) (h₁ : |a^2-D| ≤ E) (h₂ : |b^2-D| ≤ E) :
    |a-b|^2 ≤ 2*E := by
  rw [sq_abs]
  rw [abs_le] at h₁ h₂
  rcases le_total a b with h|h
  · linarith [mul_le_mul_of_nonneg_left h ha]
  · linarith [mul_le_mul_of_nonneg_left h hb]

theorem diagonal_gap :
    ∀ᶠ Z : ℝ in atTop, ∀ {x B : ℝ} {g h : ℕ → ℝ} {z : ℕ → ℂ},
      Window x Z → PrimeWeights x Z g → PrimeWeights x Z h → (∀ n ∈ interval x Z, ‖z n‖ ≤ B) →
      ∀ q : ℕ, ∀ [NeZero q], (q:ℝ) ≤ Z →
        Endpoints.diagonal q (interval x Z) (modulate (g-h) z) ≤ 258*Z*B^2 := by
  filter_upwards [gap_bound] with Z hp x B g h z t hg hh hz q hq hu
  rw [Endpoints.diagonal,units,sum_filter]
  apply le_trans _ (show (∑ n ∈ interval x Z, 2 * gap x Z q n * B^2) ≤ 258*Z*B^2 by
    rw [← sum_mul,← mul_sum]
    exact mul_le_mul_of_nonneg_right (by linarith [hp t q hu]) (sq_nonneg _))
  refine sum_le_sum fun n hn => ?_
  have h₁ := gap_one t hg q hn
  have h₂ := gap_one t hh q hn
  have hi := (abs_nonneg _).trans h₁
  rw [modulate,norm_mul,Complex.norm_real,Real.norm_eq_abs,Pi.sub_apply,mul_pow]
  by_cases hc : n.Coprime q
  · rw [ite_eq_left hc]
    rw [ite_eq_left hc] at h₁ h₂
    exact mul_le_mul (two_square (hg.bound.2 n hn).1 (hh.bound.2 n hn).1 h₁ h₂)
      (pow_le_pow_left₀ (norm_nonneg _) (hz n hn) 2) (sq_nonneg _) (by positivity)
  · rw [ite_eq_right hc]
    positivity

theorem sub_bound (hz : ∀ n ∈ S, ‖z n‖ ≤ B) (g h : ℕ → ℝ) (n : ℕ) (hn : n ∈ S) :
    ‖modulate (g-h) z n‖ ≤ B * difference g h n := by
  rw [modulate,difference,norm_mul,Complex.norm_real,Real.norm_eq_abs,Pi.sub_apply,mul_comm]
  exact mul_le_mul_of_nonneg_right (hz n hn) (abs_nonneg _)

theorem sub_eval (S : Finset ℕ) (g h : ℕ → ℝ) (z : ℕ → ℂ) (χ : DC q) :
    evalSum S (modulate (g-h) z) χ =
      evalSum S (modulate g z) χ - evalSum S (modulate h z) χ := by
  simp only [evalSum,modulate,Pi.sub_apply,Complex.ofReal_sub,sub_mul,sum_sub_distrib]

end
end PrimeVariance.ConductorSieve
