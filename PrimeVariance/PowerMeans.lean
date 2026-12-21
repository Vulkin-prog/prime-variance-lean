module

public import PrimeVariance.ShiftEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite weighted fourth moments and summation -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Sift

open Mixed Exc
open scoped Real SchwartzMap FourierTransform Topology

variable {ι : Type*} {F : Finset ι} {s t u v I : Finset ℕ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G V δ ε η ξ θ β a₀ b₀ x y z : ℝ}
variable {d q r e a n m j k p i l o : ℕ} {χ : DC q} {σ c : Sign}
variable {f g b : ℕ → ℂ} {ω : ι → ℕ → ℂ} {w : ι → ℝ} {J : ι → ℕ → ℕ → ℂ}
variable {W Φ : 𝓢(ℝ, ℂ)}
variable {A₀ B₀ : ArithmeticFunction ℝ}
variable {E Δ : ℝ}
variable {v₁ τ ρ ν ℓ₀ α : ℝ} {Λ₀ : ℕ → ℝ} {w₁ w₂ : ι → ℂ}
variable {W₀ : ℝ} {a₁ a₂ a₃ : ι → ℂ} {κ : Type*} {G₀ : Finset κ}
variable {h b₁ b₂ l₁ l₂ r₁ r₂ : ℕ}

theorem average_sq (hw : ∀ i ∈ F, 0 ≤ w i) (v : ι → ℝ) :
    (∑ i ∈ F, w i * v i)^2 ≤ (∑ i ∈ F, w i) * ∑ i ∈ F, w i * v i^2 := by
  have he := sum_mul_sq_le_sq_mul_sq F (fun i => √(w i)) (fun i => √(w i)*v i)
  simp only [← mul_assoc,← sq,mul_pow] at he
  simp only [sum_congr rfl (fun i hi => Real.sq_sqrt (hw i hi)),
    sum_congr rfl (fun i hi => congrArg (· * v i) (Real.sq_sqrt (hw i hi))),
    sum_congr rfl (fun i hi => congrArg (· * v i^2) (Real.sq_sqrt (hw i hi)))] at he
  exact he

theorem average_fourth (hw : ∀ i ∈ F, 0 ≤ w i) (v : ι → ℝ) :
    (∑ i ∈ F, w i * v i)^4 ≤ (∑ i ∈ F, w i)^3 * ∑ i ∈ F, w i * v i^4 := by
  rw [show (4:ℕ) = 2*2 by decide]
  simp only [pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (average_sq hw v) 2).trans ?_
  rw [mul_pow,pow_succ (∑ i ∈ F, w i) 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left (average_sq hw (fun i => v i ^ 2)) (sq_nonneg _)

theorem power_sum {z : κ → ι → ℂ} {a : κ → ℂ} (hb : 0 ≤ B)
    (hc : ∑ j ∈ G₀, ‖a j‖ ≤ C)
    (hz : ∀ j ∈ G₀, ∑ i ∈ F, ‖z j i‖^4 ≤ B) :
    ∑ i ∈ F, ‖∑ j ∈ G₀, a j*z j i‖^4 ≤ C^4 * B := by
  have hn := sum_nonneg (s := G₀) (fun j _ => norm_nonneg (a j))
  calc
    _ ≤ ∑ i ∈ F, (∑ j ∈ G₀, ‖a j‖)^3 * ∑ j ∈ G₀, ‖a j‖ * ‖z j i‖^4 := by
      refine sum_le_sum fun i _ => ?_
      refine le_trans ?_ (average_fourth (fun j _ => norm_nonneg (a j)) (fun j => ‖z j i‖))
      exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [norm_mul] using norm_sum_le G₀ (fun j => a j*z j i)) 4
    _ ≤ (∑ j ∈ G₀, ‖a j‖)^3 * ∑ j ∈ G₀, ‖a j‖ * B := by
      rw [← mul_sum,sum_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine sum_le_sum fun j hj => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hz j hj) (norm_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul,← mul_assoc,← pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hc _) hb

theorem power_uniform {z : κ → ι → ℂ} (hb : 0 ≤ B) (hc : (G₀.card : ℝ) ≤ C)
    (hz : ∀ j ∈ G₀, ∑ i ∈ F, ‖z j i‖^4 ≤ B) :
    ∑ i ∈ F, ‖∑ j ∈ G₀, z j i‖^4 ≤ C^4 * B := by
  simpa using power_sum (a := fun _ => 1) hb (by simpa using hc) hz (C := C)

theorem power_add (f g : ι → ℂ) (hf : ∑ i ∈ F, ‖f i‖^4 ≤ B)
    (hg : ∑ i ∈ F, ‖g i‖^4 ≤ B) :
    ∑ i ∈ F, ‖f i+g i‖^4 ≤ 16*B := by
  have hb : 0 ≤ B := (sum_nonneg fun _ _ => by positivity).trans hf
  let z (b : Bool) := if b then f else g
  have h (b : Bool) (_ : b ∈ univ) : ∑ i ∈ F, ‖z b i‖^4 ≤ B := by
    cases b
    · exact hg
    · exact hf
  have he := power_uniform (z := z) hb (C := 2) (by simp) h
  norm_num [z,Fintype.sum_bool] at he
  exact he

end Sift


end
end PrimeVariance
