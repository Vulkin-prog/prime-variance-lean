module

public import PrimeVariance.HybridSieve
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A geometric progression bound on the central three quarters of a period -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Height

open Mixed
open scoped Real SchwartzMap FourierTransform Topology

variable {ι κ : Type*} {F : Finset ι} {G : Finset κ} {s t u v I : Finset ℕ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G₀ V δ ε η ξ θ β a₀ b₀ x y z : ℝ}
variable {d q r e a n m j k p i l o J b₁ b₂ l₁ l₂ r₁ r₂ : ℕ} {χ : DC q} {σ c : Sign}
variable {f g b : ℕ → ℂ} {ω : ι → ℕ → ℂ} {w : ι → ℝ} {Λ₀ : ℕ → ℝ}
variable {W Φ : 𝓢(ℝ, ℂ)} {φ ψ : ℝ → ℂ}
variable {A₀ B₀ C₀ D₀ : ArithmeticFunction ℝ}
variable {E Δ : ℝ} {v₁ τ ρ ν ℓ₀ α : ℝ} {w₁ w₂ : ι → ℂ}
variable {W₀ : ℝ} {a₁ a₂ a₃ : ι → ℂ} {t₀ i₀ j₀ : ℤ}

open Vaughan


variable {γ : ℝ → ℝ} {β₀ : ℝ}

theorem chord_pos (hx : 0 ≤ x) (hu : x ≤ 3/4) : x ≤ ‖phase x - 1‖ := by
  have hs : x ≤ Real.sin (π/2*x) := Real.le_sin_mul hx (by linarith)
  have hc : 1-x ≤ Real.cos (π/2*x) := by
    have hh := Real.one_sub_mul_le_cos (by positivity : 0 ≤ π/2*x)
      (mul_le_of_le_one_right Real.pi_div_two_pos.le (by linarith))
    rw [← mul_assoc,show 2/π*(π/2) = 1 by field_simp,one_mul] at hh
    exact hh
  calc
    _ ≤ 4*(x*(1-x)) := by nlinarith
    _ ≤ 4*(Real.sin (π/2*x)*Real.cos (π/2*x)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul hs hc (by linarith) (hx.trans hs)) (by norm_num)
    _ = 2*Real.sin (x*(2*π)/2) := by
      rw [show x*(2*π)/2 = 2*(π/2*x) by ring,Real.sin_two_mul]
      ring
    _ ≤ _ := by
      rw [phase_ofReal,mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs]
      exact le_abs_self _

theorem chord (hu : |x| ≤ 3/4) : |x| ≤ ‖phase x - 1‖ := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at hu ⊢
    exact chord_pos h hu
  · rw [abs_of_nonpos h] at hu ⊢
    have he := chord_pos (neg_nonneg.mpr h) hu
    rwa [phase_neg,← map_one (starRingEnd ℂ),← map_sub,Complex.norm_conj] at he

theorem geometric (hd : 0 < δ) (hl : δ ≤ |x|) (hu : |x| ≤ 3/4) (m n : ℕ) :
    ‖∑ j ∈ Ico m n, phase (j*x)‖ ≤ 2/δ := by
  have hh := hl.trans (chord hu)
  have hn := hd.trans_le hh
  rcases le_total m n with he|he
  · simp_rw [phase_nat_mul]
    rw [geom_sum_Ico (sub_ne_zero.mp (norm_pos_iff.mp hn)) he,norm_div]
    refine div_le_div₀ (by norm_num) ((norm_sub_le _ _).trans ?_) hd hh
    simp [norm_pow]; norm_num
  · rw [Ico_eq_empty_of_le he,sum_empty,norm_zero]
    positivity

def comb (l : ℕ) (x : ℝ) : ℂ := ∑ i ∈ range l, phase (i*x)

theorem comb_bound (hd : 0 < δ) (hl : δ ≤ |x|) (hu : |x| ≤ 3/4) (l : ℕ) :
    ‖comb l x‖ ≤ 2/δ := by simpa [comb] using geometric hd hl hu 0 l

end Height


end
end PrimeVariance
