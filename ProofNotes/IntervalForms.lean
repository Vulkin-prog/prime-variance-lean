module

public import ProofNotes.IntervalLower
public import PrimeVariance.Subdivision
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Explicit powers on the two sides of the break -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.IntervalPair
@[expose] public section

open Mixed Vaughan Sift Height
open scoped Moebius SchwartzMap FourierTransform
variable {ι κ : Type*} {F : Finset ι} {G₀ : Finset κ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G V W₀ E Δ z x y u v δ ε θ ν : ℝ}
variable {q a d e i j k l m n p r t₀ u₀ h₀ J : ℕ} {s I : Finset ℕ}
variable {f b : ℕ → ℂ} {F₀ : ℝ → ℂ} {Φ W : 𝓢(ℝ,ℂ)} {c σ : Sign}
variable {ω : ι → ℕ → ℂ} {w : ι → ℝ} {a₁ a₂ a₃ : ι → ℂ}
variable {G₁ G₂ G₃ : List Factor} {p₁ p₂ p₃ : Factor}
variable {A₀ B₀ C₀ : ArithmeticFunction ℝ}
open Smooth Exc Translate
variable {χ : DC q} {t₁ o N₀ s₀ l₀ v₀ p₀ : ℕ} {k₀ : ℤ} {φ ψ : ℝ → ℂ}
variable {η ξ ρ α β γ : ℝ}
open MeasureTheory

theorem entry_small (hx : 0 < X) (hz : 0 < Z) (hl : Z ≤ X^(4/5:ℝ)) :
    entry X Z = X^(71/60:ℝ) / √Z := by
  have ht : cubeThreshold X Z ≤ X^(3/5:ℝ) := by
    rw [cubeThreshold,Real.mul_rpow hx.le hz.le]
    calc
      _ ≤ X^(1/3:ℝ)*(X^(4/5:ℝ))^(1/3:ℝ) := by gcongr
      _ = _ := by rw [← Real.rpow_mul hx.le,← Real.rpow_add hx]; norm_num
  rw [entry,shortThreshold,max_eq_left ht,← Real.rpow_add hx]
  norm_num

theorem entry_full (hx : 0 < X) (hl : 1 ≤ X) :
    entry X X = X^(3/4:ℝ) := by
  rw [entry_large hx hx (Real.rpow_le_self_of_one_le hl (by norm_num)),← Real.rpow_sub hx]
  norm_num

theorem endpoint_low (hx : 0 < X) (hz : 0 < Z) (hn : 0 < N) (hl : N ≤ X^(4/5:ℝ)) :
    endpoint X Z N = N*√Z / X^(9/10:ℝ) := by
  apply min_eq_right
  apply le_of_sq_le_sq _ (by positivity)
  have he : (X^(9/10:ℝ))^2 = X*X^(4/5:ℝ) := by
    rw [← Real.rpow_mul_natCast hx.le,mul_comm X,← Real.rpow_add_one hx.ne']; norm_num
  rw [Real.sq_sqrt (by positivity),div_pow,he,mul_pow,Real.sq_sqrt hz.le]
  field_simp
  exact hl

theorem amount_low (hx : 0 < X) (hz : 0 < Z) (hq : 0 < q) (hl : (q:ℝ) ≤ X^(4/5:ℝ)) :
    amount q X Z = 2*Real.log q - 9/10*Real.log X - 1/2*Real.log Z := by
  have hn := Nat.cast_pos (α:=ℝ) |>.mpr hq
  rw [amount,width,endpoint_low hx hz hn hl,Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),Real.log_div hz.ne' hn.ne',
    Real.log_mul hn.ne' (by positivity),Real.log_sqrt hz.le,Real.log_rpow hx]
  ring

theorem amount_high (hx : 0 < X) (hz : 0 < Z) (hq : 0 < q) (hl : X^(4/5:ℝ) ≤ (q:ℝ)) :
    amount q X Z = 3/2*Real.log (q / cubeThreshold X Z) := by
  rw [amount,endpoint_high hx hz (by positivity) hl,short_width hx hz hq]

/-- At the origin and scale of §11 the only analytic input needed for
both extended statements is the ordinary short prime count. -/
theorem by_prime_count (hp : PrimeCountGM) (hf : BoundedVariationOn φ (Set.Icc 0 1)) :
    WideLower φ ∧ TopLower φ :=
  ⟨wide_lower hp.short hf,top_lower hp.short hf⟩

end
end PrimeVariance.IntervalPair
