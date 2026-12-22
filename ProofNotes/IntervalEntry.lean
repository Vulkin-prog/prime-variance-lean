module

public import ProofNotes.IntervalAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The new threshold on q and endpoint of the test band -/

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

/-- In the range Z ≥ X^(4/5), this equals X^(11/12) / Z^(1/6). -/
def entry (X Z : ℝ) := X^(7/12:ℝ) * shortThreshold X Z / √Z

/-- Only the second branch restricts the band when q is below X^(4/5). -/
def endpoint (X Z N : ℝ) := min √(N*Z/X) (N*√Z / X^(9/10:ℝ))

theorem threshold_lower (hx : 0 < X) (hz : 0 < Z) (hZX : Z ≤ X) :
    X^(1/6:ℝ)*√Z ≤ shortThreshold X Z := by
  apply le_trans _ (le_max_right _ _)
  rw [cubeThreshold,Real.mul_rpow hx.le hz.le,Real.sqrt_eq_rpow,
    show (1:ℝ)/2 = 1/6+1/3 by norm_num,Real.rpow_add hz,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc
    _ ≤ X^(1/6:ℝ)*X^(1/6:ℝ) := by gcongr
    _ = _ := by rw [← Real.rpow_add hx]; norm_num

theorem entry_lower (hx : 0 < X) (hz : 0 < Z) (hZX : Z ≤ X) :
    X^(3/4:ℝ) ≤ entry X Z := by
  rw [entry,le_div_iff₀ (by positivity)]
  calc
    _ = X^(7/12:ℝ)*(X^(1/6:ℝ)*√Z) := by
      rw [← mul_assoc,← Real.rpow_add hx]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (threshold_lower hx hz hZX) (by positivity)

theorem entry_threshold (hx : 1 ≤ X) (hz : 0 < Z) (hZX : Z ≤ X) :
    shortThreshold X Z * X^(1/12:ℝ) ≤ entry X Z := by
  have hx' := zero_lt_one.trans_le hx
  have ht := (cubeThreshold_pos hx' hz).trans_le (le_max_right (X^(3/5:ℝ)) _)
  have ht' : 0 < shortThreshold X Z := ht
  rw [entry,le_div_iff₀ (by positivity)]
  calc
    _ ≤ shortThreshold X Z * X^(1/12:ℝ) * √X := by gcongr
    _ = _ := by
      rw [Real.sqrt_eq_rpow,mul_assoc,← Real.rpow_add hx',mul_comm]
      norm_num

theorem entry_dominates (hx : 1 ≤ X) (hz : 0 < Z) (hZX : Z ≤ X) :
    shortThreshold X Z ≤ entry X Z := by
  have ht : 0 < shortThreshold X Z := (cubeThreshold_pos (zero_lt_one.trans_le hx) hz).trans_le
    (le_max_right _ _)
  exact (le_mul_of_one_le_right ht.le (Real.one_le_rpow hx (by norm_num))).trans
    (entry_threshold hx hz hZX)

theorem endpoint_pos (hx : 0 < X) (hz : 0 < Z) (hn : 0 < N) : 0 < endpoint X Z N := by
  unfold endpoint
  positivity

theorem endpoint_sq (hx : 0 < X) (hz : 0 < Z) (hn : 0 < N) :
    X*endpoint X Z N ^ 2 ≤ N*Z :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (endpoint_pos hx hz hn).le
    (min_le_left _ _) 2) hx.le).trans_eq (by rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hx.ne'])

theorem endpoint_weight (hx : 0 < X) (hz : 0 < Z) (hn : 0 < N) :
    X*endpoint X Z N ^ 2*X^(4/5:ℝ) ≤ Z*N^2 := by
  have he : (X^(9/10:ℝ))^2 = X*X^(4/5:ℝ) := by
    rw [← Real.rpow_mul_natCast hx.le,mul_comm X,← Real.rpow_add_one hx.ne']
    norm_num
  calc
    _ ≤ X*(N*√Z / X^(9/10:ℝ))^2*X^(4/5:ℝ) := by
      have := endpoint_pos hx hz hn
      gcongr
      exact min_le_right _ _
    _ = _ := by rw [div_pow,mul_pow,he,Real.sq_sqrt hz.le]; field_simp

/-- The extension is quantitative even in the second branch. -/
theorem endpoint_gain (hx : 1 ≤ X) (hz : 0 < Z) (hZX : Z ≤ X) (hn : entry X Z ≤ N) :
    (Z/shortThreshold X Z)*X^(1/60:ℝ) ≤ endpoint X Z N := by
  have hx' := zero_lt_one.trans_le hx
  have ht : 0 < shortThreshold X Z :=
    (cubeThreshold_pos hx' hz).trans_le (le_max_right _ _)
  have he := (entry_threshold hx hz hZX).trans hn
  apply le_min
  · apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hx',mul_pow,div_pow,div_mul_eq_mul_div,div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    calc
      _ = (X*Z) * (Z * X^(1/30:ℝ)) := by
        rw [← Real.rpow_mul_natCast hx'.le,show 1/60*(↑(2:ℕ):ℝ) = 1/30 by norm_num]
        ring
      _ ≤ shortThreshold X Z ^ 3 * (Z * X^(1/12:ℝ)) := by
        have := threshold_cube hx' hz
        gcongr; norm_num
      _ = (shortThreshold X Z * X^(1/12:ℝ))*Z*shortThreshold X Z^2 := by ring
      _ ≤ _ := by gcongr
  · rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div,div_mul_eq_mul_div,
      div_le_iff₀ ht]
    have h₁ := threshold_lower hx' hz hZX
    have h₂ : X^(1/3:ℝ)*Z ≤ shortThreshold X Z ^ 2 := by
      have hh := pow_le_pow_left₀ (by positivity) h₁ 2
      rw [mul_pow,Real.sq_sqrt hz.le,← Real.rpow_mul_natCast hx'.le] at hh
      norm_num at hh
      exact hh
    calc
      _ = X^(7/12:ℝ) * (X^(1/3:ℝ)*Z) := by
        rw [mul_assoc,← Real.rpow_add hx',mul_comm Z,← mul_assoc,← Real.rpow_add hx']
        norm_num
      _ ≤ X^(7/12:ℝ) * shortThreshold X Z ^ 2 := by gcongr
      _ = entry X Z*√Z*shortThreshold X Z := by
        unfold entry
        rw [div_mul_cancel₀ _ (by positivity)]
        ring
      _ ≤ _ := by gcongr

end
end PrimeVariance.IntervalPair
