module

public import ProofNotes.IntervalLift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The extended lower bound from only the short prime count -/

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

/-- Both assertions in Theorem 1.5 with the extended logarithmic width.
Only meant for use above the new entry threshold. -/
def WideLower (f : ℝ → ℂ) : Prop :=
  ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ (Z : ℝ) (q : ℕ) [NeZero q],
    entry X Z * X^δ ≤ (q:ℝ) → (q:ℝ) ≤ Z → Z ≤ X →
    let M := Z*(energyOn 1 f * amount q X Z - ε * Real.log X)
    M ≤ Dvariance q f X Z ∧ (q%4 ≠ 2 → ∀ σ, M ≤ mean q σ (fun χ => ‖Mixed.D f X Z χ‖^2))

theorem wide_lower (hp : ShortPNT) (hf : BoundedVariationOn φ (Set.Icc 0 1)) :
    WideLower φ := by
  intro δ ε hd he
  filter_upwards [extended_lift hp hf hd he,extended_primitive hp hf hd he]
    with X hc hm Z q hq hl hqz hzx
  have heq : primeSum φ X Z 1 (q := q) = Mixed.D φ X Z :=
    funext fun _ => primeSum_one _ _ _ _
  rw [Dvariance_eq,← heq]
  exact ⟨hc (NeZero.pos q) hl hqz hzx,hm (NeZero.pos q) hl hqz hzx⟩

/-- The gain in width is a finite comparison. The variance theorem
above also needs a power margin over the entry threshold. -/
theorem width_improvement (hx : 1 ≤ X) (hq : 0 < q)
    (ht : entry X Z ≤ q) (hqz : (q:ℝ) ≤ Z) (hzx : Z ≤ X) :
    energyOn 1 φ * Real.log (q/shortThreshold X Z) +
      energyOn 1 φ * Real.log X / 60 ≤ energyOn 1 φ * amount q X Z := by
  have h := mul_le_mul_of_nonneg_left (gain_log hx hq hqz hzx ht) (energyOn_nonneg 1 φ)
  linarith only [h]

theorem entry_large (hx : 0 < X) (hz : 0 < Z) (hl : X^(4/5:ℝ) ≤ Z) :
    entry X Z = X^(11/12:ℝ) / Z^(1/6:ℝ) := by
  have ht : X^(3/5:ℝ) ≤ cubeThreshold X Z := by
    rw [cubeThreshold,Real.mul_rpow hx.le hz.le]
    calc
      _ = X^(1/3:ℝ)*(X^(4/5:ℝ))^(1/3:ℝ) := by
        rw [← Real.rpow_mul hx.le,← Real.rpow_add hx]; norm_num
      _ ≤ _ := by gcongr
  rw [entry,shortThreshold,max_eq_right ht,cubeThreshold,Real.mul_rpow hx.le hz.le,
    ← mul_assoc,← Real.rpow_add hx,Real.sqrt_eq_rpow]
  rw [div_eq_div_iff (by positivity) (by positivity),mul_assoc,← Real.rpow_add hz]
  norm_num

theorem entry_high (hx : 0 < X) (hz : 0 < Z) (hl : X^(4/5:ℝ) ≤ Z) :
    entry X Z * X^(1/60:ℝ) ≤ X^(4/5:ℝ) := by
  rw [entry_large hx hz hl,div_mul_eq_mul_div,div_le_iff₀ (by positivity),← Real.rpow_add hx]
  calc
    _ = X^(4/5:ℝ)*(X^(4/5:ℝ))^(1/6:ℝ) := by
      rw [← Real.rpow_mul hx.le,← Real.rpow_add hx]; norm_num
    _ ≤ _ := by gcongr

theorem endpoint_high (hx : 0 < X) (hz : 0 < Z) (hn : 0 < N) (hl : X^(4/5:ℝ) ≤ N) :
    endpoint X Z N = √(N*Z/X) := by
  apply min_eq_left
  apply le_of_sq_le_sq _ (by positivity)
  have he : (X^(9/10:ℝ))^2 = X*X^(4/5:ℝ) := by
    rw [← Real.rpow_mul_natCast hx.le,mul_comm X,← Real.rpow_add_one hx.ne']; norm_num
  rw [Real.sq_sqrt (by positivity),div_pow,he,mul_pow,Real.sq_sqrt hz.le]
  field_simp
  exact hl

/-- The factor 3/2 is recovered at X^(4/5), including the boundary.
This concerns origin X and both types of variance. -/
def TopLower (f : ℝ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ (Z : ℝ) (q : ℕ) [NeZero q],
    X^(4/5:ℝ) ≤ (q:ℝ) → (q:ℝ) ≤ Z → Z ≤ X →
    let M := Z*(energyOn 1 f * (3/2 * Real.log (q / cubeThreshold X Z)) - ε * Real.log X)
    M ≤ Dvariance q f X Z ∧ (q%4 ≠ 2 → ∀ σ, M ≤ mean q σ (fun χ => ‖Mixed.D f X Z χ‖^2))

theorem WideLower.top (h : WideLower φ) : TopLower φ := by
  intro ε he
  filter_upwards [h (1/60) ε (by norm_num) he,eventually_gt_atTop (0:ℝ)]
    with X hb hx Z q hq hl hqz hzx
  have hn := Nat.cast_pos (α:=ℝ) |>.mpr (NeZero.pos q)
  have hz := hn.trans_le hqz
  have ht := (entry_high hx hz (hl.trans hqz)).trans hl
  have h₁ := hb Z q ht hqz hzx
  unfold amount at h₁
  rw [endpoint_high hx hz hn hl,short_width hx hz (NeZero.pos q)] at h₁
  exact h₁

theorem top_lower (hp : ShortPNT) (hf : BoundedVariationOn φ (Set.Icc 0 1)) :
    TopLower φ := (wide_lower hp hf).top

end
end PrimeVariance.IntervalPair
