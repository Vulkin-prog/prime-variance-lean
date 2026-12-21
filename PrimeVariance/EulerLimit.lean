module

public import PrimeVariance.EulerModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The Gaussian limit for the full multiplicative model -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Gaussian

open Complex (I exp)
open scoped Topology Real
variable {H Y L X C D A B x y u v r a b : ℝ} {w W Φ : 𝓢(ℝ, ℂ)} {k n p q : ℕ}
variable {σ τ : Equiv.Perm (Fin k)}
variable {ι : Type*} {δ : ℝ} {a₁ a₂ b₁ b₂ z t : ℂ}
variable {m : ℕ} [NeZero m] {V : Box k} {i j : Fin k}
variable {S : Finset Nat.Primes} {α ε : ℝ}

theorem model_split (S : Finset Nat.Primes) (m q n : ℕ) [NeZero m] (hH : 0 < H) (V : Box k) :
    eulerModel S m q n H V =
      quotient H V * (primeBlock S m q n H V * zetaRest S H V) := by
  let z := ∏ p ∈ S, shape (localZ p) H V
  have hn : z ≠ 0 := prod_ne_zero_iff.mpr (fun p _ => local_shape_ne p.2.two_le hH V)
  have he : primeBlock S m q n H V = eulerModel S m q n H V * z⁻¹ := by
    simp only [primeBlock,correction,prod_mul_distrib,eulerModel,z,prod_inv_distrib]
  rw [he]
  change _ = _ * (_ * (z * _))
  have := quotient_ne hH V
  field_simp

def modelCost (k : ℕ) (α : ℝ) := badCost k α * regularCost k * Real.exp 1

theorem modelCost_one (k : ℕ) (α : ℝ) : 1 ≤ modelCost k α :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_badCost k α) (one_le_regularCost k)) (Real.one_le_exp_iff.mpr zero_le_one)

theorem model_bound (h : DivisorRange q X H α) (hm : 2 < m) (hn : 2 ≤ n)
    (hs : Adequate k H S) :
    CorrectionBound (k := k) H (modelCost k α) (eulerModel S m q n H) := by
  intro σ V
  rw [model_split _ _ _ _ h.height,norm_mul,norm_mul]
  have hw : ‖zetaRest S H (chart H σ V)‖ ≤ Real.exp 1 := by
    have hu := norm_sub_norm_le (zetaRest S H (chart H σ V)) 1
    rw [norm_one] at hu
    linarith [rest_bound h.height hs (chart H σ V),
      Real.exp_le_exp.mpr (inv_le_one_of_one_le₀ h.one)]
  have he := finite_bound h S hm hn σ V
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (mul_le_mul he hw (norm_nonneg _) ((norm_nonneg _).trans he)).trans_eq
    (by unfold modelCost; ring)

structure ModelData (k m q n : ℕ) (S : Finset Nat.Primes) (X H L C α : ℝ) : Prop where
  range : DivisorRange q X H α
  height : 2 ≤ H
  lower : 0 ≤ L
  upper : L ≤ C*H
  order : 2 < m
  truncate : 2 ≤ n
  full : Adequate k H S

theorem ModelData.toRange (d : ModelData k m q n S X H L C α)
    (hw : HasCompactSupport (⇑w)) (W : 𝓢(ℝ, ℂ)) :
    ModelRange (k := k) H L C (modelCost k α) w W (eulerModel S m q n H) :=
  ⟨d.height,d.lower,d.upper,model_continuous _ _ _ _ _ _,
    model_int hw d.height d.truncate W _ _ _ _ _,model_bound d.range d.order d.truncate d.full⟩

variable {l : Filter ι} {h x a : ι → ℝ} {M N Q : ι → ℕ} [∀ i, NeZero (M i)]
  {U : ι → Finset Nat.Primes}

theorem model_follows (hh : Tendsto h l atTop) (hn : Tendsto N l atTop)
    (hr : ∀ᶠ i in l, ModelData k (M i) (Q i) (N i) (U i) (x i) (h i) (a i) C α) :
    Follows (k := k) l h (fun i => eulerModel (U i) (M i) (Q i) (N i) (h i)) := by
  intro σ V hd
  have he := finite_limit (M := M) (Q := Q) (x := x) (α := α) U hh hn
    (hr.mono (fun _ hi => ⟨hi.range,hi.order⟩)) σ V
  have hu := rest_limit (k := k) (U := U) hh (hr.mono (fun _ hi => hi.full))
    (fun i => chart (h i) σ V)
  have ht := ((quotient_limit hd σ).comp hh).mul (he.mul hu)
  rw [mul_one,mul_one] at ht
  apply ht.congr'
  filter_upwards [hr] with i hi
  rw [model_split _ _ _ _ hi.range.height]
  simp only [Function.comp_apply]
  ring

/-- All Euler factors are included. The finite set can depend arbitrarily on
the parameters as long as it contains a sufficiently long initial segment. -/
theorem model_limit [l.IsCountablyGenerated]
    (hw : HasCompactSupport (⇑w)) (hw' : ∀ t ≤ 0, w t = 0)
    (hΦ : ∀ t ≤ 0, Φ t = 0) (hh : Tendsto h l atTop) (hn : Tendsto N l atTop)
    (hr : ∀ᶠ i in l, ModelData k (M i) (Q i) (N i) (U i) (x i) (h i) (a i) C α) (σ : Sign) :
    Tendsto (fun i => avgPower k (modelSum (S := U i) (m := M i) (Q i) (N i)
      (h i) (a i) w (Smooth.G σ Φ)) / (h i:ℂ)^k) l (𝓝 (gaussianMass k w Φ : ℂ)) := by
  have he := compare hw hw' hΦ (modelCost_one k α) hh σ
    (hr.mono (fun _ hi => hi.toRange hw _)) (model_follows hh hn hr)
  apply he.congr'
  filter_upwards [hr] with i hi
  rw [model_power hw hi.height hi.truncate]


end Gaussian

end
end PrimeVariance
