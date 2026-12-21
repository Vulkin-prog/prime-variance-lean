module

public import PrimeVariance.PrimeInput
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The hybrid first moment from individual prime estimates -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

/-- The sums in Theorem 1.5 and Lemma 10.1. -/
def D (f : ℝ → ℂ) (X Z : ℝ) {m : ℕ} (χ : DC m) : ℂ :=
  ∑ n ∈ interval X Z, mangoldtWeight (sample f X Z) n * χ n

theorem short_grid {X Z : ℝ} (hZ : 1 ≤ Z) (hz : Z ≤ X) : Grid X Z 1 (2*X) :=
  ⟨by linarith,hZ,by norm_num,by norm_num,by linarith,by linarith⟩

theorem SharpTwists.D_bound {X Z B : ℝ} (h : SharpTwists (2*X) B)
    (hZ : 1 ≤ Z) (hz : Z ≤ X) {m : ℕ} [NeZero m] (hm : (m : ℝ) ≤ (2*X)^2)
    {χ : DC m} (hχ : χ ≠ 1) {f : ℝ → ℂ} (hf : BoundedVariationOn f (Set.Icc 0 1)) :
    ‖D f X Z χ‖ ≤ 4 * B * radius f 1 := by
  have g := short_grid hZ hz
  have eq : D f X Z χ = ∑ n ∈ PrimeVariance.interval X (1*Z), centred χ n * sample f X Z n := by
    rw [one_mul]
    refine sum_congr rfl fun n _ => ?_
    rw [centred, pole,ite_eq_right hχ,sub_zero,mangoldtWeight,mul_right_comm]
  rw [eq]
  exact h.weighted hm χ g.within (g.samples hf)

theorem family_size {S : ℝ} (hS : 0 ≤ S) {a : ℕ} (ha : 0 < a) {F : Finset ℕ}
    (hF : Within F (2*S)) (A : ∀ s, Finset (DC (s*a))) :
    ∑ s ∈ F, ((A s).card : ℝ) ≤ 4*S^2*a := by
  calc
    _ ≤ ∑ _s ∈ F, 2*S*a := by
      refine sum_le_sum fun s hs => ?_
      obtain ⟨hh,h'⟩ := hF s hs
      have : NeZero (s*a) := ⟨(Nat.mul_pos hh ha).ne'⟩
      apply (Nat.cast_le.mpr ((card_le_totient _).trans (Nat.totient_le _))).trans
      rw [Nat.cast_mul]
      gcongr
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (card_within hF (by positivity))
        (by positivity : 0 ≤ 2*S*a)).trans_eq (by ring)

/-- Stronger first term of (10.1), conditional here on the uniform prime
estimate. No lower cutoff on s and no primitivity condition are needed. -/
theorem UniformTwists.hybrid (h : UniformTwists) {f : ℝ → ℂ}
    (hf : BoundedVariationOn f (Set.Icc 0 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ {Z : ℝ}, 1 ≤ Z → Z ≤ X → ∀ {S : ℝ}, 0 ≤ S →
      ∀ {a : ℕ}, 0 < a → S*a ≤ X^2 → ∀ {F : Finset ℕ}, Within F (2*S) →
      ∀ (A : ∀ s, Finset (DC (s*a))), (∀ s ∈ F, ∀ χ ∈ A s, χ ≠ 1) →
      ∑ s ∈ F, ∑ χ ∈ A s, ‖D f X Z χ‖ ≤
        16 * radius f 1 * X^δ * (S^2*a * Real.sqrt X) := by
  filter_upwards [h δ hδ,eventually_gt_atTop 0] with X hX hx Z hZ hz S hS a ha
    hsa F hF A hA
  have hD := ((short_grid hZ hz).samples hf).nonneg
  let B := Real.sqrt X * X^δ
  have hb : 0 ≤ B := by unfold B; positivity
  calc
    _ ≤ ∑ s ∈ F, (A s).card * (4*B*radius f 1) := by
      refine sum_le_sum fun s hs => ?_
      obtain ⟨hh,h'⟩ := hF s hs
      have : NeZero (s*a) := ⟨(Nat.mul_pos hh ha).ne'⟩
      have hc : ((s*a : ℕ) : ℝ) ≤ (2*X)^2 := by
        rw [Nat.cast_mul]
        apply (mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg a)).trans
        nlinarith
      exact (sum_le_sum (fun χ hχ => hX.D_bound hZ hz hc (hA _ hs χ hχ) hf)).trans_eq
        (by rw [sum_const,nsmul_eq_mul])
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (family_size hS ha hF A)
        (by positivity : 0 ≤ 4*B*radius f 1)).trans_eq (by unfold B; ring)

end Mixed

end
end PrimeVariance
