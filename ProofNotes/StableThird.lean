module

public import ProofNotes.FourthThirdSign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite moment inequalities for simultaneous large values -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.AtOne
@[expose] public section

open Mixed Fractional Unweighted
variable {q d k n : ℕ} {σ : Sign} {X Y K H T R L C M D E b c a u v t y Z ρ η δ ε κ : ℝ}
variable {f : ℝ → ℂ}

variable {ι : Type*} {S : Finset ι} {g h r : ι → ℝ} {N B α β : ℝ}

theorem first_upper (hm : 0 < M) (hn : 0 < N) (hs : (S.card:ℝ) ≤ M)
    (hc : 0 ≤ C) (h₂ : (∑ i ∈ S, g i^2) ≤ C*M*N^2) :
    (∑ i ∈ S, g i) ≤ √C*M*N := by
  apply le_of_sq_le_sq _ (by positivity)
  refine (cauchy S g).trans ((mul_le_mul hs h₂ (sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity)).trans_eq ?_)
  rw [mul_pow,mul_pow,Real.sq_sqrt hc]
  ring

theorem small_third (hg : ∀ i ∈ S, 0 ≤ g i) (hm : 0 < M) (hn : 0 < N)
    (hs : (S.card:ℝ) ≤ M) (ht : 0 ≤ t) (h₂ : (∑ i ∈ S, g i^2) ≤ t^2*M*N^2) :
    (∑ i ∈ S, g i^((4:ℝ)/3)) ≤ M*(t*N)^((4:ℝ)/3) := by
  have hw := (interpolate hg).trans
    (mul_le_mul (cauchy S g) h₂ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have hs' := mul_le_mul hs h₂ (sum_nonneg fun _ _ => sq_nonneg _) hm.le
  have hi := hw.trans (mul_le_mul_of_nonneg_right hs' (by positivity))
  by_contra! h
  have hh := pow_lt_pow_left₀ h (by positivity) (by decide : 3 ≠ 0)
  rw [mul_pow,power_four (mul_nonneg ht hn.le)] at hh
  linarith

theorem rooted_third (hm : 0 < M) (hn : 0 < N) (ht : 0 ≤ t) :
    (M*(t*N)^((4:ℝ)/3))^(1/((4:ℝ)/3)) = M^(1/((4:ℝ)/3))*(t*N) := by
  rw [Real.mul_rpow hm.le (by positivity),one_div,Real.rpow_rpow_inv (by positivity) (by norm_num)]

/-- Passage to a smaller statistic by a mean-square approximation.
The normalizing mass need only dominate the cardinality. -/
theorem stable_third (hg : ∀ i ∈ S, 0 ≤ g i) (hh : ∀ i ∈ S, 0 ≤ h i)
    (hr : ∀ i ∈ S, 0 ≤ r i) (hle : ∀ i ∈ S, g i ≤ h i + r i)
    (hm : 0 < M) (hn : 0 < N) (hs : (S.card:ℝ) ≤ M) (hb : 0 < b) (ht : 0 ≤ t)
    (h₁ : M*((b+t)*N)^((4:ℝ)/3) ≤ ∑ i ∈ S, g i^((4:ℝ)/3))
    (h₂ : (∑ i ∈ S, r i^2) ≤ t^2*M*N^2) :
    M*(b*N)^((4:ℝ)/3) ≤ ∑ i ∈ S, h i^((4:ℝ)/3) := by
  let p := (4:ℝ)/3
  have hp : 0 < 1/p := by unfold p; norm_num
  have h₃ := small_third hr hm hn hs ht h₂
  have hu : (M*((b+t)*N)^p)^(1/p) ≤
      (∑ i ∈ S, h i^p)^(1/p) + (M*(t*N)^p)^(1/p) := by
    have H := Real.Lp_add_le S h r (by norm_num : 1 ≤ p)
    have h₄ (i : ι) (hi : i ∈ S) : |h i|^p = h i^p := by rw [abs_of_nonneg (hh i hi)]
    have h₅ (i : ι) (hi : i ∈ S) : |r i|^p = r i^p := by rw [abs_of_nonneg (hr i hi)]
    rw [sum_congr rfl h₄,sum_congr rfl h₅] at H
    apply le_trans _ (H.trans
      (add_le_add le_rfl (Real.rpow_le_rpow (sum_nonneg (fun i hi =>
        Real.rpow_nonneg (hr i hi) _)) h₃ hp.le)))
    apply Real.rpow_le_rpow (by positivity) (h₁.trans _) hp.le
    exact sum_le_sum fun i hi => Real.rpow_le_rpow (hg i hi)
      ((hle i hi).trans (le_abs_self _)) (by norm_num)
  unfold p at hu
  rw [rooted_third hm hn (add_nonneg hb.le ht),rooted_third hm hn ht] at hu
  by_contra! h'
  have hu' := Real.rpow_lt_rpow (sum_nonneg fun i hi => Real.rpow_nonneg (hh i hi) _) h' hp
  unfold p at hu'
  rw [rooted_third hm hn hb.le] at hu'
  linarith

/-- Lower mass for a large-values set using the second moment once,
and the four-thirds moment on the set itself. -/
theorem mass_of_third (hg : ∀ i ∈ S, 0 ≤ g i) (hm : 0 < M) (hn : 0 < N) (hc : 0 < C)
    (hd : 0 ≤ D) (h₁ : D*M*N^((4:ℝ)/3) ≤ ∑ i ∈ S, g i^((4:ℝ)/3))
    (h₂ : (∑ i ∈ S, g i^2) ≤ C*M*N^2) :
    D^3/C^2*M ≤ S.card := by
  have hw := (interpolate hg).trans
    (mul_le_mul (cauchy S g) h₂ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have hs' := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) S.card)
  have hi := (pow_le_pow_left₀ (by positivity) h₁ 3).trans
    (hw.trans (mul_le_mul_of_nonneg_right hs' (by positivity)))
  rw [mul_pow,mul_pow,power_four hn.le] at hi
  apply le_of_mul_le_mul_right _ (show 0 < C^2*M^2*N^4 by positivity)
  field_simp at hi ⊢
  linarith

theorem mass_above (hg : ∀ i ∈ S, 0 ≤ g i) (hm : 0 < M) (hn : 0 < N)
    (hs : (S.card:ℝ) ≤ M) (hc : 0 < C) (ht : 0 ≤ t) (hb : t ≤ b)
    (h₁ : M*(b*N)^((4:ℝ)/3) ≤ ∑ i ∈ S, g i^((4:ℝ)/3))
    (h₂ : (∑ i ∈ S, g i^2) ≤ C*M*N^2) :
    (b^((4:ℝ)/3)-t^((4:ℝ)/3))^3/C^2*M ≤ ((S.filter fun i => t*N ≤ g i).card:ℝ) := by
  let T := S.filter fun i => t*N ≤ g i
  let U := S.filter fun i => ¬t*N ≤ g i
  have ht' : T ⊆ S := filter_subset _ _
  have hu' : U ⊆ S := filter_subset _ _
  have hu : ∑ i ∈ U, g i^((4:ℝ)/3) ≤ M*(t*N)^((4:ℝ)/3) := by
    have hu₀ := (Nat.cast_le (α := ℝ)).mpr (card_le_card hu')
    have hi := sum_le_card_nsmul U (fun i => g i^((4:ℝ)/3)) ((t*N)^((4:ℝ)/3))
      (fun i hi => Real.rpow_le_rpow (hg i (hu' hi))
        (lt_of_not_ge (mem_filter.mp hi).2).le (by norm_num))
    rw [nsmul_eq_mul] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right (hu₀.trans hs) (by positivity))
  have h₃ : (∑ i ∈ T, g i^((4:ℝ)/3)) + (∑ i ∈ U, g i^((4:ℝ)/3)) =
      (∑ i ∈ S, g i^((4:ℝ)/3)) := sum_filter_add_sum_filter_not _ _ _
  refine mass_of_third (fun i hi => hg i (ht' hi)) hm hn hc
    (sub_nonneg.mpr (Real.rpow_le_rpow ht hb (by norm_num))) ?_
    ((sum_le_sum_of_subset_of_nonneg ht' (fun _ _ _ => sq_nonneg _)).trans h₂)
  rw [Real.mul_rpow (ht.trans hb) hn.le] at h₁
  rw [Real.mul_rpow ht hn.le] at hu
  linarith

end
end PrimeVariance.AtOne
