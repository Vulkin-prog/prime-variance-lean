module

public import PrimeVariance.Short
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite square mean estimates used in §8 -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

namespace Exc

variable {ι κ : Type*} {S : Finset ι} {T : Finset κ} {A B C : ℝ} {a : ι → ℝ}
  {F : ι → κ → ℂ}

theorem mixed_cs {f g : κ → ℂ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hf : ∑ r ∈ T, ‖f r‖^2 ≤ A^2*C) (hg : ∑ r ∈ T, ‖g r‖^2 ≤ B^2*C) :
    ∑ r ∈ T, ‖f r‖*‖g r‖ ≤ A*B*C := by
  apply le_of_sq_le_sq _ (by positivity)
  exact (sum_mul_sq_le_sq_mul_sq T (fun r => ‖f r‖) (fun r => ‖g r‖)).trans
    ((mul_le_mul hf hg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq (by ring))

/-- Triangle inequality for a square mean, allowing zero envelope terms. -/
theorem sum_sq (hC : 0 ≤ C) (ha : ∀ i ∈ S, 0 ≤ a i)
    (h : ∀ i ∈ S, ∑ r ∈ T, ‖F i r‖^2 ≤ (a i)^2*C) :
    ∑ r ∈ T, ‖∑ i ∈ S, F i r‖^2 ≤ (∑ i ∈ S, a i)^2*C := by
  apply (sum_le_sum (fun r _ => pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S (fun i => F i r)) 2)).trans
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  rw [sum_comm]
  exact sum_le_sum fun j hj => mixed_cs (ha _ hj) (ha _ hi) hC (h _ hj) (h _ hi)

theorem sum_sq_le (hC : 0 ≤ C) (ha : ∀ i ∈ S, 0 ≤ a i) (hA : ∑ i ∈ S, a i ≤ A)
    (h : ∀ i ∈ S, ∑ r ∈ T, ‖F i r‖^2 ≤ (a i)^2*C) :
    ∑ r ∈ T, ‖∑ i ∈ S, F i r‖^2 ≤ A^2*C :=
  (sum_sq hC ha h).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg ha) hA _) hC)

theorem sum_sq_const (hC : 0 ≤ C) (hS : (S.card : ℝ) ≤ A)
    (h : ∀ i ∈ S, ∑ r ∈ T, ‖F i r‖^2 ≤ C) :
    ∑ r ∈ T, ‖∑ i ∈ S, F i r‖^2 ≤ A^2*C := by
  apply sum_sq_le hC (a := fun _ => 1) (fun _ _ => zero_le_one) (by simpa using hS)
  simpa only [one_pow,one_mul] using h

theorem scale_sq {f g : κ → ℂ} (h : ∀ r ∈ T, ‖f r‖ ≤ A*‖g r‖)
    (hg : ∑ r ∈ T, ‖g r‖^2 ≤ C) : ∑ r ∈ T, ‖f r‖^2 ≤ A^2*C := by
  apply (sum_le_sum (fun r hr => pow_le_pow_left₀ (norm_nonneg _) (h r hr) 2)).trans
  simp only [mul_pow,← mul_sum]
  exact mul_le_mul_of_nonneg_left hg (sq_nonneg _)


/-- A boundary term at the final index, interior differences elsewhere. -/
def edge {α : Type*} [Sub α] (p : ℕ) (g : ℕ → α) (j : ℕ) :=
  if j = p then g j else g j - g (j+1)

theorem edge_sum {α : Type*} [AddCommGroup α] {p i : ℕ} (g : ℕ → α)
    (hi : i ∈ Icc 1 p) :
    ∑ j ∈ Icc 1 p with i ≤ j, edge p g j = g i := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  have he : (Icc 1 p).filter (fun j => i ≤ j) = Ico i (p+1) := by ext; simp; omega
  rw [he,sum_Ico_succ_top hu]
  have h : ∑ j ∈ Ico i p, edge p g j = -∑ j ∈ Ico i p, (g (j+1)-g j) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j hj => by simp [edge,(mem_Ico.mp hj).2.ne]
  rw [h,sum_Ico_sub g hu]
  simp [edge]

theorem edge_total {p : ℕ} {a : ℕ → ℝ} (hA : 0 ≤ A)
    (h : (∑ j ∈ Ico 1 p, a j) + B ≤ A) :
    (∑ j ∈ Icc 1 p, if j = p then B else a j) ≤ A := by
  by_cases hp : 1 ≤ p
  · rw [show Icc 1 p = Ico 1 (p+1) by ext; simp, sum_Ico_succ_top hp]
    convert h using 2
    · exact sum_congr rfl fun j hj => ite_eq_right (mem_Ico.mp hj).2.ne
    · exact ite_eq_left rfl
  · rw [Icc_eq_empty_of_lt (by omega : p < 1),sum_empty]; exact hA

theorem uniform_total {p : ℕ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hp : (p:ℝ) ≤ C) :
    (∑ j ∈ Icc 1 p, if j = p then B else A) ≤ C*A+B := by
  apply edge_total (by positivity)
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans hp) hA) _

/-- Abel summation on positive integers. -/
theorem by_prefix (p : ℕ) (w g : ℕ → ℂ) :
    ∑ i ∈ Icc 1 p, w i * g i =
      ∑ j ∈ Icc 1 p, edge p w j * ∑ i ∈ Icc 1 j, g i := by
  have h (j : ℕ) (hj : j ∈ Icc 1 p) : Icc 1 j = (Icc 1 p).filter (fun i => i ≤ j) := by
    have := (mem_Icc.mp hj).2
    ext; simp; omega
  conv_rhs =>
    arg 2; ext j
    rw [mul_sum]
  rw [sum_congr rfl (fun j hj => show (∑ i ∈ Icc 1 j, edge p w j * g i) =
    ∑ i ∈ Icc 1 p with i ≤ j, edge p w j * g i by rw [← h j hj])]
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter,← sum_mul,edge_sum _ hi]



end Exc

end Mixed

end
end PrimeVariance
