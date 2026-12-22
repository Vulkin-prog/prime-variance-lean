module

public import ProofNotes.CountingWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removing prime powers and the small prime cutoff

Both changes cost O(√X) in a single character sum, uniformly in the
modulus. No upper estimate for the mean square of the main sum is used. -/

open Finset Filter ArithmeticFunction
open scoped Real SchwartzMap Classical ComplexConjugate Topology
noncomputable section
namespace PrimeVariance.Unweighted
@[expose] public section

open Mixed Vaughan

variable {X T : ℝ} {q n : ℕ}

/-- The actual primes in [1,X]. -/
def primes (X : ℝ) : Finset ℕ := (initial X).filter Nat.Prime

/-- The logarithmic prime weight. -/
def logWeight (n : ℕ) : ℝ := Real.log n

/-- The count is a real sum with unit weights. -/
def ones (_ : ℕ) : ℝ := 1

/-- Proper prime powers are the discrepancy between ψ and θ. -/
def excess (n : ℕ) : ℝ := Λ n - if n.Prime then Real.log n else 0

theorem excess_zero (h : n.Prime) : excess n = 0 := by
  rw [excess,ite_eq_left h,vonMangoldt_apply_prime h,sub_self]

theorem excess_nonneg (n : ℕ) : 0 ≤ excess n := by
  by_cases h : n.Prime
  · rw [excess_zero h]
  · rw [excess,ite_eq_right h,sub_zero]
    exact vonMangoldt_nonneg

theorem excess_total (X : ℝ) :
    ∑ n ∈ initial X, excess n = Chebyshev.psi X - Chebyshev.theta X := by
  simp only [excess,sum_sub_distrib,initial_psi,← sum_filter]
  rw [← interval_start]
  simp [Chebyshev.theta,interval]

theorem error_prime (hx : 1 < X) (h : n.Prime) :
    |Λ n * ratio X n - Real.log X| ≤
      if n ∈ initial (X^(1/4:ℝ)) then Real.log X else 0 := by
  have hp := zero_lt_one.trans hx
  have hz : 0 < X^(1/4:ℝ) := by positivity
  have hn : (1:ℝ) < n := by exact_mod_cast h.one_lt
  rw [vonMangoldt_apply_prime h]
  split_ifs with hmem
  · have hm : (n:ℝ) ≤ X^(1/4:ℝ) := ((in_initial hz.le _).mp hmem).2
    have hu := Real.log_le_log (zero_lt_one.trans hn) hm
    rw [Real.log_rpow hp] at hu
    have h₀ := Real.log_pos hn
    have h₁ := ratio_pos hx n
    have h₂ := mul_le_mul_of_nonneg_left (ratio_upper hx n) h₀.le
    exact abs_le.mpr ⟨by nlinarith [Real.log_pos hx],by linarith [Real.log_pos hx]⟩
  · have hlt : X^(1/4:ℝ) < (n:ℝ) := lt_of_not_ge
      (fun z => hmem ((in_initial hz.le _).mpr ⟨h.pos,z⟩))
    rw [ratio,max_eq_right hlt.le,mul_div_cancel₀ _ (Real.log_pos hn).ne',sub_self,abs_zero]

theorem error_at (hx : 1 < X) (n : ℕ) :
    |Λ n * ratio X n - (if n.Prime then Real.log X else 0)| ≤
      4 * excess n + if n ∈ initial (X^(1/4:ℝ)) then Real.log X else 0 := by
  by_cases h : n.Prime
  · rw [ite_eq_left h,excess_zero h,mul_zero,zero_add]
    exact error_prime hx h
  · have h₀ : 0 ≤ Λ n := vonMangoldt_nonneg
    have h₁ := mul_le_mul_of_nonneg_left (ratio_upper hx n) h₀
    simp only [excess,ite_eq_right h,sub_zero,abs_of_nonneg (mul_nonneg h₀ (ratio_pos hx n).le)]
    split_ifs <;> linarith [Real.log_pos hx]

theorem tiny_primes (hx : 1 < X) :
    (∑ n ∈ initial X, if n ∈ initial (X^(1/4:ℝ)) then Real.log X else 0)
      ≤ 4 * √X := by
  have hp := zero_lt_one.trans hx
  let T := X^(1/4:ℝ)
  have ht : 0 < T := by unfold T; positivity
  have hu : T ≤ X :=
    (Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num : (1:ℝ)/4 ≤ 1)).trans_eq (Real.rpow_one X)
  have hi : initial T ⊆ initial X := Icc_subset_Icc le_rfl (Nat.floor_mono hu)
  rw [← sum_filter,show (initial X).filter (· ∈ initial T) = initial T by
    ext n; simp only [mem_filter]; exact and_iff_right_of_imp (fun hn => hi hn),
    sum_const,nsmul_eq_mul]
  have hc : ((initial T).card : ℝ) ≤ T := by
    simp only [initial,Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.floor_le ht.le
  have he : T*T = √X := by
    rw [Real.sqrt_eq_rpow,show T*T = X^((1:ℝ)/4+1/4) from (Real.rpow_add hp _ _).symm]
    norm_num
  have hl : Real.log X ≤ 4*T := by
    have z := Real.log_le_rpow_div hp.le (by norm_num : (0:ℝ)<1/4)
    unfold T
    linarith
  exact (mul_le_mul hc hl (Real.log_pos hx).le ht.le).trans_eq (by rw [← he]; ring)

/-- A common estimate with no normalization by the number of characters. -/
theorem remove_nonprimes (a w : ℕ → ℝ) (χ : DC q) :
    ‖twist (initial X) a χ - twist (primes X) w χ‖ ≤
      ∑ n ∈ initial X, |a n - if n.Prime then w n else 0| := by
  rw [twist,twist,primes,sum_filter,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro n _
  rw [show (if n.Prime then (w n:ℂ)*χ n else 0) =
      ((if n.Prime then w n else (0:ℝ)):ℂ) * χ n by split_ifs <;> simp,
    ← sub_mul]
  split_ifs <;> rw [← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs] <;>
    exact mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)

theorem chebyshev_error (X : ℝ) (χ : DC q) :
    ‖A X χ - twist (primes X) logWeight χ‖ ≤ Chebyshev.psi X - Chebyshev.theta X := by
  refine (remove_nonprimes _ _ _).trans_eq ?_
  change ∑ n ∈ initial X, |excess n| = _
  rw [← excess_total]
  exact sum_congr rfl fun n _ => abs_of_nonneg (excess_nonneg n)

theorem clipped_twist (hx : 1 < X) (χ : DC q) :
    primeSum (clipped X) 0 X 1 χ = twist (initial X) (fun n => Λ n * ratio X n) χ := by
  simp only [primeSum,one_mul,interval_start,twist,mangoldtWeight,sample_clipped hx,
    Complex.ofReal_mul]

theorem scaled_twist (X : ℝ) (χ : DC q) :
    twist (primes X) (fun _ => Real.log X) χ =
      (Real.log X : ℂ) * twist (primes X) ones χ := by
  simp only [twist,ones,Complex.ofReal_one,one_mul,mul_sum]

theorem counting_error (hx : 1 < X) (χ : DC q) :
    ‖primeSum (clipped X) 0 X 1 χ - (Real.log X : ℂ) * twist (primes X) ones χ‖ ≤
      4 * (Chebyshev.psi X - Chebyshev.theta X) + 4 * √X := by
  rw [clipped_twist hx,← scaled_twist]
  refine (remove_nonprimes _ _ _).trans ((sum_le_sum (fun n _ => error_at hx n)).trans ?_)
  rw [sum_add_distrib,← mul_sum,excess_total]
  exact add_le_add le_rfl (tiny_primes hx)

/-- One constant valid for all characters of all moduli for X > 1. -/
theorem uniform_errors :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, 1 < X → ∀ {q : ℕ} (χ : DC q),
      ‖A X χ - twist (primes X) logWeight χ‖ ≤ C * √X ∧
      ‖primeSum (clipped X) 0 X 1 χ - (Real.log X:ℂ) * twist (primes X) ones χ‖ ≤ C * √X := by
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨4*|C|+4,by positivity,?_⟩
  intro X hx q χ
  have hh := (hC X).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg X))
  have hs := Real.sqrt_nonneg X
  have ht := mul_nonneg (abs_nonneg C) hs
  exact ⟨(chebyshev_error X χ).trans (by linarith), (counting_error hx χ).trans (by linarith)⟩

end
end PrimeVariance.Unweighted
