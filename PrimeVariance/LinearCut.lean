module

public import PrimeVariance.ConvolutionCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Type I by partial summation on the long variable -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Vaughan

open Mixed
open scoped Real SchwartzMap FourierTransform Topology

variable {ι : Type*} {F : Finset ι} {s t u v I : Finset ℕ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G V δ ε η ξ θ β a₀ b₀ x y z : ℝ}
variable {d q r e a n m j k p i l o : ℕ} {χ : DC q} {σ c : Sign}
variable {f g b : ℕ → ℂ} {ω : ι → ℕ → ℂ} {w : ι → ℝ} {J : ι → ℕ → ℕ → ℂ}
variable {W Φ : 𝓢(ℝ, ℂ)}
variable {A₀ B₀ : ArithmeticFunction ℝ}

def Simple (A : ArithmeticFunction ℝ) (T K : ℝ) : Prop :=
  ∀ j : ℕ, (j:ℝ) ≤ T → Samples 0 j (lift A) K

theorem simple_ones (T : ℝ) (hk : 1 ≤ K) : Simple ones T K := by
  intro j _
  refine ⟨zero_le_one.trans hk,fun i hi => ?_,?_⟩
  · rw [lift,one_real (mem_Ioc.mp hi).1,Complex.ofReal_one,norm_one]
    exact hk
  have he (i : ℕ) (hi : i ∈ Ico (0+1) j) : ‖lift ones (i+1)-lift ones i‖ = 0 := by
    rw [lift,lift,one_real (by omega : 0 < i+1),one_real (mem_Ico.mp hi).1,sub_self,norm_zero]
  rw [sum_eq_zero he]
  exact zero_le_one.trans hk

theorem simple_log (hk : 0 ≤ K) (hl : Real.log T ≤ K) : Simple ArithmeticFunction.log T K := by
  intro j hj
  refine ⟨hk,fun i hi => ?_,?_⟩
  · obtain ⟨hi,hij⟩ := mem_Ioc.mp hi
    rw [lift,log_apply,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hi))]
    exact (Real.log_le_log (by positivity) ((Nat.cast_le.mpr hij).trans hj)).trans hl
  rcases Nat.eq_zero_or_pos j with rfl | hj'
  · simpa using hk
  have he (i : ℕ) (hi : i ∈ Ico (0+1) j) :
      ‖lift ArithmeticFunction.log (i+1)-lift ArithmeticFunction.log i‖ =
        Real.log (i+1:ℕ) - Real.log i := by
    have hi' : 0 < i := (mem_Ico.mp hi).1
    rw [lift,lift,log_apply,log_apply,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by positivity) (Nat.cast_le.mpr
        (Nat.le_succ i))))]
  rw [sum_congr rfl he, sum_Ico_sub (fun n : ℕ => Real.log n) hj']
  simpa using (Real.log_le_log (by positivity) hj).trans hl

theorem initial_ioc (j : ℕ) : initial j = Ioc 0 j := by
  ext n
  exact (mem_prefix _ _).trans mem_Ioc.symm

def Prefix (F : Finset ι) (ω : ι → ℕ → ℂ) (B : ℝ) :=
  ∀ i ∈ F, ∀ j : ℕ, ‖∑ n ∈ Ioc 0 j, ω i n‖ ≤ B

theorem Simple.estimate (h : Simple A₀ T K) (hp : Prefix F ω B) (hb : 0 ≤ B)
    {i : ι} (hi : i ∈ F) (hj : (j:ℝ) ≤ T) : ‖twistAt A₀ j ω i‖ ≤ B*(2*K) := by
  rw [twistAt,initial_ioc]
  simp_rw [mul_comm (lift _ _)]
  exact (h j hj).abel (ω i) hb (fun n _ => hp i hi n)

theorem linear_row (hs : PolynomialSieve F ω D) (A B : ArithmeticFunction ℝ) (j : ℕ)
    (i : ι) (hm : 0 < m) :
    (∑ n ∈ initial j, cut ω (lift A) (lift B) j i m n) =
      lift A m * ω i m * twistAt B (j/m) ω i := by
  have he : initial (j/m:ℕ) = (initial j).filter fun n => m*n ≤ j := by
    ext n
    rw [mem_prefix,mem_filter,mem_prefix,Nat.le_div_iff_mul_le hm,mul_comm m]
    exact ⟨fun h => ⟨⟨h.1,(show n ≤ n*m from Nat.le_mul_of_pos_right _ hm).trans h.2⟩,h.2⟩,
      fun h => ⟨h.1.1,h.2⟩⟩
  rw [twistAt,he,sum_filter,mul_sum]
  exact sum_congr rfl fun n _ => by
    simp only [cut,hyperbola,tensor,hs.mul,mul_ite,mul_zero]
    split <;> ring

theorem typeI (hs : PolynomialSieve F ω D) (hw : ∀ i ∈ F, 0 ≤ w i)
    (hω : ∀ i ∈ F, ∀ n : ℕ, ‖ω i n‖ ≤ 1) (hp : Prefix F ω B) (hb : 0 ≤ B)
    (hk : 0 ≤ K) (hu : 0 ≤ U) (ha : Extend A₀ T K) (h : Simple B₀ T K) (hj : (j:ℝ) ≤ T) :
    total F w (twistAt (low U A₀ * B₀) j ω) ≤ (∑ i ∈ F, w i) * (2*U*B*K^2) := by
  rw [conv_eq,total,sum_mul]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
  let s := (initial j).filter fun m : ℕ => (m:ℝ) ≤ U
  have ht : Within s U := fun _ hm => ⟨(within_initial _ _ (mem_filter.mp hm).1).1,
    (mem_filter.mp hm).2⟩
  have he : boxSum (initial j) (initial j) (cut ω (lift (low U A₀)) (lift B₀) j) i =
      ∑ m ∈ s, lift A₀ m * ω i m * twistAt B₀ (j/m) ω i := by
    rw [boxSum,show s = _ from rfl,sum_filter]
    refine sum_congr rfl fun m hm => ?_
    rw [linear_row hs _ _ _ _ (within_initial _ _ hm).1,lift,low_apply,lift]
    split <;> simp
  rw [he]
  refine (norm_sum_le _ _).trans (le_trans (b := ∑ _ ∈ s, K*(B*(2*K))) ?_ ?_)
  · refine sum_le_sum fun m hm => ?_
    have ht' := (within_initial _ _ (mem_filter.mp hm).1).2.trans hj
    have hm' : ‖lift A₀ m‖ ≤ K := by
      rw [lift,Complex.norm_real,Real.norm_eq_abs]
      exact ha m (ht m hm).1 ht'
    rw [norm_mul,norm_mul]
    exact mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _) (hω i hi m)).trans hm')
      (h.estimate hp hb hi ((Nat.cast_le.mpr (Nat.div_le_self _ _)).trans hj))
        (norm_nonneg _) hk
  · rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (card_within ht hu) (by positivity :
      0 ≤ K*(B*(2*K)))).trans_eq (by ring)

end Vaughan


end
end PrimeVariance
