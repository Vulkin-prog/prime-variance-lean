module

public import PrimeVariance.BlockSieve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Interpolation and the number of large values -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Fractional

open Mixed
open scoped Real Topology
variable {ι : Type*} {k q n : ℕ} {σ : Sign} {X Y H J P P₀ L C U Z K α δ ε η ρ a b c x y r : ℝ}
variable {f : ℝ → ℂ} {w W Φ : 𝓢(ℝ, ℂ)} {s t : Finset ℕ}
variable {ζ : ℝ}
variable {Q D M N A B : ℝ} {d p : ℕ}
variable {v : ι → ℝ} {S T : Finset ι}

theorem power_four (hx : 0 ≤ x) : (x^((4:ℝ)/3))^3 = x^4 := by
  rw [← Real.rpow_mul_natCast hx,show (4:ℝ)/3*((3:ℕ):ℝ) = ((4:ℕ):ℝ) by norm_num,
    Real.rpow_natCast]

theorem interpolate (hv : ∀ i ∈ S, 0 ≤ v i) :
    (∑ i ∈ S, v i^((4:ℝ)/3))^3 ≤ (∑ i ∈ S, v i)^2 * ∑ i ∈ S, v i^2 := by
  let u := fun i => v i ^ ((2:ℝ)/3)
  have he (i : ι) (hi : i ∈ S) : 0 ≤ u i := Real.rpow_nonneg (hv i hi) _
  have hp : Real.HolderConjugate (3/2) 3 := Real.holderConjugate_iff.mpr (by norm_num)
  have hh := Real.inner_le_Lp_mul_Lq_of_nonneg S hp he he
  have h₁ : (∑ i ∈ S, u i * u i) = ∑ i ∈ S, v i^((4:ℝ)/3) := by
    refine sum_congr rfl fun i hi => ?_
    rw [← sq,← Real.rpow_mul_natCast (hv i hi)]
    norm_num
  have h₂ : (∑ i ∈ S, u i^((3:ℝ)/2)) = ∑ i ∈ S, v i := by
    refine sum_congr rfl fun i hi => ?_
    rw [← Real.rpow_mul (hv i hi)]
    norm_num
  have h₃ : (∑ i ∈ S, u i^(3:ℝ)) = ∑ i ∈ S, v i^2 := by
    refine sum_congr rfl fun i hi => ?_
    rw [← Real.rpow_mul (hv i hi)]
    norm_num
  rw [h₁,h₂,h₃] at hh
  have h := pow_le_pow_left₀ (sum_nonneg (fun i hi => Real.rpow_nonneg (hv i hi) _)) hh 3
  rw [mul_pow,← Real.rpow_mul_natCast (sum_nonneg hv),
    ← Real.rpow_mul_natCast (sum_nonneg (fun i _ => sq_nonneg (v i)))] at h
  norm_num at h
  exact h

theorem interpolate_lower (hv : ∀ i ∈ S, 0 ≤ v i) (hm : 0 < M) (hn : 0 < N)
    (hd : 0 < D) (hc : 0 < C)
    (h₁ : D*M*N^((4:ℝ)/3) ≤ ∑ i ∈ S, v i^((4:ℝ)/3))
    (h₂ : ∑ i ∈ S, v i^2 ≤ C*M*N^2) :
    √(D^3/C)*M*N ≤ ∑ i ∈ S, v i := by
  apply le_of_sq_le_sq _ (sum_nonneg hv)
  apply le_of_mul_le_mul_right _ (show 0 < C*M*N^2 by positivity)
  have h := (pow_le_pow_left₀ (by positivity) h₁ 3).trans (interpolate hv)
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)))
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),mul_pow (D*M),power_four hn.le]
  field_simp
  norm_num

theorem cauchy (S : Finset ι) (v : ι → ℝ) :
    (∑ i ∈ S, v i)^2 ≤ (S.card:ℝ)*∑ i ∈ S, v i^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) v


theorem cauchy_upper (hm : 0 < M) (hn : 0 < N) (hc : 0 < C) (hs : (S.card:ℝ) ≤ 4*M)
    (h₂ : ∑ i ∈ S, v i^2 ≤ C*M*N^2) :
    ∑ i ∈ S, v i ≤ 2*√C*M*N := by
  apply le_of_sq_le_sq _ (by positivity)
  refine (cauchy S v).trans ((mul_le_mul hs h₂ (sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity)).trans_eq ?_)
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hc.le]
  ring

theorem large_values (hm : 0 < M) (hn : 0 < N) (hc : 0 < C)
    (hs : (S.card:ℝ) ≤ 4*M) (ha : 0 < a) (hb : 0 < b) (hb' : b ≤ a/8)
    (h₁ : a*M*N ≤ ∑ i ∈ S, v i) (h₂ : ∑ i ∈ S, v i^2 ≤ C*M*N^2) :
    (a^2/(4*C))*M ≤ ((S.filter fun i => b*N ≤ v i).card:ℝ) := by
  let T := S.filter fun i => b*N ≤ v i
  let U := S.filter fun i => ¬b*N ≤ v i
  have hu : ∑ i ∈ U, v i ≤ a/2*M*N := by
    have hu' := (Nat.cast_le (α := ℝ)).mpr (card_le_card
      (show U ⊆ S from filter_subset _ _))
    have ht := sum_le_card_nsmul U v (b*N) (fun _ hi => (lt_of_not_ge (mem_filter.mp hi).2).le)
    rw [nsmul_eq_mul] at ht
    exact ht.trans ((mul_le_mul (hu'.trans hs) (mul_le_mul_of_nonneg_right hb' hn.le)
      (by positivity) (by positivity)).trans_eq (by ring))
  have hl : a/2*M*N ≤ ∑ i ∈ T, v i := by
    have he : ∑ i ∈ T, v i + ∑ i ∈ U, v i = ∑ i ∈ S, v i :=
      sum_filter_add_sum_filter_not S (fun i => b*N ≤ v i) v
    linarith
  have ht : ∑ i ∈ T, v i^2 ≤ C*M*N^2 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans h₂
  apply le_of_mul_le_mul_right _ (show 0 < C*M*N^2 by positivity)
  refine le_trans ?_ (((pow_le_pow_left₀ (by positivity) hl 2).trans (cauchy T v)).trans
    (mul_le_mul_of_nonneg_left ht (by positivity)))
  exact le_of_eq (by field_simp; norm_num)

end Fractional

end
end PrimeVariance
