module

public import PrimeVariance.EulerWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cancellation against the inverse zeta factors -/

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

theorem Expansion.sub_one (h : δ ∈ Set.Icc (0:ℝ) 1) (hz : ‖z‖ ≤ δ^2) :
    Expansion δ 1 (1-z) 0 (-z) := by
  have := h.1
  refine ⟨h,le_rfl,by simpa,by simpa,?_⟩
  simp only [add_zero,← sub_eq_add_neg,sub_self,norm_zero]
  positivity

theorem Expansion.inv (h : δ ∈ Set.Icc (0:ℝ) 1) (hs : δ^2 ≤ 1/2) (hz : ‖z‖ ≤ δ^2) :
    Expansion δ 2 (1-z)⁻¹ 0 z := by
  have hd := h.1
  have he := one_sub_ne (hz.trans_lt (by linarith))
  refine ⟨h,by norm_num,by rw [norm_zero]; positivity,by nlinarith,?_⟩
  rw [add_zero,show (1-z)⁻¹ - (1+z) = (1-z)⁻¹*z^2 by field_simp; ring,
    norm_mul,norm_pow]
  apply (mul_le_mul (near_sq_bound hs hz) (pow_le_pow_left₀ (norm_nonneg _) hz 2)
    (by positivity) (by norm_num)).trans
  rw [← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd h.2 (by decide)) (by norm_num)

def invCost (k : ℕ) := 12 * (12 * (12*(12:ℝ))^k)^k * (12 * (12*48)^(k-1))^k

theorem inverse_shape_expansion (hp : 2 ≤ p) (hH : 0 < H) (V : Box k) :
    Expansion (radius p) (invCost k) (shape (localZ p) H V)⁻¹ 0
      (-quadraticPart (attenHalf p ∘ aH H) (attenHalf p ∘ bH H) V) := by
  have hs := radius_mem hp
  have ha (u v : Freq) :
      Expansion (radius p) 12 (cross (localZ p) H u v)⁻¹ 0
        (-(attenHalf p (aH H u) * conj (attenHalf p (aH H v)) +
          attenHalf p (bH H u) * conj (attenHalf p (bH H v)))) := by
    have e := (Expansion.sub_one hs (one_bound hp
      (s := aH H u + conj (aH H v)) (by simp; positivity))).mul
      (Expansion.sub_one hs (one_bound hp (s := bH H u + conj (bH H v)) (by simp; positivity)))
    rw [cross,← attenHalf_conj,← attenHalf_conj,attenHalf_mul,attenHalf_mul]
    simpa only [localZ,mul_inv,inv_inv,mul_one,zero_mul,zero_add,add_zero,neg_add] using e
  have hb (i j : Fin k) :
      Expansion (radius p) 48 (side (localZ p) H V i j)⁻¹ 0
        (attenHalf p (aH H (V.1 i)) * attenHalf p (bH H (V.1 j)) +
         conj (attenHalf p (aH H (V.2 i)) * attenHalf p (bH H (V.2 j)))) := by
    have e := (Expansion.inv hs (radius_small hp) (one_bound hp
      (s := aH H (V.1 i) + bH H (V.1 j)) (by simp; positivity))).mul
      (Expansion.inv hs (radius_small hp) (one_bound hp
        (s := conj (aH H (V.2 i) + bH H (V.2 j))) (by simp; positivity)))
    rw [side,map_mul,← attenHalf_conj,← attenHalf_conj,attenHalf_mul,attenHalf_mul]
    rw [map_add] at e
    simpa only [localZ,map_add,mul_inv,inv_inv,zero_mul,zero_add,add_zero,
      show (12:ℝ)*2*2=48 by norm_num] using e
  have hr := Expansion.prod_zero (ι := Fin k) univ hs fun i _ =>
    Expansion.prod_zero (ι := Fin k) univ hs fun j _ => ha (V.1 i) (V.2 j)
  have ht1 (i : Fin k) := Expansion.prod_zero (univ.erase i) hs fun j _ => hb i j
  simp only [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at ht1
  have ht := Expansion.prod_zero (ι := Fin k) univ hs fun i _ => ht1 i
  have e := hr.mul ht
  simp only [card_univ,Fintype.card_fin,
    prod_inv_distrib,sum_neg_distrib,zero_mul,add_zero] at e
  rw [shape,mul_inv,quadraticPart,sub_eq_add_neg,neg_add,neg_neg]
  exact e


end Gaussian

end
end PrimeVariance
