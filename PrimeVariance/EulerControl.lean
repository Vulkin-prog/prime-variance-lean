module

public import PrimeVariance.PairBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform variation of the local inverse zeta quotient -/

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

def single (p : ℕ) (z : ℂ) := 1 - z / (p:ℂ)

theorem single_conj (p : ℕ) (z : ℂ) : single p (conj z) = conj (single p z) := by
  simp [single]

theorem single_small (hp : 2 ≤ p) (hz : ‖z‖ ≤ 1) :
    ‖single p z‖ ≤ 2 ∧ single p z ≠ 0 ∧ ‖(single p z)⁻¹‖ ≤ 2 := by
  have he : ‖z / (p:ℂ)‖ ≤ radius p^2 := by
    rw [norm_div,Complex.norm_natCast,radius_sq,← one_div]
    exact div_le_div_of_nonneg_right hz (by positivity)
  have hc := he.trans (radius_small hp)
  exact ⟨(norm_sub_le _ _).trans (by rw [norm_one]; linarith),
    one_sub_ne (hc.trans_lt (by norm_num)), near_sq_bound (radius_small hp) he⟩

theorem single_bound (hp : 2 ≤ p) (hz : ‖z‖ ≤ 1) (ht : ‖t‖ ≤ 1) (he : ‖z-t‖ ≤ D) :
    PairBound (D / p) 2 (single p z) (single p t) := by
  refine ⟨(single_small hp hz).1,(single_small hp ht).1,?_⟩
  rw [single,single,sub_sub_sub_cancel_left,← sub_div,norm_div,norm_sub_rev,Complex.norm_natCast]
  have hd := (norm_nonneg _).trans he
  exact (div_le_div_of_nonneg_right he (by positivity : 0 ≤ (p:ℝ))).trans (by
    linarith [show 0 ≤ D/p by positivity])

theorem single_inv_bound (hp : 2 ≤ p) (hz : ‖z‖ ≤ 1) (ht : ‖t‖ ≤ 1) (he : ‖z-t‖ ≤ D) :
    PairBound (D / p) 32 (single p z)⁻¹ (single p t)⁻¹ := by
  obtain ⟨_,hz',ha⟩ := single_small hp hz
  obtain ⟨_,ht',hb⟩ := single_small hp ht
  exact (single_bound hp hz ht he).inv hz' ht' (by linarith) (by linarith) (by norm_num)
    |>.mono (by have := (norm_nonneg _).trans he; positivity) (by norm_num)

def invVar (k : ℕ) := 2 * (2*(2*8:ℝ)^k)^k * (2*(2*2048)^(k-1))^k

structure PrimeControl (D : ℝ) (p : ℕ) (H : ℝ) (U : Box k)
    (F : Fin k → Fin k → ℂ) (t : ℂ) : Prop where
  nonneg : 0 ≤ D
  small : ∀ i j, ‖F i j‖ ≤ 1
  diagonal : ∀ i, F i i = t
  ca : ∀ i j, ‖atten p (aH H (U.1 i) + conj (aH H (U.2 j))) - F i j‖ ≤ D
  cb : ∀ i j, ‖atten p (bH H (U.1 i) + conj (bH H (U.2 j))) - conj (F i j)‖ ≤ D
  sl : ∀ i j, ‖atten p (aH H (U.1 i) + bH H (U.1 j)) - F i j‖ ≤ D
  sr : ∀ i j, ‖atten p (aH H (U.2 i) + bH H (U.2 j)) - F i j‖ ≤ D

theorem inverse_variation (hp : 2 ≤ p) (hH : 0 < H)
    {F : Fin k → Fin k → ℂ} (hc : PrimeControl D p H V F t) :
    PairBound (D/p) (invVar k) (shape (localZ p) H V)⁻¹
      ((single p t * conj (single p t))^k) := by
  let G (i j : Fin k) := single p (F i j) * conj (single p (F i j))
  have hd : 0 ≤ D/p := div_nonneg hc.nonneg (by positivity)
  have hu (i j : Fin k) : PairBound (D/p) 8 (cross (localZ p) H (V.1 i) (V.2 j))⁻¹ (G i j) := by
    have e := (single_bound hp (atten_bound (by omega) (by simp; positivity)) (hc.small i j)
      (hc.ca i j)).mul (single_bound hp (atten_bound (by omega) (by simp; positivity))
        (by simpa using hc.small i j : ‖conj (F i j)‖ ≤ 1) (hc.cb i j))
    rw [cross,mul_inv,localZ,localZ,inv_inv,inv_inv]
    rw [single_conj,show (2:ℝ)*2*2=8 by norm_num] at e
    exact e
  have hv (i j : Fin k) : PairBound (D/p) 2048 (side (localZ p) H V i j)⁻¹ (G i j)⁻¹ := by
    have e := (single_inv_bound hp (atten_bound (by omega) (by simp; positivity))
      (hc.small i j) (hc.sl i j)).mul (single_inv_bound hp
        (atten_bound (by omega) (by simp; positivity)) (hc.small i j) (hc.sr i j)).conjugate
    simp only [map_inv₀,← single_conj,← atten_conj,show (2:ℝ)*32*32=2048 by norm_num] at e
    simp only [side,mul_inv,inv_inv,G,← single_conj]
    exact e
  have hn : offProd G ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j _ => ?_
    have he := (single_small hp (hc.small i j)).2.1
    exact mul_ne_zero he (by simpa using he)
  have he := (PairBound.rect hd hu).mul (PairBound.off hd hv)
  have hw : rectProd G * offProd (fun i j => (G i j)⁻¹) = (single p t * conj (single p t))^k := by
    rw [← offProd_diag,show offProd (fun i j => (G i j)⁻¹) = (offProd G)⁻¹ by
      simp only [offProd,prod_inv_distrib]]
    rw [mul_comm (offProd G),mul_assoc,mul_inv_cancel₀ hn,mul_one]
    simp only [G,hc.diagonal,prod_const,card_univ,Fintype.card_fin]
  rw [hw] at he
  simp only [shape,mul_inv,rectProd,offProd,← prod_inv_distrib]
  exact he


end Gaussian

end
end PrimeVariance
