module

public import PrimeVariance.EulerInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local factors of the finite multiplicative model -/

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

def geometric (n : ℕ) (z : ℂ) := ∑ r ∈ range (n+1), z ^ r
def goodFactor (p n : ℕ) (H : ℝ) (z : ℂ) (v : Freq) :=
  geometric n (conj z * attenHalf p (bH H v)) -
    (p : ℂ) / (p-1 : ℂ) * (z * attenHalf p (aH H v))
def badFactor (p : ℕ) (H : ℝ) (v : Freq) := 1 + atten p (sH H v) / (p-1 : ℂ)
def factor (q p n : ℕ) (H : ℝ) (z : ℂ) :=
  if p ∣ q then badFactor p H else goodFactor p n H z

def localMean (m q p n : ℕ) [NeZero m] (H : ℝ) (V : Box k) :=
  avg fun x : ZMod m => bundle (factor q p n H (root x)) V
def correction (m q p n : ℕ) [NeZero m] (H : ℝ) (V : Box k) :=
  localMean m q p n H V * (shape (localZ p) H V)⁻¹

theorem geometric_diff (hz : ‖z‖ ≤ 3/4) (n : ℕ) :
    ‖geometric n z - (1-z)⁻¹‖ ≤ 4 * ‖z‖^(n+1) := by
  have he := one_sub_ne (hz.trans_lt (by norm_num))
  have h : geometric n z - (1-z)⁻¹ = -(1-z)⁻¹ * z^(n+1) := by
    apply mul_right_cancel₀ he
    rw [sub_mul,geometric,geom_sum_mul_neg, inv_mul_cancel₀ he]
    field_simp
    ring
  rw [h,norm_mul,norm_neg,norm_pow]
  exact mul_le_mul_of_nonneg_right ((inv_near_bound hz (by norm_num)).trans (by norm_num))
    (by positivity)

theorem geometric_error (hn : 2 ≤ n) (hz : ‖z‖ ≤ 3/4) :
    ‖geometric n z - (1 + z + z^2)‖ ≤ 8 * ‖z‖^3 := by
  have he := one_sub_ne (hz.trans_lt (by norm_num))
  have h : (1-z)⁻¹ - (1+z+z^2) = (1-z)⁻¹*z^3 := by field_simp; ring
  apply (norm_sub_le_norm_sub_add_norm_sub _ (1-z)⁻¹ _).trans
  rw [h,norm_mul,norm_pow]
  have hi := inv_near_bound hz (by norm_num)
  have hc : ‖(1-z)⁻¹‖ ≤ 4 := hi.trans (by norm_num)
  have ht := geometric_diff hz n
  have hw := pow_le_pow_of_le_one (norm_nonneg z) (hz.trans (by norm_num : (3:ℝ)/4 ≤ 1))
    (by omega : 3 ≤ n+1)
  nlinarith [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ ‖z‖^3)]

theorem norm_prev (hp : 2 ≤ p) : ‖(p:ℂ)-1‖ = (p:ℝ)-1 := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp
  rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by linarith)]

theorem prev_ne (hp : 2 ≤ p) : (p:ℂ)-1 ≠ 0 := by
  have : (2:ℝ) ≤ p := by exact_mod_cast hp
  exact norm_pos_iff.mp (by rw [norm_prev hp]; linarith)

theorem prev_bound (hp : 2 ≤ p) : ‖((p:ℂ)-1)⁻¹‖ ≤ 2 * radius p^2 := by
  rw [norm_inv,norm_prev hp,radius_sq]
  have : (2:ℝ) ≤ p := by exact_mod_cast hp
  have h : 0 < (p:ℝ)-1 := by linarith
  field_simp
  linarith

theorem good_expansion (hp : 2 ≤ p) (hH : 0 < H) (hn : 2 ≤ n) (x : ZMod m) (v : Freq) :
    Expansion (radius p) 10 (goodFactor p n H (root x) v)
      (linearTerm (attenHalf p (aH H v)) (attenHalf p (bH H v)) (root x))
      (squareTerm (attenHalf p (bH H v)) (root x)) := by
  let c := conj (root x) * attenHalf p (bH H v)
  let d := root x * attenHalf p (aH H v)
  have hc : ‖c‖ ≤ radius p := by
    simp only [c,norm_mul,RCLike.norm_conj,root_norm,one_mul]
    exact half_bound hp (by simp; positivity)
  have hd : ‖d‖ ≤ radius p := by
    simp only [d,norm_mul,root_norm,one_mul]
    exact half_bound hp (by simp; positivity)
  have hr := radius_pos hp
  refine ⟨radius_mem hp,by norm_num,(norm_sub_le c d).trans (by linarith),?_,?_⟩
  · change ‖c^2‖ ≤ _
    rw [norm_pow]
    nlinarith [norm_nonneg c]
  · change ‖geometric n c - (p:ℂ)/(p-1 : ℂ)*d - (1+(c-d)+c^2)‖ ≤ _
    rw [show geometric n c - (p:ℂ)/(p-1 : ℂ)*d - (1+(c-d)+c^2) =
      (geometric n c - (1+c+c^2)) - ((p:ℂ)-1)⁻¹*d by
        have := prev_ne hp
        field_simp
        ring]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    have h₁ := (geometric_error hn (hc.trans (radius_le hp))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg c) hc 3) (by norm_num))
    have h₂ := mul_le_mul (prev_bound hp) hd (norm_nonneg d) (by positivity)
    exact (add_le_add h₁ h₂).trans_eq (by ring)



def goodCost (k : ℕ) := 12 * (12 * (12 * 10:ℝ)^k * (12*10)^k) * invCost k

theorem good_bound (hm : 2 < m) (hp : 2 ≤ p) (hq : ¬ p ∣ q) (hH : 0 < H) (hn : 2 ≤ n)
    (V : Box k) : ‖correction m q p n H V - 1‖ ≤ goodCost k * radius p^3 := by
  have he := bundle_expansion hm (radius_mem hp)
    (F := fun x => goodFactor p n H (root x)) (a := attenHalf p ∘ aH H)
    (b := attenHalf p ∘ bH H) (good_expansion hp hH hn) V
  have ht := (he.mul (inverse_shape_expansion hp hH V)).error
  simp only [add_neg_cancel,zero_mul,add_zero] at ht
  simp only [correction,localMean,factor,ite_eq_right hq]
  exact ht

theorem good_summable (k : ℕ) : Summable (fun p : Nat.Primes => goodCost k * radius p^3) := by
  have he : Summable (fun p : ℕ => radius p^3) := by
    refine (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2)).congr (fun p => ?_)
    rw [radius,Real.sqrt_eq_rpow,inv_pow,← Real.rpow_mul_natCast (by positivity),one_div]
    norm_num
  exact (he.subtype Nat.Prime).mul_left _

end Gaussian

end
end PrimeVariance
