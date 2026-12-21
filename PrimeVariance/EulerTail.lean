module

public import PrimeVariance.EulerZeta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform omission of the primes beyond a finite cutoff -/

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

def attenRadius (H : ℝ) (p : ℕ) := Real.exp (-(2*H⁻¹) * Real.log p)

theorem tail_control (H : ℝ) (V : Box k) (p : ℕ) :
    PrimeControl (attenRadius H p) p H V (fun _ _ => 0) 0 := by
  refine ⟨(Real.exp_pos _).le,fun i j => by simp,fun _ => rfl,?_,?_,?_,?_⟩ <;>
    intros i j <;> simp only [map_zero,sub_zero,norm_atten,Complex.add_re,Complex.conj_re,
      re_aH,re_bH,← two_mul,attenRadius,le_refl]

def tailWeight (k : ℕ) (H : ℝ) (p : Nat.Primes) :=
  invVar k * (attenRadius H p / (p:ℕ))

theorem tail_weight_bound (hH : 0 < H) (V : Box k) (p : Nat.Primes) :
    ‖(shape (localZ p) H V)⁻¹ - 1‖ ≤ tailWeight k H p := by
  have he := (inverse_variation p.2.two_le hH (tail_control H V p)).diff
  simp only [single,zero_div,sub_zero,map_one,mul_one,one_pow] at he
  exact he

theorem attenRadius_eq (H : ℝ) (p : Nat.Primes) :
    attenRadius H p / (p:ℕ) = 1 / ((p:ℕ):ℝ)^(1+2*H⁻¹:ℝ) := by
  have hp : (0:ℝ) < (p:ℕ) := by exact_mod_cast p.2.pos
  rw [attenRadius,Real.rpow_add hp,Real.rpow_one,Real.rpow_def_of_pos hp,mul_comm (Real.log _),
    neg_mul,Real.exp_neg]
  ring

theorem tail_summable (k : ℕ) (hH : 0 < H) : Summable (tailWeight k H) := by
  have he := Real.summable_one_div_nat_rpow.mpr (by
    linarith [inv_pos.mpr hH] : (1:ℝ) < 1+2*H⁻¹)
  exact ((he.subtype Nat.Prime).mul_left (invVar k)).congr
    fun p => congrArg (fun x : ℝ => invVar k * x) (attenRadius_eq H p).symm

def Adequate (k : ℕ) (H : ℝ) (S : Finset Nat.Primes) :=
  ∀ T : Finset Nat.Primes, Disjoint T S → ∑ p ∈ T, tailWeight k H p ≤ H⁻¹

theorem adequate_exists (k : ℕ) (hH : 0 < H) :
    ∃ S : Finset Nat.Primes, Adequate k H S := by
  obtain ⟨S,hS⟩ := summable_iff_vanishing_norm.mp (tail_summable k hH) _ (inv_pos.mpr hH)
  exact ⟨S,fun T hd => (le_abs_self _).trans (hS T hd).le⟩

theorem Adequate.mono {T : Finset Nat.Primes} (h : Adequate k H S) (hs : S ⊆ T) :
    Adequate k H T := fun U hu => h U (hu.mono_right hs)

def zetaRest (S : Finset Nat.Primes) (H : ℝ) (V : Box k) :=
  (∏ p ∈ S, shape (localZ p) H V) * (quotient H V)⁻¹

theorem rest_bound (hH : 0 < H) (h : Adequate k H S) (V : Box k) :
    ‖zetaRest S H V - 1‖ ≤ Real.exp H⁻¹ - 1 := by
  have ht : Tendsto (fun T : Finset Nat.Primes => ∏ p ∈ T, shape (localZ p) H V) atTop
      (𝓝 (quotient H V)) := euler_quotient hH V
  have he := (((ht.inv₀ (quotient_ne hH V)).const_mul
    (∏ p ∈ S, shape (localZ p) H V)).sub_const 1).norm
  apply le_of_tendsto he
  filter_upwards [eventually_ge_atTop S] with T hT
  have hn : (∏ p ∈ S, shape (localZ p) H V) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun p _ => local_shape_ne p.2.two_le hH V)
  change ‖(∏ p ∈ S, shape (localZ p) H V) * (∏ p ∈ T, shape (localZ p) H V)⁻¹ - 1‖ ≤ _
  rw [← prod_sdiff hT,mul_inv,mul_left_comm,mul_inv_cancel₀ hn,mul_one,← prod_inv_distrib]
  apply (prod_error (T \ S) (fun p => (shape (localZ p) H V)⁻¹)).trans
  gcongr
  exact (sum_le_sum (fun p _ => tail_weight_bound hH V p)).trans (h _ sdiff_disjoint)

theorem rest_limit {l : Filter ι} {h : ι → ℝ} {U : ι → Finset Nat.Primes}
    (hh : Tendsto h l atTop) (hs : ∀ᶠ i in l, Adequate k (h i) (U i)) (V : ι → Box k) :
    Tendsto (fun i => zetaRest (U i) (h i) (V i)) l (𝓝 1) := by
  have ht := hh.inv_tendsto_atTop.rexp.sub_const 1
  rw [Real.exp_zero,sub_self] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ ht
  filter_upwards [hs,hh.eventually (eventually_gt_atTop 0)] with i hi hi'
    using rest_bound hi' hi (V i)


end Gaussian

end
end PrimeVariance
