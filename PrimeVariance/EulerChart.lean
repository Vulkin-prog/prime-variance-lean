module

public import PrimeVariance.EulerControl
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Approaching a matching surface at a quantitative rate -/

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

structure NearAxis (D : ℝ) (s t : ℂ) : Prop where
  re : 0 ≤ s.re
  axis : t.re = 0
  dist : ‖s-t‖ ≤ D

theorem NearAxis.add (h : NearAxis D a₁ a₂) (h' : NearAxis D b₁ b₂) :
    NearAxis (2*D) (a₁+b₁) (a₂+b₂) := by
  refine ⟨by rw [Complex.add_re]; exact add_nonneg h.re h'.re,by simp [h.axis,h'.axis],?_⟩
  rw [add_sub_add_comm,two_mul]
  exact (norm_add_le _ _).trans (add_le_add h.dist h'.dist)

theorem NearAxis.conjugate (h : NearAxis D z t) : NearAxis D (conj z) (conj t) :=
  ⟨by simpa using h.re,by simpa using h.axis,by simpa [← map_sub] using h.dist⟩

theorem NearAxis.atten_dist (h : NearAxis D z t) (hp : 2 ≤ p) :
    ‖atten p z - atten p t‖ ≤ min 2 (2 * D * Real.log p) := by
  have hp' : 1 ≤ p := by omega
  apply le_min
  · exact (norm_sub_le _ _).trans (by linarith [atten_bound hp' h.re,atten_bound hp' h.axis.ge])
  · have := Real.log_nonneg (by exact_mod_cast hp' : (1:ℝ) ≤ p)
    exact (atten_diff hp' h.re h.axis).trans (by gcongr; exact h.dist)

def speed (H : ℝ) (V : Box k) := 20*volumeSize V/H

def rate (p : ℕ) (H : ℝ) (V : Box k) := min 2 (2 * (2*speed H V) * Real.log p)

theorem rate_nonneg (hp : 2 ≤ p) (hH : 0 < H) (V : Box k) : 0 ≤ rate p H V := by
  have := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (show 1 ≤ p by omega))
  have := volume_pos V
  unfold rate speed
  positivity

theorem rate_upper (p : ℕ) (H : ℝ) (V : Box k) :
    rate p H V ≤ 80*volumeSize V*Real.log p/H := by
  exact (min_le_right _ _).trans_eq (by unfold speed; ring)

theorem norm_axis (x : ℝ) : ‖axis x‖ ≤ 8*|x| := by
  simp only [axis,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,
    Complex.norm_ofNat,abs_of_pos Real.pi_pos,mul_one]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) (abs_nonneg _)

theorem near_a (hH : 0 < H) {v : Freq} {y : ℝ} (hv : |v.1| ≤ volumeSize V)
    (hy : |y| ≤ volumeSize V) :
    NearAxis (speed H V) (aH H (v.1,v.2+y/H)) (axis v.2) := by
  refine ⟨by simp; positivity,axis_re _,?_⟩
  have e : aH H (v.1,v.2+y/H) - axis v.2 = (1+axis y-axis v.1)/H := by
    simp only [aH,bH,sH,axis,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_inv,div_eq_mul_inv]
    ring
  rw [e,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hH,speed]
  apply div_le_div_of_nonneg_right _ hH.le
  apply (norm_sub_le _ _).trans
  have h := norm_add_le (1:ℂ) (axis y)
  rw [norm_one] at h
  linarith [norm_axis y,norm_axis v.1,volume_one V]

theorem near_b (hH : 0 < H) (v : Freq) (hy : |y| ≤ volumeSize V) :
    NearAxis (speed H V) (bH H (v.1,v.2+y/H)) (-axis v.2) := by
  refine ⟨by simp; positivity,by simp,?_⟩
  have e : bH H (v.1,v.2+y/H) - -axis v.2 = (1-axis y)/H := by
    simp only [bH,axis,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_inv,div_eq_mul_inv]
    ring
  rw [e,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hH,speed]
  apply div_le_div_of_nonneg_right _ hH.le
  apply (norm_sub_le _ _).trans
  rw [norm_one]
  linarith [norm_axis y,volume_one V]

def matched (D H : ℝ) (v : Freq) (x : ℝ) :=
  NearAxis D (aH H v) (axis x) ∧ NearAxis D (bH H v) (-axis x)

theorem matched_indices (hH : 0 < H) (V : Box k) (i : Fin k) :
    matched (speed H V) H (V.1 i) (V.1 i).2 ∧
    matched (speed H V) H ((localBox H V).2 i) (V.1 i).2 := by
  have hh := (freq_abs (left_span V i)).1.trans (volume_span V)
  have he := freq_abs (right_span V i)
  have h0 : |(0:ℝ)| ≤ volumeSize V := by rw [abs_zero]; exact (volume_pos V).le
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · simpa only [zero_div,add_zero,Prod.mk.eta] using near_a hH hh h0
  · simpa only [zero_div,add_zero,Prod.mk.eta] using near_b hH (V.1 i) h0
  · exact near_a hH (v := ((V.2 i).1,(V.1 i).2)) (he.1.trans (volume_span V))
      (he.2.trans (volume_span V))
  · exact near_b hH ((V.2 i).1,(V.1 i).2) (he.2.trans (volume_span V))



theorem matched.s {v : Freq} (h : matched D H v x) :
    NearAxis (2*D) (sH H v) 0 := by
  simpa only [aH,sub_add_cancel,add_neg_cancel] using h.1.add h.2

theorem chart_control (hp : 2 ≤ p) (hH : 0 < H) (V : Box k) :
    PrimeControl (rate p H V) p H (localBox H V) (fun i j => atten p (phaseGap V i j)) 1 := by
  have he := matched_indices hH V
  refine ⟨rate_nonneg hp hH _,fun i j => atten_bound (by omega) (by simp),
    fun i => by simp [phaseGap],?_,?_,?_,?_⟩
  · intro i j
    have hh := ((he i).1.1.add (he j).2.1.conjugate).atten_dist hp
    rw [axis_conj] at hh
    exact hh
  · intro i j
    have hh := ((he i).1.2.add (he j).2.2.conjugate).atten_dist hp
    rw [← atten_conj,phaseGap,sub_eq_add_neg (axis (V.1 i).2),map_add,axis_conj]
    exact hh
  · intro i j
    exact ((he i).1.1.add (he j).1.2).atten_dist hp
  · intro i j
    exact ((he i).2.1.add (he j).2.2).atten_dist hp

def baseFactor (p : ℕ) := (p:ℂ)/(p-1 : ℂ)
def unshifted (k p : ℕ) := (baseFactor p * conj (baseFactor p))^k

theorem baseFactor_eq (hp : 2 ≤ p) : baseFactor p = 1+((p:ℂ)-1)⁻¹ := by
  have := prev_ne hp
  unfold baseFactor
  field_simp
  ring

theorem baseFactor_bound (hp : 2 ≤ p) : ‖baseFactor p‖ ≤ 2 := by
  exact (baseFactor_eq hp) ▸ (norm_add_le _ _).trans
    (by rw [norm_one]; linarith [prev_bound hp,radius_small hp])

theorem baseFactor_cancel (hp : 2 ≤ p) : baseFactor p * single p 1 = 1 := by
  have := prev_ne hp
  have : (p:ℂ) ≠ 0 := by positivity
  unfold baseFactor single
  field_simp

theorem unshifted_cancel (hp : 2 ≤ p) (k : ℕ) :
    unshifted k p * (single p 1 * conj (single p 1))^k = 1 := by
  rw [unshifted,← mul_pow,mul_mul_mul_comm,← map_mul,baseFactor_cancel hp,map_one,mul_one,one_pow]

theorem bundle_chart (U : Freq → ℂ) (H : ℝ) (σ : Equiv.Perm (Fin k)) (V : Box k) :
    bundle U (chart H σ V) = bundle U (localBox H V) := by
  rw [chart,bundle_pairs,bundle,prod_mul_distrib,map_prod]

theorem correction_chart (m : ℕ) [NeZero m] (q p n : ℕ) (H : ℝ)
    (σ : Equiv.Perm (Fin k)) (V : Box k) :
    correction m q p n H (chart H σ V) = correction m q p n H (localBox H V) := by
  simp only [correction,localMean,bundle_chart]
  rw [chart,shape_rearrange]

end Gaussian

end
end PrimeVariance
