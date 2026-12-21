module

public import PrimeVariance.ZetaBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform separation on the shifted contours -/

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
variable {v₁ v₂ : Freq} {T g : ℝ} {z : ℂ}

structure Located (T g : ℝ) (z : ℂ) : Prop where
  height : 1 ≤ T
  pos : 0 < g
  re : 0 < z.re
  upper : ‖z‖ ≤ 40*T
  near : ‖z‖ ≤ 40*T*g
  lower : g ≤ 40*T*‖z‖

theorem Located.conjugate (h : Located T g z) : Located T g (conj z) :=
  ⟨h.height,h.pos,by simpa using h.re,by simpa using h.upper,
    by simpa using h.near,by simpa using h.lower⟩

theorem locate (hH : 1 ≤ H) (hT : 1 ≤ T) (hx : |x| ≤ T) (hy : |y| ≤ T)
    (hu : |u| ≤ 2*T) (hr : z.re = 2*H⁻¹)
    (hi : z.im = 2*π*(x-y-u*H⁻¹)) :
    Located T (bracket H⁻¹ x y) z := by
  have hh := zero_lt_one.trans_le hH
  have ht := zero_lt_one.trans_le hT
  have hn := inv_pos.mpr hh
  have hm := mul_le_mul_of_nonneg_right hT hn.le
  have hu' := mul_le_mul_of_nonneg_right hu hn.le
  have he : |u*H⁻¹| ≤ 2*T*H⁻¹ := by rwa [abs_mul,abs_of_pos hn]
  have ha := (abs_sub _ _).trans (add_le_add hx hy)
  have hc : 2*π ≤ 8 := by linarith [Real.pi_le_four]
  have hv : 1 ≤ 2*π := by linarith [Real.two_le_pi]
  have hi' : |z.im| = 2*π*|x-y-u*H⁻¹| := by
    rw [hi,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
  have he' : ‖z‖ ≤ 2*H⁻¹ + 8*(|x-y|+2*T*H⁻¹) := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [hr,abs_of_pos (by positivity : 0 < 2*H⁻¹),hi']
    exact add_le_add_right (mul_le_mul hc
      ((abs_sub _ _).trans (add_le_add_right he _)) (abs_nonneg _) (by norm_num)) _
  refine ⟨hT,bracket_pos hn _ _,by rw [hr]; positivity,?_,?_,?_⟩
  · have hs : H⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hH
    linarith only [he',ha,hs,hT,mul_le_mul_of_nonneg_left hs ht.le]
  · unfold bracket
    linarith only [he',mul_le_mul_of_nonneg_right hT (abs_nonneg (x-y)),hm, hn,
      mul_nonneg ht.le (abs_nonneg (x-y))]
  · have h₀ : |x-y-u*H⁻¹| ≤ ‖z‖ := by
      apply le_trans _ (Complex.abs_im_le_norm z)
      rw [hi']
      exact le_mul_of_one_le_left (abs_nonneg _) hv
    have h₁ : 2*H⁻¹ ≤ ‖z‖ := hr ▸ Complex.re_le_norm z
    have h₂ : |x-y| ≤ ‖z‖ + 2*T*H⁻¹ :=
      by simpa only [sub_zero] using (abs_sub_le (x-y) (u*H⁻¹) 0).trans (add_le_add h₀ (by simpa using he : |u*H⁻¹ - 0| ≤ 2*T*H⁻¹))
    unfold bracket
    linarith only [h₁,h₂,hn,mul_le_mul_of_nonneg_left h₁ ht.le,
      mul_le_mul_of_nonneg_right hT (norm_nonneg z)]

@[simp] theorem im_sH (H : ℝ) (v : Freq) : (sH H v).im = -(2*π*v.1)*H⁻¹ := by
  rw [sH,div_eq_mul_inv,← Complex.ofReal_inv]
  simp

@[simp] theorem im_bH (H : ℝ) (v : Freq) : (bH H v).im = -(2*π*v.2) := by
  simp [bH,← Complex.ofReal_inv]

@[simp] theorem im_aH (H : ℝ) (v : Freq) : (aH H v).im = 2*π*(v.2-v.1*H⁻¹) := by
  rw [aH,Complex.sub_im,im_sH,im_bH]
  ring


theorem freq_abs {v : Freq} (h : ‖v‖ ≤ T) : |v.1| ≤ T ∧ |v.2| ≤ T := by
  simpa only [Real.norm_eq_abs] using And.intro ((norm_fst_le v).trans h)
    ((norm_snd_le v).trans h)

theorem locate_a (hH : 1 ≤ H) (hT : 1 ≤ T) (hv : ‖v₁‖ ≤ T) (hw : ‖v₂‖ ≤ T) :
    Located T (sep H v₁ v₂) (aH H v₁ + conj (aH H v₂)) := by
  obtain ⟨hy,hx⟩ := freq_abs hv
  obtain ⟨hy',hx'⟩ := freq_abs hw
  have ht := (abs_sub _ _).trans (add_le_add hy hy')
  apply locate hH hT hx hx' (ht.trans_eq (two_mul _).symm)
  · simp; ring
  · simp; ring

theorem locate_b (hH : 1 ≤ H) (hT : 1 ≤ T) (hv : ‖v₁‖ ≤ T) (hw : ‖v₂‖ ≤ T) :
    Located T (sep H v₁ v₂) (bH H v₁ + conj (bH H v₂)) := by
  rw [sep,bracket_comm]
  apply locate hH hT (freq_abs hw).2 (freq_abs hv).2 (u := 0) (by simp; linarith)
  · simp; ring
  · simp; ring

theorem locate_ab (hH : 1 ≤ H) (hT : 1 ≤ T) (hv : ‖v₁‖ ≤ T) (hw : ‖v₂‖ ≤ T) :
    Located T (sep H v₁ v₂) (aH H v₁ + bH H v₂) := by
  apply locate hH hT (freq_abs hv).2 (freq_abs hw).2 (u := v₁.1)
    (by linarith [(freq_abs hv).1])
  · simp; ring
  · simp; ring

def zValue (z : ℂ) := regular z / z

theorem zValue_eq (hz : z ≠ 0) : zValue z = riemannZeta (1+z) := by
  rw [zValue,regular_apply hz,mul_div_cancel_left₀ _ hz]

theorem zValue_ne (hz : z ≠ 0) (hr : 0 ≤ z.re) : zValue z ≠ 0 :=
  div_ne_zero (regular_ne hr) hz

theorem zValue_cont (hz : z ≠ 0) : ContinuousAt zValue z :=
  (regular_continuous.continuousAt).div continuousAt_id hz

/-- A common power for all four types of factor in the zeta quotient. -/
theorem zValue_bounds :
    ∃ B : ℝ, 40 ≤ B ∧ ∀ {T g : ℝ} {z : ℂ}, Located T g z →
    ‖zValue z‖ ≤ (B*T)^23/g ∧ ‖(zValue z)⁻¹‖ ≤ (B*T)^23*g ∧ ‖z⁻¹‖ ≤ (B*T)^23/g := by
  obtain ⟨C,hC,hc⟩ := regular_poly
  let B := C+40
  have hb : 40 ≤ B := by unfold B; linarith
  refine ⟨B,hb,?_⟩
  intro T g z h
  have ht := h.height
  have hg := h.pos
  have hr := h.re
  have hn := lt_of_lt_of_le hr (Complex.re_le_norm z)
  have he : C+‖z‖ ≤ B*T := by
    unfold B
    linarith [h.upper,mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ C)]
  obtain ⟨_,hr₁,hr₂⟩ := hc z hr.le
  have ha := pow_le_pow_left₀ (by linarith [norm_nonneg z] : 0 ≤ C+‖z‖) he 22
  have hh : 40*T ≤ B*T := mul_le_mul_of_nonneg_right hb (by linarith)
  have hl := h.lower.trans (mul_le_mul_of_nonneg_right hh hn.le)
  have hu := h.near.trans (mul_le_mul_of_nonneg_right hh hg.le)
  have hp : 1 ≤ B*T := by linarith
  have hd : ‖z⁻¹‖ ≤ (B*T)/g := by
    rw [norm_inv,← one_div,div_le_div_iff₀ hn hg,one_mul]
    exact hl
  have ht' := zero_lt_one.trans_le hp
  refine ⟨?_,?_,hd.trans (div_le_div_of_nonneg_right
    (le_self_pow₀ hp (by decide : 23 ≠ 0)) hg.le)⟩
  · rw [zValue,div_eq_mul_inv,norm_mul]
    exact (mul_le_mul (hr₁.trans ha) hd (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · rw [zValue,inv_div,div_eq_mul_inv,norm_mul]
    exact (mul_le_mul hu (hr₂.trans ha) (norm_nonneg _) (by positivity)).trans_eq (by ring)

def spanBox (V : Box k) := 1+‖V‖

theorem span_one (V : Box k) : 1 ≤ spanBox V := le_add_of_nonneg_right (norm_nonneg _)

theorem left_span (V : Box k) (i : Fin k) : ‖V.1 i‖ ≤ spanBox V :=
  (norm_le_pi_norm _ _).trans ((norm_fst_le V).trans (le_add_of_nonneg_left zero_le_one))

theorem right_span (V : Box k) (i : Fin k) : ‖V.2 i‖ ≤ spanBox V :=
  (norm_le_pi_norm _ _).trans ((norm_snd_le V).trans (le_add_of_nonneg_left zero_le_one))

end Gaussian

end
end PrimeVariance
