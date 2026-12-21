module

public import PrimeVariance.ZetaShape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rescaling one pairing and identifying the unpaired arguments -/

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
variable {V : Box k} {i j : Fin k}

/-- The unscaled coordinates in each box are (y,x) and (y',z). -/
def moved (H : ℝ) (v w : Freq) : Freq := (w.1,v.2+w.2/H)

def localBox (H : ℝ) (V : Box k) : Box k :=
  (V.1,fun i => moved H (V.1 i) (V.2 i))

def chart (H : ℝ) (σ : Equiv.Perm (Fin k)) (V : Box k) :=
  rearrange σ (localBox H V)

def distinct (V : Box k) : Prop := Function.Injective fun i => (V.1 i).2

def axis (x : ℝ) : ℂ := 2*π*I*x

@[simp] theorem axis_re (x : ℝ) : (axis x).re = 0 := by simp [axis]

@[simp] theorem axis_conj (x : ℝ) : conj (axis x) = -axis x := by simp [axis,map_ofNat]

theorem axis_ne (h : x ≠ y) : axis x - axis y ≠ 0 := by
  rw [axis,axis,← mul_sub]
  exact mul_ne_zero (by simp [Real.pi_ne_zero]) (sub_ne_zero.mpr (by exact_mod_cast h))

theorem axis_diff (hd : distinct V) (hne : i ≠ j) :
    axis (V.1 i).2 - axis (V.1 j).2 ≠ 0 :=
  axis_ne (fun he => hne (hd he))

def phaseGap (V : Box k) (i j : Fin k) := axis (V.1 i).2 - axis (V.1 j).2

@[simp] theorem gap_re (V : Box k) (i j : Fin k) : (phaseGap V i j).re = 0 := by
  simp [phaseGap]

theorem inv_complex : Tendsto (fun H : ℝ => (H : ℂ)⁻¹) atTop (𝓝 0) := by
  simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal

theorem a_left (v : Freq) :
    Tendsto (fun H : ℝ => aH H v) atTop (𝓝 (axis v.2)) := by
  have he := ((inv_complex.const_mul (2-2*π*I*v.1)).sub (inv_complex.sub_const (axis v.2)))
  simpa [aH,sH,bH,axis,div_eq_mul_inv] using he

theorem b_left (v : Freq) :
    Tendsto (fun H : ℝ => bH H v) atTop (𝓝 (-axis v.2)) := by
  simpa [bH,axis] using inv_complex.sub_const (axis v.2)

theorem b_right (v w : Freq) :
    Tendsto (fun H : ℝ => bH H (moved H v w)) atTop (𝓝 (-axis v.2)) := by
  have hm := (((inv_complex.const_mul (w.2 : ℂ)).const_add (v.2:ℂ)).const_mul (2*π*I))
  simpa [bH,moved,axis,div_eq_mul_inv] using inv_complex.sub hm

theorem a_right (v w : Freq) :
    Tendsto (fun H : ℝ => aH H (moved H v w)) atTop (𝓝 (axis v.2)) := by
  have hm : Tendsto (fun H : ℝ => sH H (moved H v w)) atTop (𝓝 0) := by
    simpa [sH,moved,div_eq_mul_inv] using (inv_complex.const_mul (2-2*π*I*w.1))
  simpa only [aH,zero_sub,neg_neg] using hm.sub (b_right v w)

theorem star_to_conj (z : ℂ) : star z = conj z := rfl

theorem cross_a_lim (V : Box k) (i j : Fin k) :
    Tendsto (fun H : ℝ => aH H (V.1 i) + conj (aH H ((localBox H V).2 j))) atTop
      (𝓝 (phaseGap V i j)) := by
  simpa only [star_to_conj,phaseGap,sub_eq_add_neg,axis_conj,localBox] using
    (a_left (V.1 i)).add ((a_right (V.1 j) (V.2 j)).star)

theorem cross_b_lim (V : Box k) (i j : Fin k) :
    Tendsto (fun H : ℝ => bH H (V.1 i) + conj (bH H ((localBox H V).2 j))) atTop
      (𝓝 (conj (phaseGap V i j))) := by
  simpa only [star_to_conj,phaseGap,sub_eq_add_neg,map_add,map_neg,axis_conj,localBox] using
    (b_left (V.1 i)).add ((b_right (V.1 j) (V.2 j)).star)

theorem side_l_lim (V : Box k) (i j : Fin k) :
    Tendsto (fun H : ℝ => aH H (V.1 i) + bH H (V.1 j)) atTop (𝓝 (phaseGap V i j)) := by
  simpa only [star_to_conj,phaseGap,sub_eq_add_neg] using (a_left (V.1 i)).add (b_left (V.1 j))

theorem side_r_lim (V : Box k) (i j : Fin k) :
    Tendsto (fun H : ℝ => conj (aH H ((localBox H V).2 i) + bH H ((localBox H V).2 j)))
      atTop (𝓝 (conj (phaseGap V i j))) := by
  simpa only [star_to_conj,phaseGap,sub_eq_add_neg,localBox] using
    ((a_right (V.1 i) (V.2 i)).add (b_right (V.1 j) (V.2 j))).star


theorem shape_rearrange (F : ℂ → ℂ) (H : ℝ) (σ : Equiv.Perm (Fin k)) (V : Box k) :
    shape F H (rearrange σ V) = shape F H V := by
  let G (U : Box k) (i j : Fin k) := (F (conj (aH H (U.2 i) + bH H (U.2 j))))⁻¹
  have he : offProd (G (rearrange σ V)) = offProd (G V) := by
    rw [← offProd_perm (G (rearrange σ V)) σ]
    simp only [G,rearrange_right]
  rw [shape,shape,← rectProd_right (fun i j => cross F H ((rearrange σ V).1 i)
    ((rearrange σ V).2 j)) σ]
  unfold side
  simp only [rearrange_left,rearrange_right,offProd_mul]
  rw [show offProd (fun i j => (F (conj (aH H ((rearrange σ V).2 i) +
    bH H ((rearrange σ V).2 j))))⁻¹) = _ from he]

theorem off_continuous {F : ℂ → ℂ} (hd : distinct V)
    (hc : ∀ z : ℂ, z.re = 0 → z ≠ 0 → ContinuousAt F z ∧ F z ≠ 0)
    (hne : i ≠ j) :
    Tendsto (fun H : ℝ =>
      cross F H (V.1 i) ((localBox H V).2 j) * side F H (localBox H V) i j)
      atTop (𝓝 1) := by
  have hz : phaseGap V i j ≠ 0 := axis_diff hd hne
  obtain ⟨hl,hl'⟩ := hc _ (gap_re _ _ _) hz
  obtain ⟨hr,hr'⟩ := hc (conj (phaseGap V i j)) (by simp) (by simpa using hz)
  have he := ((hl.tendsto.comp (cross_a_lim V i j)).mul
    (hr.tendsto.comp (cross_b_lim V i j))).mul
    (((hl.tendsto.comp (side_l_lim V i j)).inv₀ hl').mul
      ((hr.tendsto.comp (side_r_lim V i j)).inv₀ hr'))
  rw [← mul_inv, mul_inv_cancel₀ (mul_ne_zero hl' hr')] at he
  exact he

def residual (H : ℝ) (V : Box k) :=
  offProd (fun i j => cross zValue H (V.1 i) (V.2 j) * side zValue H V i j) *
    ∏ i, cross regular H (V.1 i) (V.2 i)

theorem residual_limit (hd : distinct V) :
    Tendsto (fun H : ℝ => residual H (localBox H V)) atTop (𝓝 1) := by
  have h₁ : ∀ i j : Fin k, i ≠ j → Tendsto (fun H : ℝ =>
      cross zValue H (V.1 i) ((localBox H V).2 j) * side zValue H (localBox H V) i j)
      atTop (𝓝 1) :=
    fun _ _ h => off_continuous hd
      (fun z hz h' => ⟨zValue_cont h',zValue_ne h' hz.ge⟩) h
  have h₂ (i : Fin k) : Tendsto (fun H : ℝ =>
      cross regular H (V.1 i) ((localBox H V).2 i)) atTop (𝓝 1) := by
    have hu := (regular_continuous.continuousAt.tendsto.comp (cross_a_lim V i i)).mul
      (regular_continuous.continuousAt.tendsto.comp (cross_b_lim V i i))
    simpa only [phaseGap,sub_self,map_zero,regular_zero,mul_one,Function.comp_def,cross] using hu
  have h₃ (i : Fin k) : Tendsto (fun H : ℝ => ∏ j ∈ univ.erase i,
      cross zValue H (V.1 i) ((localBox H V).2 j) * side zValue H (localBox H V) i j)
      atTop (𝓝 1) := by
    simpa only [prod_const_one] using tendsto_finsetProd (univ.erase i)
      (fun j hj => h₁ i j (mem_erase.mp hj).1.symm)
  have he := (tendsto_finsetProd univ (fun i _ => h₃ i)).mul (tendsto_finsetProd univ
    (fun i _ => h₂ i))
  simp only [prod_const_one,mul_one] at he
  exact he

theorem extract_poles (H : ℝ) (σ : Equiv.Perm (Fin k)) (V : Box k) :
    quotient H (chart H σ V) = residual H (localBox H V) * poles H σ (chart H σ V) := by
  rw [quotient,chart,shape_rearrange,shape,← offProd_diag, residual,offProd_mul]
  have he (v w : Freq) :
      cross zValue H v w = cross regular H v w * pole H v w := by
    simp only [cross,zValue,pole,div_eq_mul_inv]
    ring
  simp only [poles,rearrange_left,rearrange_right]
  rw [mul_assoc (offProd _ * _),← prod_mul_distrib]
  simp_rw [← he]
  ring

end Gaussian

end
end PrimeVariance
