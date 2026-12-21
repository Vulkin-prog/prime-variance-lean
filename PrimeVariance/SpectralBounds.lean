module

public import PrimeVariance.Coordinates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absorbing polynomial growth into the smooth factors -/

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

def size (v : Freq) := (1+|v.1|)*(1+|v.2|)
def sectionSize (X : Points k) := ∏ i, size (X i)
def volumeSize (V : Box k) := sectionSize V.1 * sectionSize V.2

theorem size_one (v : Freq) : 1 ≤ size v :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (abs_nonneg _))
    (le_add_of_nonneg_right (abs_nonneg _))

theorem section_one (X : Points k) : 1 ≤ sectionSize X :=
  one_le_prod₀ fun _ _ => size_one _

theorem volume_one (V : Box k) : 1 ≤ volumeSize V :=
  one_le_mul_of_one_le_of_one_le (section_one _) (section_one _)

theorem section_span (X : Points k) : 1 + ‖X‖ ≤ sectionSize X := by
  apply (le_sub_iff_add_le'.mp ?_ : 1+‖X‖ ≤ sectionSize X)
  apply (pi_norm_le_iff_of_nonneg (sub_nonneg.mpr (section_one X))).mpr
  intro i
  have hh : size (X i) ≤ sectionSize X := by
    unfold sectionSize
    rw [← mul_prod_erase _ _ (mem_univ i)]
    exact le_mul_of_one_le_right (zero_le_one.trans (size_one _))
      (one_le_prod₀ fun _ _ => size_one _)
  rw [le_sub_iff_add_le',Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  apply le_trans _ hh
  unfold size
  have ht := mul_nonneg (abs_nonneg (X i).1) (abs_nonneg (X i).2)
  rcases le_total |(X i).1| |(X i).2| with h | h
  · rw [max_eq_right h]; linarith [abs_nonneg (X i).1]
  · rw [max_eq_left h]; linarith [abs_nonneg (X i).2]

theorem volume_span (V : Box k) : spanBox V ≤ volumeSize V := by
  rw [spanBox,Prod.norm_def,add_max,volumeSize]
  exact max_le ((section_span V.1).trans
    (le_mul_of_one_le_right (zero_le_one.trans (section_one _)) (section_one _)))
    ((section_span V.2).trans
      (le_mul_of_one_le_left (zero_le_one.trans (section_one _)) (section_one _)))

theorem schwartz_decay (W : 𝓢(ℝ, ℂ)) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, (1+|x|)^n * ‖W x‖ ≤ B := by
  let C := 2^n * (Finset.Iic (n,0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) W
  refine ⟨|C|+1,by positivity,?_⟩
  intro x
  apply le_trans _ ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
  simpa [C] using! SchwartzMap.one_add_le_sup_seminorm_apply (m := (n,0))
    (le_refl n) (le_refl 0) W x

theorem spectral_decay (hw : HasCompactSupport (⇑w)) (W : 𝓢(ℝ, ℂ)) (C : ℝ) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {H L : ℝ}, 2 ≤ H → L ≤ C*H → ∀ v : Freq,
      size v ^ n * ‖spectral H L w W v‖ ≤ B := by
  obtain ⟨U,hu⟩ := window_smooth hw
  obtain ⟨A,hA,h₁⟩ := schwartz_decay (𝓕 U) n
  obtain ⟨D,hD,h₂⟩ := logSpace_decay W n
  refine ⟨A*D*Real.exp C,by positivity,?_⟩
  intro H L hh hl v
  have ha := h₁ v.1
  rw [SchwartzMap.fourier_coe,hu] at ha
  have hd := h₂ _ (rho_mem hh) v.2
  have he := Real.exp_le_exp.mpr ((div_le_iff₀ (by linarith : 0 < H)).mpr hl)
  simp only [spectral,norm_mul,norm_phase,size,mul_pow]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul
    (mul_le_mul ha hd (by positivity) hA.le) he (by positivity) (by positivity))

theorem section_decay {f : Freq → ℂ} (h : ∀ v : Freq, size v ^ n * ‖f v‖ ≤ B)
    (X : Points k) : sectionSize X ^ n * ‖∏ i, f (X i)‖ ≤ B^k := by
  rw [sectionSize,norm_prod,← prod_pow,← prod_mul_distrib]
  exact (prod_le_prod₀ (fun i _ =>
    mul_nonneg (pow_nonneg (zero_le_one.trans (size_one _)) _) (norm_nonneg _))
    (fun i _ => h (X i))).trans_eq (by rw [prod_const,card_univ,Fintype.card_fin])

theorem bundle_decay (hw : HasCompactSupport (⇑w)) (W : 𝓢(ℝ, ℂ)) (C : ℝ) (n k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {H L : ℝ}, 2 ≤ H → L ≤ C*H → ∀ V : Box k,
      volumeSize V ^ n * ‖bundle (spectral H L w W) V‖ ≤ B := by
  obtain ⟨B,hB,h⟩ := spectral_decay hw W C n
  refine ⟨B^k * B^k,by positivity,?_⟩
  intro H L hh hl V
  rw [volumeSize,bundle,mul_pow,norm_mul,Complex.norm_conj,mul_mul_mul_comm]
  exact mul_le_mul (section_decay (h hh hl) _) (section_decay (h hh hl) _)
    (mul_nonneg (pow_nonneg (zero_le_one.trans (section_one _)) _) (norm_nonneg _)) (by positivity)


end Gaussian

end
end PrimeVariance
