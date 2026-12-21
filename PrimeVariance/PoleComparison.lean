module

public import PrimeVariance.Surfaces
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pointwise comparison of the quotient and the sum of paired poles -/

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

theorem scale_pair (hH : 0 < H) (v w : Freq) :
    pole H v (moved H v w) / (H:ℂ)^2 = pole 1 v (moved 1 v w) := by
  have ha : H * (aH H v + conj (aH H (moved H v w))) =
      aH 1 v + conj (aH 1 (moved 1 v w)) := by
    simp only [aH,bH,sH,moved,Complex.ofReal_one, Complex.ofReal_add, Complex.ofReal_div,
      map_sub,map_mul,map_add,map_div₀,map_inv₀,Complex.conj_ofReal,Complex.conj_I,map_one,
      map_ofNat]
    field_simp
    ring
  have hb : H * (bH H v + conj (bH H (moved H v w))) =
      bH 1 v + conj (bH 1 (moved 1 v w)) := by
    simp only [bH,moved,Complex.ofReal_one, Complex.ofReal_add, Complex.ofReal_div,
      map_sub,map_mul,map_add,map_div₀,map_inv₀,Complex.conj_ofReal,Complex.conj_I,map_one,
      map_ofNat]
    field_simp
    ring
  rw [pole,pole,← ha,← hb, mul_inv,mul_inv]
  ring

def profile (V : Box k) (i : Fin k) := pole 1 (V.1 i) (moved 1 (V.1 i) (V.2 i))
def lead (V : Box k) := ∏ i, profile V i

theorem pair_scaled_limit (hd : distinct V) (i j : Fin k) :
    Tendsto (fun H : ℝ => pole H (V.1 i) ((localBox H V).2 j) / (H:ℂ)^2) atTop
      (𝓝 (if i = j then profile V i else 0)) := by
  by_cases he : i = j
  · subst j
    rw [ite_eq_left rfl]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with H hp
    exact (scale_pair hp _ _).symm
  · rw [ite_eq_right he]
    have hn : phaseGap V i j ≠ 0 := axis_diff hd he
    have hu := ((cross_a_lim V i j).inv₀ hn).mul
      ((cross_b_lim V i j).inv₀ (by simpa using hn))
    have ht := hu.mul (inv_complex.pow 2)
    simpa only [pole,div_eq_mul_inv,inv_pow,zero_pow (by decide : 2 ≠ 0),mul_zero] using ht

theorem peaks_limit (hd : distinct V) (σ τ : Equiv.Perm (Fin k)) :
    Tendsto (fun H : ℝ => poles H τ (chart H σ V) / (H:ℂ)^(2*k)) atTop
      (𝓝 (if τ = σ then lead V else 0)) := by
  let j (i : Fin k) := σ.symm (τ i)
  have he (H : ℝ) (i : Fin k) : (chart H σ V).2 (τ i) = (localBox H V).2 (j i) := by
    have hr := rearrange_right σ (localBox H V) (j i)
    rwa [show σ (j i) = τ i from σ.apply_symm_apply _] at hr
  have hf : (∏ i, if i = j i then profile V i else 0) = (if τ = σ then lead V else 0) := by
    split_ifs with h
    · subst τ
      simp [j,lead]
    · have hne : ∃ i, i ≠ j i := by
        by_contra! h'
        apply h
        apply Equiv.ext
        intro i
        exact (σ.apply_symm_apply (τ i)).symm.trans (congrArg σ (h' i).symm)
      obtain ⟨i,hi⟩ := hne
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  have ht := tendsto_finsetProd univ (fun i _ => pair_scaled_limit hd i (j i))
  simp only [prod_div_distrib,prod_const,card_univ,Fintype.card_fin,← pow_mul,hf] at ht
  simp only [poles,he]
  exact ht

theorem peaks_sum_limit (hd : distinct V) (σ : Equiv.Perm (Fin k)) :
    Tendsto (fun H : ℝ => allPoles H (chart H σ V) / (H:ℂ)^(2*k)) atTop (𝓝 (lead V)) := by
  have ht := tendsto_finsetSum univ (fun τ _ => peaks_limit hd σ τ)
  simpa only [← sum_div,allPoles,sum_ite_eq',mem_univ,ite_true] using ht

theorem quotient_limit (hd : distinct V) (σ : Equiv.Perm (Fin k)) :
    Tendsto (fun H : ℝ => quotient H (chart H σ V) / (H:ℂ)^(2*k)) atTop
      (𝓝 (lead V)) := by
  have ht := (residual_limit hd).mul (peaks_limit hd σ σ)
  simpa only [ite_true,one_mul,extract_poles, mul_div_assoc] using ht

theorem relative_limit (hd : distinct V) (σ : Equiv.Perm (Fin k)) :
    Tendsto (fun H : ℝ => (quotient H (chart H σ V) - allPoles H (chart H σ V)) /
      (H:ℂ)^(2*k)) atTop (𝓝 0) := by
  simpa only [sub_div,sub_self] using (quotient_limit hd σ).sub (peaks_sum_limit hd σ)


end Gaussian

end
end PrimeVariance
