module

public import PrimeVariance.PrimeMass
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smooth approximation inside the open support -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

open MeasureTheory
open scoped SchwartzMap

variable {f g : ℝ → ℂ} {J ε : ℝ}

/-- Squared norm of the zero extension of f from the interval. -/
def energyOn (J : ℝ) (f : ℝ → ℂ) : ℝ := ∫ t in Set.Ioc 0 J, ‖f t‖^2

theorem energyOn_nonneg (J : ℝ) (f : ℝ → ℂ) : 0 ≤ energyOn J f :=
  integral_nonneg fun _ => sq_nonneg _

theorem bv_integrable (hJ : 0 ≤ J) (hf : BoundedVariationOn f (Set.Icc 0 J)) :
    Integrable f (volume.restrict (Set.Ioc 0 J)) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hJ).mp
    (hf.intervalIntegrable (by rw [Set.uIcc_of_le hJ]))

theorem bv_mem (hJ : 0 ≤ J) (hf : BoundedVariationOn f (Set.Icc 0 J)) :
    MemLp f 2 (volume.restrict (Set.Ioc 0 J)) := by
  refine MemLp.of_bound (bv_integrable hJ hf).aestronglyMeasurable (radius f J) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact variation_norm hf (Set.Ioc_subset_Icc_self ht) ⟨le_rfl,hJ⟩

theorem square_integrable (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 J))) :
    Integrable (fun t => ‖f t‖^2) (volume.restrict (Set.Ioc 0 J)) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
    hf.integrable_norm_rpow (by norm_num) (by simp)

theorem approximate (hJ : 0 ≤ J) (hf : BoundedVariationOn f (Set.Icc 0 J))
    (he : 0 < ε) : ∃ g : 𝓢(ℝ, ℂ), energyOn J (f - ⇑g) ≤ ε := by
  have hm := bv_mem hJ hf
  obtain ⟨g,hg,hg',hg''⟩ := hm.exist_eLpNorm_sub_le (by simp) (by norm_num)
    (Real.sqrt_pos.mpr he)
  have hmg : MemLp g 2 (volume.restrict (Set.Ioc 0 J)) :=
    hg'.continuous.memLp_of_hasCompactSupport hg
  rw [(hm.sub hmg).eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp),
    ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _),ENNReal.toReal_ofNat] at hg''
  simp only [Real.rpow_two, ← one_div,← Real.sqrt_eq_rpow] at hg''
  exact ⟨hg.toSchwartzMap hg', (Real.sqrt_le_sqrt_iff he.le).mp hg''⟩

theorem trim_inequality (a b : ℂ) {u M : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (ha : ‖a‖ ≤ M) :
    ‖a - u • b‖^2 ≤ 2*‖a-b‖^2 + 2*M^2*(1-u) := by
  have hv := sub_nonneg.mpr hu'
  have ht : ‖a - u • b‖ ≤ ‖a-b‖ + (1-u)*M := by
    rw [show a - u • b = u • (a-b) + (1-u) • a by
      rw [smul_sub,sub_smul,one_smul]; abel]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs, Real.norm_eq_abs,abs_of_nonneg hu,abs_of_nonneg hv]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hu')
      (mul_le_mul_of_nonneg_left ha hv)
  apply (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
  have hsq : (1-u)^2 ≤ 1-u := by nlinarith
  nlinarith [sq_nonneg (‖a-b‖-(1-u)*M), mul_le_mul_of_nonneg_right hsq (sq_nonneg M)]


theorem trim (hJ : 0 < J) (hf : BoundedVariationOn f (Set.Icc 0 J))
    (g : 𝓢(ℝ, ℂ)) {u : ℝ → ℝ} (hc : Continuous u) (hs : HasCompactSupport u)
    (hu : ∀ t, 0 ≤ u t ∧ u t ≤ 1) (ht : tsupport u ⊆ Set.Ioo 0 J) :
    energyOn J (f - u • ⇑g) ≤ 2*energyOn J (f - ⇑g) +
      2 * (radius f J)^2 * (J - ∫ t, u t) := by
  let ν := volume.restrict (Set.Ioc 0 J)
  have he : (∫ t, u t ∂ν) = ∫ t, u t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t hh => Classical.byContradiction
      fun ht' => hh (Set.Ioo_subset_Ioc_self (ht (subset_tsupport _ ht')))
  have hi : Integrable u ν := hc.integrable_of_hasCompactSupport hs
  have hi₀ : Integrable (fun _ : ℝ => (1:ℝ)) ν := integrable_const _
  have hx : (∫ t, (1 - u t) ∂ν) = J - ∫ t, u t := by
    rw [integral_sub hi₀ hi,he]
    change (∫ _t in Set.Ioc 0 J, (1:ℝ)) - _ = _
    rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left hJ.le,smul_eq_mul,mul_one]
  have h₁ := bv_mem hJ.le hf
  have h₂ := bv_mem hJ.le (schwartz_bv g J)
  have h₃ : MemLp (u • ⇑g) 2 ν := (hc.smul g.continuous).memLp_of_hasCompactSupport hs.smul_right
  have h₄ := square_integrable (h₁.sub h₂)
  apply le_trans (b := ∫ t, (2*‖(f-⇑g) t‖^2 + 2*(radius f J)^2*(1-u t)) ∂ν)
  · apply integral_mono_ae (square_integrable (h₁.sub h₃))
      ((h₄.const_mul 2).add ((hi₀.sub hi).const_mul _))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
    exact trim_inequality _ _ (hu t).1 (hu t).2
      (variation_norm hf (Set.Ioc_subset_Icc_self ht') ⟨le_rfl,hJ.le⟩)
  · have hi₁ : Integrable (fun t => 1 - u t) ν := hi₀.sub hi
    rw [integral_add (h₄.const_mul 2) (hi₁.const_mul (2*(radius f J)^2)),
      integral_const_mul, integral_const_mul,hx]
    exact le_rfl

/-- Smooth tests with support strictly inside the open interval suffice. -/
theorem approximate_cutoff (hJ : 0 < J) (hf : BoundedVariationOn f (Set.Icc 0 J))
    (he : 0 < ε) : ∃ Φ : 𝓢(ℝ, ℂ), Cutoff Φ J ∧ tsupport (⇑Φ) ⊆ Set.Ioo 0 J ∧
        energyOn J (f - ⇑Φ) ≤ ε := by
  obtain ⟨g,hg⟩ := approximate hJ.le hf (show 0 < ε/4 by positivity)
  let r := radius f J
  let δ := min (J/3) (ε/(8*(1+r^2)))
  have hd : 0 < δ := lt_min (by positivity) (by positivity)
  have h₁ : δ ≤ J/3 := min_le_left _ _
  have h₂ : δ ≤ ε/(8*(1+r^2)) := min_le_right _ _
  obtain ⟨u,hc,hs,ht,hu,hu',hv⟩ :=
    Real.exists_contDiff_indicator_Icc_le_le_indicator_Ioo hd
      (show δ ≤ J-δ by linarith) (show J-δ < J by linarith)
  have hbound (t : ℝ) : 0 ≤ u t ∧ u t ≤ 1 := by
    refine ⟨le_trans ?_ (hu t),(hu' t).trans ?_⟩ <;> simp only [Set.indicator,Pi.one_apply]
      <;> split <;> norm_num
  have hsm := hc.smul (g.smooth ⊤)
  let Φ := (hs.smul_right (f' := ⇑g)).toSchwartzMap hsm
  have hts : tsupport (⇑Φ) ⊆ Set.Ioo 0 J := by
    change tsupport (u • ⇑g) ⊆ _
    refine Set.Subset.trans (closure_mono ?_) ht
    intro t h
    change u t ≠ 0
    exact fun he => h (by simp [he])
  refine ⟨Φ,fun t h => Set.Ioo_subset_Ioc_self (hts (subset_tsupport _ h)),hts,?_⟩
  apply (trim hJ hf g hc.continuous hs hbound ht).trans
  have ha := (le_div_iff₀ (by positivity)).mp h₂
  have hb : J - ∫ t, u t ≤ 2*δ := by linarith [hv.1]
  have hd' := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*r^2 by positivity)
  change 2*energyOn J (f - ⇑g) + 2*r^2*(J-∫ t, u t) ≤ ε
  linarith
end Mixed

end
end PrimeVariance
