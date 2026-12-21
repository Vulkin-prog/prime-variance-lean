module

public import PrimeVariance.FractionalHolder
public import PrimeVariance.BandError
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smooth plateaux and the squarefree harmonic mass -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Fractional

open Mixed
open scoped Real Topology
variable {ι : Type*} {k q n : ℕ} {σ : Sign} {X Y H J P P₀ L C U Z K α δ ε η ρ a b c x y r : ℝ}
variable {f : ℝ → ℂ} {w W Φ : 𝓢(ℝ, ℂ)} {s t : Finset ℕ}

structure Plateau (w : 𝓢(ℝ, ℂ)) (η : ℝ) : Prop where
  pos : 0 < η
  small : η ≤ 1/3
  real : ∀ t, w t = ↑(w t).re
  nonneg : ∀ t, 0 ≤ (w t).re
  le_one : ∀ t, (w t).re ≤ 1
  inside : ∀ t, w t ≠ 0 → t ∈ Set.Ioo (η/2) 1
  full : ∀ t ∈ Set.Icc η (1-η), w t = 1

theorem plateau_exists (he : 0 < η) (he' : η ≤ 1/3) : ∃ w, Plateau w η := by
  obtain ⟨u,hc,hs,ht,hu,hu',_⟩ :=
    Real.exists_contDiff_indicator_Icc_le_le_indicator_Ioo (show η/2 < η by linarith)
      (show η ≤ 1-η by linarith) (show 1-η < 1 by linarith)
  let w := (hs.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hc)
  have hw (t : ℝ) : w t = ↑(u t) := rfl
  have hb (t : ℝ) : 0 ≤ u t ∧ u t ≤ 1 := by
    refine ⟨le_trans ?_ (hu t),(hu' t).trans ?_⟩ <;> simp only [Set.indicator,Pi.one_apply]
      <;> split <;> norm_num
  refine ⟨w,he,he',fun t => by simp [hw],fun t => (hb t).1,fun t => (hb t).2,?_,?_⟩
  · intro t h
    apply ht
    apply subset_tsupport
    exact fun h' => h (by rw [hw,h',Complex.ofReal_zero])
  · intro t h
    have hl := hu t
    rw [Set.indicator_of_mem h,Pi.one_apply] at hl
    rw [hw,le_antisymm (hb t).2 hl,Complex.ofReal_one]

theorem Plateau.cutoff (hw : Plateau w η) : Cutoff w 1 := by
  intro t h
  exact ⟨(half_pos hw.pos).trans (hw.inside t h).1,(hw.inside t h).2.le⟩

theorem Plateau.energy (hw : Plateau w η) : Smooth.energy w ≤ 1 := by
  rw [← cutoff_energy hw.cutoff,energyOn]
  calc
    _ ≤ ∫ _ in Set.Ioc (0:ℝ) 1, (1:ℝ) := by
      refine integral_mono (Smooth.integrable_sq w).integrableOn (integrableOn_const ?_) ?_
      · simp [Real.volume_Ioc]
      intro t
      change ‖w t‖^2 ≤ (1:ℝ)
      rw [hw.real t,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      exact pow_le_one₀ (hw.nonneg _) (hw.le_one _)
    _ = _ := by simp [Real.volume_real_Ioc]

def mass (s : Finset ℕ) (H Y : ℝ) (w : 𝓢(ℝ, ℂ)) : ℝ :=
  ∑ d ∈ s, 1/(d.totient:ℝ) * (Gaussian.bandWeight H Y w d).re


theorem Plateau.mass_le (hw : Plateau w η) (s : Finset ℕ) (H Y : ℝ) :
    mass s H Y w ≤ bandMass s := by
  refine sum_le_sum fun d _ => ?_
  exact mul_le_of_le_one_right (by positivity) (hw.le_one _)

theorem Plateau.mass_ge (hw : Plateau w η) (hh : 0 < H) (hy : 0 < Y) :
    bandMass (band (Y * Real.exp (η*H)) (Y * Real.exp ((1-η)*H))) ≤
      mass (band Y (Y*Real.exp H)) H Y w := by
  let t := band (Y * Real.exp (η*H)) (Y * Real.exp ((1-η)*H))
  have hl := le_mul_of_one_le_right hy.le (Real.one_le_exp_iff.mpr (mul_nonneg hw.pos.le hh.le))
  have hu := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_of_le_one_left hh.le (sub_le_self 1 hw.pos.le))) hy.le
  have ht (d : ℕ) (hd : d ∈ t) := (mem_band (by positivity) d).mp hd
  calc
    _ = mass t H Y w := by
      refine sum_congr rfl fun d hd => ?_
      obtain ⟨hl',hu'⟩ := (ht d hd).1
      have hd' := hy.trans_le (hl.trans hl')
      rw [← Real.log_le_log_iff (by positivity) hd',
        Real.log_mul hy.ne' (Real.exp_pos _).ne',Real.log_exp] at hl'
      rw [← Real.log_le_log_iff hd' (by positivity),
        Real.log_mul hy.ne' (Real.exp_pos _).ne',Real.log_exp] at hu'
      have h : (Real.log d - Real.log Y)/H ∈ Set.Icc η (1-η) :=
        ⟨(le_div_iff₀ hh).mpr (by linarith),(div_le_iff₀ hh).mpr (by linarith)⟩
      rw [Gaussian.bandWeight,hw.full _ h,Complex.one_re,mul_one]
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) (fun d _ _ =>
        mul_nonneg (by positivity) (hw.nonneg _))
      exact (mem_band (by positivity) _).mpr ⟨⟨hl.trans (ht d hd).1.1,
        (ht d hd).1.2.trans hu⟩,(ht d hd).2⟩

theorem mass_approx : ∃ K : ℝ, 1 ≤ K ∧ ∀ {w : 𝓢(ℝ, ℂ)} {η Y H : ℝ}, Plateau w η →
    1 ≤ Y → 0 < H → |mass (band Y (Y*Real.exp H)) H Y w - H| ≤ 2*η*H+K := by
  obtain ⟨K,hk,h⟩ := band_asymptotic
  refine ⟨K,hk,?_⟩
  intro w η Y H hw hy hh
  have hy' := zero_lt_one.trans_le hy
  have hl := le_mul_of_one_le_right hy'.le (Real.one_le_exp_iff.mpr (mul_nonneg hw.pos.le hh.le))
  have hu : Y*Real.exp (η*H) ≤ Y*Real.exp ((1-η)*H) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith [hw.small]) hh.le)) hy'.le
  have h₁ := (abs_le.mp (h (hy.trans hl) hu)).1
  have h₂ := (abs_le.mp (h hy (le_mul_of_one_le_right hy'.le
    (Real.one_le_exp_iff.mpr hh.le)))).2
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul hy'.ne' (Real.exp_pos _).ne',Real.log_mul hy'.ne' (Real.exp_pos _).ne',
    Real.log_exp,Real.log_exp] at h₁
  rw [Real.log_div (by positivity) hy'.ne',Real.log_mul hy'.ne' (Real.exp_pos _).ne',
    Real.log_exp] at h₂
  exact abs_le.mpr ⟨by linarith [hw.mass_ge hh hy'],by
    linarith [hw.mass_le (band Y (Y*Real.exp H)) H Y,mul_pos hw.pos hh]⟩

end Fractional

end
end PrimeVariance
