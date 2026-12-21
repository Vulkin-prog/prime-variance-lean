module

public import PrimeVariance.Dominant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local error integrals in the matching coordinates -/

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
variable {M : Box k → ℂ}

theorem bundle_continuous {F : Freq → ℂ} (hf : Continuous F) (k : ℕ) :
    Continuous (bundle (k := k) F) := by
  unfold bundle
  fun_prop

theorem poles_continuous (hh : 0 < H) (k : ℕ) : Continuous (allPoles (k := k) H) := by
  have ha (v w : Freq) : aH H v + conj (aH H w) ≠ 0 := by
    have hu : 0 < (aH H v + conj (aH H w)).re := by simp; positivity
    exact fun h => by simp [h] at hu
  have hb (v w : Freq) : bH H v + conj (bH H w) ≠ 0 := by
    have hu : 0 < (bH H v + conj (bH H w)).re := by simp; positivity
    exact fun h => by simp [h] at hu
  have h₁ : Continuous (aH H) := by unfold aH sH bH; fun_prop
  have h₂ : Continuous (bH H) := by unfold bH; fun_prop
  apply continuous_finsetSum
  intro σ _
  apply continuous_finsetProd
  intro i _
  exact (Continuous.inv₀ (by fun_prop) (fun _ => ha _ _)).mul
    (Continuous.inv₀ (by fun_prop) (fun _ => hb _ _))

theorem chart_measurable (H : ℝ) (σ : Equiv.Perm (Fin k)) : Measurable (chart H σ) := by
  have hc : Continuous (localBox (k := k) H) := by unfold localBox moved; fun_prop
  exact (rearrange σ).measurable.comp hc.measurable

def discrepancy (H L : ℝ) (w W : 𝓢(ℝ, ℂ)) (M : Box k → ℂ) (V : Box k) :=
  bundle (spectral H L w W) V * (M V - allPoles H V)

def chartError (H L : ℝ) (w W : 𝓢(ℝ, ℂ)) (M : Box k → ℂ) (σ : Equiv.Perm (Fin k))
    (V : Box k) :=
  discrepancy H L w W M (chart H σ V) * partition H σ (chart H σ V) / (H:ℂ)^(2*k)

theorem discrepancy_int (hh : 2 ≤ H) (hw : HasCompactSupport (⇑w))
    (hi : Integrable fun V : Box k => bundle (spectral H L w W) V * M V) :
    Integrable (discrepancy H L w W M) := by
  unfold discrepancy
  simp only [mul_sub]
  exact hi.sub (allPoles_int hh hw W L k)

theorem chart_meas (hh : 2 ≤ H) (hw : HasCompactSupport (⇑w)) (hc : Continuous M)
    (σ : Equiv.Perm (Fin k)) :
    AEStronglyMeasurable (chartError H L w W M σ) volume := by
  have hp : 0 < H := by linarith
  have hs := bundle_continuous (spectral_continuous hh hw W L) k
  have ht := ((hs.mul (hc.sub (poles_continuous hp k))).mul
    (Complex.continuous_ofReal.comp (partition_continuous hp σ))).div_const ((H:ℂ)^(2*k))
  exact (ht.measurable.comp (chart_measurable H σ)).aestronglyMeasurable

/-- Only relative growth of the arithmetic correction on each chart is needed. -/
def CorrectionBound (H D : ℝ) (M : Box k → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin k)) (V : Box k),
    ‖M (chart H σ V)‖ ≤ ‖quotient H (chart H σ V)‖ * (D * Real.sqrt (volumeSize V))

theorem chart_majorant (hw : HasCompactSupport (⇑w)) (W : 𝓢(ℝ, ℂ)) (C : ℝ) (hd : 1 ≤ D)
    (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {H L : ℝ}, 2 ≤ H → L ≤ C*H →
      ∀ {M : Box k → ℂ}, CorrectionBound H D M →
      ∀ (σ : Equiv.Perm (Fin k)) (V : Box k),
        ‖chartError H L w W M σ V‖ ≤ B * benchmark V := by
  obtain ⟨A,n,hA,ha⟩ := global_bound k
  obtain ⟨B,hB,hb⟩ := bundle_decay hw W C (n+2) k
  refine ⟨B*A*D,by positivity,?_⟩
  intro H L hh hl M hm σ V
  have hp : 0 < H := by linarith
  let U := chart H σ V
  have he : 1 ≤ D*Real.sqrt (volumeSize V) :=
    one_le_mul_of_one_le_of_one_le hd (Real.one_le_sqrt.mpr (volume_one V))
  have hs : ‖M U - allPoles H U‖ ≤
      (‖quotient H U‖ + ‖allPoles H U‖) * (D*Real.sqrt (volumeSize V)) := by
    rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hm σ V)
      (le_mul_of_one_le_right (norm_nonneg _) he))
  simp only [chartError,discrepancy,norm_div,norm_mul,norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hp.le,Real.norm_of_nonneg (partition_pos hp σ _).le]
  apply le_trans _ (majorize hp σ V (norm_nonneg _) (by positivity) (zero_le_one.trans he)
    (hb hh hl U) (ha (by linarith : 1 ≤ H) U) le_rfl)
  rw [mul_assoc _ (‖quotient H U‖ + _) (D * _)]
  have := partition_pos hp σ U
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (norm_nonneg _)) this.le) (by positivity)



end Gaussian

end
end PrimeVariance
