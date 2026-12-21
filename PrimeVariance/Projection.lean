module

public import PrimeVariance.Approx
public import PrimeVariance.Mean
public import PrimeVariance.Energy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Projection by the nonnegativity of the residual square -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

open MeasureTheory
open scoped SchwartzMap

variable {f : ℝ → ℂ} {Φ : 𝓢(ℝ, ℂ)} {J : ℝ}

theorem cutoff_energy (hΦ : Cutoff Φ J) : energyOn J Φ = Smooth.energy Φ := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  have h : Φ x = 0 := Classical.byContradiction fun he => hx (hΦ x he)
  simp [h]

theorem sub_square (a b : ℂ) : ‖a-b‖^2 = ‖a‖^2 + ‖b‖^2 - 2*(a*conj b).re := by
  simp only [Complex.sq_norm, Complex.normSq_sub]

theorem overlap (hJ : 0 ≤ J) (hf : BoundedVariationOn f (Set.Icc 0 J))
    (hΦ : Cutoff Φ J) :
    2*(pairingIntegral f Φ J).re - Smooth.energy Φ =
      energyOn J f - energyOn J (f - ⇑Φ) := by
  have ha := square_integrable (bv_mem hJ hf)
  have hb := square_integrable (bv_mem hJ (schwartz_bv Φ J))
  have hc := bv_integrable hJ (product_bv hf Φ)
  have hd : Integrable (fun t => (product f Φ t).re) (volume.restrict (Set.Ioc 0 J)) := hc.re
  have he : (∫ t in Set.Ioc 0 J, (product f Φ t).re) =
      (∫ t in Set.Ioc 0 J, product f Φ t).re := integral_re hc
  rw [← cutoff_energy hΦ, pairingIntegral,intervalIntegral.integral_of_le hJ,← he]
  unfold energyOn
  simp only [Pi.sub_apply,sub_square]
  have hab : Integrable (fun t => ‖f t‖^2 + ‖Φ t‖^2) (volume.restrict (Set.Ioc 0 J)) := ha.add hb
  unfold product at hd ⊢
  rw [integral_sub hab (hd.const_mul 2),integral_add ha hb,integral_const_mul]
  ring

def average (q : ℕ) (σ : Sign) (F : DC q → ℂ) := (∑ χ ∈ family q σ, F χ) / (family q σ).card

theorem average_re (q : ℕ) (σ : Sign) (F : DC q → ℂ) :
    (average q σ F).re = mean q σ (fun χ => (F χ).re) := by
  rw [average,mean,← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_sum]

theorem projection (q : ℕ) (σ : Sign) (A B : DC q → ℂ) :
    2*(average q σ (fun χ => A χ * conj (B χ))).re - mean q σ (fun χ => ‖B χ‖^2) ≤
      mean q σ (fun χ => ‖A χ‖^2) := by
  rw [sub_le_iff_le_add, average_re, ← mean_mul, ← mean_add]
  apply mean_mono
  intro χ _
  linarith [sq_nonneg ‖A χ - B χ‖, sub_square (A χ) (B χ)]

theorem average_bound {q : ℕ} {σ : Sign} {F : DC q → ℂ} {z : ℂ} {E : ℝ}
    (hm : 0 < (family q σ).card)
    (h : ‖(∑ χ ∈ family q σ, F χ) - (family q σ).card * z‖ ≤ (family q σ).card * E) :
    ‖average q σ F - z‖ ≤ E := by
  have he : (↑(family q σ).card : ℂ) ≠ 0 := by positivity
  rw [average,div_sub' he, norm_div,Complex.norm_natCast, div_le_iff₀ (by positivity)]
  simpa only [mul_comm] using h

/-- Finite dual estimate with no normalization by the energy of the test. -/
theorem project {q : ℕ} {σ : Sign} {A B : DC q → ℂ} {E D Z H : ℝ}
    (hJ : 0 ≤ J) (hf : BoundedVariationOn f (Set.Icc 0 J)) (hΦ : Cutoff Φ J)
    (h : ‖average q σ (fun χ => A χ * conj (B χ)) - H*(Z*pairingIntegral f Φ J)‖ ≤ E)
    (hc : mean q σ (fun χ => ‖B χ‖^2) ≤ Z*H*Smooth.energy Φ + D) :
    Z*H*(energyOn J f - energyOn J (f - ⇑Φ)) - (2*E + D) ≤ mean q σ (fun χ => ‖A χ‖^2) := by
  have he := (Complex.abs_re_le_norm _).trans h
  simp only [Complex.sub_re,Complex.re_ofReal_mul] at he
  rw [← overlap hJ hf hΦ]
  linarith only [(abs_le.mp he).1,hc,projection q σ A B]

end Mixed

end
end PrimeVariance
