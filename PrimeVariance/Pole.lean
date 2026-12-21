module

public import PrimeVariance.Mellin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two real Laplace integrals for a paired pole -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Gaussian

open Complex (I exp)
open scoped Topology Real
variable {H Y L X C D A B x y u v r a b : ℝ} {w W Φ : 𝓢(ℝ, ℂ)} {k n p q : ℕ}

abbrev positiveLine : Measure ℝ := volume.restrict (Set.Ioi 0)
abbrev quadrant : Measure (ℝ × ℝ) := positiveLine.prod positiveLine

/-- Two simple poles for a matching between frequencies. -/
def pole (H : ℝ) (v v' : Freq) :=
  (aH H v + conj (aH H v'))⁻¹ * (bH H v + conj (bH H v'))⁻¹

theorem laplace_aux {z : ℂ} (hz : 0 < z.re) :
    (∫ t, exp (-z*t) ∂positiveLine) = z⁻¹ := by
  rw [positiveLine, integral_exp_mul_complex_Ioi (by simpa)]
  simp

theorem laplace (hh : 0 < H) (v v' : Freq) :
    (∫ x, damp H x.1 x.2 v * conj (damp H x.1 x.2 v') ∂quadrant) = pole H v v' := by
  have ha : 0 < (aH H v + conj (aH H v')).re := by simp; positivity
  have hb : 0 < (bH H v + conj (bH H v')).re := by simp; positivity
  rw [pole, ← laplace_aux ha, ← laplace_aux hb, ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [damp,damp,← Complex.exp_conj,← Complex.exp_add,← Complex.exp_add]
  simp only [map_neg,map_add,map_mul,Complex.conj_ofReal]
  congr 1
  ring

def pairIntegrand (H L : ℝ) (w W : 𝓢(ℝ, ℂ)) (p : Freq × Freq) (x : ℝ × ℝ) :=
  spectral H L w W p.1 * conj (spectral H L w W p.2) *
    (damp H x.1 x.2 p.1 * conj (damp H x.1 x.2 p.2))

theorem pair_int (hH : 2 ≤ H) (hw : HasCompactSupport (⇑w)) (W : 𝓢(ℝ, ℂ)) (L : ℝ) :
    Integrable (Function.uncurry (pairIntegrand H L w W)) (volume.prod quadrant) := by
  have hp : 0 < H := by linarith
  have ht := spectral_int hH hw W L
  have hj : Integrable (fun t : ℝ => Real.exp ((-2/H)*t)) positiveLine :=
    integrableOn_exp_mul_Ioi (div_neg_of_neg_of_pos (by norm_num) hp) 0
  have hf := (ht.norm.mul_prod ht.norm).mul_prod (hj.mul_prod hj)
  have hc : Continuous (Function.uncurry (pairIntegrand H L w W)) := by
    have := spectral_continuous hH hw W L
    unfold Function.uncurry pairIntegrand damp aH sH bH
    fun_prop
  apply hf.mono' hc.aestronglyMeasurable
  filter_upwards with p
  simp only [Function.uncurry,pairIntegrand,norm_mul,Complex.norm_conj,norm_damp]
  rw [← Real.exp_add,← Real.exp_add]
  exact le_of_eq (by ring_nf)

theorem pole_int (hH : 2 ≤ H) (hw : HasCompactSupport (⇑w)) (W : 𝓢(ℝ, ℂ)) (L : ℝ) :
    Integrable (fun p : Freq × Freq => spectral H L w W p.1 * conj (spectral H L w W p.2) *
      pole H p.1 p.2) := by
  have hi := (pair_int hH hw W L).integral_prod_left
  simpa only [Function.uncurry,pairIntegrand,integral_const_mul,laplace
    (by linarith : 0 < H)] using hi

theorem pair_one (hH : 2 ≤ H) (hw : HasCompactSupport (⇑w)) (W : 𝓢(ℝ, ℂ)) (L : ℝ)
    (x : ℝ × ℝ) :
    (∫ p, pairIntegrand H L w W p x) =
      (↑(‖w ((x.1-L)/H)‖^2 * ‖logSpace (1/2) W (x.2+L-x.1)‖^2) : ℂ) := by
  let f (v : Freq) := spectral H L w W v * damp H x.1 x.2 v
  have he (p : Freq × Freq) : pairIntegrand H L w W p x = f p.1 * conj (f p.2) := by
    simp only [pairIntegrand,f,map_mul]
    ring
  simp_rw [he]
  rw [Measure.volume_eq_prod,integral_prod_mul f (fun t => conj (f t)),integral_conj,mul_comm,Complex.conj_mul']
  simp only [f,mellin_inv hH hw,norm_mul,Complex.ofReal_mul,Complex.ofReal_pow,mul_pow]


def pairReal (H L : ℝ) (w W : 𝓢(ℝ, ℂ)) (x : ℝ × ℝ) :=
  ‖w ((x.1-L)/H)‖^2 * ‖logSpace (1/2) W (x.2+L-x.1)‖^2

theorem pairReal_int (hH : 2 ≤ H) (hw : HasCompactSupport (⇑w)) (W : 𝓢(ℝ, ℂ)) (L : ℝ) :
    Integrable (pairReal H L w W) quadrant := by
  have hi := (pair_int hH hw W L).integral_prod_right
  simp only [Function.uncurry,pair_one hH hw] at hi
  exact hi.re

/-- This avoids a contour shift, including when L = 0. -/
theorem pole_integral (hH : 2 ≤ H) (hw : HasCompactSupport (⇑w)) (W : 𝓢(ℝ, ℂ)) (L : ℝ) :
    (∫ p : Freq × Freq, spectral H L w W p.1 * conj (spectral H L w W p.2) *
      pole H p.1 p.2) = ↑(∫ x, pairReal H L w W x ∂quadrant) := by
  have he := integral_integral_swap (pair_int hH hw W L)
  simp_rw [pair_one hH hw,integral_complex_ofReal] at he
  simp only [pairIntegrand,integral_const_mul,laplace (by linarith : 0 < H)] at he
  exact he

end Gaussian

end
end PrimeVariance
