module

public import PrimeVariance.Sampling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Coprimality density in Poisson sampling -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
namespace Smooth
@[expose] public section

open ArithmeticFunction

theorem totient_density {m : ℕ} (hm : 0 < m) :
    ∑ d ∈ m.divisors, (moebius d : ℂ) / d = (m.totient : ℂ) / m := by
  have he := DFunLike.congr_fun (coe_moebius_mul_coe_id ℂ) m
  rw [ArithmeticFunction.mul_apply] at he
  simp only [intCoe_apply, natCoe_apply, id_apply, totient_apply] at he
  rw [Nat.sum_divisorsAntidiagonal (fun d k => (moebius d : ℂ) * (k : ℂ))] at he
  rw [← he, sum_div]
  refine sum_congr rfl fun d hd => ?_
  have hd' := Nat.pos_of_mem_divisors hd
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) (by positivity)]
  field_simp

theorem summable_step (W : 𝓢(ℝ, ℂ)) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℤ => W (n * t) := by
  simpa only [div_inv_eq_mul] using summable_scaled W (inv_ne_zero ht.ne')

/-- The error may depend on the step and modulus. -/
theorem coprime_sampling_at (W : 𝓢(ℝ, ℂ)) {m : ℕ} (hm : 0 < m)
    {t C : ℝ} (ht : 0 < t) (h : ∀ d ∈ m.divisors,
      ‖(∑' n : ℤ, W (n * (d*t))) - (((d*t)⁻¹ : ℝ) : ℂ) * ∫ x, W x‖ ≤ C) :
      ‖(∑' n : ℤ, if n.natAbs.Coprime m then W (n * t) else 0) -
        (((m.totient : ℝ) / m / t : ℝ) : ℂ) * ∫ x, W x‖ ≤ C * m.divisors.card := by
  let I := ∫ x, W x
  let A (d : ℕ) := ∑' n : ℤ, W (n * (d * t))
  have he (d : ℕ) : ∑' n : ℤ, W ((↑((d : ℤ) * n) : ℝ) * t) = A d := by
    exact tsum_congr fun n => by rw [Int.cast_mul, Int.cast_natCast, mul_comm (d : ℝ), mul_assoc]
  rw [tsum_coprime hm.ne' _ (summable_step W ht)]
  simp only [he, Complex.ofReal_div, Complex.ofReal_natCast, ← totient_density hm,
    sum_div, sum_mul, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => C) ?_).trans_eq ?_)
  · intro d hd
    rw [show (moebius d : ℂ) * A d - (moebius d : ℂ) / d / t * I =
      (moebius d : ℂ) * (A d - (((d * t : ℝ)⁻¹ : ℝ) : ℂ) * I) by
        simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast,
          mul_inv, div_eq_mul_inv]
        ring, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_moebius_le d)).trans (h d hd)
  · simp [mul_comm]

theorem coprime_sampling (W : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : ℕ}, 0 < m → ∀ {t : ℝ}, 0 < t →
      ‖(∑' n : ℤ, if n.natAbs.Coprime m then W (n * t) else 0) -
        (((m.totient : ℝ) / m / t : ℝ) : ℂ) * ∫ x, W x‖ ≤ C * m.divisors.card := by
  obtain ⟨C,hC,h⟩ := sampling W
  refine ⟨C,hC,fun {m} hm {t} ht => ?_⟩
  exact coprime_sampling_at W hm ht fun d hd =>
    h _ (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)) ht)

theorem parity_sampling_at (Φ : 𝓢(ℝ, ℂ)) (hΦ : ∀ x ≤ 0, Φ x = 0)
    (σ : Sign) {m : ℕ} (hm : 1 < m) {t C : ℝ} (ht : 0 < t)
    (hr : ‖(∑' n : ℤ, if n.natAbs.Coprime m then square (G σ Φ) (n * t) else 0) -
        (((m.totient : ℝ) / m / t : ℝ) : ℂ) * ∫ x, square (G σ Φ) x‖ ≤ C)
    (s : Finset ℕ) (hs : ∀ j ∈ s, 0 < j ∧ j.Coprime m) :
    ∑ j ∈ s, ‖G σ Φ (j * t)‖ ^ 2 ≤
        (m.totient : ℝ) / m / t * energy Φ + C/2 := by
  let W := G σ Φ
  let f (n : ℤ) := if n.natAbs.Coprime m then square W (n * t) else 0
  let g (j : ℕ) := if j.Coprime m then ‖W (j * t)‖ ^ 2 else 0
  have hf : Summable f := by
    refine Summable.of_norm_bounded (summable_step (square W) ht).norm fun n => ?_
    unfold f
    split
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  have h0 : f 0 = 0 := by simp [f, Nat.coprime_zero_left, hm.ne']
  have he (j : ℕ) : f j = (g j : ℂ) := by
    simp [f,g,apply_ite Complex.ofReal]
  have hg : Summable g := by
    rw [← Complex.summable_ofReal]
    simp_rw [← he]
    exact hf.comp_injective Nat.cast_injective
  have hneg (j : ℕ) : f (-(j : ℤ)) = f j := by
    simp only [f, Int.natAbs_neg, Int.cast_neg, neg_mul, square_apply, W, G_neg_norm]
  have ht' : ∑' n, f n = ((2 * ∑' j, g j : ℝ) : ℂ) := by
    rw [tsum_split_zero f hf h0]
    simp only [hneg, he, ← two_mul, tsum_mul_left, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_tsum]
  change ‖(∑' n, f n) - _ * ∫ x, square (G σ Φ) x‖ ≤ _ at hr
  rw [ht', integral_square, energy_G σ Φ hΦ, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hr
  refine le_trans (b := ∑' j, g j) ?_ ?_
  · have he' (j : ℕ) (hj : j ∈ s) : ‖G σ Φ (j * t)‖ ^ 2 = g j :=
      (ite_eq_left (hs j hj).2).symm
    rw [sum_congr rfl he']
    exact hg.sum_le_tsum s (fun j _ => by split <;> positivity)
  · linarith [(le_abs_self _).trans hr]

/-- Sampling only the positive frequencies, with the density factor intact. -/
theorem parity_sampling (Φ : 𝓢(ℝ, ℂ)) (hΦ : ∀ x ≤ 0, Φ x = 0) (σ : Sign) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : ℕ}, 1 < m → ∀ {t : ℝ}, 0 < t →
      ∀ s : Finset ℕ, (∀ j ∈ s, 0 < j ∧ j.Coprime m) →
      ∑ j ∈ s, ‖G σ Φ (j * t)‖ ^ 2 ≤
        (m.totient : ℝ) / m / t * energy Φ + C * m.divisors.card := by
  let W := G σ Φ
  obtain ⟨C,hC,h⟩ := coprime_sampling (square W)
  refine ⟨C/2, by positivity, fun {m} hm {t} ht s hs => ?_⟩
  apply (parity_sampling_at Φ hΦ σ hm ht (h (by omega : 0 < m) ht) s hs).trans_eq
  ring

end
end Smooth
end PrimeVariance
