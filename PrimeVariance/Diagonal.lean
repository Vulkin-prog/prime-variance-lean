module

public import PrimeVariance.Rectangle
public import PrimeVariance.Subpower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The diagonal, including the small denominators -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Cost

/-- A common arithmetic bound at the scale X. -/
structure Control (X K : ℝ) : Prop where
  scale : 1 ≤ X
  one : 1 ≤ K
  tau : ∀ {n : ℕ}, 0 < n → (n : ℝ) ≤ X ^ 2 → (n.divisors.card : ℝ) ≤ K
  mass : ∀ s : Finset ℕ, (∀ n ∈ s, 0 < n ∧ (n : ℝ) ≤ X) → bandMass s ≤ K

theorem control_range {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, Control X (X ^ δ) := by
  filter_upwards [eventually_ge_atTop 1, divisor_range hδ, bandMass_range hδ]
    with X hX hd hm
  exact ⟨hX,Real.one_le_rpow hX hδ.le,hd,hm⟩

variable {X K P Y J D : ℝ} {a d q : ℕ} {s : Finset ℕ}

theorem Control.small (h : Control X K) {n : ℕ} (hn : 0 < n) (hnX : (n : ℝ) ≤ X) :
    (n.divisors.card : ℝ) ≤ K := h.tau hn (hnX.trans (le_self_pow₀ h.scale (by decide)))

theorem Control.ratio (h : Control X K) {n : ℕ} (hn : 0 < n) (hnX : (n : ℝ) ≤ X) :
    (n : ℝ) / n.totient ≤ K := (totient_ratio hn).trans (h.small hn hnX)

/-- The density of coprime frequencies removes one totient and leaves φ(q)/q. -/
theorem density_cancel (hq : 0 < q) (hd : 0 < d) (hc : d.Coprime q)
    (hY : 0 < Y) (E : ℝ) :
    Y * ((1 / (d.totient : ℝ)) ^ 2 *
      ((↑(d*q).totient : ℝ) / ↑(d*q) / (Y / d) * E)) =
      (q.totient : ℝ) / q * E * (1 / (d.totient : ℝ)) := by
  have ht := Nat.totient_pos.mpr hd
  rw [Nat.totient_mul hc, Nat.cast_mul, Nat.cast_mul]
  field_simp

theorem sampling_loss (h : Control X K) (hq : 0 < q) (hqX : (q : ℝ) ≤ X)
    (hd : 0 < d) (hdX : (d : ℝ) ≤ X) (hD : 0 < D) (hband : Y * D ≤ a * (d : ℝ))
    {C : ℝ} (hC : 0 ≤ C) (hCK : C ≤ K) :
    Y * ((1 / (d.totient : ℝ)) ^ 2 * (C * (d*q).divisors.card)) ≤
      a * K ^ 3 / D * (1 / (d.totient : ℝ)) := by
  have hK := zero_lt_one.trans_le h.one
  have ht := Nat.totient_pos.mpr hd
  have hdq : (↑(d*q).divisors.card : ℝ) ≤ K := h.tau (Nat.mul_pos hd hq) (by
    rw [Nat.cast_mul, sq]; exact mul_le_mul hdX hqX (by positivity) (zero_le_one.trans h.scale))
  have hy : Y / d.totient ≤ a * K / D := by
    apply (div_le_div_of_nonneg_right ((le_div_iff₀ hD).mpr hband)
      (Nat.cast_nonneg d.totient)).trans
    rw [show (a * (d : ℝ) / D) / d.totient = a * ((d : ℝ) / d.totient) / D by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h.ratio hd hdX)
      (by positivity)) hD.le
  calc
    _ = Y / d.totient * (C * (d*q).divisors.card) * (1 / (d.totient : ℝ)) := by ring
    _ ≤ (a * K / D * (K * K)) * (1 / (d.totient : ℝ)) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul hy
        (mul_le_mul hCK hdq (by positivity) hK.le) (by positivity) (by positivity))
        (by positivity)
    _ = _ := by ring

/-- A sampling estimate applicable at every coprime frequency denominator. -/
def SampleBound (W : 𝓢(ℝ, ℂ)) (E K : ℝ) : Prop :=
  ∀ {m : ℕ}, 1 < m → ∀ {t : ℝ}, 0 < t →
    ∀ u : Finset ℕ, (∀ j ∈ u, 0 < j ∧ j.Coprime m) →
    ∑ j ∈ u, ‖W (j * t)‖ ^ 2 ≤
      (m.totient : ℝ) / m / t * E + K * m.divisors.card

theorem row_of_samples (hq : 0 < q) (hd : 0 < d) (hc : d.Coprime q)
    (hY : 0 < Y) {W : 𝓢(ℝ, ℂ)} {E R : ℝ} {J : ℝ}
    (he : ∑ j ∈ freqs q J d, ‖W (j * (Y/d))‖^2 ≤
      ((d*q).totient : ℝ) / ↑(d*q) / (Y/d) * E + R) :
    Y * ∑ j ∈ freqs q J d, ‖coeff W Y ⟨d,j⟩‖ ^ 2 ≤
      (q.totient : ℝ) / q * E * (1 / (d.totient : ℝ)) +
        Y * ((1 / (d.totient : ℝ)) ^ 2 * R) := by
  calc
    _ ≤ Y * ((1 / (d.totient : ℝ)) ^ 2 * ∑ j ∈ freqs q J d, ‖W (j * (Y / d))‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hY.le
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      simp only [coeff, norm_mul, mul_pow, ← mul_div_assoc]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (sharp_norm_le d) _) (by positivity)
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
        (by positivity : 0 ≤ (1 / (d.totient : ℝ)) ^ 2)) hY.le).trans
      rw [mul_add, mul_add, density_cancel hq hd hc hY]

theorem row_diagonal (h : Control X K) (hq : 1 < q) (hqX : (q : ℝ) ≤ X)
    (hd : 0 < d) (hdX : (d : ℝ) ≤ X) (hc : d.Coprime q)
    (hY : 0 < Y) (hD : 0 < D) (hband : Y * D ≤ a * (d : ℝ))
    {W : 𝓢(ℝ, ℂ)} {E : ℝ} (hb : SampleBound W E K) (J : ℝ) :
    Y * ∑ j ∈ freqs q J d, ‖coeff W Y ⟨d,j⟩‖ ^ 2 ≤
      ((q.totient : ℝ) / q * E + a * K ^ 3 / D) * (1 / (d.totient : ℝ)) := by
  have hdq := hq.trans_le (Nat.le_mul_of_pos_left q hd)
  have he := hb hdq (by positivity : 0 < Y / d) (freqs q J d) fun j hj => (mem_filter.mp hj).2
  apply (row_of_samples (by omega) hd hc hY he).trans
  rw [add_mul]
  exact add_le_add_right
        (sampling_loss h (by omega) hqX hd hdX hD hband (zero_le_one.trans h.one) le_rfl) _

/-- No lower cutoff on d is required. The factor a in the error will pair with 1/φ(a). -/
theorem diagonal_le (h : Control X K) (hq : 1 < q) (hqX : (q : ℝ) ≤ X)
    (hs : Slice s q P) (hP : P ≤ X) (hY : 0 < Y) (hD : 0 < D)
    (hband : ∀ d ∈ s, Y * D ≤ a * (d : ℝ)) {W : 𝓢(ℝ, ℂ)} {E : ℝ}
    (hb : SampleBound W E K) (J : ℝ) :
    Y * diagonal s q W Y J ≤ (q.totient : ℝ) / q * E * bandMass s + a * K ^ 4 / D := by
  have hK := zero_lt_one.trans_le h.one
  have hmass := h.mass s fun d hd => ⟨hs.pos d hd, (hs.le d hd).trans hP⟩
  rw [diagonal, pairs, sum_sigma, mul_sum]
  apply (sum_le_sum fun d hd => row_diagonal h hq hqX (hs.pos d hd)
    ((hs.le d hd).trans hP) (hs.unit d hd) hY hD (hband d hd) hb J).trans
  rw [← mul_sum, ← bandMass, add_mul]
  apply add_le_add_right
  exact (mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ (a : ℝ) * K ^ 3 / D)).trans_eq
    (by ring)


end Cost

end
end PrimeVariance
