module

public import PrimeVariance.ShiftError
public import PrimeVariance.Recombine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sharp diagonal estimate for §11 -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Cost

open Smooth
variable {X Y K D T J P : ℝ} {a d q : ℕ} {σ : Sign} {s : Finset ℕ} {Φ : 𝓢(ℝ, ℂ)}

theorem shift_loss (h : Control X K) (hq : 0 < q) (hqX : (q : ℝ) ≤ X)
    (hd : 0 < d) (hdX : (d : ℝ) ≤ X) (hY : 0 < Y) (hD : 1 ≤ D)
    (ha : 0 < a) (hband : Y * D^2 ≤ a * (d : ℝ)) (T : ℝ) :
    Y * ((1 / (d.totient : ℝ)) ^ 2 * (loss X Y T D K d * (d*q).divisors.card)) ≤
      2*a*K^3/D*(1/(d.totient : ℝ)) + a*K^4/(Y*D^2)*peaks X Y T D d := by
  have hK := zero_lt_one.trans_le h.one
  have ht := Nat.totient_pos.mpr hd
  have hD₀ := zero_lt_one.trans_le hD
  have hr := h.ratio hd hdX
  have hp := peaks_nonneg X Y T D d
  have hdq : (↑(d*q).divisors.card : ℝ) ≤ K := h.tau (Nat.mul_pos hd hq) (by
    rw [Nat.cast_mul, sq]; exact mul_le_mul hdX hqX (by positivity) (zero_le_one.trans h.scale))
  have hy := mul_le_mul_of_nonneg_left (le_self_pow₀ hD (by decide : 2 ≠ 0)) hY.le
  have h₁ := sampling_loss h hq hqX hd hdX hD₀ (hy.trans hband) hK.le le_rfl
  have h₂ : (d:ℝ) / d.totient * K * (d*q).divisors.card / D * (1/(d.totient:ℝ)) ≤
      a*K^3/D * (1/(d.totient:ℝ)) := by
    have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
    apply le_trans (b := K*K*K/D * (1/(d.totient:ℝ))) (by gcongr)
    rw [show K*K*K = K^3 by ring]
    gcongr
    exact le_mul_of_one_le_left (by positivity) ha'
  have hi : 1/(d:ℝ) ≤ a/(Y*D^2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact hband
  have h₃ : ((d:ℝ) / d.totient)^2 * K * (d*q).divisors.card * (1/(d:ℝ)) *
      peaks X Y T D d ≤ a*K^4/(Y*D^2)*peaks X Y T D d := by
    apply mul_le_mul_of_nonneg_right _ hp
    apply le_trans (b := K^2*K*K*(a/(Y*D^2))) (by gcongr)
    exact le_of_eq (by ring)
  unfold loss
  apply le_trans _ ((add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring))
  apply le_of_eq
  field_simp
  ring


theorem shift_errors (h : Control X K) (hk : 3 ≤ K)
    (hY : 1 ≤ Y) (hD : 1 ≤ D) (hs : Slice s q P) (hP : P ≤ X)
    (hband : ∀ d ∈ s, Y * D^2 ≤ a * (d : ℝ))
    (ha : 0 < a) (hq : 0 < q) (hqX : (q : ℝ) ≤ X) (T : ℝ) :
    ∑ d ∈ s, Y * ((1 / (d.totient : ℝ)) ^ 2 * (loss X Y T D K d * (d*q).divisors.card)) ≤
      a * (K^2)^4 / D := by
  have hK := zero_lt_one.trans_le h.one
  have hD₀ := zero_lt_one.trans_le hD
  have hY₀ := zero_lt_one.trans_le hY
  have hmass := h.mass s fun d hd => ⟨hs.pos d hd,(hs.le d hd).trans hP⟩
  apply (sum_le_sum fun d hd => shift_loss h hq hqX (hs.pos d hd) ((hs.le d hd).trans hP)
    hY₀ hD ha (hband d hd) T).trans
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← bandMass]
  apply (add_le_add (mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ 2*a*K^3/D))
    (mul_le_mul_of_nonneg_left (peaks_sum h hY hD₀.le T s) (by positivity :
      0 ≤ a*K^4/(Y*D^2)))).trans
  calc
    _ = a * (2*K^4 + 18*K^5) / D := by field_simp
    _ ≤ _ := by
      have hh := pow_le_pow_left₀ (by norm_num) hk 3
      have hu : K^4 ≤ K^5 := pow_le_pow_right₀ h.one (by decide)
      apply div_le_div_of_nonneg_right _ hD₀.le
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      linarith only [hu, mul_le_mul_of_nonneg_right hh (show 0 ≤ K^5 by positivity),
        show 0 ≤ K^5 by positivity]

theorem shift_diagonal (h : Control X K) (hk : 3 ≤ K) (hq : 1 < q) (hqX : (q : ℝ) ≤ X)
    (hs : Slice s q P) (hP : P ≤ X) (ha : 0 < a)
    (hband : ∀ d ∈ s, Y * D^2 ≤ a * (d : ℝ)) (hb : ShiftControl X Y T D K Φ) (J : ℝ)
    (σ : Sign) :
    Y * diagonal s q (G σ (shift Φ T)) Y J ≤
      (q.totient : ℝ) / q * energy (shift Φ T) * bandMass s + a * (K^2)^4 / D := by
  rw [energy_shift,diagonal, pairs, sum_sigma, mul_sum]
  have hq' := zero_lt_one.trans hq
  have he (d : ℕ) (hd : d ∈ s) := hb.sample (hs.pos d hd)
    (hq.trans_le (Nat.le_mul_of_pos_left q (hs.pos d hd))) σ (freqs q J d)
    fun _ hj => (mem_filter.mp hj).2
  apply (sum_le_sum fun d hd => row_of_samples hq' (hs.pos d hd)
    (hs.unit d hd) hb.pos (he d hd)).trans
  rw [sum_add_distrib,← mul_sum,← bandMass]
  exact add_le_add_right (shift_errors h hk hb.step hb.split hs hP hband ha hq' hqX T) _

theorem Control.restrict {Z K' : ℝ} (h : Control X K) (hZ : 1 ≤ Z) (hZX : Z ≤ X) (hk : K ≤ K') :
    Control Z K' where
  scale := hZ
  one := h.one.trans hk
  tau := fun hn hnZ => (h.tau hn (hnZ.trans (pow_le_pow_left₀ (zero_le_one.trans hZ) hZX 2))).trans hk
  mass := fun s hs => (h.mass s fun n hn => ⟨(hs n hn).1,(hs n hn).2.trans hZX⟩).trans hk



end Cost

end
end PrimeVariance
