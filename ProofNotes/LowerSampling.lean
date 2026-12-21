module

public import PrimeVariance.Cost
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A lower sampling bound on the same rectangle as the upper bound -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section
namespace BandOverlap

open Smooth Cost

variable {X Y K E D P L U J : ℝ} {a b d p q : ℕ} {σ : Sign} {s t : Finset ℕ}

def sampled (W : 𝓢(ℝ, ℂ)) (t : ℝ) (m j : ℕ) :=
  if j.Coprime m then W (j*t) else 0

theorem sampled_summable (W : 𝓢(ℝ, ℂ)) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (sampled W t m) := by
  have he : Summable (fun j : ℕ => W (j*t)) := by
    simpa only [Function.comp_def,Int.cast_natCast] using
      (summable_step W ht).comp_injective (Nat.cast_injective (R := ℤ))
  refine Summable.of_norm_bounded he.norm fun j => ?_
  unfold sampled
  split
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

/-- The sum outside the frequencies in §6, before dividing by φ(d)². -/
theorem sample_tail (W : 𝓢(ℝ, ℂ)) (k : ℕ) (m : ℕ)
    (hd : 0 < d) (hdP : (d : ℝ) ≤ P) (hP : P ≤ X)
    (hY : 1 ≤ Y) (hD : 0 < D) (hJ : 0 ≤ J) (hcut : P * D ≤ J * Y) :
    ‖(∑' j, sampled W (Y/d) m j) -
      ∑ j ∈ range (⌊J⌋₊+1), sampled W (Y/d) m j‖ ≤
      tailConstant W k * X ^ 2 / D ^ k := by
  let A := SchwartzMap.seminorm ℝ (k + 2) 0 W
  have hA : 0 ≤ A := apply_nonneg _ _
  have hY₀ := zero_lt_one.trans_le hY
  have hX := (Nat.cast_pos.mpr hd).trans_le (hdP.trans hP)
  have hg := (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left
    (A / D ^ k * X ^ 2)
  apply (truncate_le _ (sampled_summable W m (by positivity)) hg
    (fun j => by positivity) ?_).trans_eq
  · rw [tsum_mul_left, tailConstant]
    unfold A
    ring
  intro j hj
  have hj' := (Nat.floor_lt hJ).mp (Nat.le_of_not_gt (mt mem_range.mpr hj))
  have hj₀ := hJ.trans_lt hj'
  have hv : D ≤ j * Y / d := by
    rw [le_div_iff₀ (by positivity), mul_comm D]
    exact (mul_le_mul_of_nonneg_right hdP hD.le).trans (hcut.trans
      (mul_le_mul_of_nonneg_right hj'.le hY₀.le))
  have hs : ‖sampled W (Y/d) m j‖ ≤ ‖W (j * Y / d)‖ := by
    unfold sampled
    split
    · rw [← mul_div_assoc]
    · rw [norm_zero]; exact norm_nonneg _
  refine hs.trans ((rapid W k hD hv).trans ?_)
  rw [show A / D ^ k * X ^ 2 * ((j : ℝ) ^ 2)⁻¹ =
    A / D ^ k / ((j : ℝ) / X) ^ 2 by rw [div_pow, div_div_eq_mul_div, div_eq_mul_inv _ ((j : ℝ) ^ 2)]]
  apply div_le_div_of_nonneg_left (div_nonneg hA (by positivity)) (by positivity)
  have hy : (j : ℝ) ≤ j * Y := le_mul_of_one_le_right hj₀.le hY
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div₀ (by positivity) hy (by positivity) (hdP.trans hP)) _

theorem sample_positive (Φ : 𝓢(ℝ, ℂ)) (hΦ : ∀ x ≤ 0, Φ x = 0) (σ : Sign)
    {m : ℕ} (hm : 1 < m) {t C : ℝ} (ht : 0 < t)
    (hr : ‖(∑' n : ℤ, if n.natAbs.Coprime m then square (G σ Φ) (n * t) else 0) -
        (((m.totient : ℝ) / m / t : ℝ) : ℂ) * ∫ x, square (G σ Φ) x‖ ≤ C) :
    ‖(∑' j, sampled (square (G σ Φ)) t m j) -
      (((m.totient : ℝ) / m / t * energy Φ : ℝ) : ℂ)‖ ≤ C/2 := by
  let W := G σ Φ
  let f (n : ℤ) := if n.natAbs.Coprime m then square W (n*t) else 0
  have hf : Summable f := by
    refine Summable.of_norm_bounded (summable_step (square W) ht).norm fun n => ?_
    unfold f
    split
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  have h0 : f 0 = 0 := by simp [f, Nat.coprime_zero_left, hm.ne']
  have he (j : ℕ) : f j = sampled (square (G σ Φ)) t m j := by simp [f,W,sampled]
  have hneg (j : ℕ) : f (-(j : ℤ)) = f j := by
    simp only [f, Int.natAbs_neg, Int.cast_neg, neg_mul, square_apply, W, G_neg_norm]
  change ‖(∑' n, f n) - _ * ∫ x, square (G σ Φ) x‖ ≤ _ at hr
  rw [tsum_split_zero f hf h0,integral_square,energy_G σ Φ hΦ] at hr
  simp only [hneg,he,← two_mul,tsum_mul_left,Complex.ofReal_mul,Complex.ofReal_ofNat] at hr
  rw [Complex.ofReal_mul,le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
  rw [mul_left_comm _ (2:ℂ),← mul_sub,norm_mul,Complex.norm_ofNat] at hr
  exact hr

theorem sample_finite (W : 𝓢(ℝ, ℂ)) (hm : 1 < d*q) (t J : ℝ) :
    ∑ j ∈ range (⌊J⌋₊+1), sampled (square W) t (d*q) j =
      ((∑ j ∈ freqs q J d, ‖W (j * t)‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum,freqs,sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j = 0
  · simp [hj,sampled,Nat.coprime_zero_left,hm.ne']
  · simp [sampled,Nat.pos_of_ne_zero hj]

/-- Every sample in the frequency rectangle is retained. -/
def LowerSamples (q : ℕ) (W : 𝓢(ℝ, ℂ)) (E K P Y J : ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → (d:ℝ) ≤ P →
    (↑(d*q).totient : ℝ) / ↑(d*q) / (Y/d) * E ≤
    ∑ j ∈ freqs q J d, ‖W (j * (Y/d))‖^2 + K * (d*q).divisors.card

theorem samples_from_tail (Φ : 𝓢(ℝ, ℂ)) (hΦ : ∀ x ≤ 0, Φ x = 0) (σ : Sign)
    (z : Scales X q P Y D J) {C : ℝ} (hK : C/2+1 ≤ K)
    (hr : ∀ {m : ℕ}, 0 < m → ∀ {t : ℝ}, 0 < t →
      ‖(∑' n : ℤ, if n.natAbs.Coprime m then square (G σ Φ) (n*t) else 0) -
        (((m.totient : ℝ) / m / t : ℝ) : ℂ) * ∫ x, square (G σ Φ) x‖ ≤ C * m.divisors.card)
    {k : ℕ} (ht : tailConstant (square (G σ Φ)) k * X^2 ≤ D^k) :
    LowerSamples q (G σ Φ) (energy Φ) K P Y J := by
  intro d hd hdP
  have hm := z.q_one.trans_le (Nat.le_mul_of_pos_left q hd)
  have hy : 0 < Y/d := div_pos (zero_lt_one.trans_le z.Y_one) (by positivity)
  have hD := zero_lt_one.trans_le z.D_one
  have h₁ := sample_positive Φ hΦ σ hm hy (hr (by omega) hy)
  have h₂ := sample_tail (square (G σ Φ)) k (d*q) hd hdP z.P_le z.Y_one hD z.J_nn z.cut
  rw [sample_finite _ hm] at h₂
  rw [norm_sub_rev] at h₁
  have h₃ := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h₃
  have hdq : (1:ℝ) ≤ (d*q).divisors.card := by
    exact_mod_cast card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩⟩
  apply sub_le_iff_le_add'.mp
  apply ((le_abs_self _).trans h₃).trans
  have hb := (div_le_one (by positivity)).mpr ht
  nlinarith only [hb,hdq,mul_le_mul_of_nonneg_right hK (zero_le_one.trans hdq)]

theorem samples_lower (Φ : 𝓢(ℝ, ℂ)) (hΦ : ∀ x ≤ 0, Φ x = 0) (σ : Sign) (hL : 0 < L)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {P Y J : ℝ}, Scales X q P Y (X^L) J →
      LowerSamples q (G σ Φ) (energy Φ) (X^δ) P Y J := by
  obtain ⟨C,_,h⟩ := coprime_sampling (square (G σ Φ))
  obtain ⟨k,hk⟩ := tail_range (square (G σ Φ)) hL δ
  filter_upwards [hk,eventually_ge_atTop 1,
    (tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop (C/2+1))]
    with X ht hX hK q P Y J z
  apply samples_from_tail Φ hΦ σ z hK h (k := k+1)
  have ht₀ := tailConstant_nonneg (square (G σ Φ)) (k+1)
  have hX₀ := zero_lt_one.trans_le hX
  have hd := Real.one_le_rpow hX hδ.le
  refine le_trans ?_ (ht.trans (pow_le_pow_right₀ z.D_one (Nat.le_succ k)))
  exact mul_le_mul (le_mul_of_one_le_left ht₀ hd)
    (pow_le_pow_right₀ hX (by decide)) (by positivity) (by positivity)

theorem row_lower (h : Control X K) (z : Scales X q P Y D J)
    (hd : 0 < d) (hdP : (d:ℝ) ≤ P) (hc : d.Coprime q) (hf : Squarefree d)
    (hband : Y * D ≤ a * (d : ℝ))
    {W : 𝓢(ℝ, ℂ)} (hb : LowerSamples q W E K P Y J) :
    ((q.totient : ℝ) / q * E - a * K^3 / D) * (1 / (d.totient : ℝ)) ≤
      Y * ∑ j ∈ freqs q J d, ‖coeff W Y ⟨d,j⟩‖ ^ 2 := by
  have hq := zero_lt_one.trans z.q_one
  have hY := zero_lt_one.trans_le z.Y_one
  have hD := zero_lt_one.trans_le z.D_one
  rw [sub_mul,sub_le_iff_le_add,← density_cancel hq hd hc hY]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb d hd hdP)
    (by positivity : 0 ≤ (1 / (d.totient : ℝ)) ^ 2)) hY.le).trans
  rw [mul_add,mul_add]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hY.le
    rw [mul_sum]
    simp only [coeff,norm_mul,mul_pow,sharp_norm hf,← mul_div_assoc]
    exact le_rfl
  · exact sampling_loss h hq z.q_le hd (hdP.trans z.P_le) hD hband
      (zero_le_one.trans h.one) le_rfl

theorem diagonal_lower (h : Control X K) (z : Scales X q P Y D J)
    (hs : Slice s q P) (hsf : ∀ d ∈ s, Squarefree d)
    (hband : ∀ d ∈ s, Y * D ≤ a * (d : ℝ))
    {W : 𝓢(ℝ, ℂ)} (hb : LowerSamples q W E K P Y J) :
    (q.totient : ℝ) / q * E * bandMass s ≤ Y * diagonal s q W Y J + a * K ^ 4 / D := by
  have hK := zero_lt_one.trans_le h.one
  have hD := zero_lt_one.trans_le z.D_one
  have hmass := h.mass s fun d hd => ⟨hs.pos d hd, (hs.le d hd).trans z.P_le⟩
  have hi := sum_le_sum (s := s) fun d hd =>
    row_lower h z (hs.pos d hd) (hs.le d hd) (hs.unit d hd) (hsf d hd) (hband d hd) hb
  rw [← mul_sum,← bandMass,sub_mul,← mul_sum,sub_le_iff_le_add] at hi
  rw [diagonal,pairs,sum_sigma]
  apply hi.trans
  apply add_le_add_right
  exact (mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ (a:ℝ) * K ^ 3 / D)).trans_eq
    (by ring)

end BandOverlap

end
end PrimeVariance
