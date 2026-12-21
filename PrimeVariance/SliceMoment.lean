module

public import PrimeVariance.Tail
public import PrimeVariance.Mean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The second moment on each coprime slice -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Cost

/-- Parameters used by the rectangular truncation. Here D is the margin X^λ. -/
structure Scales (X : ℝ) (q : ℕ) (P Y D J : ℝ) : Prop where
  q_one : 1 < q
  q_le : (q : ℝ) ≤ X
  P_pos : 0 < P
  P_le : P ≤ X
  Y_one : 1 ≤ Y
  Y_le : Y ≤ X
  D_one : 1 ≤ D
  J_nn : 0 ≤ J
  cut : P * D ≤ J * Y
  area : P * J * D ≤ q

variable {X K P Y D J E : ℝ} {a q : ℕ} {σ : Sign} {s : Finset ℕ}

theorem gram_loss (h : Control X K) (z : Scales X q P Y D J)
    (hm : 0 < (family q σ).card)
    (hf : (q : ℝ) ≤ 4 * (family q σ).card * (q.divisors.card : ℝ) ^ 2) :
    2 * P * J * q.divisors.card / (family q σ).card ≤ 8 * K ^ 3 / D := by
  have hD := zero_lt_one.trans_le z.D_one
  have ht := h.small (zero_lt_one.trans z.q_one) z.q_le
  have hm' : (0 : ℝ) < (family q σ).card := by exact_mod_cast hm
  have hk := zero_lt_one.trans_le h.one
  rw [div_le_div_iff₀ hm' hD]
  calc
    _ = 2 * (P * J * D) * q.divisors.card := by ring
    _ ≤ 2 * (4 * (family q σ).card * (q.divisors.card : ℝ) ^ 2) * q.divisors.card :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (z.area.trans hf)
        (by norm_num)) (by positivity)
    _ = 8 * (q.divisors.card : ℝ) ^ 3 * (family q σ).card := by ring
    _ ≤ _ := by gcongr

theorem combine_losses (hD : 1 ≤ D) (hK : 1 ≤ K) {A M : ℝ}
    (hA : 1 ≤ A) (hM : 0 ≤ M) (hMK : M ≤ K ^ 2) :
    (1 + 1/D) * ((1 + 8*K^3/D) * (M + A*K^4/D)) + (1+D) * (1/D^2) ≤
      M + A * (37 * K ^ 7 / D) := by
  have hD₀ := zero_lt_one.trans_le hD
  have hK₀ := zero_lt_one.trans_le hK
  have hA₀ := zero_lt_one.trans_le hA
  have hK₃ : 1 ≤ K ^ 3 := one_le_pow₀ hK
  have hd : 1 / D ≤ 1 := (div_le_one hD₀).mpr hD
  have he : (1 + 1/D) * (1 + 8*K^3/D) ≤ 1 + 17*K^3/D := by
    have hu := mul_le_of_le_one_left (by positivity : 0 ≤ 8*K^3/D) hd
    have ht := div_le_div_of_nonneg_right hK₃ hD₀.le
    simp only [div_eq_mul_inv] at hu ht ⊢
    linarith
  have he' : (1 + 1/D) * (1 + 8*K^3/D) ≤ 18*K^3 := by
    apply he.trans
    have hu := div_le_self (by positivity : 0 ≤ 17*K^3) hD
    linarith
  have h₁ : (1+1/D) * (1+8*K^3/D) * M ≤ M + A * (17 * K^7 / D) := by
    apply (mul_le_mul_of_nonneg_right he hM).trans
    rw [add_mul, one_mul]
    apply add_le_add_right
    calc
      _ ≤ 17*K^3/D * K^2 := mul_le_mul_of_nonneg_left hMK (by positivity)
      _ = 17*K^5/D := by ring
      _ ≤ 17*K^7/D := by gcongr; norm_num
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hA
  have h₂ : (1+1/D)*(1+8*K^3/D) * (A*K^4/D) ≤ A * (18 * K^7 / D) :=
    (mul_le_mul_of_nonneg_right he' (by positivity : 0 ≤ A*K^4/D)).trans_eq (by ring)
  have h₃ : (1+D) * (1/D^2) ≤ A * (2 * K^7 / D) := by
    calc
      _ ≤ (2*D) * (1/D^2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 2 / D := by field_simp
      _ ≤ 2 * K^7 / D :=
        div_le_div_of_nonneg_right (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hK)) hD₀.le
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hA
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

theorem slice_moment_of_diagonal [NeZero q] (h : Control X K) (z : Scales X q P Y D J)
    (hm : 0 < (family q σ).card)
    (hf : (q : ℝ) ≤ 4 * (family q σ).card * (q.divisors.card : ℝ) ^ 2)
    (hs : Slice s q P) (ha : 0 < a)
    {W : 𝓢(ℝ, ℂ)} (hE : 0 ≤ E) (hEK : E ≤ K)
    (hd : Y * diagonal s q W Y J ≤ (q.totient : ℝ) / q * E * bandMass s + a * K ^ 4 / D)
    {k : ℕ} (ht : K * tailConstant W (k+1) * X ^ 3 ≤ D ^ k) :
    Y * mean q σ (fun χ => ‖dual s W Y χ‖ ^ 2) ≤
      (q.totient : ℝ) / q * E * bandMass s + a * (37 * K ^ 7 / D) := by
  have hD := zero_lt_one.trans_le z.D_one
  have hY := zero_lt_one.trans_le z.Y_one
  have hK := zero_lt_one.trans_le h.one
  have hJ := z.J_nn
  have hP := z.P_pos
  have hm₀ := bandMass_nonneg s
  have hmass := h.mass s fun d hd => ⟨hs.pos d hd, (hs.le d hd).trans z.P_le⟩
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hr : (q.totient : ℝ) / q ≤ 1 := (div_le_one hq).mpr (by exact_mod_cast Nat.totient_le q)
  have he : (q.totient : ℝ) / q * E * bandMass s ≤ K ^ 2 := by
    rw [sq]
    exact mul_le_mul ((mul_le_of_le_one_left hE hr).trans hEK) hmass hm₀ hK.le
  apply (mean_sq_split hm (dual s W Y) (trunc s W Y J) hY.le hD
    (fun χ _ => tail_sq h W χ hs z.P_le z.Y_one z.Y_le hD hJ z.cut ht)).trans
  apply le_trans _ (combine_losses z.D_one h.one (by exact_mod_cast ha) (by positivity) he)
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (mul_le_mul_of_nonneg_left (truncated_moment hs hJ W Y hm) hY.le).trans
  rw [mul_left_comm Y]
  exact mul_le_mul (add_le_add_right (gram_loss h z hm hf) _) hd
    (mul_nonneg hY.le (sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)


theorem slice_moment [NeZero q] (h : Control X K) (z : Scales X q P Y D J)
    (hm : 0 < (family q σ).card)
    (hf : (q : ℝ) ≤ 4 * (family q σ).card * (q.divisors.card : ℝ) ^ 2)
    (hs : Slice s q P) (ha : 0 < a) (hband : ∀ d ∈ s, Y * D ≤ a * (d : ℝ))
    {W : 𝓢(ℝ, ℂ)} (hE : 0 ≤ E) (hEK : E ≤ K) (hb : SampleBound W E K)
    {k : ℕ} (ht : K * tailConstant W (k+1) * X ^ 3 ≤ D ^ k) :
    Y * mean q σ (fun χ => ‖dual s W Y χ‖ ^ 2) ≤
      (q.totient : ℝ) / q * E * bandMass s + a * (37 * K ^ 7 / D) :=
  slice_moment_of_diagonal h z hm hf hs ha hE hEK
    (diagonal_le h z.q_one z.q_le hs z.P_le (zero_lt_one.trans_le z.Y_one)
      (zero_lt_one.trans_le z.D_one) hband hb J) ht

end Cost

end
end PrimeVariance
