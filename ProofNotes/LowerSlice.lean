module

public import ProofNotes.LowerSampling
public import ProofNotes.BandOverlap
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A two-sided moment estimate on each coprime slice -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section
namespace BandOverlap

open Smooth Cost

variable {X Y K E D P L U J : ℝ} {a b d p q : ℕ} {σ : Sign} {s t : Finset ℕ}

theorem reverse_losses {A M R T V : ℝ} (hD : 1 ≤ D) (hK : 1 ≤ K) (hA : 1 ≤ A)
    (hM : 0 ≤ M) (hMK : M ≤ K ^ 2)
    (h₁ : M ≤ R + A*K^4/D) (h₂ : R ≤ M + A*K^4/D)
    (h₃ : R ≤ T + 8*K^3/D * R)
    (h₄ : T ≤ (1 + 1/D) * V + (1+D) * (1/D^2)) :
    M ≤ V + A * (37 * K ^ 7 / D) := by
  have hd := zero_lt_one.trans_le hD
  have hk := zero_lt_one.trans_le hK
  have ha := zero_lt_one.trans_le hA
  rcases le_total M V with hv | hv
  · exact hv.trans (le_add_of_nonneg_right (by positivity))
  have hi := combine_losses hD hK hA hM hMK
  have h₅ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 8*K^3/D)
  have h₆ := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 1/D)
  have h₇ : 0 ≤ 1/D * (A*K^4/D + 8*K^3/D * (M + A*K^4/D)) := by positivity
  linarith only [hi,h₁,h₃,h₄,h₅,h₆,h₇]

theorem reverse_gram [NeZero q] (h : Control X K) (z : Scales X q P Y D J)
    (hm : 0 < (family q σ).card)
    (hf : (q : ℝ) ≤ 4 * (family q σ).card * (q.divisors.card : ℝ) ^ 2)
    (hs : Slice s q P) (W : 𝓢(ℝ, ℂ)) :
    Y * diagonal s q W Y J ≤ Y * mean q σ (fun χ => ‖trunc s W Y J χ‖ ^ 2) +
      8*K^3/D * (Y * diagonal s q W Y J) := by
  have hj := z.J_nn
  have hy := zero_le_one.trans z.Y_one
  have hi := (box hs hj).second_moment_mean σ hm (fun i => coeff W Y i.val)
  simp_rw [polynomial_eq hs hj W Y,
    sum_coe_sort (pairs s q J) (fun i => ‖coeff W Y i‖ ^ 2)] at hi
  have h₀ : 0 ≤ diagonal s q W Y J := sum_nonneg fun _ _ => sq_nonneg _
  have hx := (neg_le_abs _).trans hi
  rw [neg_sub] at hx
  rw [mul_left_comm (8*K^3/D),← mul_add]
  apply mul_le_mul_of_nonneg_left _ hy
  exact sub_le_iff_le_add'.mp (hx.trans (mul_le_mul_of_nonneg_right (gram_loss h z hm hf) h₀))
theorem slice_moment_lower [NeZero q] (h : Control X K) (z : Scales X q P Y D J)
    (hm : 0 < (family q σ).card)
    (hf : (q : ℝ) ≤ 4 * (family q σ).card * (q.divisors.card : ℝ) ^ 2)
    (hs : Slice s q P) (ha : 0 < a)
    {W : 𝓢(ℝ, ℂ)} (hE : 0 ≤ E) (hEK : E ≤ K)
    (hd : Y * diagonal s q W Y J ≤ (q.totient : ℝ) / q * E * bandMass s + a * K ^ 4 / D)
    (hlo : (q.totient : ℝ) / q * E * bandMass s ≤ Y * diagonal s q W Y J + a * K ^ 4 / D)
    {k : ℕ} (ht : K * tailConstant W (k+1) * X ^ 3 ≤ D ^ k) :
    (q.totient : ℝ) / q * E * bandMass s ≤
      Y * mean q σ (fun χ => ‖dual s W Y χ‖ ^ 2) + a * (37 * K ^ 7 / D) := by
  have hD := zero_lt_one.trans_le z.D_one
  have hY := zero_lt_one.trans_le z.Y_one
  have hK := zero_lt_one.trans_le h.one
  have hJ := z.J_nn
  have hm₀ := bandMass_nonneg s
  have hmass := h.mass s fun d hd => ⟨hs.pos d hd, (hs.le d hd).trans z.P_le⟩
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hr : (q.totient : ℝ) / q ≤ 1 := (div_le_one hq).mpr (by exact_mod_cast Nat.totient_le q)
  have he : (q.totient : ℝ) / q * E * bandMass s ≤ K ^ 2 := by
    rw [sq]
    exact mul_le_mul ((mul_le_of_le_one_left hE hr).trans hEK) hmass hm₀ hK.le
  apply reverse_losses z.D_one h.one (by exact_mod_cast ha) (by positivity) he hlo hd
    (reverse_gram h z hm hf hs W)
  apply mean_sq_split hm (trunc s W Y J) (dual s W Y) hY.le hD
  intro χ _
  rw [norm_sub_rev]
  exact tail_sq h W χ hs z.P_le z.Y_one z.Y_le hD hJ z.cut ht

def quadratic (q : ℕ) [NeZero q] (σ : Sign) (Φ : 𝓢(ℝ, ℂ)) (X : ℝ) (s : Finset ℕ) :=
  mean q σ (fun χ => ‖test s sharp Φ X χ‖ ^ 2) / X

/-- Slices can overlap. They may also be empty. -/
def Accurate (q : ℕ) [NeZero q] (σ : Sign) (Φ : 𝓢(ℝ, ℂ)) (X P D R : ℝ) : Prop :=
  ∀ (s : Finset ℕ), Slice s q P → (∀ d ∈ s, Squarefree d) →
    ∀ a : ℕ, 0 < a → (∀ d ∈ s, X / q * D ≤ a * (d:ℝ)) →
      |quadratic q σ Φ X s - dens q * energy Φ * bandMass s| ≤ a * R

theorem accurate [NeZero q] (h : Control X K) (z : Scales X q P (X/q) D J)
    (hm : 0 < (family q σ).card)
    (hf : (q:ℝ) ≤ 4 * (family q σ).card * (q.divisors.card : ℝ)^2)
    (Φ : 𝓢(ℝ, ℂ)) (hEK : energy Φ ≤ K)
    (hb : SampleBound (G σ Φ) (energy Φ) K)
    (hl : LowerSamples q (G σ Φ) (energy Φ) K P (X/q) J)
    {k : ℕ} (ht : K * tailConstant (G σ Φ) (k+1) * X^3 ≤ D^k) :
    Accurate q σ Φ X P D (37*K^7/D) := by
  intro s hs hsf a ha hband
  have hX := zero_lt_one.trans_le h.scale
  have hq := z.q_one.ne'
  have hu := diagonal_le h z.q_one z.q_le hs z.P_le (zero_lt_one.trans_le z.Y_one)
    (zero_lt_one.trans_le z.D_one) hband hb J
  have hd := diagonal_lower h z hs hsf hband hl
  have upper := slice_moment_of_diagonal h z hm hf hs ha (energy_nonneg Φ) hEK hu ht
  have lower := slice_moment_lower h z hm hf hs ha (energy_nonneg Φ) hEK hu hd ht
  unfold quadratic dens
  rw [mean_congr (fun χ hχ => test_dual_norm (fun d hd => ⟨hs.pos d hd,hs.unit d hd⟩)
    Φ hX hχ hq), mean_mul, mean_mul,mul_div_cancel_left₀ _ hX.ne',abs_le]
  constructor <;> linarith only [upper,lower]

end BandOverlap

end
end PrimeVariance
