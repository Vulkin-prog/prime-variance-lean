module

public import PrimeVariance.SliceMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recombining the slices with the sharp leading coefficient -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Cost

variable {X K P Y D J E : ℝ} {a q : ℕ} {σ : Sign} {s : Finset ℕ}

theorem slice_properties (ha : a ∈ locals q) (hs : ∀ l ∈ s, Squarefree l)
    (hl : ∀ l ∈ s, Y * D ≤ (l : ℝ) ∧ (l : ℝ) ≤ P) :
    Slice (slice s q a) q P ∧ ∀ d ∈ slice s q a, Y * D ≤ a * (d : ℝ) := by
  have ha₀ := Nat.pos_of_ne_zero (mem_locals.mp ha).2.2.ne_zero
  have hm (d : ℕ) (hd : d ∈ slice s q a) := (mem_slice ha₀).mp hd
  refine ⟨⟨?_, ?_, fun d hd => (hm d hd).1⟩, ?_⟩
  · intro d hd
    exact Nat.pos_of_ne_zero (Nat.squarefree_mul_iff.mp (hs _ (hm d hd).2)).2.2.ne_zero
  · intro d hd
    exact (Nat.cast_le.mpr (Nat.le_mul_of_pos_left d ha₀)).trans (hl _ (hm d hd).2).2
  · intro d hd
    simpa only [Nat.cast_mul] using (hl _ (hm d hd).2).1

theorem sum_ratio (h : Control X K) (hq : 0 < q) (hqX : (q : ℝ) ≤ X) :
    ∑ a ∈ locals q, (a : ℝ) / a.totient ≤ K ^ 2 := by
  have hK := zero_lt_one.trans_le h.one
  have hn : ((locals q).card : ℝ) ≤ K :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans (h.small hq hqX)
  calc
    _ ≤ ∑ _a ∈ locals q, K := by
      refine sum_le_sum fun a ha => h.ratio (Nat.pos_of_ne_zero (mem_locals.mp ha).2.2.ne_zero) ?_
      exact (Nat.cast_le.mpr (Nat.le_of_dvd hq (mem_locals.mp ha).1)).trans hqX
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, sq]; exact mul_le_mul_of_nonneg_right hn hK.le

/-- Cancel the exact local density against the Cauchy factor. -/
theorem recombine [NeZero q] (h : Control X K) (hqX : (q : ℝ) ≤ X)
    (hs : ∀ l ∈ s, Squarefree l) (E : ℝ) (hD : 0 < D) :
    (q : ℝ) / q.totient * ∑ a ∈ locals q, 1 / (a.totient : ℝ) *
      ((q.totient : ℝ) / q * E * bandMass (slice s q a) + a * (37 * K ^ 7 / D)) ≤
      bandMass s * E + 37 * K ^ 10 / D := by
  have hq := NeZero.pos q
  have hK := zero_lt_one.trans_le h.one
  have ht := Nat.totient_pos.mpr hq
  have he (a : ℕ) : 1 / (a.totient : ℝ) * ((q.totient : ℝ) / q * E *
      bandMass (slice s q a) + a * (37 * K ^ 7 / D)) =
      (q.totient : ℝ) / q * E * (1 / (a.totient : ℝ) * bandMass (slice s q a)) +
        ((a : ℝ) / a.totient) * (37 * K ^ 7 / D) := by ring
  simp_rw [he]
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, ← bandMass_slices hs, mul_add]
  apply add_le_add
  · exact le_of_eq (by field_simp)
  · calc
      _ ≤ K * (K ^ 2 * (37 * K ^ 7 / D)) := by
        have h₁ := h.ratio hq hqX
        have h₂ := sum_ratio h hq hqX
        gcongr
      _ = _ := by ring

theorem mean_slices [NeZero q] (hs : ∀ l ∈ s, Squarefree l)
    (Φ : 𝓢(ℝ, ℂ)) (hX : 0 < X) (σ : Sign) :
    mean q σ (fun χ => ‖test s sharp Φ X χ‖ ^ 2) ≤ (q : ℝ) / q.totient *
      ∑ a ∈ locals q, 1 / (a.totient : ℝ) *
        mean q σ (fun χ => ‖test (slice s q a) sharp Φ X χ‖ ^ 2) := by
  refine (mean_mono (σ := σ) (fun χ _ => test_slices_le (q := q) hs Φ hX χ)).trans_eq ?_
  rw [mean_mul, mean_sum]
  simp_rw [mean_mul]

theorem finite_of_diagonal [NeZero q] (h : Control X K) (z : Scales X q P (X/q) D J)
    (hm : 0 < (family q σ).card)
    (hf : (q : ℝ) ≤ 4 * (family q σ).card * (q.divisors.card : ℝ) ^ 2)
    (hs : ∀ l ∈ s, Squarefree l)
    (hl : ∀ l ∈ s, X / q * D ≤ (l : ℝ) ∧ (l : ℝ) ≤ P) (Φ : 𝓢(ℝ, ℂ))
    (hEK : Smooth.energy Φ ≤ K)
    (hd : ∀ a ∈ locals q, Slice (slice s q a) q P →
      (∀ d ∈ slice s q a, X / q * D ≤ a * (d : ℝ)) →
      X / q * diagonal (slice s q a) q (Smooth.G σ Φ) (X/q) J ≤
      (q.totient : ℝ) / q * Smooth.energy Φ * bandMass (slice s q a) + a * K ^ 4 / D)
    {k : ℕ} (ht : K * tailConstant (Smooth.G σ Φ) (k+1) * X ^ 3 ≤ D ^ k) :
    mean q σ (fun χ => ‖test s sharp Φ X χ‖ ^ 2) ≤
      X * (bandMass s * Smooth.energy Φ + 37 * K ^ 10 / D) := by
  have hX := zero_lt_one.trans_le h.scale
  have hD := zero_lt_one.trans_le z.D_one
  apply (mean_slices hs Φ hX σ).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (recombine h z.q_le hs (Smooth.energy Φ) hD) hX.le)
  rw [mul_left_comm X]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  conv_rhs => rw [mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [mul_left_comm X]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  obtain ⟨ha',hl'⟩ := slice_properties ha hs hl
  have h₀ := Nat.pos_of_ne_zero (mem_locals.mp ha).2.2.ne_zero
  have hq := z.q_one.ne'
  rw [mean_congr (fun χ hχ => test_dual_norm (fun d hd => ⟨ha'.pos d hd,ha'.unit d hd⟩)
    Φ hX hχ hq), mean_mul, mean_mul]
  exact mul_le_mul_of_nonneg_left
    (slice_moment_of_diagonal h z hm hf ha' h₀ (Smooth.energy_nonneg Φ) hEK
      (hd a ha ha' hl') ht) hX.le


/-- A finite form of Proposition 2.2, valid on arbitrary squarefree subsets of the band. -/
theorem finite [NeZero q] (h : Control X K) (z : Scales X q P (X/q) D J)
    (hm : 0 < (family q σ).card)
    (hf : (q : ℝ) ≤ 4 * (family q σ).card * (q.divisors.card : ℝ) ^ 2)
    (hs : ∀ l ∈ s, Squarefree l)
    (hl : ∀ l ∈ s, X / q * D ≤ (l : ℝ) ∧ (l : ℝ) ≤ P) (Φ : 𝓢(ℝ, ℂ))
    (hEK : Smooth.energy Φ ≤ K)
    (hb : SampleBound (Smooth.G σ Φ) (Smooth.energy Φ) K)
    {k : ℕ} (ht : K * tailConstant (Smooth.G σ Φ) (k+1) * X ^ 3 ≤ D ^ k) :
    mean q σ (fun χ => ‖test s sharp Φ X χ‖ ^ 2) ≤
      X * (bandMass s * Smooth.energy Φ + 37 * K ^ 10 / D) :=
  finite_of_diagonal h z hm hf hs hl Φ hEK (fun _ _ ha hb' =>
    diagonal_le h z.q_one z.q_le ha z.P_le (zero_lt_one.trans_le z.Y_one)
      (zero_lt_one.trans_le z.D_one) hb' hb J) ht

end Cost

end
end PrimeVariance
