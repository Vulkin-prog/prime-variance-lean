module

public import PrimeVariance.Recombine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Proposition 2.2 with a uniform power saving -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Cost

variable {X L P D : ℝ} {q : ℕ}

theorem sqrt_le_q (hX : 1 ≤ X) (hq : 0 < q) (hD : 1 ≤ D)
    (h₁ : X / q * D ≤ P) (h₂ : P * D ≤ Real.sqrt X) : Real.sqrt X ≤ q := by
  have hX' := zero_lt_one.trans_le hX
  have hq' : 0 < (q : ℝ) := by positivity
  have ht := (le_mul_of_one_le_right (by positivity : 0 ≤ X / (q : ℝ)) hD).trans h₁
  have hu := (le_mul_of_one_le_right ((by positivity : 0 ≤ X / (q : ℝ)).trans ht) hD).trans h₂
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hX')
  rw [← sq, Real.sq_sqrt hX'.le]
  exact (div_le_iff₀ hq').mp (ht.trans hu)

theorem scales (hX : 1 ≤ X) (hq : 1 < q) (hqX : (q : ℝ) ≤ X) (hD : 1 ≤ D)
    (h₁ : X / q * D ≤ P) (h₂ : P * D ≤ Real.sqrt X) :
    Scales X q P (X/q) D (P*D/(X/q)) := by
  have hX' := zero_lt_one.trans_le hX
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr (zero_lt_one.trans hq)
  have hD' := zero_lt_one.trans_le hD
  have hP : 0 < P := lt_of_lt_of_le (by positivity) h₁
  have hs := (le_mul_of_one_le_right hP.le hD).trans h₂
  refine ⟨hq,hqX,hP,hs.trans (Real.sqrt_le_self_iff.mpr (Or.inr hX)),
    (one_le_div hq').mpr hqX,div_le_self hX'.le (by exact_mod_cast hq.le),
    hD, by positivity, by rw [div_mul_cancel₀ _ (by positivity)], ?_⟩
  have hp := pow_le_pow_left₀ (by positivity) h₂ 2
  rw [Real.sq_sqrt hX'.le] at hp
  rw [show P * (P * D / (X / q)) * D = (P * D)^2 / (X / q) by ring,
    div_le_iff₀ (by positivity), mul_div_cancel₀ _ hq'.ne']
  exact hp

theorem error_range (L : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, 37 * (X ^ (ε / 11)) ^ 10 / X ^ L ≤ X ^ (-L + ε) := by
  have hd : 0 < ε / 11 := by positivity
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop 37)] with X hX he
  rw [Real.rpow_add hX, Real.rpow_neg hX.le, mul_comm ((X ^ L)⁻¹), ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ X ^ (ε / 11) * (X ^ (ε / 11)) ^ 10 := mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by
      rw [← pow_succ', ← Real.rpow_mul_natCast hX.le]
      congr 1
      norm_num

theorem sampling_range (Φ : 𝓢(ℝ, ℂ)) (hΦ : ∀ x ≤ 0, Φ x = 0)
    (σ : Sign) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, SampleBound (Smooth.G σ Φ) (Smooth.energy Φ) (X ^ δ) := by
  obtain ⟨C,_,h⟩ := Smooth.parity_sampling Φ hΦ σ
  filter_upwards [(tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop C)]
    with X hX m hm t ht u hu
  exact (h hm ht u hu).trans (add_le_add_right
    (mul_le_mul_of_nonneg_right hX (Nat.cast_nonneg _)) _)

/-- Uniform in the modulus, the two endpoints and the chosen subset of the band. -/
theorem subset (Φ : 𝓢(ℝ, ℂ)) (hΦ : ∀ x ≤ 0, Φ x = 0)
    (σ : Sign) (hL : 0 < L) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ}, 0 < q → (q : ℝ) ≤ X → q % 4 ≠ 2 →
    ∀ {P : ℝ}, X / q * X ^ L ≤ P → P ≤ Real.sqrt X * X ^ (-L) →
    ∀ {s : Finset ℕ}, (∀ l ∈ s, Squarefree l) →
      (∀ l ∈ s, X / q * X ^ L ≤ (l : ℝ) ∧ (l : ℝ) ≤ P) →
      mean q σ (fun χ => ‖test s sharp Φ X χ‖ ^ 2) ≤
        X * (bandMass s * Smooth.energy Φ + X ^ (-L + ε)) := by
  have hd : 0 < ε / 11 := by positivity
  obtain ⟨k,ht⟩ := tail_range (Smooth.G σ Φ) hL (ε/11)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_family_lower.and (eventually_gt_atTop 1))
  filter_upwards [control_range hd, error_range L hε, sampling_range Φ hΦ σ hd,
    ht, (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop (Smooth.energy Φ)),
    Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop (N : ℝ))]
    with X h he hb ht' hE hN' q hq hqX h4 P hlo hhi s hs hl
  have hX := zero_lt_one.trans_le h.scale
  have hD := Real.one_le_rpow h.scale hL.le
  rw [Real.rpow_neg hX.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at hhi
  have hNq := Nat.cast_le.mp (hN'.trans (sqrt_le_q h.scale hq hD hlo hhi))
  obtain ⟨hf,hq'⟩ := hN q hNq
  obtain ⟨hm,hf'⟩ := hf h4 σ
  have : NeZero q := ⟨hq.ne'⟩
  have z := scales h.scale hq' hqX hD hlo hhi
  exact (finite h z hm hf' hs hl Φ hE hb ht').trans
    (mul_le_mul_of_nonneg_left (add_le_add_right he _) hX.le)


end Cost

/-- Stronger form of the test cost. The two signs are simultaneous. -/
theorem cost_power (Φ : 𝓢(ℝ, ℂ)) (hΦ : ∀ x ≤ 0, Φ x = 0)
    {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ σ : Sign, ∀ {q : ℕ}, 0 < q → (q : ℝ) ≤ X → q % 4 ≠ 2 →
    ∀ {P₀ P : ℝ}, X / q * X ^ L ≤ P₀ → P₀ ≤ P → P ≤ Real.sqrt X * X ^ (-L) →
      mean q σ (fun χ => ‖test (band P₀ P) sharp Φ X χ‖ ^ 2) ≤
        X * (bandMass (band P₀ P) * Smooth.energy Φ + X ^ (-L + ε)) := by
  apply eventually_all.mpr
  intro σ
  filter_upwards [Cost.subset Φ hΦ σ hL hε, eventually_gt_atTop 0]
    with X h hX q hq hqX h4 P₀ P hlo hpp hhi
  have hp := (by positivity : 0 ≤ X / (q : ℝ) * X ^ L).trans (hlo.trans hpp)
  refine h hq hqX h4 (hlo.trans hpp) hhi (fun _ hl => band_sqfree hl) ?_
  intro l hl
  obtain ⟨⟨hl₀,hl₁⟩,_⟩ := (mem_band hp l).mp hl
  exact ⟨hlo.trans hl₀,hl₁⟩

/-- Proposition 2.2, with uniform little-o written using an arbitrary ε. -/
theorem proposition_2_2 (Φ : 𝓢(ℝ, ℂ)) (hΦ : ∀ x ≤ 0, Φ x = 0)
    {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ σ : Sign, ∀ {q : ℕ}, 0 < q → (q : ℝ) ≤ X → q % 4 ≠ 2 →
    ∀ {P₀ P : ℝ}, X / q * X ^ L ≤ P₀ → P₀ ≤ P → P ≤ Real.sqrt X * X ^ (-L) →
      mean q σ (fun χ => ‖test (band P₀ P) sharp Φ X χ‖ ^ 2) ≤
        X * bandMass (band P₀ P) * Smooth.energy Φ + ε * X * Real.log X := by
  have hd : 0 < L/2 := by positivity
  filter_upwards [cost_power Φ hΦ hL hd, (tendsto_rpow_neg_atTop hd).eventually_le_const hε,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1), eventually_gt_atTop 0]
    with X h he hl hX σ q hq hqX h4 P₀ P hlo hpp hhi
  apply (h σ hq hqX h4 hlo hpp hhi).trans
  rw [mul_add, ← mul_assoc, show -L + L/2 = -(L/2) by ring]
  apply add_le_add_right
  exact (mul_le_mul_of_nonneg_left he hX.le).trans (by
    rw [mul_comm X]; exact le_mul_of_one_le_right (by positivity) hl)

end
end PrimeVariance
