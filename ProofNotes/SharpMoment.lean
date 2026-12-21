module

public import ProofNotes.Polarization
public import ProofNotes.DivisorDrift
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An asymptotic formula for the norm of the sharp test in Proposition 2.2 -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section
namespace BandOverlap

open Smooth Cost

variable {X Y K E D P L U J : ℝ} {a b d p q : ℕ} {σ : Sign} {s t : Finset ℕ}

theorem volume_difference (q : ℕ) (f g : ℕ → ℝ) :
    |volume q f - volume q g| ≤ volume q (fun a => |f a - g a|) := by
  simp only [volume,← sum_sub_distrib,← mul_sub]
  apply (abs_sum_le_sum_abs _ _).trans_eq
  exact sum_congr rfl fun a _ => by rw [abs_mul,abs_of_nonneg (wt_nonneg a)]

theorem pair_difference (q : ℕ) (f g : ℕ → ℕ → ℝ) :
    |pairsum q f - pairsum q g| ≤ pairsum q (fun a b => |f a b - g a b|) :=
  (volume_difference q _ _).trans (volume_mono fun a _ => volume_difference q (f a) (g a))

theorem average_indices (h : Control X K) [NeZero q] (hqX : (q:ℝ) ≤ X) :
    pairsum q (fun a b => (a:ℝ) + b) ≤ 2 * K^3 := by
  have hp := NeZero.pos q
  have hk := zero_lt_one.trans_le h.one
  have ht : total q ≤ K := h.ratio hp hqX
  have hw : volume q Nat.cast ≤ K^2 := by
    refine le_trans (le_of_eq ?_) (sum_ratio h hp hqX)
    exact sum_congr rfl fun a _ => by simp only [wt]; ring
  have hv := mul_le_mul ht hw (show 0 ≤ volume q Nat.cast from
    sum_nonneg fun a _ => mul_nonneg (wt_nonneg a) (Nat.cast_nonneg a)) hk.le
  rw [pairsum_add q (fun a _ => (a:ℝ)) (fun _ b => (b:ℝ)),
    pairsum_swap q (fun _ b => (b:ℝ)),pairsum_left]
  linarith

theorem finite_overlap [NeZero q] {Φ : 𝓢(ℝ, ℂ)} (h : Control X K) (hqX : (q:ℝ) ≤ X)
    (hD : 0 < D) (hs : ∀ l ∈ s, Squarefree l)
    (hl : ∀ l ∈ s, X / q * D ≤ (l:ℝ) ∧ (l:ℝ) ≤ P)
    (ha : Accurate q σ Φ X P D (37*K^7/D)) :
    |quadratic q σ Φ X s - energy Φ * mainMass s q| ≤ 148*K^10/D := by
  have hX := zero_lt_one.trans_le h.scale
  have hk := zero_lt_one.trans_le h.one
  let f (a b : ℕ) := cross q σ Φ X (slice s q a) (slice s q b)
  let g (a b : ℕ) := dens q * energy Φ * joints s q a b
  have hh : pairsum q g = energy Φ * mainMass s q := by
    unfold g mainMass
    rw [pairsum_mul]; ring
  rw [quadratic_eq hX hs,← hh]
  apply (pair_difference q f g).trans
  apply (pairsum_mono (g := fun a b => 2 * (37*K^7/D) * ((a:ℝ)+b))
    (fun _ hx _ hy => crossing_error hX ha hs hl hx hy)).trans
  rw [pairsum_mul]
  exact (mul_le_mul_of_nonneg_left (average_indices h hqX)
    (by positivity : 0 ≤ 2 * (37*K^7/D))).trans_eq (by ring)

theorem overlap_error_range (L : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, 148 * (X ^ (ε / 11)) ^ 10 / X ^ L ≤ X ^ (-L + ε) := by
  have hd : 0 < ε / 11 := by positivity
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop 148)] with X hX he
  rw [Real.rpow_add hX, Real.rpow_neg hX.le, mul_comm ((X ^ L)⁻¹), ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ X ^ (ε / 11) * (X ^ (ε / 11)) ^ 10 := mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by
      rw [← pow_succ', ← Real.rpow_mul_natCast hX.le]
      congr 1
      norm_num

/-- On any squarefree subset, the averaged intersection mass is exact
up to a power saving, uniformly in the sign and all arithmetic parameters. -/
theorem sharp_overlap (Φ : 𝓢(ℝ, ℂ)) (hΦ : ∀ x ≤ 0, Φ x = 0)
    {ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ σ : Sign, ∀ {q : ℕ} [NeZero q], (q : ℝ) ≤ X → q % 4 ≠ 2 →
    ∀ {P : ℝ}, X / q * X ^ L ≤ P → P ≤ Real.sqrt X * X ^ (-L) →
    ∀ {s : Finset ℕ}, (∀ l ∈ s, Squarefree l) →
      (∀ l ∈ s, X / q * X ^ L ≤ (l : ℝ) ∧ (l : ℝ) ≤ P) →
      |quadratic q σ Φ X s - energy Φ * mainMass s q| ≤ X ^ (-L + ε) := by
  apply eventually_all.mpr
  intro σ
  have hd : 0 < ε / 11 := by positivity
  obtain ⟨k,ht⟩ := tail_range (Smooth.G σ Φ) hL (ε/11)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_family_lower.and (eventually_gt_atTop 1))
  filter_upwards [control_range hd, overlap_error_range L hε, sampling_range Φ hΦ σ hd,
    samples_lower Φ hΦ σ hL hd, ht, (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop (Smooth.energy Φ)),
    Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop (N : ℝ))]
    with X h he hb hc ht' hE hN' q _ hqX h4 P hlo hhi s hs hl
  have hq := NeZero.pos q
  have hX := zero_lt_one.trans_le h.scale
  have hD := Real.one_le_rpow h.scale hL.le
  rw [Real.rpow_neg hX.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at hhi
  have hNq := Nat.cast_le.mp (hN'.trans (sqrt_le_q h.scale hq hD hlo hhi))
  obtain ⟨hf,hq'⟩ := hN q hNq
  obtain ⟨hm,hf'⟩ := hf h4 σ
  have z := scales h.scale hq' hqX hD hlo hhi
  exact (finite_overlap h hqX (zero_lt_one.trans_le hD) hs hl
    (accurate h z hm hf' Φ hE hb (hc z) ht')).trans he

/-- The upper bound from Proposition 2.2 is attained to within a doubly
logarithmic error on the full band. The constants are independent of
its endpoints. The statement even covers bands shorter than the error. -/
theorem sharp_asymptotic (Φ : 𝓢(ℝ, ℂ)) (hΦ : ∀ x ≤ 0, Φ x = 0)
    {ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℝ in atTop, ∀ σ : Sign,
    ∀ {q : ℕ} [NeZero q], (q : ℝ) ≤ X → q % 4 ≠ 2 →
    ∀ {U P : ℝ}, X / q * X ^ L ≤ U → U ≤ P → P ≤ Real.sqrt X * X ^ (-L) →
      let H := bandMass (band U P) * energy Φ
      let V := mean q σ (fun χ => ‖test (band U P) sharp Φ X χ‖ ^ 2) / X
      H - energy Φ * (C + 2 * Real.log (Real.log X)) - X ^ (-L + ε) ≤ V ∧
        V ≤ H + X ^ (-L + ε) := by
  obtain ⟨C,hC,h⟩ := loss_bound
  refine ⟨C,hC,?_⟩
  filter_upwards [sharp_overlap Φ hΦ hL hε,eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with X hs hX hlog σ q _ hqX h4 U P hu hUP hP
  have hp := NeZero.pos q
  have hU : 1 ≤ U := (one_le_mul_of_one_le_of_one_le
    ((one_le_div (by positivity)).mpr hqX) (Real.one_le_rpow hX hL.le)).trans hu
  obtain ⟨h₁,h₂⟩ := h hlog hqX hU hUP
  have hi := hs σ hqX h4 (hu.trans hUP) hP
    (s := band U P) (fun _ hl => band_sqfree hl) (fun l hl => by
      obtain ⟨⟨a,b⟩,_⟩ := (mem_band (zero_le_one.trans (hU.trans hUP)) l).mp hl
      exact ⟨hu.trans a,b⟩)
  obtain ⟨h₃,h₄⟩ := abs_le.mp hi
  unfold quadratic at h₃ h₄
  have hE := energy_nonneg Φ
  dsimp only
  constructor
  · linarith only [h₃,mul_le_mul_of_nonneg_left h₂ hE]
  · linarith only [h₄,mul_nonneg hE h₁]

end BandOverlap

end
end PrimeVariance
