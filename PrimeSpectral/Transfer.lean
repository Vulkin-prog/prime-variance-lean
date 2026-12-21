module

public import PrimeSpectral.Prime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Passing from a second moment of prime sums to a second moment over zeros -/

open Finset Filter MeasureTheory
open scoped Classical Real ComplexConjugate ArithmeticFunction Topology
noncomputable section
namespace PrimeVariance.Spectral
@[expose] public section

open Complex (I)
open Zeta23
variable {F k : ℝ → ℂ} {X C a b u δ ε : ℝ} {q n : ℕ}

open Mixed

variable {D B E L R T : ℝ} {σ : Sign}

/-- Absorb a bounded pointwise error after normalizing the prime sum by √X. -/
theorem square_compare {A Z : DC q → ℂ} (hx : 0 < X) (hd : 0 < D)
    (hm : 0 < (family q σ).card)
    (h : ∀ χ ∈ family q σ, ‖Z χ + (↑(√X) : ℂ)⁻¹ * A χ‖ ≤ B) :
    X⁻¹ * mean q σ (fun χ => ‖A χ‖^2) ≤
      (1+1/D) * mean q σ (fun χ => ‖Z χ‖^2) + (1+D)*B^2 := by
  rw [← mean_mul,← mean_mul,← mean_const hm ((1+D)*B^2),← mean_add]
  refine mean_mono fun χ hχ => ?_
  have h₁ := norm_sq_split ((↑(√X) : ℂ)⁻¹ * A χ) (-Z χ) hd
  rw [norm_neg,sub_neg_eq_add,add_comm _ (Z χ)] at h₁
  have h₂ : ‖(↑(√X) : ℂ)⁻¹ * A χ‖^2 = X⁻¹ * ‖A χ‖^2 := by
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow,inv_pow,Real.sq_sqrt hx.le]
  rw [h₂] at h₁
  exact h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (h χ hχ) 2) (by positivity)))

/-- The extra constant C in the upper cutoff is absorbed by the margin on u. -/
theorem range_margin (hd : 0 < δ) (hd' : δ ≤ 1/2) (hc : 1 ≤ C) (hq : 1 ≤ (q:ℝ))
    (hC : Real.log C ≤ δ/4 * Real.log q) (hu : 1 ≤ u) (hv : u ≤ 3/2 - δ) :
    (C * (q:ℝ)^u)^(2/3+δ/6) ≤ (q:ℝ) ∧ (q:ℝ) ≤ C * (q:ℝ)^u ∧
    Real.log (C * (q:ℝ)^u) ≤ 2 * Real.log q := by
  have hq' := zero_lt_one.trans_le hq
  have hc' := zero_lt_one.trans_le hc
  have hl := Real.log_nonneg hq
  have h₁ : Real.log (C * (q:ℝ)^u) ≤ (3/2 - 3*δ/4) * Real.log q := by
    rw [Real.log_mul hc'.ne' (by positivity),Real.log_rpow hq']
    linarith only [hC,mul_le_mul_of_nonneg_right hv hl]
  refine ⟨?_,(Real.self_le_rpow_of_one_le hq hu).trans
    (le_mul_of_one_le_left (by positivity) hc),h₁.trans ?_⟩
  · rw [← Real.log_le_log_iff (by positivity) hq',Real.log_rpow (by positivity)]
    apply (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2/3+δ/6)).trans
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hl (by nlinarith)
  · exact mul_le_mul_of_nonneg_right (by linarith) hl

/-- Bookkeeping for the arbitrary loss in the lower bound. -/
theorem catch_error (he : 0 < ε) (hD : 0 < D) (hL : 0 ≤ L)
    (hT : T ≤ E) (hd : E ≤ D * ε/2)
    (hB : R ≤ ε/4*L) (hs : T*L-ε/4*L-R ≤ (1+1/D)*B) :
    (T-ε)*L ≤ B := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+1/D)
  have he' : (1/D) * (T-ε) ≤ ε/2 := by
    rw [one_div,inv_mul_le_iff₀ hD]
    linarith
  linarith only [mul_le_mul_of_nonneg_right he' hL,hs,hB]

theorem large_moduli (c : ℝ) (hd : 0 < δ) :
    ∀ᶠ q : ℕ in atTop, c ≤ δ * Real.log q := by
  filter_upwards [(Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop (c/δ))]
    with q h
  exact (div_le_iff₀' hd).mp h

theorem transfer (hb : Bounds F a C) (hf : ContDiff ℝ 2 F)
    (Z : {q : ℕ} → [NeZero q] → ℝ → DC q → ℂ)
    (hB : ∀ {q : ℕ} [NeZero q], 1 < q → ∀ {X : ℝ}, 0 < X → 1 < a*X →
      ∀ χ : DC q, χ.IsPrimitive →
        ‖Z X χ + (↑(√X) : ℂ)⁻¹ * primeSum (shrink F C) 0 (C*X) 2 χ‖ ≤ B)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ [NeZero q], q%4 ≠ 2 →
    ∀ u : ℝ, 1 ≤ u → u ≤ 3/2-δ → ∀ σ : Sign,
      ((3/2-u)*(∫ t : ℝ, ‖F t‖^2)-ε)*Real.log q ≤
        mean q σ (fun χ => ‖Z ((q:ℝ)^u) χ‖^2) := by
  let E := ∫ t : ℝ, ‖F t‖^2
  have hE : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
  let D := 2*(E+1)/ε
  have hD : 0 < D := by unfold D; positivity
  have hDE : E ≤ D*ε/2 := by
    unfold D
    rw [div_mul_cancel₀ _ he.ne']
    linarith
  let R := E*Real.log C+(1+D)*B^2
  have hc := hb.pos
  have ha := hb.lower
  obtain ⟨Y,hY⟩ := eventually_atTop.mp
    (Vaughan.theorem_1_2 (shrink_bv hf C) (δ/6) (ε/(8*C))
      (by positivity) (by positivity))
  filter_upwards [large_moduli (Real.log C) (by positivity : 0 < δ/4),
    large_moduli R (by positivity : 0 < ε/4),eventually_gt_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop Y),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (1/a)),
    eventually_family_lower] with q hC hr hq hy hq₀ hm hq' h4 u hu hu' σ
  have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast hq.le
  let X := (q:ℝ)^u
  have hqX : (q:ℝ) ≤ X := Real.self_le_rpow_of_one_le hq₁ hu
  have hx : 0 < X := (zero_lt_one.trans_le hq₁).trans_le hqX
  have hax : 1 < a*X := (div_lt_iff₀' ha).mp (hq₀.trans_le hqX)
  obtain ⟨hr₁,hr₂,hr₃⟩ := range_margin hd hd' hb.upper hq₁ hC hu hu'
  have h0 := hY (C*X) (hy.trans hr₂) hr₁ hr₂ h4 σ
  have h1 := mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ X⁻¹)
  have heX := hB hq hx hax
  have h2 := square_compare hx hD (hm h4 σ).1 (fun χ hχ =>
    heX χ ((mem_family χ σ).mp hχ).1)
  have h3 := h1.trans h2
  rw [width_formula (by omega) (by positivity),
    ← mul_assoc,show X⁻¹*(C*X) = C by field_simp,
    mul_sub C _ _,← mul_assoc C,hb.energy] at h3
  apply catch_error (E := E) he hD (Real.log_nonneg hq₁)
    (mul_le_of_le_one_left hE (by linarith : 3/2-u ≤ 1)) hDE hr
  have h4' : C * (ε/(8*C)) = ε/8 := by field_simp
  have h5 : Real.log (C*X) = Real.log C+u*Real.log q := by
    rw [Real.log_mul hc.ne' hx.ne']
    exact congrArg (Real.log C + ·) (Real.log_rpow (by positivity) u)
  have h6 : ε/8 * Real.log (C*X) ≤ ε/4 * Real.log q := by
    change Real.log (C*X) ≤ 2*Real.log q at hr₃
    linarith only [mul_le_mul_of_nonneg_left hr₃ he.le]
  rw [← mul_assoc C (ε/(8*C)),h4'] at h3
  change E * _ - _ ≤ _ at h3
  change (_ * E)*_ - _ - R ≤ _
  dsimp only [R]
  rw [h5] at h3 h6
  linarith only [h3,h6]

end
end PrimeVariance.Spectral
