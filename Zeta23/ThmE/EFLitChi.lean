/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmE/EFLitChi.lean — the literature-form explicit formula for L(s,χ)
(primitive χ mod q > 1) and its bridge to ExplicitFormulaPaperChi.

The paper does not display the χ-EF ([thm:E] proof (i),
§8.2, says only "the derivation of Appendix A applies to [IK04, Theorem 5.12] for
L(s,χ)"); literatureRHSchi below is a transcription of IK04-Thm-5.12-for-L(s,χ), with
the χ/conj(χ) leg assignment forced by the paper's ν-side display P_{X,χ} (§8.2).

Conventions: h := paperFT k (h(z) = ∫k(u)e^{izu}du); κ = (1−χ(−1))/2; no pole terms (Λ(s,χ)
entire for primitive χ, q > 1); coefficients c n = (coeff χ) n (the character values ℕ → ℂ).
-/
/-
This file is part of a copy of the folder zeta23 of https://github.com/anthropics/formal-math at
commit 6bb031d7ecd6f25331359cd20e5d4333f389da9b (Apache-2.0). Modified 2026 by James Campbell Ross
Stuart Kerr: ported to Lean's module system and to Lean 4.35.0 / Mathlib v4.35.0. The changes are
listed in PORTING.md.
-/
/- Modified for prime-variance-lean, Lean 4.37.1 (2026). See THIRD_PARTY/zeta23/CHANGES.md. -/
module

public import Zeta23.ThmE.Hypotheses
public import Zeta23.ExplicitFormula
public import Zeta23.ExplicitFormula.Bridge

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Real Set Complex
open scoped BigOperators ArithmeticFunction

namespace Zeta23
namespace ThmE

/-- Right-hand side of the literature explicit formula for L(s,χ), primitive χ mod q > 1
(IK04 Thm 5.12 specialised; transcription — see file header):
  −Σ_{n≥1} (Λ(n)/√n)(c(n) k(log n) + conj(c(n)) k(−log n))
    + (1/2π)∫_ℝ h(r)·[Re ψ(1/4 + κ/2 + ir/2) + log(q/π)] dr. -/
def literatureRHSchi (κ q : ℕ) (c : ℕ → ℂ) (k : ℝ → ℂ) : ℂ :=
  - ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
      * (c n * k (Real.log n) + (starRingEnd ℂ) (c n) * k (-Real.log n))
  + (1 / (2 * π) : ℂ) * ∫ r : ℝ, paperFT k r
      * ((((Complex.digamma (1 / 4 + (κ : ℂ) / 2 + I * r / 2)).re + Real.log (q / π) : ℝ)) : ℂ)

/-- **H-EF(χ), literature form**: for every k ∈ C_c²(ℝ), the zero sum converges absolutely and
  Σ_ρ m_ρ h(γ_ρ) = literatureRHSchi. -/
def EF_lit_chi (κ q : ℕ) (c : ℕ → ℂ) (Z : ZeroConfig) : Prop :=
  ∀ k : ℝ → ℂ, ContDiff ℝ 2 k → HasCompactSupport k →
    Summable (fun ρ : Z.carrier => (Z.mult ρ : ℂ) * paperFT k (gammaOf ρ)) ∧
    ∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * paperFT k (gammaOf ρ) = literatureRHSchi κ q c k

/-- κ-shifted archimedean term (mirror of Zeta23.EF.gamma_term): pointwise-rearrangement of the
bracket into μ_χ (muq's definition is (1/2π)(log(q/π) + Re ψ(1/4+κ/2+iτ/2))). -/
theorem gamma_term_chi {κ q : ℕ} (_hq : 1 ≤ q) (k : ℝ → ℂ) :
    (1 / (2 * π) : ℂ) * ∫ r : ℝ, paperFT k r
        * ((((Complex.digamma (1 / 4 + (κ : ℂ) / 2 + I * r / 2)).re + Real.log (q / π) : ℝ)) : ℂ)
      = ∫ τ : ℝ, paperFT k τ * (muq κ q τ : ℂ) := by
  rw [← Zeta23.EF.cintegral_const_mul]
  congr 1
  ext r
  simp only [muq]
  push_cast
  ring

/-- From H-Gamma(chi): |mu_chi(tau)| <= K2 (1+|tau|)^(1/2) for all tau (continuity on [-1,1];
Stirling with log(q|tau|/2pi) and log x <= 2 x^(1/2) for |tau| >= 1). -/
theorem abs_muq_le_of_gammaFactsChi {κ q : ℕ} (hΓq : GammaFactsChi κ q) (hq : 1 ≤ q) :
    ∃ K₂ : ℝ, 0 ≤ K₂ ∧ ∀ τ : ℝ, |muq κ q τ| ≤ K₂ * (1 + |τ|) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC⟩ := hΓq.stirling
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hΓq.smooth.continuous.continuousOn (s := Icc (-1 : ℝ) 1))
  have hπ : 0 < 1 / (2 * π) := by positivity
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  set Lq : ℝ := |Real.log (2 * π / q)| with hLq
  set K₂ : ℝ := max M 0 + |C| + (1 / (2 * π)) * Lq + 1 / π with hK₂
  have hLq0 : 0 ≤ Lq := abs_nonneg _
  have hK₂nn : 0 ≤ K₂ := by
    have h1 : 0 ≤ max M 0 := le_max_right _ _
    have h2 : (0:ℝ) ≤ 1 / π := by positivity
    positivity
  refine ⟨K₂, hK₂nn, fun τ => ?_⟩
  have hb1 : 1 ≤ (1 + |τ|) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by linarith [abs_nonneg τ]) (by norm_num)
  rcases le_or_gt |τ| 1 with hτ | hτ
  · have := hM τ (abs_le.mp hτ)
    rw [Real.norm_eq_abs] at this
    calc |muq κ q τ| ≤ max M 0 := this.trans (le_max_left _ _)
      _ ≤ K₂ * 1 := by
        rw [mul_one, hK₂]
        have : (0:ℝ) ≤ 1 / π := by positivity
        have : (0:ℝ) ≤ (1 / (2 * π)) * Lq := by positivity
        linarith [abs_nonneg C]
      _ ≤ K₂ * (1 + |τ|) ^ (1 / 2 : ℝ) := by gcongr
  · have hτ1 : 1 ≤ |τ| := hτ.le
    have hst := hC τ hτ1
    have hsq : 1 ≤ τ ^ 2 := by rw [← sq_abs]; nlinarith
    have hCτ : C / τ ^ 2 ≤ |C| := by
      calc C / τ ^ 2 ≤ |C| / τ ^ 2 := by gcongr; exact le_abs_self C
        _ ≤ |C| := div_le_self (abs_nonneg C) hsq
    have hlogsplit : (q : ℝ) * |τ| / (2 * π) = |τ| / (2 * π / q) := by
      field_simp
    have hlog : |Real.log ((q:ℝ) * |τ| / (2 * π))| ≤ Real.log |τ| + Lq := by
      rw [hlogsplit, Real.log_div (by positivity) (by positivity)]
      calc abs (Real.log |τ| - Real.log (2 * π / q))
          ≤ abs (Real.log |τ|) + Lq := abs_sub _ _
        _ = Real.log |τ| + Lq := by rw [abs_of_nonneg (Real.log_nonneg hτ1)]
    have hlog2 : Real.log |τ| ≤ 2 * (1 + |τ|) ^ (1 / 2 : ℝ) := by
      have := Real.log_le_rpow_div (abs_nonneg τ) (by norm_num : (0 : ℝ) < 1 / 2)
      have hmono : |τ| ^ (1 / 2 : ℝ) ≤ (1 + |τ|) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (abs_nonneg τ) (by linarith) (by norm_num)
      calc Real.log |τ| ≤ |τ| ^ (1 / 2 : ℝ) / (1 / 2) := this
        _ = 2 * |τ| ^ (1 / 2 : ℝ) := by ring
        _ ≤ 2 * (1 + |τ|) ^ (1 / 2 : ℝ) := by gcongr
    have hmu : |muq κ q τ| ≤ |C| + (1 / (2 * π)) * (Real.log |τ| + Lq) := by
      have htri : |muq κ q τ| ≤ |muq κ q τ - 1 / (2 * π) * Real.log ((q:ℝ) * |τ| / (2 * π))|
          + |1 / (2 * π) * Real.log ((q:ℝ) * |τ| / (2 * π))| := by
        have := abs_add_le (muq κ q τ - 1 / (2 * π) * Real.log ((q:ℝ) * |τ| / (2 * π)))
          (1 / (2 * π) * Real.log ((q:ℝ) * |τ| / (2 * π)))
        rwa [sub_add_cancel] at this
      calc |muq κ q τ| ≤ C / τ ^ 2 + |1 / (2 * π) * Real.log ((q:ℝ) * |τ| / (2 * π))| := by
            linarith
        _ ≤ |C| + (1 / (2 * π)) * (Real.log |τ| + Lq) := by
            rw [abs_mul, abs_of_pos hπ]
            gcongr
    set b := (1 + |τ|) ^ (1 / 2 : ℝ) with hb
    calc |muq κ q τ| ≤ |C| + (1 / (2 * π)) * (Real.log |τ| + Lq) := hmu
      _ ≤ |C| + (1 / (2 * π)) * (2 * b + Lq) := by gcongr
      _ = (|C| + (1 / (2 * π)) * Lq) * 1 + (1 / π) * b := by ring
      _ ≤ (|C| + (1 / (2 * π)) * Lq) * b + (1 / π) * b := by
          gcongr
      _ = (|C| + (1 / (2 * π)) * Lq + 1 / π) * b := by ring
      _ ≤ K₂ * b := by
          gcongr
          rw [hK₂]
          linarith [le_max_right M 0]

/-- k in C_c^2 and H-Gamma(chi) imply h_k times mu_chi is integrable. -/
theorem integrable_paperFT_mul_muq {κ q : ℕ} {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k)
    (hkc : HasCompactSupport k) (hΓq : GammaFactsChi κ q) (hq : 1 ≤ q) :
    Integrable (fun τ : ℝ => paperFT k τ * (muq κ q τ : ℂ)) := by
  obtain ⟨Lam, hLam⟩ := Zeta23.EF.exists_abs_le_of_hasCompactSupport hkc
  obtain ⟨K₂, hK₂, hmu⟩ := abs_muq_le_of_gammaFactsChi hΓq hq
  set K₁ : ℝ := (∫ u, ‖k u‖) + ∫ u, ‖deriv (deriv k) u‖ with hK₁
  have hK₁nn : 0 ≤ K₁ := by positivity
  have hmeas : AEStronglyMeasurable (fun τ : ℝ => paperFT k τ * (muq κ q τ : ℂ)) :=
    (Zeta23.EF.integrable_paperFT_ofReal (Zeta23.EF.integrable_fourier_of_contDiff_two hk hkc)).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp hΓq.smooth.continuous).aestronglyMeasurable
  have hdom : Integrable (fun τ : ℝ => 2 * K₁ * K₂ * (1 + ‖τ‖) ^ (-(3 / 2) : ℝ)) :=
    (integrable_one_add_norm (by rw [Module.finrank_self]; norm_num)).const_mul _
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun τ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hb : 0 < 1 + |τ| := by linarith [abs_nonneg τ]
  have h1 : ‖paperFT k τ‖ * (1 + τ ^ 2) ≤ K₁ := Zeta23.EF.norm_paperFT_mul_one_add_sq_le hk hLam τ
  have h2 : |muq κ q τ| ≤ K₂ * (1 + |τ|) ^ (1 / 2 : ℝ) := hmu τ
  have hsq : (1 + |τ|) ^ (2 : ℝ) ≤ 2 * (1 + τ ^ 2) := by
    rw [Real.rpow_two]
    nlinarith [sq_abs τ, sq_nonneg (1 - |τ|)]
  have key : (1 + |τ|) ^ (1 / 2 : ℝ) ≤ 2 * (1 + τ ^ 2) * (1 + |τ|) ^ (-(3 / 2) : ℝ) := by
    rw [show (1 / 2 : ℝ) = 2 + (-(3 / 2)) by norm_num, Real.rpow_add hb]
    exact mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hb.le _)
  calc ‖paperFT k τ‖ * |muq κ q τ|
      ≤ ‖paperFT k τ‖ * (K₂ * (1 + |τ|) ^ (1 / 2 : ℝ)) := by gcongr
    _ ≤ ‖paperFT k τ‖ * (K₂ * (2 * (1 + τ ^ 2) * (1 + |τ|) ^ (-(3 / 2) : ℝ))) := by gcongr
    _ = (‖paperFT k τ‖ * (1 + τ ^ 2)) * (2 * K₂ * (1 + |τ|) ^ (-(3 / 2) : ℝ)) := by ring
    _ ≤ K₁ * (2 * K₂ * (1 + |τ|) ^ (-(3 / 2) : ℝ)) := by
        gcongr
    _ = 2 * K₁ * K₂ * (1 + |τ|) ^ (-(3 / 2) : ℝ) := by ring

end ThmE
end Zeta23
