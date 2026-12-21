module

public import PrimeVariance.BandGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common power saving for the translated and initial mixed moments -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

variable {q : ℕ} {X Z H K P₀ P : ℝ} {a : ℝ → ℂ}

theorem Gap.cost (h : Gap q X Z H P₀ P) (hK : 10 ≤ K) :
    (q : ℝ) * (K ^ 10 * P * (6*(Z/q)) + K ^ 11 * (3*Z*K^2) * (6*(Z/q)/P₀) +
      12 * K ^ 10 * (2*(Real.sqrt X*K)) * P * Real.sqrt (6*(Z/q))) + 2 * (2*X) * K ^ 6 ≤
        q * Z * (K^15 / H) := by
  have hx := h.Xpos
  have hz := h.Zpos
  have hq := h.qpos
  have hp := zero_lt_one.trans_le h.Pge
  have hp₀ := zero_lt_one.trans_le h.P₀ge
  have hh := h.Hpos
  have hk : 1 ≤ K := by linarith
  have hk' := zero_lt_one.trans_le hk
  have h₁ : P * (6*(Z/q)) ≤ 6*(Z/H) := by
    have hu := (le_div_iff₀ hh).mpr h.Ple
    exact (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 6*(Z/q))).trans_eq
      (by field_simp)
  have h₂ : 6*(Z/q)/P₀ ≤ 6/H := by
    rw [div_le_div_iff₀ hp₀ hh,mul_assoc]
    exact mul_le_mul_of_nonneg_left h.low (by norm_num)
  have h₃ : Real.sqrt X * P * Real.sqrt (6*(Z/q)) ≤ 3 * (Z/H) := by
    rw [Real.sqrt_mul (by norm_num)]
    have hs : Real.sqrt 6 ≤ 3 := (Real.sqrt_le_iff).mpr (by norm_num)
    calc
      _ ≤ Real.sqrt X * P * (3 * Real.sqrt (Z/q)) := by gcongr
      _ = 3 * (Real.sqrt X * P * Real.sqrt (Z/q)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hh).mpr h.combined) (by norm_num)
  have h₄ : X ≤ q*(Z/H) := by rw [← mul_div_assoc]; exact (le_div_iff₀ hh).mpr h.diagonal
  calc
    _ = (q : ℝ) * (K^10 * (P*(6*(Z/q))) + 3*Z*K^13 * (6*(Z/q)/P₀) +
      24*K^11 * (Real.sqrt X * P * Real.sqrt (6*(Z/q)))) + 4*X*K^6 := by ring
    _ ≤ (q : ℝ) * (K^13 * (6*(Z/H)) + 3*Z*K^13 * (6/H) +
      24*K^13 * (3*(Z/H))) + 4*(q*(Z/H))*K^13 := by
        have ht := pow_le_pow_right₀ hk (by decide : 10 ≤ 13)
        have hu := pow_le_pow_right₀ hk (by decide : 11 ≤ 13)
        have hv := pow_le_pow_right₀ hk (by decide : 6 ≤ 13)
        gcongr
    _ = q*Z*((100*K^13)/H) := by ring
    _ ≤ _ := by
      have h₅ : 100 ≤ K^2 := by nlinarith
      rw [show K^15 = K^2*K^13 by ring]
      gcongr

theorem Bounds.mono (h : Bounds X K) {U : ℝ} (hU : K ≤ U) : Bounds X U where
  scale := h.scale
  one := h.one.trans hU
  tau := fun hn hx => (h.tau hn hx).trans hU
  mass := fun s hs => (h.mass s hs).trans hU
  two := h.two.trans hU
  log := h.log.trans hU
  harmonic := fun s hs => (h.harmonic s hs).trans hU
  excluded := fun hn hx => (h.excluded hn hx).trans hU

theorem bounds_twice {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, Bounds (2*X) (X^δ) := by
  have ht := tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 2)
  filter_upwards [ht.eventually (bounds_range (half_pos hd)),eventually_ge_atTop (2:ℝ)]
    with X h hX
  change Bounds (X * 2) ((X * 2)^(δ/2)) at h
  rw [mul_comm X] at h
  have hx : 0 < X := by linarith
  apply h.mono
  apply (Real.rpow_le_rpow (by positivity) (show 2*X ≤ X^2 by nlinarith) (half_pos hd).le).trans_eq
  rw [← Real.rpow_natCast_mul hx.le,show (↑(2:ℕ) : ℝ)*(δ/2) = δ by norm_num; ring]


open scoped SchwartzMap

theorem UniformTwists.mixed (h : UniformTwists) {J : ℝ} (hf : BoundedVariationOn a (Set.Icc 0 J))
    {Φ : 𝓢(ℝ, ℂ)} (hΦ : Cutoff Φ J) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {x Z H P₀ P : ℝ}, Grid x Z J (2*X) → Gap q X Z H P₀ P →
      ∀ {I : Finset ℕ} {b : ℕ → ℂ}, Support I b P₀ P (X^(ε/15)) → ∀ σ : Sign,
      ‖discrepancy q σ (interval x (J*Z)) (sample a x Z) (translate Φ x Z) I b‖ ≤
        q * Z * (X^ε/H) := by
  have hd : 0 < ε/15 := by positivity
  have ht := tendsto_rpow_atTop hd
  filter_upwards [h _ hd, bounds_twice hd, ht.eventually (eventually_ge_atTop 10),
    ht.eventually (eventually_ge_atTop (radius a J)),
    ht.eventually (eventually_ge_atTop (cutoffSize Φ)),
    ht.eventually (eventually_ge_atTop (5*radius a J*cutoffSize Φ))]
    with X hp hb h₀ hfK hwK hk q x Z H P₀ P g ha I b hI σ
  have hx := ha.Xpos
  have : NeZero q := ⟨ha.pos.ne'⟩
  have hs := g.scheme (ha.height.trans (by linarith)) hb ha.below hf hΦ hfK hwK hk
  apply (finite_mixed σ hs hI (zero_lt_one.trans_le ha.P₀ge) ha.width ha.upper
    (hp.prefixes g.within)).trans
  apply (ha.cost h₀).trans_eq
  rw [← Real.rpow_mul_natCast hx.le,show ε/15 * (↑(15 : ℕ) : ℝ) = ε by norm_num]
end Mixed

end
end PrimeVariance
