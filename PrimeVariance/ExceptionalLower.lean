module

public import PrimeVariance.ExceptionalSignal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lower bounds for the primitive families with few exceptions -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

namespace Exc

open scoped SchwartzMap
variable {X K P₀ P Q R H : ℝ} {a e u t h N j r d q : ℕ} {S U I : Finset ℕ}
  {b : ℕ → ℂ} {f : ℝ → ℂ} {Φ : 𝓢(ℝ, ℂ)} {c p : Sign}

variable {δ θ ν ε κ γ v τ : ℝ}

theorem cost (hΦ : Cutoff Φ 2) (ht : 0 < θ) :
    ∀ᶠ X : ℝ in atTop, ∀ {δ Q P : ℝ}, θ ≤ δ → Scales X Q P δ →
      ∀ {q : ℕ}, Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q % 4 ≠ 2 →
      ∀ σ, CostAt q σ 0 X (X/Q*X^θ) P Φ := by
  filter_upwards [cost_power Φ hΦ.negative ht (half_pos ht)] with X hc δ Q P hd s q hq hu h4 σ
  have hx := s.Xpos
  have hp := Nat.cast_pos.mp (s.Qpos.trans_le hq)
  have hlo := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hx.le s.Qpos hq)
    (by positivity : 0 ≤ X^θ)
  have hhi : P ≤ Real.sqrt X * X^(-θ) := by
    rw [Real.rpow_neg hx.le,← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le s.height hd)
      (zero_le_one.trans s.Pone)).trans s.cap
  unfold CostAt
  simp only [testSum_zero]
  apply (hc σ hp hu h4 hlo (s.ordered hd) hhi).trans
  rw [mul_add, ← mul_assoc]
  have hn : X^(-θ+θ/2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos s.height (by linarith)
  exact add_le_add_right (mul_le_of_le_one_right hx.le hn) _

theorem Scales.log_le (s : Scales X Q P δ) : Real.log (P*Q/X) ≤ Real.log X := by
  have hq := s.Qpos
  have hx := s.Xpos
  have hp := zero_lt_one.trans_le s.Pone
  apply Real.log_le_log (by positivity)
  exact (div_le_iff₀ hx).mpr (mul_le_mul (s.P_le_Q.trans s.stop) s.stop hq.le hx.le)

theorem Scales.log_width (s : Scales X Q P δ) (θ : ℝ) :
    Real.log (P / (X/Q*X^θ)) = Real.log (P*Q/X) - θ*Real.log X := by
  have hq := s.Qpos
  have hx := s.Xpos
  have hp := zero_lt_one.trans_le s.Pone
  rw [show P/(X/Q*X^θ) = (P*Q/X)/X^θ by field_simp, Real.log_div (by positivity)
    (by positivity),Real.log_rpow hx]

theorem choose {A : ℝ} (hd : 0 < δ) (he : 0 < ε) (hA : 0 ≤ A) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ δ ∧ ∀ᶠ X : ℝ in atTop, ∀ {Q P : ℝ}, Scales X Q P δ →
      ∀ D : ℝ, D ≤ ε/8 → A * Real.log (P*Q/X) - ε * Real.log X ≤
        bandMass (band (X/Q*X^θ) P) * (A-D) - 5 := by
  obtain ⟨C,hC,hc⟩ := band_asymptotic
  let θ := min δ (ε/(4*(A+1)))
  have ht : 0 < θ := lt_min hd (by positivity)
  have hl : θ ≤ δ := min_le_left _ _
  have hle : θ*A ≤ ε/4 := by
    have hu := (le_div_iff₀ (by positivity : 0 < 4*(A+1))).mp
      (show θ ≤ ε/(4*(A+1)) from min_le_right _ _)
    linarith
  refine ⟨θ,ht,hl,?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop C),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((C*A+5)/(ε/2)))]
    with X h₂ h₃ Q P s D hD
  have hf := one_le_mul_of_one_le_of_one_le ((one_le_div s.Qpos).mpr s.stop)
    (Real.one_le_rpow s.height ht.le)
  have hb := hc hf (s.ordered hl)
  rw [s.log_width] at hb
  let M := bandMass (band (X/Q*X^θ) P)
  have hm : 0 ≤ M := bandMass_nonneg _
  have hx := Real.log_nonneg s.height
  have hM : M ≤ 2*Real.log X := by
    unfold M
    linarith [(abs_le.mp hb).2,s.log_le,mul_nonneg ht.le hx]
  have h₄ : M*D ≤ 2*Real.log X*(ε/8) :=
    (mul_le_mul_of_nonneg_left hD hm).trans (mul_le_mul_of_nonneg_right hM (by positivity))
  have h₅ := mul_le_mul_of_nonneg_right (abs_le.mp hb).1 hA
  have h₆ := mul_le_mul_of_nonneg_right hle hx
  have h₇ := (div_le_iff₀ (by positivity)).mp h₃
  unfold M at h₄
  linarith only [h₄,h₅,h₆,h₇]


/-- The primitive assertion of Theorem 1.3, with separate losses for the
exceptional count and the variance. -/
theorem primitive_lower (h : UniformTwists) (hf : BoundedVariationOn f (Set.Icc 0 2))
    (hd : 0 < δ) (he : 0 < ε) (hn : 0 < ν) :
    ∀ᶠ X : ℝ in atTop, ∀ {Q P : ℝ}, Scales X Q P δ →
      ∃ E : Finset ℕ, Count E X Q P ν ∧
        ∀ {q : ℕ}, Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E → q % 4 ≠ 2 → ∀ σ,
          X*(energyOn 2 f * Real.log (P*Q/X) - ε*Real.log X) ≤
            mean q σ (fun χ => ‖primeSum f 0 X 2 χ‖^2) := by
  obtain ⟨θ,ht,htd,hw⟩ := choose hd he (energyOn_nonneg 2 f)
  obtain ⟨Φ,hΦ,_,he'⟩ := approximate_cutoff (by norm_num : (0:ℝ) < 2) hf
    (show 0 < ε/8 by positivity)
  filter_upwards [hw,main h hf hΦ ht hn,cost hΦ ht] with X hw hm hc Q P s
  obtain ⟨E,hE,hm'⟩ := hm htd s
  refine ⟨E,hE,?_⟩
  intro q hq hu ho h4 σ
  have hp := main_project (by norm_num) hf hΦ (hm' hq hu ho h4 σ) (hc htd s hq hu h4 σ)
  exact le_trans ((mul_le_mul_of_nonneg_left (hw s _ he') s.Xpos.le).trans_eq (by ring)) hp



end Exc

end Mixed

end
end PrimeVariance
