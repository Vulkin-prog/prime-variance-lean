module

public import PrimeVariance.ExceptionalMixed
public import PrimeVariance.CoreLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Diagonal and primitive average for exceptional moduli -/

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

theorem scale_cost (hx : 1 ≤ X) (hk : 1 ≤ K) (hp : P ≤ Real.sqrt X)
    (hs : 10*K^3 ≤ Real.sqrt X) {T D : ℝ} (ht : T ≤ K) (hd : 0 ≤ D) (hd' : D ≤ K) :
    2*P*K^2 + T * (4*(Real.sqrt X*K+1)*D) ≤ X := by
  have hx' := zero_lt_one.trans_le hx
  have hk' := zero_lt_one.trans_le hk
  have hh : Real.sqrt X*K+1 ≤ 2*Real.sqrt X*K := by
    linarith [one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hx) hk]
  calc
    _ ≤ 2*Real.sqrt X*K^3 + K * (4*(2*Real.sqrt X*K)*K) := by
      have hh' := pow_le_pow_right₀ hk (by decide : 2 ≤ 3)
      exact add_le_add (by gcongr)
        (mul_le_mul ht (by gcongr) (by positivity) hk'.le)
    _ = Real.sqrt X*(10*K^3) := by ring
    _ ≤ X := (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg X)).trans_eq
      (Real.mul_self_sqrt hx'.le)

theorem signal (h : UniformTwists) (hf : BoundedVariationOn f (Set.Icc 0 2))
    (Φ : 𝓢(ℝ, ℂ)) : ∀ᶠ X : ℝ in atTop, ∀ {P₀ P : ℝ}, 0 ≤ P → P ≤ Real.sqrt X →
      ‖diagonal f 0 X 2 (band P₀ P) sharp Φ -
        (bandMass (band P₀ P) : ℂ) * (X * pairingIntegral f Φ 2)‖ ≤ X := by
  let κ : ℝ := 1/2/2/15
  have hk : 0 < κ := by unfold κ; norm_num
  filter_upwards [h κ hk, bounds_twice hk, power_gap (by norm_num : (0:ℝ) < 1/2),
    (tendsto_rpow_atTop hk).eventually (eventually_ge_atTop (radius (product f Φ) 2)),
    eventually_ge_atTop (1:ℝ)] with X ht hb he hr hx P₀ P hp hP
  have hx' := zero_lt_one.trans_le hx
  have hh : P ≤ 2*X := hP.trans ((Real.sqrt_le_iff.mpr ⟨hx'.le,by nlinarith⟩).trans (by linarith))
  have hi : Support (band P₀ P) sharp P₀ P (X^κ) := Support.bandSharp hb hp hh
  have hs : 10*(X^κ)^3 ≤ Real.sqrt X := by
    rw [Real.sqrt_eq_rpow]
    exact (mul_le_mul_of_nonneg_right he.1 (by positivity : 0 ≤ (X^κ)^3)).trans
      ((mul_comm _ _).le.trans he.2)
  have hm := hb.mass (band P₀ P) fun n hn =>
    ⟨(hi.within n hn).1,(hi.upper n hn).trans hh⟩
  apply ((full_grid hx).signal (by norm_num) hb hp hh ht.nonneg
    (fun _ hj => ht.trivial hb.scale hj) hf hr hi.within hi.sqfree).trans
  exact scale_cost hx hb.one hP hs hm (radius_nonneg _ _) hr


/-- Accuracy at most twice the interval length after normalization by the family size. -/
theorem main (h : UniformTwists) (hf : BoundedVariationOn f (Set.Icc 0 2))
    (hΦ : Cutoff Φ 2) (ht : 0 < θ) (hn : 0 < ν) :
    ∀ᶠ X : ℝ in atTop, ∀ {δ Q P : ℝ}, θ ≤ δ → Scales X Q P δ →
      ∃ E : Finset ℕ, Count E X Q P ν ∧
        ∀ {q : ℕ}, Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E → q % 4 ≠ 2 → ∀ σ,
          ‖average q σ (fun χ => primeSum f 0 X 2 χ *
            conj (testSum (band (X/Q*X^θ) P) sharp Φ 0 X χ)) -
            (bandMass (band (X/Q*X^θ) P) : ℂ) * (X * pairingIntegral f Φ 2)‖ ≤ 2*X := by
  obtain ⟨κ,hk,ha⟩ := raw h hf hΦ ht hn
  filter_upwards [ha,signal h hf Φ,large_range (show 0 < κ/4 by positivity),bounds_range hk]
    with X hr hs hl hb δ Q P hd s
  have hx := s.Xpos
  have hp := zero_le_one.trans s.Pone
  have hP : P ≤ Real.sqrt X :=
    (le_mul_of_one_le_right hp (Real.one_le_rpow s.height s.margin.le)).trans s.cap
  obtain ⟨E,he,hE⟩ := hr hd s le_rfl (s.ordered hd)
    (Support.bandSharp hb hp (s.P_le_Q.trans s.stop))
  refine ⟨E,he,?_⟩
  intro q hQ hu ho h4 σ
  have hm := hl (s.sqrt.trans hQ) hu h4 σ
  have hu' : (X^(κ/4))^3 * 1 ≤ X^κ := by
    rw [mul_one,← Real.rpow_mul_natCast hx.le]
    apply Real.rpow_le_rpow_of_exponent_le s.height
    push_cast
    linarith
  let T := diagonal f 0 X 2 (band (X/Q*X^θ) P) sharp Φ
  rw [← sub_add_sub_cancel _ T _,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hs hp hP))
  simp only [testSum_zero]
  apply hm.normalize (by positivity) hx.le (by positivity) (by norm_num) hu'
  rw [mul_assoc, ← mul_div_assoc, mul_one]
  exact hE hQ hu ho σ



end Exc

end Mixed

end
end PrimeVariance
