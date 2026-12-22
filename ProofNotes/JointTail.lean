module

public import ProofNotes.JointBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removing the additive term in the exceptional count of Section 9 -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology
noncomputable section
namespace PrimeVariance.Exceptions
@[expose] public section

open Mixed Vaughan Mixed.Exc Unweighted

variable {X Q P δ ε b ν u v r a B : ℝ} {q : ℕ} {f : ℝ → ℂ}

theorem min_width (s : Exc.Scales X Q P δ) : X^(1+δ) ≤ P*Q := by
  rw [Real.rpow_add s.Xpos,Real.rpow_one]
  simpa only [mul_right_comm (X/Q),div_mul_cancel₀ _ s.Qpos.ne'] using
    mul_le_mul_of_nonneg_right s.low s.Qpos.le

theorem small_cutoff (s : Exc.Scales X Q P δ) (hp : P^2 ≤ Q) (hq : Q ≤ (q:ℝ)) :
    X^(2/3+δ/2) ≤ (q:ℝ) ∧ Real.log (P*Q/X) ≤ Real.log ((q:ℝ)^(3/2:ℝ)/X) := by
  have hn := s.Xpos
  have hP := zero_lt_one.trans_le s.Pone
  have hQ := s.Qpos
  have hq' := hQ.trans_le hq
  have hi : P*Q ≤ (q:ℝ)^(3/2:ℝ) := by
    rw [show (3/2:ℝ) = 1/2+1 by norm_num,Real.rpow_add_one hq'.ne',← Real.sqrt_eq_rpow]
    exact mul_le_mul ((Real.le_sqrt hP.le hq'.le).mpr (hp.trans hq)) hq hQ.le (by positivity)
  refine ⟨?_,Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hi hn.le)⟩
  apply (Real.rpow_le_rpow_iff (by positivity) hq'.le (by norm_num : (0:ℝ) < 3/2)).mp
  rw [← Real.rpow_mul hn.le]
  exact (Real.rpow_le_rpow_of_exponent_le s.height
    (by linarith [s.margin] : (2/3+δ/2)*(3/2) ≤ 1+δ)).trans ((min_width s).trans hi)

/-- If P is at most the square root of the modulus lower bound, the
individual result suffices. Otherwise the signal is at least one. -/
theorem without_one (h : UniformTwists) (hf : BoundedVariationOn f (Set.Icc 0 2))
    (hd : 0 < δ) (he : 0 < ε) (hn : 0 < ν) :
    ∀ᶠ X : ℝ in atTop, ∀ {Q P : ℝ}, Exc.Scales X Q P δ →
      ∃ E : Finset ℕ, (E.card:ℝ) ≤ X^ν * (P^2/Q) ∧
        ∀ {q : ℕ} [NeZero q], Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
          joint f q X (Real.log (P*Q/X)) ε := by
  filter_upwards [together h hf hd he (half_pos hn),individual hf (half_pos hd) he,
    (tendsto_rpow_atTop (half_pos hn)).eventually (eventually_ge_atTop 2)]
    with X hb hi hx Q P s
  have hX := s.Xpos
  have hQ := s.Qpos
  by_cases hp : P^2 ≤ Q
  · refine ⟨∅,by simp only [card_empty,Nat.cast_zero]; positivity,?_⟩
    intro q hq h₁ h₂ _
    have ht := small_cutoff s hp h₁
    exact smaller_width s.height ht.2 (hi ht.1 h₂)
  obtain ⟨E,hE,ho⟩ := hb s
  refine ⟨E,hE.bound.trans ?_,ho⟩
  have hs : 1 ≤ P^2/Q := (one_le_div hQ).mpr (le_of_not_ge hp)
  have heq : X^ν = X^(ν/2)*X^(ν/2) := by rw [← Real.rpow_add hX,add_halves]
  rw [heq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold signalScale
  exact (show 1+P^2/Q ≤ 2*(P^2/Q) by linarith).trans
    (mul_le_mul_of_nonneg_right hx (by positivity))

/-- Replace the absolute loss by the same loss in the width of every
estimate. No division by the energy is needed when the energy vanishes. -/
theorem normalize (f : ℝ → ℂ) (ha : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {X : ℝ} {q : ℕ} [NeZero q] {u : ℝ}, 1 ≤ X →
      joint f q X u ε → joint f q X (u-a*Real.log X) 0 := by
  by_cases h : 0 < energyOn 2 f
  · refine ⟨min a (energyOn 2 f*a),by positivity,?_⟩
    intro X q hq u hx hj
    have hl := Real.log_nonneg hx
    apply relax hx hj
    · simp only [zero_mul,sub_zero]
      exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_right (min_le_left _ _) hl)
    · rw [mul_sub,zero_mul,sub_zero,← mul_assoc]
      exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_right (min_le_right _ _) hl)
  have he := le_antisymm (not_lt.mp h) (energyOn_nonneg 2 f)
  refine ⟨a,ha,?_⟩
  intro X q hq u hx hj
  refine ⟨by simpa only [zero_mul,sub_zero] using hj.1,?_⟩
  simpa only [he,zero_mul] using (zero_bound f q X).2

/-- Move the cutoff down, unless the original target is already nonpositive. -/
theorem adjusted (hx : 1 ≤ X) (hq : 0 < Q) (hu : Q ≤ X)
    (hp : 0 < P) (hs : P ≤ √X) (ha : 0 < a) (he : a+a ≤ ε)
    (hl : X^(1+ε) ≤ P*Q) : Exc.Scales X Q (P/X^(ε-a)) a := by
  have hn := zero_lt_one.trans_le hx
  have he' : a ≤ ε := by linarith
  rw [Real.sqrt_eq_rpow] at hs
  refine ⟨hx,ha,?_,hu,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hp
    calc
      _ ≤ X^(1/2:ℝ) * X^(1/2+a) := mul_le_mul_of_nonneg_right hs (by positivity)
      _ = X^(1+a) := by rw [← Real.rpow_add hn]; ring_nf
      _ ≤ P*Q := (Real.rpow_le_rpow_of_exponent_le hx (by linarith : 1+a ≤ 1+ε)).trans hl
  · rw [le_div_iff₀ (by positivity),mul_assoc,← Real.rpow_add hn,add_sub_cancel,
      div_mul_eq_mul_div,div_le_iff₀ hq]
    rwa [Real.rpow_add hn,Real.rpow_one] at hl
  · calc
      _ ≤ X^(1/2:ℝ) / X^(ε-a) := div_le_div_of_nonneg_right hs (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_sub hn]
        exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)

/-- A common power saving, with a relative loss ε in the normalized
width. This includes P = √X and arbitrarily small positive P and Q. -/
theorem power_saving (h : UniformTwists) (hf : BoundedVariationOn f (Set.Icc 0 2))
    (hb : 0 < b) (he : b < 2*ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {Q P : ℝ}, 0 < Q → Q ≤ X → 0 < P → P ≤ √X →
      ∃ E : Finset ℕ, (E.card:ℝ) ≤ P^2/(Q * X^b) ∧
        ∀ {q : ℕ} [NeZero q], Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
          joint f q X (Real.log (P*Q/X)-ε*Real.log X) 0 := by
  let a := (2*ε-b)/4
  have ha : 0 < a := by unfold a; linarith
  obtain ⟨η,hη,hr⟩ := normalize f ha
  filter_upwards [without_one h hf ha hη (add_pos ha ha),eventually_ge_atTop (1:ℝ)]
    with X ht hx Q P hq hu hp hs
  have hn := zero_lt_one.trans_le hx
  by_cases hl : X^(1+ε) ≤ P*Q
  · have s := adjusted hx hq hu hp hs ha (by unfold a; linarith) hl
    obtain ⟨E,hE,hm⟩ := ht s
    refine ⟨E,hE.trans (le_of_eq ?_),?_⟩
    · have hpow : X^(a+a)*X^b = (X^(ε-a))^2 := by
        rw [← Real.rpow_add hn,pow_two,← Real.rpow_add hn]
        congr 1
        unfold a
        ring
      field_simp
      simpa only [mul_add,mul_one] using hpow
    · intro q hq₀ h₁ h₂ ho
      have hh := hr hx (hm h₁ h₂ ho)
      rw [div_mul_eq_mul_div,div_right_comm,
        Real.log_div (by positivity) (by positivity),Real.log_rpow hn] at hh
      convert hh using 1
      ring
  · refine ⟨∅,by simp only [card_empty,Nat.cast_zero]; positivity,?_⟩
    intro q hq₀ _ _ _
    apply smaller_width hx _ (zero_bound f q X)
    apply sub_nonpos.mpr
    rw [← Real.log_rpow hn]
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hn,← Real.rpow_add_one hn.ne',add_comm ε]
    exact le_of_not_ge hl

/-- Return to the additive error of Theorem 1.3. -/
theorem additive_error (f : ℝ → ℂ) (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ {X : ℝ} {q : ℕ} [NeZero q] {u : ℝ}, 1 ≤ X →
      joint f q X (u-b*Real.log X) 0 → joint f q X u ε := by
  have hn := energyOn_nonneg 2 f
  let b := ε/(1+energyOn 2 f)
  have hb : 0 < b := by unfold b; positivity
  have hd : b*(1+energyOn 2 f) = ε := div_mul_cancel₀ _ (by positivity)
  have h₁ : b ≤ ε := by nlinarith
  have h₂ : energyOn 2 f*b ≤ ε := by nlinarith
  refine ⟨b,hb,?_⟩
  intro X q hq u hx hj
  have hl := Real.log_nonneg hx
  apply relax hx hj
  · rw [zero_mul,sub_zero]
    exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_right h₁ hl)
  · rw [mul_sub,zero_mul,sub_zero,← mul_assoc]
    exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_right h₂ hl)

/-- The last comparison in Section 9, including the case P³ < X.
The nonvanishing input enters through UniformTwists. -/
theorem section_nine (h : UniformTwists) (hf : BoundedVariationOn f (Set.Icc 0 2))
    (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ X : ℝ in atTop, ∀ {Q P δ : ℝ}, Exc.Scales X Q P δ →
      ∃ E : Finset ℕ, (E.card:ℝ) ≤ P^2/(Q * X^b) ∧
        P^2/(Q * X^b) ≤ P^3/X^(1+δ+b) ∧ (P^3 ≤ X → E = ∅) ∧
        ∀ {q : ℕ} [NeZero q], Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
          joint f q X (Real.log (P*Q/X)) ε := by
  obtain ⟨b,hb,hr⟩ := additive_error f he
  refine ⟨b,hb,?_⟩
  filter_upwards [power_saving h hf hb (by linarith : b < 2*b),eventually_gt_atTop (1:ℝ)]
    with X ht hx Q P δ s
  have hX := s.Xpos
  have hQ := s.Qpos
  have hP := zero_lt_one.trans_le s.Pone
  have hs : P ≤ √X := by
    rw [Real.sqrt_eq_rpow]
    exact s.high.trans (Real.rpow_le_rpow_of_exponent_le s.height (by linarith [s.margin]))
  obtain ⟨E,hE,hm⟩ := ht hQ s.stop hP hs
  have hc : P^2/(Q * X^b) ≤ P^3/X^(1+δ+b) := by
    rw [Real.rpow_add hX]
    field_simp
    simpa [mul_comm] using min_width s
  refine ⟨E,hE,hc,?_,fun h₁ h₂ ho => hr s.height (hm h₁ h₂ ho)⟩
  intro hp
  have hl : (E.card:ℝ) < 1 := by
    apply lt_of_le_of_lt (hE.trans hc)
    rw [div_lt_one (by positivity)]
    exact hp.trans_lt ((Real.rpow_one X).symm.trans_lt
      (Real.rpow_lt_rpow_of_exponent_lt hx (by linarith [s.margin])))
  have : E.card < 1 := by exact_mod_cast hl
  exact card_eq_zero.mp (by omega)

end
end PrimeVariance.Exceptions
