module

public import ProofNotes.SignAgreement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The limiting four-thirds coefficient near the upper endpoint -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.AtOne
@[expose] public section

open Mixed Fractional Unweighted
variable {q d k n : ℕ} {σ : Sign} {X Y K H T R L C M D E b c a u v t y Z ρ η δ ε κ : ℝ}
variable {f : ℝ → ℂ}

open Endpoints
variable {F : Finset (DC q)} {G : Sums}

def eitherSign (q : ℕ) (F : Finset (DC q)) (M : ℝ) : Prop :=
  ∃ σ, (F = part q σ ∧ M = halfMass q) ∨ (F = family q σ ∧ M = F.card ∧ q%4 ≠ 2)

theorem selection.weaken (hF : selection q X ρ F M) : eitherSign q F M := by
  obtain ⟨σ,h|⟨hf,hm,h4,_⟩⟩ := hF
  · exact ⟨σ,Or.inl h⟩
  · exact ⟨σ,Or.inr ⟨hf,hm,h4⟩⟩

theorem fourthirds_sign (hg : partLower 2 G E) (hv : primitiveLower 2 G E)
    (hd : 0 < δ) (hb : 0 < b) (hb' : b < √(3*δ/4)/factorialRoot 2 * √E) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q], X^((2:ℝ)/3+δ) ≤ (q:ℝ) → (q:ℝ) ≤ X →
      ∀ {F : Finset (DC q)} {M}, eitherSign q F M →
        M*(b*normalizer X)^((4:ℝ)/3) ≤ ∑ χ ∈ F, ‖G X q χ‖^((4:ℝ)/3) := by
  let ε := √(3*δ/4)/factorialRoot 2 * √E - b
  have he : 0 < ε := sub_pos.mpr hb'
  have hf := factorialRoot_pos 2
  filter_upwards [hg (3*δ/4) ε (by positivity) he,hv (3*δ/4) ε (by positivity) he,
    eventually_gt_atTop 1] with X ht hu hx q hq hl hq' F M hF
  have hh := height_two hx hl
  have hp := normalizer_pos hx
  have hs : b*normalizer X ≤ √(X * Real.log X) * (factor 2 q X E - ε) := by
    rw [mul_comm b]
    apply mul_le_mul_of_nonneg_left _ hp.le
    have hc := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hh) hf.le) (Real.sqrt_nonneg E)
    unfold factor ε
    linarith
  rw [← exponent_two]
  obtain ⟨σ,⟨rfl,rfl⟩|⟨rfl,rfl,h4⟩⟩ := hF
  · exact part_sum (by decide : 0 < 2) (by positivity) (hs.trans (ht hq' hh σ))
  · exact family_sum (by decide : 0 < 2) (by positivity) (hs.trans (hu hq' h4 hh σ))

/-- The endpoint coefficient, whose fourth power is 1/32. -/
def limit := (1:ℝ)/(2*factorialRoot 2)

theorem limit_pos : 0 < limit := by
  have := factorialRoot_pos 2
  unfold limit
  positivity

theorem limit_four : limit^4 = 1/32 := by
  have h : factorialRoot 2 ^ 4 = 2 := by
    simpa [Nat.factorial] using factorialRoot_pow (by decide : 0 < 2)
  rw [limit,div_pow,mul_pow,h]
  norm_num

theorem limit_criterion (hc : 32*b^4 < 1) : b < limit := by
  by_contra! h
  linarith [pow_le_pow_left₀ limit_pos.le h 4, limit_four]

theorem narrow_log (hd : 0 < ρ) (hs : δ < 1/3) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ}, X ≤ q*(Real.log X)^(1-ρ) → X^((2:ℝ)/3+δ) ≤ (q:ℝ) := by
  have hh : 0 < 1/3 - δ := sub_pos.mpr hs
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_gt_atTop (1:ℝ),(isLittleO_log_rpow_atTop hh).eventuallyLE] with X hl hx he q hq
  have hp := zero_lt_one.trans hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx.le),
    abs_of_nonneg (Real.rpow_nonneg hp.le _)] at he
  have hu := (Real.rpow_le_rpow_of_exponent_le hl (by linarith : 1-ρ ≤ 1)).trans_eq
    (Real.rpow_one _)
  apply le_of_mul_le_mul_right _ (show 0 < X^(1/3-δ) by positivity)
  rw [← Real.rpow_add hp,show 2/3+δ+(1/3-δ) = 1 by ring,Real.rpow_one]
  exact hq.trans (mul_le_mul_of_nonneg_left (hu.trans he) (by positivity))

theorem enough (hd : 0 < ρ) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ}, X ≤ q*(Real.log X)^(1-ρ) → 2 < q := by
  filter_upwards [narrow_log hd (by norm_num : (0:ℝ) < 1/3),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3+0)).eventually (eventually_gt_atTop (2:ℝ))]
    with X ht hu q hl
  exact_mod_cast hu.trans_le (ht hl)

theorem slope (hb : 0 < b) (hb' : b < limit) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/3 ∧ b < √(3*δ/4)/factorialRoot 2 := by
  obtain ⟨a,ha,ha'⟩ := exists_between hb'
  have ha₀ := hb.trans ha
  have hp := factorialRoot_pos 2
  rw [limit,lt_div_iff₀ (by positivity)] at ha'
  have hx : a*factorialRoot 2 < 1/2 := by linarith
  refine ⟨4/3*(a*factorialRoot 2)^2,by positivity,?_,?_⟩
  · have := pow_lt_pow_left₀ hx (by positivity) (by decide : 2 ≠ 0)
    linarith
  · rw [show 3*(4/3*(a*factorialRoot 2)^2)/4 = (a*factorialRoot 2)^2 by ring,
      Real.sqrt_sq (by positivity),mul_div_cancel_right₀ _ hp.ne']
    exact ha

theorem fourthirds_top (hg : partLower 2 G E) (hv : primitiveLower 2 G E) (he : 0 < E)
    (hd : 0 < ρ) (hb : 0 < b) (hb' : b < limit) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q], X ≤ q*(Real.log X)^(1-ρ) → (q:ℝ) ≤ X →
      ∀ {F : Finset (DC q)} {M}, eitherSign q F M →
        M*(b*√E*normalizer X)^((4:ℝ)/3) ≤ ∑ χ ∈ F, ‖G X q χ‖^((4:ℝ)/3) := by
  obtain ⟨δ,hδ,hu,hs⟩ := slope hb hb'
  filter_upwards [narrow_log hd hu,fourthirds_sign hg hv hδ (by positivity : 0 < b*√E)
    (mul_lt_mul_of_pos_right hs (by positivity))] with X ht hh q hq hl hq'
  exact hh (ht hl) hq'

end
end PrimeVariance.AtOne
