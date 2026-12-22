module

public import ProofNotes.FactorBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # How often the primitive comparison can lose a logarithmic power -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.Endpoints
@[expose] public section

open Pairs Unweighted Mixed BandOverlap

variable {x X Y Z C A D ε δ : ℝ} {S T : Finset ℕ} {d h n m p q : ℕ}
variable {g : ℕ → ℕ} {w : ℕ → ℝ} {c : ℕ → ℂ}

variable {a b β z ρ γ : ℝ} {f : ℝ → ℂ}

/-- The large-deviation exponent from the moment of 2^ω(q). -/
def rate (β : ℝ) :=
  let z := β/Real.log 2
  z*Real.log z - z + 1

theorem rate_positive (hb : Real.log 2 < β) : 0 < rate β := by
  let z := β/Real.log 2
  have ht := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hz : 1 < z := (one_lt_div ht).mpr hb
  have hz' := zero_lt_one.trans hz
  have hi := Real.log_lt_sub_one_of_pos (inv_pos.mpr hz') (inv_ne_one.mpr hz.ne')
  rw [Real.log_inv] at hi
  have hh := mul_lt_mul_of_pos_left hi hz'
  rw [mul_sub,mul_inv_cancel₀ hz'.ne',mul_one] at hh
  change 0 < z*Real.log z - z + 1
  linarith

theorem moment_exponent (hb : Real.log 2 < β) :
    ∃ a : ℝ, 0 < a ∧ rate β = β*a-((2:ℝ)^a-1) := by
  let z := β/Real.log 2
  let a := Real.log z/Real.log 2
  have ht := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hz : 1 < z := (one_lt_div ht).mpr hb
  have hz' := zero_lt_one.trans hz
  refine ⟨a,div_pos (Real.log_pos hz) ht,?_⟩
  have he : (2:ℝ)^a = z := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    unfold a
    rw [mul_div_cancel₀ _ ht.ne',Real.exp_log hz']
  rw [he]
  change z*Real.log z-z+1 = _
  have hh : β*a = z*Real.log z := by unfold a z; ring
  linarith

def exceptional (X β : ℝ) :=
  {q ∈ initial X | (Real.log X)^β < multiplicity q}

theorem exceptional_count (hb : Real.log 2 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ((exceptional X β).card:ℝ) ≤ C*X/(Real.log X)^rate β := by
  obtain ⟨a,ha,he⟩ := moment_exponent hb
  obtain ⟨C,hC,h⟩ := powered_moment ha
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with X ht hx
  have hl := Real.log_pos hx
  have hi : ((exceptional X β).card:ℝ) * (Real.log X)^(β*a) ≤
      C*X*(Real.log X)^((2:ℝ)^a-1) := by
    rw [Real.rpow_mul hl.le,← nsmul_eq_mul,← sum_const]
    apply le_trans _ ht
    apply le_trans (b := ∑ q ∈ exceptional X β, multiplicity q ^ a)
    · exact sum_le_sum fun q hq => Real.rpow_le_rpow
        (by positivity) (mem_filter.mp hq).2.le ha.le
    · refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ => ?_
      exact Real.rpow_nonneg (zero_le_one.trans (multiplicity_ge n)) _
  rw [he,Real.rpow_sub hl]
  field_simp
  exact hi

/-- A single set E(Z) has the claimed relative size even after cutting
the upper endpoint back to U, anywhere in the range [√Z,Z]. -/
theorem local_count (hb : Real.log 2 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in atTop, ∀ {U : ℝ}, √Z ≤ U → U ≤ Z →
      ((exceptional Z β ∩ initial U).card:ℝ) ≤ C*U/(Real.log Z)^rate β := by
  obtain ⟨C,hC,h⟩ := exceptional_count hb
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  have hr := rate_positive hb
  have ht := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨C*2^rate β,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),
    Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop M)]
    with Z hz hk U hl hu
  have hp := zero_lt_one.trans hz
  have hU : 1 < U := (by simpa only [Real.sqrt_one] using
    (Real.sqrt_lt_sqrt zero_le_one hz).trans_le hl : 1 < U)
  have he := zero_lt_one.trans hU
  have h₁ := Real.log_pos hU
  have h₂ := Real.log_pos hz
  have hs : exceptional Z β ∩ initial U ⊆ exceptional U β := by
    intro q hq
    obtain ⟨hq,hq'⟩ := mem_inter.mp hq
    exact mem_filter.mpr ⟨hq',(Real.rpow_le_rpow h₁.le
      (Real.log_le_log he hu) (ht.trans hb).le).trans_lt (mem_filter.mp hq).2⟩
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  apply (hM U (hk.trans hl)).trans
  have hm := Real.log_le_log (Real.sqrt_pos.mpr hp) hl
  rw [Real.log_sqrt hp.le] at hm
  have hg := Real.rpow_le_rpow h₂.le (show Real.log Z ≤ 2*Real.log U by linarith) hr.le
  rw [Real.mul_rpow (by norm_num) h₁.le] at hg
  field_simp
  rwa [mul_comm _ ((2:ℝ)^rate β)]

theorem on_subset (hz : 1 < Z) (hl : Z ≤ q*(Real.log Z)^γ) (hu : (q:ℝ) ≤ Z)
    (hq : 0 < q) (ho : q ∉ exceptional Z β) :
    Z*multiplicity q ≤ q*(Real.log Z)^(1-(1-β-γ)) := by
  have hp := zero_lt_one.trans hz
  have ht := Real.log_pos hz
  have he (h : (Real.log Z)^β < multiplicity q) : False :=
    ho (mem_filter.mpr ⟨(in_initial hp.le _).mpr ⟨hq,hu⟩,h⟩)
  have hh := le_of_not_gt he
  rw [show 1-(1-β-γ) = γ+β by ring,Real.rpow_add ht,← mul_assoc]
  exact mul_le_mul hl hh (zero_le_one.trans (multiplicity_ge q)) (by positivity)

/-- Asymptotic formula off an explicit set, for either primitive parity.
The same list works for all origins and all permitted choices of prime weights. -/
def outside (f : ℝ → ℂ) (x Z γ β ε : ℝ) :=
  ∀ {w : ℕ → ℝ}, PrimeWeights x Z w →
    ∀ q : ℕ, ∀ [NeZero q], Z/(Real.log Z)^γ ≤ (q:ℝ) → (q:ℝ) ≤ Z →
      let F := evalSum (interval x Z) (modulate w (sample f x Z)) (q := q)
      let H := Z*Real.log (x+Z)
      |liftedMass q F - H*energyOn 1 f| ≤ ε*H ∧
      (q ∉ exceptional Z β → q%4 ≠ 2 → ∀ σ,
        |mean q σ (fun χ => ‖F χ‖^2) - H*energyOn 1 f| ≤ ε*H)

theorem on_range (hb : Real.log 2 < β)
    (hz : 1 ≤ Real.log Z) (hz' : 1 < Z) (h : agreement f x Z (1-β-γ) ε) :
    outside f x Z γ β ε := by
  intro w hw q hq hl hu
  have hp := Real.log_pos hz'
  have hl' := (div_le_iff₀ (by positivity)).mp hl
  have hh := Real.rpow_le_rpow_of_exponent_le hz
    (by linarith [Real.log_pos (by norm_num : (1:ℝ) < 2)] : γ ≤ 1-(1-β-γ))
  obtain ⟨hc,hm⟩ := h hw q hu
  exact ⟨hc (hl'.trans (mul_le_mul_of_nonneg_left hh (by positivity))),fun ho =>
    hm (on_subset hz' hl' hu (NeZero.pos _) ho)⟩

theorem initial_outside (hf : BoundedVariationOn f (Set.Icc 0 1))
    (hb : Real.log 2 < β) (hg : β+γ < 1) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, outside f 0 X γ β ε := by
  have hr : 0 < 1-β-γ := by linarith
  filter_upwards [first_asymptotic hf hr he,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))]
    with X h hx hl w hw
  exact on_range hb hl hx h hw

theorem translated_outside (h : squareRootMass) (hf : BoundedVariationOn f (Set.Icc 0 1))
    (hd : 0 < δ) (hb : Real.log 2 < β) (hg : β+γ < 1) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {x Z : ℝ}, 0 ≤ x → x+Z ≤ 2*X →
      X^(1/2+δ) ≤ Z → outside f x Z γ β ε := by
  have hr : 0 < 1-β-γ := by linarith
  have ht := tendsto_rpow_atTop (by positivity : 0 < 1/2+δ)
  filter_upwards [moving_asymptotic h hf hd hr he,ht.eventually (eventually_gt_atTop (1:ℝ)),
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (1:ℝ))]
    with X hh hx hl x Z hs hu hz w hw
  have hz' := hx.trans_le hz
  have ht' := hl.trans (Real.log_le_log (zero_lt_one.trans hx) hz)
  exact on_range hb ht' hz' (hh hs hu hz) hw

end
end PrimeVariance.Endpoints
