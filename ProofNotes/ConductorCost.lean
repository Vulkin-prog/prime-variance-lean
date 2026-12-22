module

public import ProofNotes.PrimitiveFraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Logarithmic ranges for the class and primitive estimates -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.Endpoints
@[expose] public section

open Pairs Unweighted Mixed BandOverlap

variable {x X Y Z C A D ε δ : ℝ} {S T : Finset ℕ} {d h n m p q : ℕ}
variable {g : ℕ → ℕ} {w : ℕ → ℝ} {c : ℕ → ℂ}

variable {f : ℝ → ℂ} {ρ : ℝ} {σ : Sign}

theorem large_moduli (hd : 0 < ρ) :
    ∀ᶠ Z : ℝ in atTop, ∀ {q : ℕ}, Z ≤ q*(Real.log Z)^(1-ρ) → q%4 ≠ 2 →
      ∀ σ, 0 < (family q σ).card := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp eventually_family_lower
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_gt_atTop (1:ℝ),Pairs.log_cost (show 0 < (1:ℝ)/(N+1) by positivity)]
    with Z hl hz hk q hq h4 σ
  have hp := zero_lt_one.trans hz
  have hi := (Real.rpow_le_rpow_of_exponent_le hl (by linarith : 1-ρ ≤ 1)).trans_eq
    (Real.rpow_one _)
  have he := hq.trans (mul_le_mul_of_nonneg_left (hi.trans hk) (by positivity))
  have hm : (N:ℝ)+1 ≤ q := by
    field_simp at he
    exact he
  exact (hN q (by exact_mod_cast (show (N:ℝ) ≤ q by linarith)) h4 σ).1

theorem log_cost (hd : 0 < ρ) (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, 1 + Real.log L ≤ ε * L^ρ := by
  filter_upwards [eventually_ge_atTop (1:ℝ),(isLittleO_log_rpow_atTop hd).def (half_pos he),
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop (1/(ε/2)))]
    with L hl hh hi
  rw [Real.norm_eq_abs, Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hl),
    abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hl) _)] at hh
  linarith [(div_le_iff₀ (half_pos he)).mp hi]

def multiplicity (q : ℕ) := (2:ℝ)^q.primeFactors.card

theorem multiplicity_ge (q : ℕ) : 1 ≤ multiplicity q := one_le_pow₀ (by norm_num)

/-- A sufficient condition for the primitive error to be small. -/
theorem parity_cost (hd : 0 < ρ) (he : 0 < ε) :
    ∀ᶠ Z : ℝ in atTop, ∀ {q : ℕ} [NeZero q],
      Z*multiplicity q ≤ q*(Real.log Z)^(1-ρ) → (q:ℝ) ≤ Z → q%4 ≠ 2 →
      ∀ σ, 0 < (family q σ).card ∧
        Z * (multiplicity q*(1+Real.log (Real.log Z))) / (family q σ).card ≤ ε*Real.log Z := by
  let a := ρ/3
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [large_moduli hd,totient_saving ha zero_lt_one,
    Real.tendsto_log_atTop.eventually (log_cost ha (by positivity : 0 < ε/8)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),eventually_gt_atTop (1:ℝ)]
    with Z ht hi hl hL hz q hq hs hu h4 σ
  have hp := zero_lt_one.trans hz
  have hσ := ht ((le_mul_of_one_le_right hp.le (multiplicity_ge q)).trans hs) h4 σ
  have hσ' : (0:ℝ) < (family q σ).card := Nat.cast_pos.mpr hσ
  have h₁ := hi hu
  rw [one_mul] at h₁
  have h₂ := (parity_size h4 hσ).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 2) (by norm_num))
      (by positivity))
  have h₃ := Real.log_pos hz
  have h₄ := Real.log_nonneg hL
  refine ⟨hσ,?_⟩
  rw [div_le_iff₀ hσ',← mul_assoc]
  calc
    _ ≤ 8*((Real.log Z)^a)^2 * (family q σ).card * (Real.log Z)^(1-ρ) *
          (ε/8 * (Real.log Z)^a) :=
      mul_le_mul (hs.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))) hl
        (by positivity) (by positivity)
    _ = _ := by
      have hh : ((Real.log Z)^a)^2 * (Real.log Z)^(1-ρ) * (Real.log Z)^a = Real.log Z := by
        rw [sq,← Real.rpow_add h₃,← Real.rpow_add h₃,← Real.rpow_add h₃,
          show a+a+(1-ρ)+a = 1 by unfold a; ring,Real.rpow_one]
      linarith only [congrArg (fun t => ε*t*(family q σ).card) hh]

def agreement (f : ℝ → ℂ) (x Z ρ ε : ℝ) :=
  ∀ {w : ℕ → ℝ}, PrimeWeights x Z w →
    ∀ q : ℕ, ∀ [NeZero q], (q:ℝ) ≤ Z →
      let F := evalSum (interval x Z) (modulate w (sample f x Z)) (q := q)
      let H := Z*Real.log (x+Z)
      (Z ≤ q*(Real.log Z)^(1-ρ) → |liftedMass q F - H*energyOn 1 f| ≤ ε*H) ∧
      (Z*multiplicity q ≤ q*(Real.log Z)^(1-ρ) → q%4 ≠ 2 → ∀ σ,
        |mean q σ (fun χ => ‖F χ‖^2) - H*energyOn 1 f| ≤ ε*H)

theorem at_top (hc : 0 < C) (hd : 0 < ρ) (he : 0 < ε) :
    ∀ᶠ Z : ℝ in atTop, ∀ {x : ℝ} {f : ℝ → ℂ}, 0 ≤ x →
      estimate f x Z C (ε/2) → agreement f x Z ρ ε := by
  let η := ε/2/C
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [centre_saving hd hη,parity_cost hd hη,eventually_gt_atTop (1:ℝ)]
    with Z hu hp hz x f hx H w hw q hq hq'
  have hn := zero_lt_one.trans hz
  have hl := Real.log_le_log hn (show Z ≤ x+Z by linarith)
  have heq : C * η = ε/2 := by unfold η; field_simp
  have hh : C*Z*(η*Real.log Z) ≤ ε/2*(Z*Real.log (x+Z)) := by
    calc
      _ = ε/2*(Z*Real.log Z) := by rw [← heq]; ring
      _ ≤ _ := by gcongr
  obtain ⟨hb,hf⟩ := H hw q hq'
  dsimp only
  constructor
  · intro h
    apply hb.trans
    have hg : C*Z^2/q.totient ≤ ε/2*(Z*Real.log (x+Z)) := by
      rw [show C*Z^2/q.totient = C*Z*(Z/q.totient) by ring]
      exact (mul_le_mul_of_nonneg_left (hu h hq') (by positivity)).trans hh
    linarith
  · intro h h4 σ
    obtain ⟨hs,ht⟩ := hp h hq' h4 σ
    apply (hf σ hs).trans
    have hg := (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ C*Z)).trans hh
    rw [← mul_div_assoc,← mul_assoc,mul_assoc C Z Z,← pow_two] at hg
    unfold multiplicity at hg
    linarith

theorem first_asymptotic (hf : BoundedVariationOn f (Set.Icc 0 1)) (hd : 0 < ρ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, agreement f 0 X ρ ε := by
  obtain ⟨C,hC,h⟩ := first_window hf
  filter_upwards [h (half_pos he),at_top hC hd he] with X ht ha
  intro w hw
  exact ha le_rfl ht hw

theorem interval_asymptotic (h : Height.ShortPNT) (hf : BoundedVariationOn f (Set.Icc 0 1))
    (hδ : 0 < δ) (hd : 0 < ρ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {Z : ℝ}, X^(3/5+δ) ≤ Z → Z ≤ X → agreement f X Z ρ ε := by
  obtain ⟨C,hC,hg⟩ := original_window h hf
  obtain ⟨M,hM⟩ := eventually_atTop.mp (at_top hC hd he)
  filter_upwards [hg hδ (half_pos he),eventually_ge_atTop (0:ℝ),
    (tendsto_rpow_atTop (by positivity : (0:ℝ) < 3/5+δ)).eventually (eventually_ge_atTop M)]
    with X ht hx hk Z hl hu
  intro w hw
  exact hM Z (hk.trans hl) hx (ht hl hu) hw

theorem moving_asymptotic (h : squareRootMass) (hf : BoundedVariationOn f (Set.Icc 0 1))
    (hδ : 0 < δ) (hd : 0 < ρ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {x Z : ℝ}, 0 ≤ x → x+Z ≤ 2*X →
      X^(1/2+δ) ≤ Z → agreement f x Z ρ ε := by
  obtain ⟨C,hC,hg⟩ := all_windows h hf
  obtain ⟨M,hM⟩ := eventually_atTop.mp (at_top hC hd he)
  filter_upwards [hg hδ (half_pos he),
    (tendsto_rpow_atTop (by positivity : (0:ℝ) < 1/2+δ)).eventually (eventually_ge_atTop M)]
    with X ht hk x Z hx hu hl
  intro w hw
  exact hM Z (hk.trans hl) hx (ht hx hu hl) hw

end
end PrimeVariance.Endpoints
