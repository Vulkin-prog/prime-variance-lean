module

public import ProofNotes.CountingPairing
public import ProofNotes.CountingPowers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Stability of the lower bound under a uniform square-root perturbation

The denominator may be larger than the family. For the variance at a
fixed modulus, it is the full totient but the principal character is absent. -/

open Finset Filter ArithmeticFunction
open scoped Real SchwartzMap Classical ComplexConjugate Topology
noncomputable section
namespace PrimeVariance.Unweighted
@[expose] public section

open Mixed Vaughan

variable {X U D δ ε η : ℝ} {q : ℕ} {σ : Sign}

variable {ι : Type*} {F : Finset ι} {a b : ι → ℂ} {C : ℝ}

/-- Mean square with an explicit normalization. -/
def mass (F : Finset ι) (D : ℝ) (a : ι → ℂ) := (∑ i ∈ F, ‖a i‖^2)/D

theorem lower_square {x y : ℂ} (hx : 0 ≤ X) (hη : 0 < η) (h : ‖x - y‖ ≤ C * √X) :
    (1-η) * ‖x‖^2 ≤ ‖y‖^2 + C^2/η * X := by
  have ht := norm_le_norm_add_norm_sub y x
  rw [norm_sub_rev] at ht
  have h₁ : ‖x‖ ≤ ‖y‖ + C * √X := ht.trans (add_le_add le_rfl h)
  have h₂ : ‖x‖^2 - 2*‖x‖*(C*√X) ≤ ‖y‖^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left h₁ (norm_nonneg x),sq_nonneg (‖x‖-‖y‖)]
  have h₃ : 2*‖x‖*(C*√X) - η*‖x‖^2 ≤ C^2/η * X := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hη]
    have hm : (C*√X)^2 = C^2*X := by rw [mul_pow,Real.sq_sqrt hx]
    nlinarith only [hm,sq_nonneg (C*√X - η*‖x‖)]
  linarith

theorem lower_mass (hx : 0 ≤ X) (hη : 0 < η) (hd : (F.card:ℝ) ≤ D)
    (h : ∀ i ∈ F, ‖a i - b i‖ ≤ C * √X) :
    (1-η) * mass F D a ≤ mass F D b + C^2/η * X := by
  have hh : 0 ≤ D := le_trans (by positivity) hd
  rcases hh.eq_or_lt with hz|hz
  · rw [← hz,mass,mass,div_zero,div_zero,mul_zero,zero_add]
    positivity
  rw [mass,mass,← mul_div_assoc,div_le_iff₀ hz,add_mul,div_mul_cancel₀ _ hz.ne',mul_sum]
  have h₁ := sum_le_sum (s := F) (fun i hi => lower_square hx hη (h i hi))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h₁
  refine h₁.trans (add_le_add le_rfl ?_)
  rw [mul_comm _ D]
  exact mul_le_mul_of_nonneg_right hd (by positivity)

theorem mass_stability (C : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {U D : ℝ}, U ≤ Real.log X →
    ∀ {ι : Type*} {F : Finset ι} {a b : ι → ℂ}, (F.card:ℝ) ≤ D →
      (∀ i ∈ F, ‖a i - b i‖ ≤ C * √X) →
      X*(U - ε/2*Real.log X) ≤ mass F D a → X*(U - ε*Real.log X) ≤ mass F D b := by
  let η := min (ε/4) 1
  have hη : 0 < η := by unfold η; positivity
  have h₁ : η ≤ 1 := min_le_right _ _
  have h₂ : η ≤ ε/4 := min_le_left _ _
  filter_upwards [eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((C^2/η)/(ε/4)))]
    with X hx hl U D hu ι F a b hd h ht
  have hp := zero_lt_one.trans hx
  have hl' := Real.log_pos hx
  have hh : C^2/η ≤ Real.log X * (ε/4) := (div_le_iff₀ (by positivity)).mp hl
  have h₃ := (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr h₁)).trans (lower_mass hp.le hη hd h)
  have h₄ : η * (U-ε/2 * Real.log X) ≤ ε/4 * Real.log X :=
    mul_le_mul_of_nonneg_left (show U-ε/2*Real.log X ≤ Real.log X by
      exact (sub_le_self _ (by positivity)).trans hu) hη.le |>.trans
      (mul_le_mul_of_nonneg_right h₂ hl'.le)
  linarith only [h₃,mul_le_mul_of_nonneg_right hh hp.le,mul_le_mul_of_nonneg_right h₄ hp.le]

theorem card_nonprincipal (q : ℕ) [NeZero q] :
    (((univ : Finset (DC q)).erase 1).card:ℝ) ≤ q.totient := by
  have hh : (univ : Finset (DC q)).card = q.totient := by
    rw [← DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q, Nat.card_eq_fintype_card]
    exact card_univ
  exact_mod_cast (card_le_card (erase_subset 1 (univ : Finset (DC q)))).trans_eq hh

theorem scaled_mass (X : ℝ) (F : Finset (DC q)) (D : ℝ) :
    mass F D (fun χ => (Real.log X:ℂ) * twist (primes X) ones χ) =
      (Real.log X)^2 * mass F D (twist (primes X) ones) := by
  simp only [mass,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    ← mul_sum,mul_div_assoc]

/-- Divide by the logarithmic weights before returning to the counts. -/
theorem remove_scale (hx : 1 < X)
    (h : X*(U - ε*Real.log X) ≤ (Real.log X)^2*D) :
    X/Real.log X * (U/Real.log X - ε) ≤ D := by
  have hl := Real.log_pos hx
  rw [← mul_le_mul_iff_right₀ (sq_pos_of_pos hl)]
  refine le_trans (le_of_eq ?_) h
  field_simp

/-- At each parity, both the logarithmic prime weights and the prime
counts obey the claimed lower bound. -/
theorem prime_families (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {U : ℝ}, Admissible q X X U δ → q%4 ≠ 2 → ∀ σ,
      X*(width q X U - ε * Real.log X) ≤
        mean q σ (fun χ => ‖twist (primes X) logWeight χ‖^2) ∧
      X/Real.log X * (width q X U/Real.log X - ε) ≤
        mean q σ (fun χ => ‖twist (primes X) ones χ‖^2) := by
  obtain ⟨C,_,hb⟩ := uniform_errors
  filter_upwards [mass_stability C he,eventually_gt_atTop (1:ℝ),
    Vaughan.initial_lower le_rfl (by norm_num) one_bv hd (half_pos he),
    clipped_lower hd (half_pos he)] with X hs hx h₁ h₂ q U g h4 σ
  have h₃ := h₁ g h4 σ
  have h₄ := h₂ g h4 σ
  simp only [one_energy,one_mul,one_prime] at h₃ h₄
  have ht := hs g.width_le (F := family q σ) le_rfl (fun χ _ => (hb hx χ).1) h₃
  have hc := hs g.width_le (F := family q σ) le_rfl (fun χ _ => (hb hx χ).2) h₄
  rw [scaled_mass] at hc
  exact ⟨ht,remove_scale hx hc⟩

theorem prime_variances (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q] {U : ℝ}, Admissible q X X U δ →
      X*(width q X U - ε * Real.log X) ≤ variance q (primes X) logWeight ∧
      X/Real.log X * (width q X U/Real.log X - ε) ≤ variance q (primes X) ones := by
  obtain ⟨C,_,hb⟩ := uniform_errors
  filter_upwards [mass_stability C he,eventually_gt_atTop (1:ℝ),
    Vaughan.lifted le_rfl (by norm_num) one_bv hd (half_pos he),
    clipped_lifted hd (half_pos he)] with X hs hx h₁ h₂ q hq U g
  have h₃ := h₁ g
  simp only [one_energy,one_mul,liftedMass,one_prime] at h₃
  have ht := hs g.width_le (card_nonprincipal q) (fun χ _ => (hb hx χ).1) h₃
  have hc := hs g.width_le (card_nonprincipal q) (fun χ _ => (hb hx χ).2) (h₂ g)
  rw [scaled_mass] at hc
  rw [parseval,parseval]
  exact ⟨ht,remove_scale hx hc⟩

end
end PrimeVariance.Unweighted
