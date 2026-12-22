module

public import ProofNotes.ExactSigns
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The diagonal after exact exclusion of the small conductor factors -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.ConductorSieve
@[expose] public section

open Pairs BandOverlap
variable {q d e p n m i j : ℕ} {u s t v w : Finset ℕ}
variable {X Y Z R T C D H L B E M N a b c r ρ κ δ ε η : ℝ} {σ : Sign}

open Endpoints Mixed Unweighted
variable {x : ℝ} {a₁ a₂ z : ℕ → ℂ} {g h : ℕ → ℝ} {S : Finset ℕ}

open AtOne DirichletCharacter
variable {k : ℕ}

theorem enough_mass (H : ℝ) :
    ∀ᶠ Z : ℝ in atTop, ∀ {q : ℕ} [NeZero q],
      Z ≤ 2*q*Real.log Z → (q:ℝ) ≤ Z → q%4 ≠ 2 → ∀ σ, 0 < (family q σ).card →
        H ≤ (family q σ).card := by
  have hp : 0 < 16*(|H|+1) := by positivity
  filter_upwards [enough_characters,eventually_gt_atTop 1,
    (isLittleO_log_rpow_rpow_atTop 3 zero_lt_one).def (inv_pos.mpr hp)]
    with Z hh hz ht q hq hl hu h4 σ hm
  have hi := Real.log_pos hz
  have h₀ := zero_lt_one.trans hz
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hi.le _),
    Real.rpow_one,abs_of_pos h₀,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at ht
  rw [← div_eq_inv_mul,le_div_iff₀ hp] at ht
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 16*(Real.log Z)^3 by positivity)
  have he := hh hl hu h4 σ hm
  linarith only [ht,he,mul_le_mul_of_nonneg_left (le_abs_self H)
    (show (0:ℝ) ≤ (Real.log Z)^3 by positivity),pow_nonneg hi.le 3]

theorem top_cutoff (hk : 0 < κ) (hk' : κ ≤ 1) (hC : 0 < C) (hc : 2 < C*κ) :
    ∀ᶠ Z : ℝ in atTop, ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ Z → ∀ k,
      full 0 (top q k) ≤ C*Pairs.mass 0 (top q k) ((Real.log Z)^κ) := by
  filter_upwards [linear_cutoff hk hk' hC hc] with Z h q hq hu k
  let d := modulus (top q k)
  have hp := subprimes (primes_of q) (top_sub q k)
  have : NeZero d := ⟨(modulus_pos hp).ne'⟩
  have hd : (d:ℝ) ≤ Z :=
    (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos q) (divides (top_sub q k)))).trans hu
  have hi := h hd
  have he : d.primeFactors = top q k := Nat.primeFactors_prod hp
  rwa [total_full,he] at hi

theorem enough_bottom (hD : C < D) :
    ∃ k : ℕ, 2 ≤ k ∧ C < D*(1-1/(k:ℝ)) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 (D/(D-C)))
  obtain ⟨hl,hu⟩ := max_lt_iff.mp hk
  have hp := sub_pos.mpr hD
  have h₀ := zero_lt_one.trans hl
  refine ⟨k,by exact_mod_cast hl,?_⟩
  rw [div_lt_iff₀ hp] at hu
  field_simp
  linarith

theorem coefficient [NeZero q] (hk : 2 ≤ k) (hC : 0 < C)
    (hD : C < D*(1-1/(k:ℝ))) (hG : 0 ≤ M) (hg : full 0 (top q k) ≤ C*M)
    (hm : C/(D*(1-1/(k:ℝ))-C) ≤ (family q σ).card) :
    halfMass q * survival (cost q) (bottom q k) ≤ D*(family q σ).card*M := by
  have ht := bottom_probability q hk
  have hi := mul_le_mul_of_nonneg_left hg
    (Nat.cast_nonneg (α := ℝ) (primitive q).card)
  have he := (abs_le.mp (Fractional.sharp_parity_error q σ)).1
  have hw : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  have hh : 0 < 1-1/(k:ℝ) := sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith))
  rw [div_le_iff₀ (sub_pos.mpr hD)] at hm
  have h₀ : (primitive q).card*C ≤ 2*(family q σ).card*(D*(1-1/(k:ℝ))) := by
    linarith only [mul_le_mul_of_nonneg_right he hC.le,hm,hC]
  apply le_of_mul_le_mul_right _ hh
  rw [halfMass]
  linarith only [ht,hi,mul_le_mul_of_nonneg_right h₀ hG]

theorem uniform_coefficient (hk : 0 < κ) (hk' : κ ≤ 1) (hc : 2 < D*κ) :
    ∃ k : ℕ, ∀ᶠ Z : ℝ in atTop, ∀ {q : ℕ} [NeZero q],
      Z ≤ 2*q*Real.log Z → (q:ℝ) ≤ Z → q%4 ≠ 2 → ∀ σ, 0 < (family q σ).card →
        halfMass q * survival (cost q) (bottom q k) ≤
          D*(family q σ).card*Pairs.mass 0 (top q k) ((Real.log Z)^κ) := by
  obtain ⟨C,h₁,h₂⟩ := exists_between ((div_lt_iff₀ hk).mpr hc)
  have hC : 0 < C := lt_trans (by positivity) h₁
  obtain ⟨k,hk₀,he⟩ := enough_bottom h₂
  refine ⟨k,?_⟩
  filter_upwards [top_cutoff hk hk' hC ((div_lt_iff₀ hk).mp h₁),
    enough_mass (C/(D*(1-1/(k:ℝ))-C)),Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (1:ℝ))] with Z hh hm hl q hq hu hv h4 σ hs
  have hp := subprimes (primes_of q) (top_sub q k)
  exact coefficient hk₀ hC he (zero_le_one.trans (mass_one 0 hp (Real.one_le_rpow hl hk.le)))
    (hh hv k) (hm hu hv h4 σ hs)

end
end PrimeVariance.ConductorSieve
