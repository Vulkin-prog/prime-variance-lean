module

public import ProofNotes.CountBlock
public import ProofNotes.WindowResults
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Nonprincipal characters of each parity, separated by conductor -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.AtOne
@[expose] public section

open Mixed Fractional Unweighted
variable {q d k n : ℕ} {σ : Sign} {X Y K H T R L C M D E b c a u v t y Z ρ η δ ε κ : ℝ}
variable {f : ℝ → ℂ}

open DirichletCharacter

/-- All characters of the prescribed sign, including the principal
character in the even case. -/
def allSigns (q : ℕ) (σ : Sign) :=
  Finset.univ.filter (fun χ : DC q => χ (-1) = σ.val)

/-- Characters used in the parity components of the empirical variance. -/
def part (q : ℕ) (σ : Sign) := (allSigns q σ).erase 1

def halfMass (q : ℕ) : ℝ := q.totient / (2:ℝ)

theorem half_pos' (q : ℕ) [NeZero q] : 0 < halfMass q := half_pos (totient_pos _)

theorem all_card (q : ℕ) [NeZero q] (hq : 2 < q) (σ : Sign) :
    ((allSigns q σ).card:ℝ) = halfMass q := by
  let _ : Fact (2 < q) := ⟨hq⟩
  have hh : ∑ χ : DC q, χ (-1) = 0 := by
    rw [sum_characters_eq ℂ,ite_eq_right ZMod.neg_one_ne_one]
  have hc : Fintype.card (DC q) = q.totient := by
    rw [← Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity]
  apply Complex.ofReal_injective
  rw [halfMass]
  push_cast
  calc
    _ = ∑ χ ∈ allSigns q σ, (1:ℂ) := by simp
    _ = _ := by
      rw [allSigns,sum_filter]
      simp only [parity_weight,← sum_div,sum_add_distrib,← mul_sum,hh,mul_zero,
        add_zero,sum_const,card_univ,hc,nsmul_eq_mul,mul_one]

theorem part_subset (q : ℕ) (σ : Sign) : part q σ ⊆ (Finset.univ : Finset (DC q)).erase 1 :=
  fun _ hχ => mem_erase.mpr ⟨(mem_erase.mp hχ).1,mem_univ _⟩

theorem part_card (q : ℕ) [NeZero q] (hq : 2 < q) (σ : Sign) :
    ((part q σ).card:ℝ) ≤ halfMass q := by
  rw [← all_card q hq σ]
  exact Nat.cast_le.mpr (card_le_card (erase_subset _ _))

theorem lift_sign (hd : d ∣ q) (χ : DC d) :
    changeLevel hd χ (-1) = χ (-1) := by
  have ht := changeLevel_eq_cast_of_dvd χ hd (-1)
  rw [Units.val_neg,Units.val_one,← ZMod.castHom_apply (h := hd) (-1),
    map_neg (ZMod.castHom hd (ZMod d)),map_one (ZMod.castHom hd (ZMod d))] at ht
  exact ht

theorem total_signs (q : ℕ) [NeZero q] (hq : 2 < q) (σ : Sign) :
    ∑ d ∈ q.divisors, ((family d σ).card:ℝ) = halfMass q := by
  let g (n : ℕ) (χ : DC n) : ℝ := if χ (-1) = σ.val then 1 else 0
  have ht := sum_conductors (q := q) (g q) g
    (by intro d hd ψ _; simp only [g,lift_sign hd])
  rw [← all_card q hq σ]
  have hc {n : ℕ} (S : Finset (DC n)) :
      ∑ χ ∈ S, g n χ = ((S.filter (fun χ => χ (-1) = σ.val)).card:ℝ) := by
    rw [← show ∑ _χ ∈ S.filter (fun χ => χ (-1) = σ.val), (1:ℝ) =
      ((S.filter (fun χ => χ (-1) = σ.val)).card:ℝ) by simp,sum_filter]
  simpa only [hc, family, allSigns] using ht.symm

theorem sign_piece (q d : ℕ) [NeZero q] (hd : d ∣ q) (hl : 1 < d)
    (σ : Sign) (g : DC q → ℝ) :
    ∑ χ ∈ part q σ with χ.conductor = d, g χ =
      ∑ ψ ∈ family d σ, g (changeLevel hd ψ) := by
  let G (χ : DC q) := if χ ∈ part q σ then g χ else 0
  have he : ∑ χ ∈ part q σ with χ.conductor = d, g χ =
      ∑ χ : DC q with χ.conductor = d, G χ := by
    rw [show (∑ χ : DC q with χ.conductor = d, G χ) =
      ∑ χ ∈ (Finset.univ.filter (fun χ : DC q => χ.conductor = d))
        with χ ∈ part q σ, g χ from (sum_filter _ _).symm,filter_filter]
    congr 1
    ext χ
    simp [and_comm]
  rw [he,sum_conductor hd,family,sum_filter]
  refine sum_congr rfl fun ψ hψ => ?_
  have hψ' : changeLevel hd ψ ≠ 1 := by
    intro he'
    have hh := (ψ.conductor_changeLevel hd).trans ((mem_primitive ψ).mp hψ)
    rw [he',conductor_one] at hh
    exact hl.ne hh
  simp only [G,part,mem_erase,hψ',ne_eq,not_false_eq_true,allSigns,mem_filter,mem_univ,
    true_and,lift_sign hd]

theorem signed_sum [NeZero q] (σ : Sign) (g : DC q → ℝ) :
    ∑ χ ∈ part q σ, g χ = ∑ d ∈ q.divisors, ∑ χ ∈ part q σ with χ.conductor = d, g χ := by
  have h (χ : DC q) (_ : χ ∈ part q σ) : χ.conductor ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,NeZero.ne _⟩
  rw [sum_fiberwise_of_maps_to h]

/-- Summing a uniform estimate on primitive families over large conductors.
The bound on the loss from the discarded conductors is relative to φ(q)/2. -/
theorem signed_transfer [NeZero q] (h : Bounds X K) (hq : (q:ℝ) ≤ X) (hq' : 2 < q)
    (hT : 1 < q/T) (ht : K^3 ≤ T) (σ : Sign) (hM : 0 ≤ M) (g : DC q → ℝ)
    (hg : ∀ χ, 0 ≤ g χ)
    (he : ∀ d ∈ q.divisors, ∀ hd : d ∣ q, q/T ≤ d → d%4 ≠ 2 →
      ((family d σ).card:ℝ)*M ≤ ∑ ψ ∈ family d σ, g (changeLevel hd ψ)) :
    halfMass q * ((1-2/K)*M) ≤ ∑ χ ∈ part q σ, g χ := by
  have hK := h.pos
  have hc : ∀ d ∈ q.divisors, ((family d σ).card:ℝ)*M ≤
      (∑ χ ∈ part q σ with χ.conductor=d, g χ) + q/T*M := by
    intro d hd
    have hu := Nat.dvd_of_mem_divisors hd
    rcases le_total ((q:ℝ)/T) d with hl | hl
    · have h₁ : 1 < d := by exact_mod_cast hT.trans_le hl
      rw [sign_piece q d hu h₁]
      apply le_add_of_le_of_nonneg _ (mul_nonneg (zero_lt_one.trans hT).le hM)
      by_cases h4 : d%4=2
      · have : NeZero d := ⟨(zero_lt_one.trans h₁).ne'⟩
        simp [family,primitive_empty h4]
      exact he d hd hu hl h4
    · apply le_add_of_nonneg_of_le (sum_nonneg fun χ _ => hg χ)
      have : NeZero d := ⟨(Nat.pos_of_mem_divisors hd).ne'⟩
      have hh : (family d σ).card ≤ d :=
        (card_le_card (filter_subset _ _)).trans ((card_le_totient _).trans (Nat.totient_le _))
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hh).trans hl) hM
  have hs := sum_le_sum hc
  rw [← sum_mul,total_signs q hq',sum_add_distrib,← signed_sum,sum_const,nsmul_eq_mul] at hs
  have hh := discard_cost h hq ht (show 0 ≤ M/K by positivity)
  rw [div_mul_cancel₀ _ hK.ne'] at hh
  unfold halfMass at *
  rw [show (q.totient:ℝ)/2*((1-2/K)*M) = q.totient/2*M-q.totient*(M/K) by field_simp]
  linarith

end
end PrimeVariance.AtOne
