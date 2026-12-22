module

public import ProofNotes.PairPeriod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One or two forbidden residues at each prime -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology
noncomputable section
namespace PrimeVariance.Pairs
@[expose] public section

variable {p h x y n : ℕ}

/-- Sieve the larger entry x and its predecessor x-h. At 2 we impose
only x ≠ 0, even when the difference h is odd. -/
def forbidden (h p : ℕ) : Finset ℕ :=
  if p = 2 ∨ p ∣ h then {0} else {0,h%p}

def kappa (h p : ℕ) : ℝ := (forbidden h p).card

def gain (h p : ℕ) : ℝ := kappa h p / ((p:ℝ) - kappa h p)

/-- The centred factor is -1 at the forbidden residues. -/
def atom (h p i : ℕ) : ℝ := if i ∈ forbidden h p then -1 else gain h p

theorem kappa_eq (h p : ℕ) :
    kappa h p = if p = 2 ∨ p ∣ h then 1 else 2 := by
  by_cases hb : p = 2 ∨ p ∣ h
  · simp [kappa,forbidden,hb]
  · have hn : 0 ≠ h%p := Ne.symm fun he => hb (Or.inr (Nat.dvd_of_mod_eq_zero he))
    simp [kappa,forbidden,hb,hn]

theorem kappa_bounds (h : ℕ) (hp : p.Prime) :
    1 ≤ kappa h p ∧ kappa h p ≤ 2 ∧ 1 ≤ (p:ℝ)-kappa h p := by
  rw [kappa_eq]
  split_ifs with hs
  · have : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    constructor
    · norm_num
    · constructor <;> linarith
  · have h₂ : p ≠ 2 := fun he => hs (Or.inl he)
    have h₃ : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
    constructor
    · norm_num
    · constructor <;> linarith

theorem gain_pos (h : ℕ) (hp : p.Prime) : 0 < gain h p := by
  obtain ⟨hl,_,hr⟩ := kappa_bounds h hp
  exact div_pos (zero_lt_one.trans_le hl) (zero_lt_one.trans_le hr)

theorem gain_le (h : ℕ) (hp : p.Prime) : gain h p ≤ p := by
  obtain ⟨hl,hu,hr⟩ := kappa_bounds h hp
  exact (div_le_self (zero_le_one.trans hl) hr).trans
    (hu.trans (by exact_mod_cast hp.two_le))

theorem gain_balance (h : ℕ) (hp : p.Prime) :
    (1+gain h p)*kappa h p = p*gain h p := by
  have hc := zero_lt_one.trans_le (kappa_bounds h hp).2.2
  unfold gain
  field_simp
  ring

theorem atom_abs (h i : ℕ) (hp : p.Prime) : |atom h p i| ≤ p := by
  unfold atom
  split_ifs
  · rw [abs_neg,abs_one]
    exact_mod_cast hp.one_le
  · rw [abs_of_pos (gain_pos h hp)]
    exact gain_le h hp

theorem forbidden_sub (h : ℕ) (hp : p.Prime) : forbidden h p ⊆ range p := by
  intro i hi
  rw [mem_range]
  unfold forbidden at hi
  split_ifs at hi
  · rw [mem_singleton] at hi
    exact hi ▸ hp.pos
  · simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact hp.pos
    · exact Nat.mod_lt _ hp.pos

theorem local_sum (h : ℕ) (hp : p.Prime) (a b : ℝ) :
    (∑ i ∈ range p, if i ∈ forbidden h p then a else b) =
      kappa h p * (a-b) + p*b := by
  have he : (range p).filter (· ∈ forbidden h p) = forbidden h p := by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp fun hi => forbidden_sub h hp hi)
  have hc (i : ℕ) : (if i ∈ forbidden h p then a else b) =
      (if i ∈ forbidden h p then a-b else 0) + b := by split_ifs <;> ring
  simp only [hc,sum_add_distrib,← sum_filter,he,sum_const,card_range,nsmul_eq_mul,kappa]

theorem local_zero (h : ℕ) (hp : p.Prime) : (∑ i ∈ range p, atom h p i) = 0 := by
  unfold atom
  rw [local_sum h hp]
  linarith [gain_balance h hp]

theorem local_square (h : ℕ) (hp : p.Prime) :
    (∑ i ∈ range p, atom h p i * atom h p i) = p * gain h p := by
  have he (i : ℕ) : atom h p i * atom h p i =
      if i ∈ forbidden h p then 1 else gain h p ^ 2 := by
    unfold atom
    split_ifs <;> ring
  simp only [he]
  rw [local_sum h hp]
  linarith [gain_balance h hp,congrArg (· * gain h p) (gain_balance h hp)]

theorem unblocked (h n : ℕ)
    (hl : ¬p ∣ n) (hu : ¬p ∣ h+n) :
    atom h p ((h+n)%p) = gain h p := by
  have h₀ : (h+n)%p ≠ 0 := fun he => hu (Nat.dvd_of_mod_eq_zero he)
  have hh : (h+n)%p ≠ h%p := by
    intro he
    have h₁ : Nat.ModEq p (h+n) (h+0) := by simpa only [add_zero] using
      (show Nat.ModEq p (h+n) h from he)
    exact hl (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel (Nat.ModEq.refl h) h₁))
  apply ite_eq_right
  unfold forbidden
  split_ifs <;> simp [h₀,hh]

end
end PrimeVariance.Pairs
