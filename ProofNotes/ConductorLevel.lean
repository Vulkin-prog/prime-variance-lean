module

public import ProofNotes.ConductorProbe
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Prime divisors of the missing part of the conductor -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.ConductorSieve
@[expose] public section

open Pairs BandOverlap
variable {q d e p n m i j : ℕ} {u s t v w : Finset ℕ}
variable {X Y Z R T C D H L B E M N a b c r ρ κ δ ε η : ℝ} {σ : Sign}

open DirichletCharacter

def cost (q p : ℕ) : ℝ := if p^2 ∣ q then p else (p:ℝ)-1

theorem cost_bounds (q : ℕ) : localBounds (cost q) q.primeFactors := by
  intro p hp
  have ht : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  unfold cost
  split_ifs <;> constructor <;> linarith

theorem divides (hs : s ⊆ q.primeFactors) : modulus s ∣ q :=
  (prod_dvd_prod_of_subset _ _ (fun n : ℕ => n) hs).trans (Nat.prod_primeFactors_dvd q)

theorem one_step (hp : p ∈ q.primeFactors) (hd : d ∣ q) (hc : p.Coprime d) :
    ((q/d).totient:ℝ) = cost q p * ((q/d/p).totient:ℝ) := by
  have hp' := Nat.prime_of_mem_primeFactors hp
  have he : p ∣ q/d := hc.dvd_of_dvd_mul_right
    (by rw [Nat.div_mul_cancel hd]; exact Nat.dvd_of_mem_primeFactors hp)
  have he' : p ∣ q/d/p ↔ p^2 ∣ q := by
    rw [Nat.dvd_div_iff_mul_dvd he,← sq]
    exact ⟨fun h => h.trans (Nat.div_dvd_of_dvd hd), fun h =>
      (hc.pow_left 2).dvd_of_dvd_mul_right (by rw [Nat.div_mul_cancel hd]; exact h)⟩
  have hi := congrArg (fun n : ℕ => (n.totient:ℝ)) (Nat.mul_div_cancel' he).symm
  rw [hi,cost]
  simp only [← he']
  split_ifs with h
  · rw [Nat.totient_mul_of_dvd h,Nat.cast_mul]
  · rw [Nat.totient_mul_of_prime_of_not_dvd hp' h,Nat.cast_mul,Nat.cast_sub hp'.one_le,
      Nat.cast_one]

theorem quotient_mass (hs : s ⊆ q.primeFactors) :
    ((q/modulus s).totient:ℝ) = q.totient * productLaw (cost q) s := by
  induction s using Finset.induction_on with
  | empty => simp [modulus,productLaw]
  | @insert p s hn ih =>
    obtain ⟨hp,hs⟩ := insert_subset_iff.mp hs
    have hc := modulus_unit (subprimes (primes_of q) hs) (Nat.prime_of_mem_primeFactors hp) hn
    have hd := divides hs
    have he := one_step hp hd hc
    have ht := zero_lt_one.trans_le (cost_bounds q p hp).1
    have hm : modulus (insert p s) = modulus s*p := by rw [modulus,prod_insert hn,mul_comm]; rfl
    rw [hm,← Nat.div_div_eq_div_mul,productLaw,prod_insert hn,mul_left_comm,
      ← productLaw,← ih hs,he,inv_mul_cancel_left₀ ht.ne']

/-- A prime is marked when the conductor divides q/p. -/
def missing (χ : DC q) := (q/χ.conductor).primeFactors

theorem primitive_missing [NeZero q] (χ : DC q) (hχ : χ ∈ primitive q) :
    missing χ = ∅ := by
  rw [missing,(mem_primitive χ).mp hχ,Nat.div_self (NeZero.pos _)]
  simp

theorem marked_iff [NeZero q] (hs : s ⊆ q.primeFactors) (χ : DC q) :
    s ⊆ missing χ ↔ χ.conductor ∣ q/modulus s := by
  have hh : 0 < q/χ.conductor := Nat.div_pos
    (Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level)
    (Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (NeZero.pos q))
  have he : modulus s ∣ q/χ.conductor ↔ χ.conductor ∣ q/modulus s := by
    rw [Nat.dvd_div_iff_mul_dvd χ.conductor_dvd_level,Nat.dvd_div_iff_mul_dvd (divides hs),
      mul_comm]
  rw [← he,missing]
  refine ⟨divides,fun h => ?_⟩
  have hx := Nat.primeFactors_mono h hh.ne'
  rw [modulus,Nat.primeFactors_prod (subprimes (primes_of q) hs)] at hx
  exact hx

theorem all_lifts [NeZero q] (hd : d ∣ q) (g : DC q → ℝ) :
    (∑ χ : DC q with χ.conductor ∣ d, g χ) =
      ∑ ψ : DC d, g (changeLevel hd ψ) := by
  symm
  refine sum_bij (fun ψ _ => changeLevel hd ψ) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ψ _
    exact mem_filter.mpr ⟨mem_univ _,(ψ.conductor_changeLevel hd).symm ▸ ψ.conductor_dvd_level⟩
  · intro ψ _ ψ' _ he
    exact changeLevel_injective hd he
  · intro χ hχ
    obtain ⟨_,hc⟩ := mem_filter.mp hχ
    exact ⟨changeLevel hc χ.primitiveCharacter,mem_univ _,
      (χ.primitiveCharacter.changeLevel_trans hc hd).symm.trans χ.changeLevel_primitiveCharacter⟩

theorem observed_eq [NeZero q] (hs : s ⊆ q.primeFactors) (g : DC q → ℝ) :
    observed univ missing g s =
      ∑ ψ : DC (q/modulus s), g (changeLevel (Nat.div_dvd_of_dvd (divides hs)) ψ) := by
  rw [← all_lifts,sum_filter,observed]
  simp only [marked_iff hs]

end
end PrimeVariance.ConductorSieve
