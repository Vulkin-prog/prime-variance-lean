module

public import PrimeVariance.Ramanujan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The squarefree band and the factors common to the modulus -/

open Finset ArithmeticFunction
open scoped Moebius Classical
noncomputable section
namespace PrimeVariance
@[expose] public section

/-- The nonzero support of the sharp coefficients. -/
def band (P₀ P : ℝ) : Finset ℕ :=
  (Icc ⌈P₀⌉₊ ⌊P⌋₊).filter Squarefree

def bandMass (s : Finset ℕ) : ℝ := ∑ d ∈ s, 1 / (d.totient : ℝ)

/-- The squarefree divisors a of q. -/
def locals (q : ℕ) : Finset ℕ := q.divisors.filter Squarefree

/-- Values of d coprime to q with ad in s. -/
def slice (s : Finset ℕ) (q a : ℕ) : Finset ℕ :=
  (s.image (fun l => l / a)).filter fun d => d.Coprime q ∧ a * d ∈ s

theorem mem_band {P₀ P : ℝ} (hP : 0 ≤ P) (l : ℕ) :
    l ∈ band P₀ P ↔ (P₀ ≤ l ∧ (l : ℝ) ≤ P) ∧ Squarefree l := by
  simp only [band, mem_filter, mem_Icc, Nat.ceil_le, Nat.le_floor_iff hP]

theorem band_sqfree {P₀ P : ℝ} {l : ℕ} (h : l ∈ band P₀ P) : Squarefree l :=
  (mem_filter.mp h).2

theorem mem_locals {q a : ℕ} : a ∈ locals q ↔ a ∣ q ∧ q ≠ 0 ∧ Squarefree a := by
  simp only [locals, mem_filter, Nat.mem_divisors, and_assoc]

theorem mem_slice {s : Finset ℕ} {q a d : ℕ} (ha : 0 < a) :
    d ∈ slice s q a ↔ d.Coprime q ∧ a * d ∈ s := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => ?_⟩
  exact mem_filter.mpr ⟨mem_image.mpr ⟨a * d, h.2, Nat.mul_div_cancel_left _ ha⟩, h⟩

theorem bandMass_nonneg (s : Finset ℕ) : 0 ≤ bandMass s :=
  sum_nonneg fun _ _ => by positivity

/-- The unique partition l = ad with a | q and (d,q) = 1. -/
theorem sum_slices {R : Type*} [AddCommMonoid R] {s : Finset ℕ}
    (hs : ∀ l ∈ s, Squarefree l) (q : ℕ) [NeZero q] (f : ℕ → R) :
    ∑ l ∈ s, f l = ∑ a ∈ locals q, ∑ d ∈ slice s q a, f (a * d) := by
  let g (l : ℕ) := l.gcd q
  have hm (l : ℕ) (hl : l ∈ s) : g l ∈ locals q :=
    mem_locals.mpr ⟨Nat.gcd_dvd_right _ _, NeZero.ne q,
      (hs l hl).squarefree_of_dvd (Nat.gcd_dvd_left _ _)⟩
  rw [← sum_fiberwise_of_maps_to hm f]
  refine sum_congr rfl fun a ha => ?_
  have ha0 := Nat.pos_of_ne_zero (mem_locals.mp ha).2.2.ne_zero
  have had := (mem_locals.mp ha).1
  symm
  refine sum_bij (fun d _ => a * d) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro d hd
    obtain ⟨hc,hm'⟩ := (mem_slice ha0).mp hd
    exact mem_filter.mpr ⟨hm', by rw [show g (a*d) = (a*d).gcd q from rfl, mul_comm,
      Nat.gcd_mul_of_coprime_of_dvd hc had]⟩
  · intro d _ e _ h
    exact Nat.eq_of_mul_eq_mul_left ha0 h
  · intro l hl
    obtain ⟨hl',rfl⟩ := mem_filter.mp hl
    have he := Nat.mul_div_cancel' (Nat.gcd_dvd_left l q)
    exact ⟨l / g l, (mem_slice ha0).mpr ⟨Nat.coprime_div_gcd_of_squarefree (hs l hl'),
      by simpa only [g, he] using hl'⟩,he⟩

theorem bandMass_slices {s : Finset ℕ} (hs : ∀ l ∈ s, Squarefree l) (q : ℕ) [NeZero q] :
    bandMass s = ∑ a ∈ locals q, 1 / (a.totient : ℝ) * bandMass (slice s q a) := by
  rw [bandMass, sum_slices hs q]
  refine sum_congr rfl fun a ha => ?_
  rw [bandMass, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have hc := (mem_filter.mp hd).2.1
  have had := hc.symm.coprime_dvd_left (mem_locals.mp ha).1
  rw [Nat.totient_mul had, Nat.cast_mul, one_div, mul_inv, one_div, one_div]

theorem totient_divisor_lower {n : ℕ} (hn : 0 < n) :
    n ≤ n.divisors.card * n.totient := by
  calc
    _ = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient _).symm
    _ ≤ ∑ _d ∈ n.divisors, n.totient :=
      sum_le_sum fun d hd => Nat.le_of_dvd (Nat.totient_pos.mpr hn)
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = _ := by simp

/-- The precise mass for Cauchy over the possible common factors. -/
theorem local_mass (q : ℕ) [NeZero q] : bandMass (locals q) = (q : ℝ) / q.totient := by
  let f := (moebius : ArithmeticFunction ℝ).pdiv (totient : ArithmeticFunction ℝ)
  have hf : f.IsMultiplicative :=
    isMultiplicative_moebius.intCast.pdiv isMultiplicative_totient.natCast
  have h := hf.prodPrimeFactors_one_sub f (NeZero.ne q)
  calc
    _ = ∑ d ∈ q.divisors, (moebius d : ℝ) * f d := by
      rw [bandMass, locals, sum_filter]
      refine sum_congr rfl fun d _ => ?_
      simp only [f, pdiv_apply, intCoe_apply, natCoe_apply, totient_apply]
      by_cases hd : Squarefree d
      · rw [ite_eq_left hd, ← mul_div_assoc, ← sq, ← Int.cast_pow,
          moebius_sq_eq_one_of_squarefree hd, Int.cast_one]
      · simp [hd, moebius_eq_zero_of_not_squarefree hd]
    _ = ∏ p ∈ q.primeFactors, (1 - f p) := h.symm
    _ = ∏ p ∈ q.primeFactors, (p : ℝ) / ((p - 1 : ℕ) : ℝ) := by
      refine prod_congr rfl fun p hp => ?_
      have hpr := Nat.prime_of_mem_primeFactors hp
      have h₀ : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
      have h₁ : (p : ℝ) - 1 ≠ 0 := (sub_pos.mpr h₀).ne'
      simp only [f, pdiv_apply, natCoe_apply, intCoe_apply, totient_apply,
        moebius_apply_prime hpr, Nat.totient_prime hpr, Nat.cast_sub hpr.one_lt.le,
        Int.cast_neg, Int.cast_one, Nat.cast_one]
      field_simp
      ring
    _ = _ := by
      rw [prod_div_distrib]
      have hpos : 0 < ∏ p ∈ q.primeFactors, (((p - 1 : ℕ) : ℝ)) :=
        prod_pos fun p hp => Nat.cast_pos.mpr (Nat.sub_pos_of_lt
          (Nat.prime_of_mem_primeFactors hp).one_lt)
      rw [div_eq_div_iff hpos.ne' (totient_pos q).ne', mul_comm _ (q.totient : ℝ)]
      simpa only [Nat.cast_mul, Nat.cast_prod] using
        (congrArg (Nat.cast : ℕ → ℝ) (Nat.totient_mul_prod_primeFactors q))

end
end PrimeVariance
