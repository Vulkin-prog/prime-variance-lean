module

public import ProofNotes.BandOverlap
public import PrimeVariance.PrimeDivisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact weighted mean of the logarithm of the common divisor -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section
namespace BandOverlap

variable {X Y K E D P L U J : ℝ} {a b d p q : ℕ} {σ : Sign} {s t : Finset ℕ}

/-- Give squarefree divisors a of q weight 1/φ(a).
The probability of divisibility by a fixed prime factor p of q is 1/p. -/
theorem divisor_weight [NeZero q] (hp : p ∈ q.primeFactors) :
    (∑ a ∈ locals q with p ∣ a, wt a) = total q / p := by
  obtain ⟨hpr,hpq,hq⟩ := Nat.mem_primeFactors.mp hp
  have hp0 := hpr.pos
  have hw : (∑ a ∈ locals q with ¬ p ∣ a, wt a) =
      ((p:ℝ)-1) * ∑ a ∈ locals q with p ∣ a, wt a := by
    rw [mul_sum]
    refine sum_bij (fun a _ => p*a) ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨ha,hn⟩ := mem_filter.mp ha
      obtain ⟨had,_,hs⟩ := mem_locals.mp ha
      have hc := hpr.coprime_iff_not_dvd.mpr hn
      exact mem_filter.mpr ⟨mem_locals.mpr ⟨hc.mul_dvd_of_dvd_of_dvd hpq had,hq,
        Nat.squarefree_mul_iff.mpr ⟨hc,hpr.squarefree,hs⟩⟩,dvd_mul_right _ _⟩
    · exact fun _ _ _ _ => Nat.eq_of_mul_eq_mul_left hp0
    · intro a ha
      obtain ⟨ha,hpa⟩ := mem_filter.mp ha
      obtain ⟨had,_,hs⟩ := mem_locals.mp ha
      have hd := Nat.div_dvd_of_dvd hpa
      have hc := (Nat.squarefree_mul_iff.mp
        (show Squarefree (p*(a/p)) by rw [Nat.mul_div_cancel' hpa]; exact hs)).1
      exact ⟨a/p,mem_filter.mpr ⟨mem_locals.mpr ⟨hd.trans had,hq,hs.squarefree_of_dvd hd⟩,
        hpr.coprime_iff_not_dvd.mp hc⟩,Nat.mul_div_cancel' hpa⟩
    · intro a ha
      have hn := hpr.coprime_iff_not_dvd.mpr (mem_filter.mp ha).2
      have hpr' : (p:ℝ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hpr.one_lt.ne')
      unfold wt
      rw [Nat.totient_mul hn,Nat.totient_prime hpr,Nat.cast_mul,Nat.cast_sub hpr.one_lt.le,
        Nat.cast_one,one_div,one_div,mul_inv,← mul_assoc,mul_inv_cancel₀ hpr',one_mul]
  have hs := sum_filter_add_sum_filter_not (locals q) (fun a => p ∣ a) wt
  have he : ∑ a ∈ locals q, wt a = total q := local_mass q
  rw [hw,he] at hs
  rw [eq_div_iff (by positivity)]
  linarith

theorem divisor_log (ha : a ∈ locals q) :
    Real.log a = ∑ p ∈ q.primeFactors, if p ∣ a then Real.log p else 0 := by
  obtain ⟨haq,hq,hs⟩ := mem_locals.mp ha
  have h : q.primeFactors.filter (fun p => p ∣ a) = a.primeFactors := by
    ext p
    simp only [mem_filter,Nat.mem_primeFactors]
    exact ⟨fun h => ⟨h.1.1,h.2,hs.ne_zero⟩,fun h => ⟨⟨h.1,h.2.1.trans haq,hq⟩,h.2.1⟩⟩
  rw [← sum_filter,h,← Real.log_prod,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]
  exact fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero

theorem average_log [NeZero q] :
    dens q * volume q (fun a => Real.log a) =
      ∑ p ∈ q.primeFactors, Real.log p / p := by
  have h : volume q (fun a => Real.log a) =
      ∑ a ∈ locals q, ∑ p ∈ q.primeFactors, if p ∣ a then wt a * Real.log p else 0 := by
    unfold volume
    refine sum_congr rfl fun a ha => ?_
    change wt a * Real.log a = _
    rw [divisor_log ha,mul_sum]
    simp only [mul_ite,mul_zero]
  rw [h,sum_comm,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_filter,← sum_mul,divisor_weight hp,← mul_assoc,← mul_div_assoc,cancel]
  ring

theorem average_log_le [NeZero q] (hq : (q:ℝ) ≤ X) (hX : 1 ≤ Real.log X) :
    dens q * volume q (fun a => Real.log a) ≤ 2 + Real.log (Real.log X) := by
  have hh := Gaussian.log_prime_sum_bound (S := q.primeFactors.subtype Nat.Prime)
    (NeZero.pos q) (fun _ hp => Nat.dvd_of_mem_primeFactors (mem_subtype.mp hp))
    hq hX zero_lt_one (le_of_eq (Real.rpow_one _))
  have he : q.primeFactors.filter Nat.Prime = q.primeFactors :=
    filter_true_of_mem fun _ hp => Nat.prime_of_mem_primeFactors hp
  have e := sum_subtype_eq_sum_filter (s := q.primeFactors) (p := Nat.Prime)
    (fun p : ℕ => Real.log p / p)
  rw [he] at e
  rw [div_one] at hh
  have hh := e.ge.trans hh
  rwa [average_log]

theorem loss_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : ℝ}, 1 ≤ Real.log X →
    ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ X → ∀ {L P : ℝ}, 1 ≤ L → L ≤ P →
    0 ≤ bandMass (band L P) - mainMass (band L P) q ∧
    bandMass (band L P) - mainMass (band L P) q ≤ C + 2 * Real.log (Real.log X) := by
  obtain ⟨C,hC,h⟩ := band_asymptotic
  refine ⟨2 * (C + 2),by linarith,?_⟩
  intro X hX q _ hq L P hL hP
  refine ⟨sub_nonneg.mpr (mainMass_le (fun _ h => band_sqfree h) q),?_⟩
  linarith [mainMass_lower (q := q) h hL hP,average_log_le hq hX]

end BandOverlap

end
end PrimeVariance
