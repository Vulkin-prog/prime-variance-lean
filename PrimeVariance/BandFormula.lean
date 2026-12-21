module

public import PrimeVariance.BandIdentity
public import PrimeVariance.Reindex
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite harmonic formula for the band mass -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace BandEstimate

open Mixed

variable {X : ℝ} {d k n : ℕ}

def har (X : ℝ) := ∑ m ∈ initial X, 1 / (m : ℝ)

def entry (d k n : ℕ) :=
  if d*k ∣ n then (moebius k : ℝ)*k / (d.totient*n : ℝ) else 0

def row (X : ℝ) (d : ℕ) :=
  1 / ((d : ℝ)*d.totient) * ∑ k ∈ d.divisors, (moebius k : ℝ)*har (X/(d*k : ℝ))

theorem replace_divisors (hn : n ∈ initial X) :
    (if Squarefree n then 1 / (n.totient : ℝ) else 0) =
      ∑ d ∈ band 1 X, ∑ k ∈ d.divisors, entry d k n := by
  obtain ⟨hn₀,hnX⟩ := within_initial _ _ hn
  have hx := (Nat.cast_nonneg _).trans hnX
  rw [identity hn₀]
  apply sum_subset
  · intro d hd
    obtain ⟨hd,_,hs⟩ := mem_locals.mp hd
    have hh := Nat.pos_of_ne_zero hs.ne_zero
    exact (mem_band hx d).mpr ⟨⟨by exact_mod_cast hh,
      (Nat.cast_le.mpr (Nat.le_of_dvd hn₀ hd)).trans hnX⟩,hs⟩
  · intro d hd h
    exact sum_eq_zero fun k _ => ite_eq_right (fun hk => h (mem_locals.mpr
      ⟨(dvd_mul_right _ _).trans hk,hn₀.ne',band_sqfree hd⟩))

theorem multiples (hX : 0 ≤ X) (hd : 0 < d) (hk : 0 < k) :
    ∑ n ∈ initial X, entry d k n =
      1 / ((d : ℝ)*d.totient) * ((moebius k : ℝ) * har (X/(d*k : ℝ))) := by
  have hd' := Nat.totient_pos.mpr hd
  have ht := Nat.mul_pos hd hk
  have hdk : 0 < (d : ℝ)*k := by positivity
  simp only [entry,← sum_filter,har,mul_sum]
  symm
  refine sum_nbij' (fun j => d*k*j) (fun n => n/(d*k)) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨hj₀,hjX⟩ := within_initial _ _ hj
    refine mem_filter.mpr ⟨(mem_initial hX _).mpr ⟨Nat.mul_pos ht hj₀,?_⟩,dvd_mul_right _ _⟩
    rw [Nat.cast_mul,Nat.cast_mul,mul_comm]
    exact (le_div_iff₀ hdk).mp hjX
  · intro n hn
    obtain ⟨hn',hn⟩ := mem_filter.mp hn
    obtain ⟨hn₀,hnX⟩ := within_initial _ _ hn'
    refine (mem_initial (by positivity) _).mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hn₀ hn) ht,(le_div_iff₀ hdk).mpr ?_⟩
    rw [← Nat.cast_mul,← Nat.cast_mul,Nat.div_mul_cancel hn]
    exact hnX
  · exact fun j _ => Nat.mul_div_cancel_left j ht
  · exact fun _ hn => Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intro j hj
    have hj₀ := (within_initial _ _ hj).1
    rw [Nat.cast_mul,Nat.cast_mul]
    field_simp

theorem formula (hX : 0 ≤ X) :
    bandMass (band 1 X) = ∑ d ∈ band 1 X, row X d := by
  calc
    _ = ∑ n ∈ initial X, (if Squarefree n then 1 / (n.totient : ℝ) else 0) := by
      simp only [bandMass,band,Nat.ceil_one,initial,sum_filter]
    _ = ∑ n ∈ initial X, ∑ d ∈ band 1 X, ∑ k ∈ d.divisors, entry d k n :=
      sum_congr rfl fun _ hn => replace_divisors hn
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      rw [sum_comm,row,mul_sum]
      exact sum_congr rfl fun k hk => multiples hX (Nat.pos_of_ne_zero (band_sqfree hd).ne_zero)
        (Nat.pos_of_mem_divisors hk)

end BandEstimate

end
end PrimeVariance
