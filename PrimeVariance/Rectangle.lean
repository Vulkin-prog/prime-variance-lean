module

public import PrimeVariance.Density
public import PrimeVariance.FractionMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rectangular truncation of the dual Ramanujan sum -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Cost

def freqs (q : ℕ) (J : ℝ) (d : ℕ) : Finset ℕ :=
  (range (⌊J⌋₊+1)).filter fun j => 0 < j ∧ j.Coprime (d * q)

def pairs (s : Finset ℕ) (q : ℕ) (J : ℝ) : Finset (Σ _ : ℕ, ℕ) :=
  s.sigma (freqs q J)

variable {s : Finset ℕ} {q : ℕ} {P J : ℝ}

theorem mem_freqs (hJ : 0 ≤ J) (d j : ℕ) :
    j ∈ freqs q J d ↔ (j : ℝ) ≤ J ∧ 0 < j ∧ j.Coprime (d*q) := by
  simp only [freqs, mem_filter, mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hJ]

theorem reduced_unique {d j d' j' : ℕ} (hd : 0 < d)
    (hc : j.Coprime d) (hc' : j'.Coprime d') (he : d * j' = j * d') :
    d = d' ∧ j = j' := by
  have h₁ : d ∣ d' := hc.symm.dvd_of_dvd_mul_left (by rw [← he]; exact dvd_mul_right _ _)
  have h₂ : d' ∣ d := hc'.symm.dvd_of_dvd_mul_right (by rw [he]; exact dvd_mul_left _ _)
  have hd' := Nat.dvd_antisymm h₁ h₂
  subst d'
  rw [mul_comm j] at he
  exact ⟨rfl,(Nat.eq_of_mul_eq_mul_left hd he).symm⟩

/-- Admissible denominators on one slice. -/
structure Slice (s : Finset ℕ) (q : ℕ) (P : ℝ) : Prop where
  pos : ∀ d ∈ s, 0 < d
  le : ∀ d ∈ s, (d : ℝ) ≤ P
  unit : ∀ d ∈ s, d.Coprime q

theorem pair_mem (hJ : 0 ≤ J) (i : ↥(pairs s q J)) :
    i.val.1 ∈ s ∧ (i.val.2 : ℝ) ≤ J ∧ 0 < i.val.2 ∧
    i.val.2.Coprime i.val.1 ∧ i.val.2.Coprime q := by
  simpa only [pairs, mem_sigma, mem_freqs hJ, Nat.coprime_mul_iff_right] using i.property

def box (hs : Slice s q P) (hJ : 0 ≤ J) : FractionBox ↥(pairs s q J) q P J where
  num i := i.val.1
  den i := i.val.2
  num_pos i := hs.pos _ (pair_mem hJ i).1
  den_pos i := (pair_mem hJ i).2.2.1
  num_le i := hs.le _ (pair_mem hJ i).1
  den_le i := (pair_mem hJ i).2.1
  num_unit i := hs.unit _ (pair_mem hJ i).1
  den_unit i := (pair_mem hJ i).2.2.2.2
  distinct i j hn he := by
    obtain ⟨h₁,h₂⟩ := reduced_unique (hs.pos _ (pair_mem hJ i).1)
      (pair_mem hJ i).2.2.2.1 (pair_mem hJ j).2.2.2.1 he
    exact hn (Subtype.ext (Sigma.ext h₁ (heq_of_eq h₂)))

def trunc (s : Finset ℕ) (W : 𝓢(ℝ, ℂ)) (Y J : ℝ) (χ : DC q) : ℂ :=
  ∑ d ∈ s, sharp d * ∑ j ∈ range (⌊J⌋₊+1), Smooth.mode W Y χ d j

def coeff (W : 𝓢(ℝ, ℂ)) (Y : ℝ) (i : Σ _ : ℕ, ℕ) : ℂ :=
  sharp i.1 * W (i.2 * Y / i.1)

def diagonal (s : Finset ℕ) (q : ℕ) (W : 𝓢(ℝ, ℂ)) (Y J : ℝ) :=
  ∑ i ∈ pairs s q J, ‖coeff W Y i‖ ^ 2

theorem polynomial_eq (hs : Slice s q P) (hJ : 0 ≤ J)
    (W : 𝓢(ℝ, ℂ)) (Y : ℝ) (χ : DC q) :
    (box hs hJ).polynomial (fun i => coeff W Y i.val) χ = trunc s W Y J χ := by
  change (∑ i : ↥(pairs s q J), coeff W Y i.val * (χ i.val.1 * conj (χ i.val.2))) = _
  rw [sum_coe_sort (pairs s q J) (fun i => coeff W Y i * (χ i.1 * conj (χ i.2))),
    pairs, sum_sigma]
  simp only [coeff, trunc, freqs, sum_filter, mul_sum, Smooth.mode, mul_assoc,
    mul_ite, mul_zero]

theorem truncated_moment [NeZero q] (hs : Slice s q P) (hJ : 0 ≤ J)
    (W : 𝓢(ℝ, ℂ)) (Y : ℝ) {σ : Sign} (hm : 0 < (family q σ).card) :
    mean q σ (fun χ => ‖trunc s W Y J χ‖ ^ 2) ≤
      (1 + 2 * P * J * q.divisors.card / (family q σ).card) * diagonal s q W Y J := by
  have h := (box hs hJ).second_moment_mean σ hm (fun i => coeff W Y i.val)
  simp_rw [polynomial_eq hs hJ W Y, sum_coe_sort (pairs s q J) (fun i => ‖coeff W Y i‖ ^ 2)] at h
  rw [add_mul, one_mul, add_comm, ← sub_le_iff_le_add]
  exact (le_abs_self _).trans h

end Cost

end
end PrimeVariance
