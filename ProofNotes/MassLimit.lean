module

public import ProofNotes.MassInclusion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A linear bound for the reciprocal of the retained proportion -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.ConductorSieve
@[expose] public section

open Pairs BandOverlap
variable {q d e p n m i j : ℕ} {u s t v w : Finset ℕ}
variable {X Y Z R T C D H L B E M N a b c r ρ κ δ ε η : ℝ} {σ : Sign}

theorem enlarged_size [NeZero q] (hx : 0 < X) (hq : (q:ℝ) ≤ X)
    (hR : 0 ≤ R) (hu : R ≤ Real.log X) :
    ((q*modulus (base R):ℕ):ℝ) ≤ X^4 := by
  have hn := modulus_pos (base_prime R)
  have hy : (0:ℝ) < modulus (base R) := Nat.cast_pos.mpr hn
  have hp : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  rw [Nat.cast_mul,← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,
    Real.log_mul hp.ne' hy.ne',Nat.cast_ofNat]
  linarith [Real.log_le_log hp hq,log_size hR]

theorem enlarged_full :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, 1 ≤ Real.log X → 0 < X →
      ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ X →
      ∀ {R : ℝ}, 0 ≤ R → R ≤ Real.log X →
        full 0 (q.primeFactors ∪ base R) ≤ C + 2*Real.log (Real.log X) := by
  obtain ⟨C,hC,h⟩ := totient_twice
  refine ⟨C+6,by positivity,?_⟩
  intro X hx hx' q _ hq R hR hu
  have hp := zero_lt_one.trans_le hx
  have hn := modulus_pos (base_prime R)
  have : NeZero (q*modulus (base R)) := ⟨(Nat.mul_pos (NeZero.pos _) hn).ne'⟩
  have he : (q*modulus (base R)).primeFactors = q.primeFactors ∪ base R := by
    rw [Nat.primeFactors_mul (NeZero.ne _) hn.ne',modulus,Nat.primeFactors_prod (base_prime R)]
  have hi : 1 ≤ Real.log (X^4) := by rw [Real.log_pow,Nat.cast_ofNat]; linarith
  have ht := h hi (enlarged_size hx' hq hR hu)
  rw [total_full,he,Real.log_pow,Nat.cast_ofNat,Real.log_mul (by norm_num) hp.ne'] at ht
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

theorem compare_masses {R : ℝ} (hu : primeSet u) (hv : primeSet v)
    (hC : 0 ≤ C) (h : full 0 (u ∪ v) ≤ C*Pairs.mass 0 (u ∪ v) R) :
    full 0 u ≤ C*Pairs.mass 0 u R := by
  have hh := proportion_union hu hv R
  have hm := full_pos 0 hu
  have hi := full_pos 0 (prime_union hu hv)
  rw [proportion,proportion,div_le_div_iff₀ hi hm] at hh
  apply le_of_mul_le_mul_right _ hi
  calc
    _ ≤ full 0 u * (C*Pairs.mass 0 (u ∪ v) R) := mul_le_mul_of_nonneg_left h hm.le
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hh hC]

/-- At level (log X)^κ we retain at least any proportion less than κ/2
of q/φ(q), uniformly in the modulus q ≤ X. -/
theorem linear_cutoff (hk : 0 < κ) (hk' : κ ≤ 1) (hC : 0 < C) (hc : 2 < C*κ) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ X →
      total q ≤ C*Pairs.mass 0 q.primeFactors ((Real.log X)^κ) := by
  obtain ⟨A,_,ha⟩ := enlarged_full
  obtain ⟨B,_,hb⟩ := band_asymptotic
  have h := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [h.eventually (eventually_ge_atTop ((A+C*B)/(C*κ-2))),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),eventually_gt_atTop 0]
    with X hl hL hx q hq hu
  have hp := zero_lt_one.trans_le hL
  let R := (Real.log X)^κ
  have hr : 1 ≤ R := Real.one_le_rpow hL hk.le
  have hr' : R ≤ Real.log X :=
    (Real.rpow_le_rpow_of_exponent_le hL hk').trans_eq (Real.rpow_one _)
  have he := (abs_le.mp (hb le_rfl hr)).1
  have hj : Real.log R = κ*Real.log (Real.log X) := Real.log_rpow hp _
  rw [div_one,hj] at he
  rw [total_full]
  apply compare_masses (primes_of q) (base_prime R) hC.le
  have hh := band_in_cutoff (zero_le_one.trans hr)
    (prime_union (primes_of q) (base_prime R)) subset_union_right
  apply (ha hL hx hu (zero_le_one.trans hr) hr').trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hh hC.le)
  have ht := (div_le_iff₀ (sub_pos.mpr hc)).mp hl
  change A+C*B ≤ Real.log (Real.log X)*(C*κ-2) at ht
  linarith only [ht,mul_le_mul_of_nonneg_left he hC.le]

end
end PrimeVariance.ConductorSieve
