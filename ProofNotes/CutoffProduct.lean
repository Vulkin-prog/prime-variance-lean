module

public import ProofNotes.IndividualFirst
public import ProofNotes.TotientConstant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Truncating the conductor sieve at a small power of log X -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.ConductorSieve
@[expose] public section

open Pairs BandOverlap
variable {q d e p n m i j : ℕ} {u s t v w : Finset ℕ}
variable {X Y Z R T C D H L B E M N a b c r ρ κ δ ε η : ℝ} {σ : Sign}

theorem primes_of (q : ℕ) : primeSet q.primeFactors :=
  fun _ hp => Nat.prime_of_mem_primeFactors hp

theorem gain_zero (p : ℕ) : gain 0 p = 1/((p:ℝ)-1) := by
  simp [gain,kappa_eq]

theorem log_term (hp : p.Prime) :
    Real.log (factor p) ≤ 2/(p:ℝ) := by
  have ht : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h₀ : (0:ℝ) < p := by linarith
  have h₁ : 0 < (p:ℝ)-1 := by linarith
  apply (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le (factor_one hp))).trans
  rw [factor,Nat.cast_sub hp.one_le,Nat.cast_one]
  field_simp
  linarith

theorem log_short (hs : s ⊆ base Y) (hy : 1 ≤ Y) (hl : 4 ≤ Real.log Y) :
    (∑ t ∈ s.powerset, signal 0 t * Real.log (modulus t)) ≤
      (4 * Real.log Y) * full 0 s := by
  have hu := subprimes (base_prime _) hs
  rw [log_identity _ hu]
  refine mul_le_mul_of_nonneg_right ?_ (full_pos _ hu).le
  have hi : (∑ p ∈ s, Real.log p / p) ≤ 4 + Real.log Y :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ hp _ => div_nonneg
      (Real.log_nonneg (by exact_mod_cast (base_prime Y _ hp).one_le)) (by positivity))).trans
        (log_base hy)
  simp only [kappa_eq,dvd_zero,or_true,ite_true,one_mul]
  linarith

theorem short_mass (hu : u ⊆ base Y) (hy : 1 ≤ Y) (hl : 4 ≤ Real.log Y) :
    full 0 u ≤ 2 * Pairs.mass 0 u (Y^8) := by
  have hn := zero_lt_one.trans_le hy
  have he : 8 * Real.log Y * full 0 u ≤
      (∑ s ∈ u.powerset, signal 0 s * Real.log (modulus s)) +
      8 * Real.log Y * Pairs.mass 0 u (Y^8) := by
    rw [full,Pairs.mass,cutoff,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun s hs => ?_
    have hp := subprimes (subprimes (base_prime _) hu) (mem_powerset.mp hs)
    have h₀ := signal_pos 0 hp
    have hm : (1:ℝ) ≤ modulus s := by exact_mod_cast modulus_pos hp
    split_ifs with hc
    · exact le_add_of_nonneg_left (mul_nonneg h₀.le (Real.log_nonneg hm))
    · have hw := Real.log_le_log (by positivity) (le_of_not_ge hc)
      rw [Real.log_pow,Nat.cast_ofNat] at hw
      rw [mul_zero,add_zero,mul_comm (signal 0 s)]
      exact mul_le_mul_of_nonneg_right hw h₀.le
  apply le_of_mul_le_mul_left _ (show 0 < Real.log Y by linarith)
  linarith [log_short hu hy hl]

def small (q : ℕ) (Y : ℝ) := q.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ Y)
def large (q : ℕ) (Y : ℝ) := q.primeFactors.filter (fun p : ℕ => ¬(p:ℝ) ≤ Y)

theorem small_base (q : ℕ) (Y : ℝ) : small q Y ⊆ base Y := by
  intro p hp
  obtain ⟨hp,hu⟩ := mem_filter.mp hp
  exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hu,Nat.prime_of_mem_primeFactors hp⟩

theorem separate (q : ℕ) [NeZero q] (Y : ℝ) :
    total q = full 0 (small q Y) * ∏ p ∈ large q Y, factor p := by
  have he (p : ℕ) (hp : p ∈ small q Y) : 1+gain 0 p = factor p := by
    have hu := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    have ha : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hu.one_lt)
    rw [factor,Nat.cast_sub hu.one_le,Nat.cast_one,gain_zero]
    field_simp
    ring
  rw [← product_total,full_prod,prod_congr rfl he,small,large,prod_filter_mul_prod_filter_not]

theorem omitted [NeZero q] (hq : (q:ℝ) ≤ X) (hL : 1 ≤ Real.log X)
    (hl : 2 ≤ Real.log (Real.log X)) (hk : 0 < κ) :
    (∏ p ∈ large q ((Real.log X)^κ), factor p) ≤ Real.exp (4/κ) := by
  let Y := (Real.log X)^κ
  have hy : 0 < Y := Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _
  have hx : Real.log Y = κ * Real.log (Real.log X) :=
    Real.log_rpow (zero_lt_one.trans_le hL) _
  have ht : 0 < Real.log Y := by rw [hx]; exact mul_pos hk (by linarith)
  have hh (p : ℕ) (hp : p ∈ large q Y) : 0 < factor p :=
    zero_lt_one.trans_le (factor_one (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1))
  rw [← Real.log_le_iff_le_exp (prod_pos hh),Real.log_prod (fun p hp => (hh p hp).ne')]
  apply le_of_mul_le_mul_left _ ht
  rw [mul_sum]
  have hw := average_log_le hq hL
  rw [average_log] at hw
  calc
    _ ≤ ∑ p ∈ large q Y, 2*(Real.log p / p) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp,hu⟩ := mem_filter.mp hp
      have h := Real.log_le_log hy (le_of_not_ge hu)
      apply (mul_le_mul_of_nonneg_left (log_term (Nat.prime_of_mem_primeFactors hp)) ht.le).trans
      exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 2/(p:ℝ))).trans_eq (by ring)
    _ ≤ ∑ p ∈ q.primeFactors, 2*(Real.log p / p) := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hp _ => ?_
      have := Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le :
        (1:ℝ) ≤ p)
      positivity
    _ ≤ _ := by
      rw [← mul_sum,hx]
      field_simp
      linarith

/-- Truncating at the power 8κ of log X costs a bounded factor,
uniformly even for highly composite q. -/
theorem truncated (hk : 0 < κ) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ X →
      total q ≤ (2*Real.exp (4/κ))*Pairs.mass 0 q.primeFactors (((Real.log X)^κ)^8) := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop (2:ℝ)),
    ((Real.tendsto_log_atTop.comp (tendsto_rpow_atTop hk)).comp Real.tendsto_log_atTop).eventually
        (eventually_ge_atTop (4:ℝ))] with X hL hl hh q hq hu
  let Y := (Real.log X)^κ
  have hy : 1 ≤ Y := Real.one_le_rpow hL hk.le
  let s := small q Y
  have hs : s ⊆ q.primeFactors := filter_subset _ _
  have hi : Pairs.mass 0 s (Y^8) ≤ Pairs.mass 0 q.primeFactors (Y^8) := by
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ hp _ =>
      (signal_pos 0 (subprimes (primes_of q) (included hp))).le)
    exact fun _ hp => mem_filter.mpr ⟨mem_powerset.mpr ((included hp).trans hs),(mem_filter.mp hp).2⟩
  rw [separate q Y]
  apply (mul_le_mul_of_nonneg_left (omitted hu hL hl hk)
    (full_pos _ (subprimes (primes_of q) hs)).le).trans
  apply (mul_le_mul_of_nonneg_right ((short_mass (small_base q Y) hy hh).trans
    (mul_le_mul_of_nonneg_left hi (by norm_num))) (Real.exp_pos _).le).trans_eq
  unfold Y
  ring

end
end PrimeVariance.ConductorSieve
