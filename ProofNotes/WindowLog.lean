module

public import ProofNotes.WindowParity
public import ProofNotes.CountBlock
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Replacing the logarithm of a prime by that of the right endpoint -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.Endpoints
@[expose] public section

open Pairs Unweighted Mixed BandOverlap

variable {x X Y Z C A D ε δ : ℝ} {S T : Finset ℕ} {d h n m p q : ℕ}
variable {g : ℕ → ℕ} {w : ℕ → ℝ} {c : ℕ → ℂ}

/-- No hypothesis about primes in short intervals is used for this loss.
The prefix bound is the ordinary Chebyshev estimate on [1,j]. -/
theorem prime_gap (t : Window x Z) :
    (∑ p ∈ localPrimes x Z, Real.log p*(Real.log (x+Z)-Real.log p)) ≤
      2*Z*(Real.log 4+4) := by
  let I := interval x Z
  let P := localPrimes x Z
  have hs : P ⊆ I := filter_subset _ _
  have hi (p : ℕ) (hp : p ∈ P) : 0 < (p:ℝ) :=
    Nat.cast_pos.mpr (mem_filter.mp hp).2.pos
  have hl (p : ℕ) (hp : p ∈ P) : 0 ≤ Real.log p :=
    Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
  have he (p : ℕ) (hp : p ∈ P) : Real.log (x+Z)-Real.log p ≤
      ∑ j ∈ I, if p ≤ j then 1/(j:ℝ) else 0 := by
    have hh := hs hp
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hh
    have hm : {j ∈ I | p ≤ j} = Icc p ⌊x+Z⌋₊ := by
      ext j
      simp only [I,interval,mem_Icc,mem_filter,mem_Ioc]
      omega
    rw [← sum_filter,hm]
    have hx := zero_lt_one.trans t.end_lt
    let F (i : ℕ) := Real.log i
    calc
      _ ≤ F (⌊x+Z⌋₊+1)-F p := by
        apply sub_le_sub _ le_rfl
        apply Real.log_le_log hx
        simpa using (Nat.lt_floor_add_one (x+Z)).le
      _ = ∑ j ∈ Icc p ⌊x+Z⌋₊, (F (j+1)-F j) := (sum_Icc_sub hu F).symm
      _ ≤ _ := by
        refine sum_le_sum fun j hj => ?_
        have hj' := (hi p hp).trans_le (Nat.cast_le.mpr (mem_Icc.mp hj).1)
        unfold F
        rw [Nat.cast_add,Nat.cast_one,← Real.log_div (by positivity) hj'.ne']
        exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp; ring)
  calc
    _ ≤ ∑ p ∈ P, ∑ j ∈ I, if p ≤ j then Real.log p * (1/(j:ℝ)) else 0 := by
      refine sum_le_sum fun p hp => ?_
      apply (mul_le_mul_of_nonneg_left (he p hp) (hl p hp)).trans_eq
      simp only [mul_sum,mul_ite,mul_zero]
    _ ≤ ∑ _j ∈ I, (Real.log 4+4) := by
      rw [sum_comm]
      refine sum_le_sum fun j hj => ?_
      have hj' : 0 < (j:ℝ) := Nat.cast_pos.mpr (within_initial _ _ (t.subset hj)).1
      rw [← sum_filter,← sum_mul,← div_eq_mul_one_div,div_le_iff₀ hj']
      refine le_trans ?_ (Chebyshev.psi_le_const_mul_self hj'.le)
      rw [← initial_psi]
      apply le_trans (b := ∑ p ∈ P with p ≤ j, Λ p)
      · exact le_of_eq (sum_congr rfl fun p hp =>
          (vonMangoldt_apply_prime (mem_filter.mp (mem_filter.mp hp).1).2).symm)
      · refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
        intro p hp
        obtain ⟨hm,hu⟩ := mem_filter.mp hp
        exact (in_initial hj'.le p).mpr ⟨(mem_filter.mp hm).2.pos,Nat.cast_le.mpr hu⟩
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (window_length t.start t.lt.le) (by positivity)

theorem gap_squares (t : Window x Z) :
    ∑ p ∈ localPrimes x Z, (Real.log (x+Z)-Real.log p)^2 ≤ 64*Z := by
  by_cases hx : x ≤ Z
  · have hs : localPrimes x Z ⊆ primes (x+Z) := by
      intro p hp
      exact mem_filter.mpr ⟨t.subset (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
    exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans
      ((log_square_total t.end_lt.le).trans (by linarith))
  have hz := zero_lt_one.trans t.lt
  calc
    _ ≤ ∑ _p ∈ localPrimes x Z, (1:ℝ) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hl,hu⟩ := (Pairs.mem_interval t.start hz.le).mp (mem_filter.mp hp).1
      have hp' := t.start.trans_lt hl
      have hn := Real.log_le_log hp' hu
      have hh := Real.log_le_log (zero_lt_one.trans t.end_lt)
        (show x+Z ≤ 2*p by linarith)
      rw [Real.log_mul (by norm_num) hp'.ne'] at hh
      exact (pow_le_pow_left₀ (sub_nonneg.mpr hn)
        (show Real.log (x+Z)-Real.log p ≤ 1 by linarith [Real.log_two_lt_d9]) 2).trans_eq
          (one_pow _)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact (Nat.cast_le.mpr (card_filter_le _ _)).trans
        ((window_length t.start t.lt.le).trans (by linarith))

theorem replace_log (t : Window x Z) :
    ∑ p ∈ localPrimes x Z, Real.log (x+Z)*(Real.log (x+Z)-Real.log p) ≤ 80*Z := by
  have he (p : ℕ) : Real.log (x+Z)*(Real.log (x+Z)-Real.log p) =
      Real.log p*(Real.log (x+Z)-Real.log p) + (Real.log (x+Z)-Real.log p)^2 := by ring
  rw [sum_congr rfl (fun p _ => he p),sum_add_distrib]
  have hz := zero_lt_one.trans t.lt
  linarith [gap_squares t,prime_gap t,mul_le_mul_of_nonneg_left
    (Real.log_le_self (by norm_num : (0:ℝ) ≤ 4)) hz.le]

/-- Only indices prime to q enter the projected character sums. -/
theorem removed_gap [NeZero q] (t : Window x Z) (hq : (q:ℝ) ≤ Z) :
    ∑ p ∈ localPrimes x Z with ¬p.Coprime q, Real.log (x+Z)*Real.log p ≤ 48*Z := by
  have hz := zero_lt_one.trans t.lt
  rw [← mul_sum]
  have hs : {p ∈ localPrimes x Z | ¬p.Coprime q} ⊆ q.primeFactors := by
    intro p hp
    obtain ⟨hp,hn⟩ := mem_filter.mp hp
    have hh := (mem_filter.mp hp).2
    exact Nat.mem_primeFactors.mpr ⟨hh,Classical.byContradiction
      fun hd => hn (hh.coprime_iff_not_dvd.mpr hd),NeZero.ne _⟩
  have ht : ∑ p ∈ q.primeFactors, Real.log p ≤ Real.log Z := by
    rw [← Real.log_prod,← Nat.cast_prod]
    · refine Real.log_le_log ?_ ((Nat.cast_le.mpr
        (Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q))).trans hq)
      exact Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd q) (NeZero.pos q))
    · exact fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hm := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => Real.log p) hs
    (fun p hp _ => Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
  calc
    _ ≤ Real.log (x+Z)*Real.log Z :=
      mul_le_mul_of_nonneg_left (hm.trans ht) (Real.log_pos t.end_lt).le
    _ ≤ 3*Real.log Z*Real.log Z := mul_le_mul_of_nonneg_right t.log_le (Real.log_pos t.lt).le
    _ ≤ _ := by linarith [Unweighted.log_cost t.lt.le,show √Z ≤ Z from
        (Real.sqrt_le_iff.mpr ⟨hz.le,by nlinarith [t.lt]⟩)]

theorem power_gap :
    ∀ᶠ Z : ℝ in atTop, ∀ {x : ℝ}, Window x Z →
      ∑ n ∈ interval x Z, Real.log (x+Z)*excess n ≤ Z := by
  filter_upwards [translated_losses] with Z hl x t
  rw [← mul_sum,mul_comm]
  apply le_trans _ (hl t)
  apply mul_le_mul_of_nonneg_right _ (Real.log_pos t.end_lt).le
  refine sum_le_sum fun n _ => ?_
  unfold losses
  apply le_add_of_nonneg_right
  split_ifs
  · exact (Real.log_pos t.end_lt).le
  · exact le_rfl

end
end PrimeVariance.Endpoints
