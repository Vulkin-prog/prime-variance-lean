module

public import ProofNotes.LateDiagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separating the small primes and the proper powers -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.ConductorSieve
@[expose] public section

open Pairs BandOverlap
variable {q d e p n m i j : ℕ} {u s t v w : Finset ℕ}
variable {X Y Z R T C D H L B E M N a b c r ρ κ δ ε η : ℝ} {σ : Sign}

open Endpoints Mixed Unweighted
variable {x : ℝ} {a₁ a₂ z : ℕ → ℂ} {g h : ℕ → ℝ} {S : Finset ℕ}

def regularPrime (x Z : ℝ) (n : ℕ) :=
  n.Prime ∧ x+Z ≤ n*(Real.log Z)^8

def bulk (x Z : ℝ) (z : ℕ → ℂ) (n : ℕ) :=
  if regularPrime x Z n then z n else 0

def remainderTerm (x Z : ℝ) (z : ℕ → ℂ) (n : ℕ) :=
  if regularPrime x Z n then 0 else z n

theorem restore (x Z : ℝ) (z : ℕ → ℂ) (χ : DC q) :
    evalSum (interval x Z) z χ =
    evalSum (interval x Z) (bulk x Z z) χ + evalSum (interval x Z) (remainderTerm x Z z) χ := by
  rw [evalSum,evalSum,evalSum,← sum_add_distrib]
  exact sum_congr rfl fun n _ => by
    by_cases h : regularPrime x Z n <;> simp [h,bulk,remainderTerm]

theorem early_prime (t : Endpoints.Window x Z) (hL : 2 ≤ Real.log Z)
    (hn : n ∈ interval x Z) (hp : n.Prime) (hb : ¬regularPrime x Z n) :
    (n:ℝ) ≤ 2*Z/(Real.log Z)^8 := by
  have hn' := ((Pairs.mem_interval t.start (zero_le_one.trans t.lt.le)).mp hn).1
  have hh : n*(Real.log Z)^8 < x+Z := lt_of_not_ge (fun h => hb ⟨hp,h⟩)
  have he : (2:ℝ) ≤ (Real.log Z)^8 := le_trans
    (by norm_num : (2:ℝ) ≤ 2^8) (pow_le_pow_left₀ (by norm_num) hL 8)
  have h₀ : 0 < Real.log Z := Real.log_pos t.lt
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) n)]

theorem gap_at_prime (hw : PrimeWeights x Z g) (hv : PrimeWeights x Z h)
    (hn : n ∈ interval x Z) (hp : n.Prime) :
    difference g h n ≤ Real.log (x+Z)-Real.log n := by
  rw [difference,abs_le]
  exact ⟨by linarith [hw.low n hn hp,(hv.bound.2 n hn).2.1],
    by linarith [hv.low n hn hp,(hw.bound.2 n hn).2.1]⟩

theorem remainder_weight (t : Endpoints.Window x Z) (hL : 2 ≤ Real.log Z)
    (hw : PrimeWeights x Z g) (hv : PrimeWeights x Z h)
    (hn : n ∈ interval x Z) (hb : ¬regularPrime x Z n) :
    difference g h n ^ 2 ≤
      (if (n:ℝ) ≤ 2*Z/(Real.log Z)^8 then (3*Real.log Z)^2 else 0) +
        (3*Real.log Z)*excess n := by
  obtain ⟨hl,hu,hh⟩ := (adm_difference hw hv).2 n hn
  have hi := hu.trans t.log_le
  have h₀ := Real.log_pos t.lt
  by_cases hp : n.Prime
  · rw [ite_eq_left (early_prime t hL hn hp hb),excess_zero hp,mul_zero,add_zero]
    exact pow_le_pow_left₀ hl hi 2
  · apply le_add_of_nonneg_of_le (by split_ifs <;> positivity)
    rw [excess,ite_eq_right hp,sub_zero,sq]
    exact mul_le_mul hi (hh hp) hl (by positivity)

theorem power_discard :
    ∀ᶠ Z : ℝ in atTop, ∀ {x : ℝ}, Endpoints.Window x Z →
      3*Real.log Z*(∑ n ∈ interval x Z, excess n) ≤ Z/(Real.log Z)^6 := by
  obtain ⟨C,hC,h⟩ := local_powers
  filter_upwards [(isLittleO_log_rpow_rpow_atTop 7
    (by norm_num : (0:ℝ) < 1/2)).def (by positivity : 0 < 1/(3*C))] with Z hl x t
  have hp := zero_lt_one.trans t.lt
  have hh := Real.log_pos t.lt
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hh.le _),
    abs_of_nonneg (Real.rpow_nonneg hp.le _),← Real.sqrt_eq_rpow,
    show (7:ℝ) = ((7:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hl
  have h₀ : 3*C*(Real.log Z)^7 ≤ √Z := by field_simp at hl; linarith
  rw [interval_excess x hp.le,le_div_iff₀ (by positivity)]
  have he := h t.start t.lt.le t.limit
  calc
    _ ≤ 3*Real.log Z*(C*√Z)*Real.log Z^6 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)
    _ = (3*C*(Real.log Z)^7)*√Z := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h₀ (Real.sqrt_nonneg Z)).trans_eq
      (Real.mul_self_sqrt hp.le)

theorem early_mass (t : Endpoints.Window x Z) :
    (∑ n ∈ interval x Z, if (n:ℝ) ≤ 2*Z/(Real.log Z)^8 then (3*Real.log Z)^2 else 0) ≤
      18*Z/(Real.log Z)^6 := by
  have hz := zero_lt_one.trans t.lt
  have hL := Real.log_pos t.lt
  let V := 2*Z/(Real.log Z)^8
  have hV : 0 ≤ V := by unfold V; positivity
  have hs : (interval x Z).filter (fun n : ℕ => (n:ℝ) ≤ V) ⊆ initial V := by
    intro n hn
    obtain ⟨hm,hu⟩ := mem_filter.mp hn
    exact (Unweighted.in_initial hV n).mpr ⟨(within_initial _ _ (t.subset hm)).1,hu⟩
  have hi : ((initial V).card:ℝ) ≤ V := by
    rw [initial,Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.floor_le hV
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hs)).trans hi)
    (sq_nonneg _)).trans_eq (by unfold V; field_simp; ring)

theorem remainder_sum :
    ∀ᶠ Z : ℝ in atTop, ∀ {x B : ℝ} {g h : ℕ → ℝ} {z : ℕ → ℂ},
      Endpoints.Window x Z → PrimeWeights x Z g → PrimeWeights x Z h →
      (∀ n ∈ interval x Z, ‖z n‖ ≤ B) →
      ∑ n ∈ interval x Z, ‖remainderTerm x Z (modulate (g-h) z) n‖^2 ≤
        B^2*(19*Z/(Real.log Z)^6) := by
  filter_upwards [power_discard,Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (2:ℝ))] with Z hp hL x B g h z t hw hv hz
  let R (n : ℕ) := (if (n:ℝ) ≤ 2*Z/(Real.log Z)^8 then (3*Real.log Z)^2 else 0) +
    3*Real.log Z*excess n
  have hr : ∑ n ∈ interval x Z, R n ≤ 19*Z/(Real.log Z)^6 := by
    unfold R
    rw [sum_add_distrib,← mul_sum]
    exact (add_le_add (early_mass t) (hp t)).trans_eq (by ring)
  apply le_trans _ (mul_le_mul_of_nonneg_left hr (sq_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  by_cases hb : regularPrime x Z n
  · rw [remainderTerm,ite_eq_left hb,norm_zero,zero_pow (by decide)]
    have hi := excess_nonneg n
    have hl := Real.log_pos t.lt
    unfold R
    split_ifs <;> positivity
  · rw [remainderTerm,ite_eq_right hb]
    have hi := pow_le_pow_left₀ (norm_nonneg _) (sub_bound hz g h n hn) 2
    rw [mul_pow] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left (remainder_weight t hL hw hv hn hb)
      (sq_nonneg _))

theorem bulk_diagonal (t : Endpoints.Window x Z) (hw : PrimeWeights x Z g)
    (hv : PrimeWeights x Z h) (hz : ∀ n ∈ interval x Z, ‖z n‖ ≤ B) (q : ℕ) :
    Endpoints.diagonal q (interval x Z) (bulk x Z (modulate (g-h) z)) ≤
      B^2*(1376*Z/Real.log Z) := by
  have h₀ := zero_lt_one.trans t.lt
  have h₁ := Real.log_pos t.lt
  have h₂ : (∑ p ∈ localPrimes x Z, (Real.log (x+Z)-Real.log p)^2) ≤ 1376*Z/Real.log Z := by
    rw [le_div_iff₀ h₁,mul_comm]
    exact (mul_le_mul_of_nonneg_right (Real.log_le_log h₀ (le_add_of_nonneg_left t.start))
      (sum_nonneg fun _ _ => sq_nonneg _)).trans (square_log_window t)
  apply le_trans _ (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))
  rw [Endpoints.diagonal,localPrimes,sum_filter,mul_sum]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (units_sub q _) (fun _ _ _ => sq_nonneg _)) ?_
  refine sum_le_sum fun n hn => ?_
  by_cases hb : regularPrime x Z n
  · rw [bulk,ite_eq_left hb,ite_eq_left hb.1]
    have hi := pow_le_pow_left₀ (norm_nonneg _) (sub_bound hz g h n hn) 2
    rw [mul_pow] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (abs_nonneg _) (gap_at_prime hw hv hn hb.1) 2) (sq_nonneg _))
  · rw [bulk,ite_eq_right hb,norm_zero,zero_pow (by decide)]
    split_ifs <;> positivity

theorem late_major (hδ : 0 < δ) :
    ∀ᶠ Z : ℝ in atTop, ∀ {x B : ℝ} {g h : ℕ → ℝ} {z : ℕ → ℂ},
      Endpoints.Window x Z → PrimeWeights x Z g → PrimeWeights x Z h →
      (∀ n ∈ interval x Z, ‖z n‖ ≤ B) →
      ∀ n ∈ interval x Z, ‖bulk x Z (modulate (g-h) z) n‖ ≤
        (B*(Real.log Z)^δ/Real.log Z)*on_primes (fun _ => Real.log (x+Z)) n := by
  filter_upwards [Real.tendsto_log_atTop.eventually
    (Endpoints.log_cost hδ (by norm_num : (0:ℝ) < 1/8))]
    with Z hl x B g h z t hw hv hz n hn
  have hh := Real.log_pos t.lt
  have hB := (norm_nonneg _).trans (hz n hn)
  have he := (t.counts.bound.2 n hn).1
  by_cases hb : regularPrime x Z n
  · have hi := Real.log_le_log (zero_lt_one.trans t.end_lt) hb.2
    have hu := hb.1.pos
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_ofNat] at hi
    have h₀ : difference g h n ≤ (Real.log Z)^δ :=
      (gap_at_prime hw hv hn hb.1).trans (by linarith)
    rw [bulk,ite_eq_left hb,on_primes,ite_eq_left hb.1]
    apply (sub_bound hz g h n hn).trans
    apply (mul_le_mul_of_nonneg_left h₀ hB).trans
    exact (div_mul_cancel₀ _ hh.ne').ge.trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (zero_lt_one.trans t.lt) (le_add_of_nonneg_left t.start))
      (by positivity))
  · rw [bulk,ite_eq_right hb,norm_zero]
    exact mul_nonneg (by positivity) he

end
end PrimeVariance.ConductorSieve
