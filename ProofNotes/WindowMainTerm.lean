module

public import ProofNotes.WindowLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A comparison with the unreduced first moment, uniform in the modulation -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.Endpoints
@[expose] public section

open Pairs Unweighted Mixed BandOverlap

variable {x X Y Z C A D ε δ : ℝ} {S T : Finset ℕ} {d h n m p q : ℕ}
variable {g : ℕ → ℕ} {w : ℕ → ℝ} {c : ℕ → ℂ}

/-- The permitted prime weights interpolate between log p and the logarithm
of the endpoint. The proper powers can be kept or dropped. -/
structure PrimeWeights (x Z : ℝ) (w : ℕ → ℝ) : Prop where
  bound : allowed (x+Z) (interval x Z) w
  low : ∀ p ∈ interval x Z, p.Prime → Real.log p ≤ w p

def gap (x Z : ℝ) (q : ℕ) (n : ℕ) :=
  Real.log (x+Z)*excess n +
    (if n.Prime then Real.log (x+Z)*(Real.log (x+Z)-Real.log n) else 0) +
    if n.Prime ∧ ¬n.Coprime q then Real.log (x+Z)*Real.log n else 0

theorem gap_bound :
    ∀ᶠ Z : ℝ in atTop, ∀ {x : ℝ}, Window x Z →
      ∀ q : ℕ, ∀ [NeZero q], (q:ℝ) ≤ Z → ∑ n ∈ interval x Z, gap x Z q n ≤ 129*Z := by
  filter_upwards [power_gap] with Z hp x t q hq hu
  simp only [gap,sum_add_distrib,← sum_filter]
  have he : {n ∈ interval x Z | n.Prime ∧ ¬n.Coprime q} =
      {n ∈ localPrimes x Z | ¬n.Coprime q} := by rw [localPrimes,filter_filter]
  rw [he]
  apply (add_le_add (add_le_add (hp t) (replace_log t)) (removed_gap t hu)).trans_eq
  ring

theorem gap_one (t : Window x Z) (hw : PrimeWeights x Z w) (q : ℕ)
    (hn : n ∈ interval x Z) :
    |(if n.Coprime q then w n^2 else 0) - Real.log (x+Z)*Λ n| ≤ gap x Z q n := by
  obtain ⟨hl,hu,hh⟩ := hw.bound.2 n hn
  have he := Real.log_pos t.end_lt
  have hΛ : 0 ≤ Λ n := vonMangoldt_nonneg
  unfold gap
  by_cases hp : n.Prime
  · have hn' := hw.low n hn hp
    have h₀ : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hp.one_le)
    have h₁ := hn'.trans hu
    have h₂ := mul_nonneg he.le (sub_nonneg.mpr h₁)
    simp only [hp,true_and,excess_zero hp,vonMangoldt_apply_prime hp,ite_true,mul_zero,zero_add]
    by_cases hc : n.Coprime q
    · rw [ite_eq_left hc,ite_eq_right (not_not.mpr hc),add_zero]
      rw [abs_le]
      constructor <;> nlinarith
    · rw [ite_eq_right hc,ite_eq_left hc,zero_sub,abs_neg,
        abs_of_nonneg (mul_nonneg he.le h₀)]
      exact le_add_of_nonneg_left h₂
  · have hi : w n^2 ≤ Real.log (x+Z)*Λ n :=
      (pow_two (w n)).le.trans (mul_le_mul hu (hh hp) hl he.le)
    simp only [hp,excess,ite_false,false_and,sub_zero,add_zero]
    split_ifs <;> rw [abs_le] <;> constructor <;> nlinarith

def modulate (w : ℕ → ℝ) (c : ℕ → ℂ) (n : ℕ) := (w n:ℂ)*c n

def reference (x Z : ℝ) (c : ℕ → ℂ) :=
  Real.log (x+Z) * ∑ n ∈ interval x Z, Λ n * ‖c n‖^2

theorem modulate_bound (hw : PrimeWeights x Z w) (hc : ∀ n ∈ interval x Z, ‖c n‖ ≤ A)
    (n : ℕ) (hn : n ∈ interval x Z) : ‖modulate w c n‖ ≤ A*w n := by
  have hn' := (hw.bound.2 n hn).1
  rw [modulate,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn',mul_comm]
  exact mul_le_mul_of_nonneg_right (hc n hn) hn'

/-- The factor 129 covers both ends of the interval, proper powers
and the exceptional primes dividing q. -/
theorem uniform_diagonal :
    ∀ᶠ Z : ℝ in atTop, ∀ {x A : ℝ} {w : ℕ → ℝ} {c : ℕ → ℂ},
      Window x Z → PrimeWeights x Z w → (∀ n ∈ interval x Z, ‖c n‖ ≤ A) →
      ∀ q : ℕ, ∀ [NeZero q], (q:ℝ) ≤ Z →
        |diagonal q (interval x Z) (modulate w c) - reference x Z c| ≤ 129*Z*A^2 := by
  filter_upwards [gap_bound] with Z hg x A w c t hw hc q hq hu
  simp only [diagonal,units,sum_filter,reference,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (hg t q hu) (sq_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun n hn => ?_
  have hi := gap_one t hw q hn
  have hj := (abs_nonneg _).trans hi
  rw [modulate,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  have h₀ : (if n.Coprime q then w n^2 * ‖c n‖^2 else 0) =
      (if n.Coprime q then w n^2 else 0) * ‖c n‖^2 := by rw [ite_mul,zero_mul]
  rw [h₀,← mul_assoc,← sub_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖c n‖)]
  exact mul_le_mul hi (pow_le_pow_left₀ (norm_nonneg _) (hc n hn) 2) (sq_nonneg _) hj

/-- A two-sided estimate for class variance in terms of actual primes. -/
theorem reduced_estimate :
    ∀ᶠ Z : ℝ in atTop, ∀ {x A : ℝ} {w : ℕ → ℝ} {c : ℕ → ℂ},
      Window x Z → PrimeWeights x Z w → (∀ n ∈ interval x Z, ‖c n‖ ≤ A) →
      ∀ q : ℕ, ∀ [NeZero q], (q:ℝ) ≤ Z →
        |liftedMass q (evalSum (interval x Z) (modulate w c)) - reference x Z c| ≤
          A^2 * (Cclass + 129) * Z^2/q.totient := by
  filter_upwards [class_comparison,uniform_diagonal] with Z h hd x A w c t hw hc q hq hu
  have hp := totient_pos q
  have h₁ := h t hw.bound (modulate_bound hw hc) q
  have h₂ := hd t hw hc q hu
  apply (abs_sub_le _ (diagonal q (interval x Z) (modulate w c)) _).trans
  apply (add_le_add h₁ h₂).trans
  have ht := (Nat.cast_le.mpr (Nat.totient_le q) : (q.totient:ℝ) ≤ q).trans hu
  field_simp
  have hz := zero_lt_one.trans t.lt
  nlinarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ A^2*Z)]

theorem primitive_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in atTop, ∀ {x A : ℝ} {w : ℕ → ℝ} {c : ℕ → ℂ},
      Window x Z → PrimeWeights x Z w → (∀ n ∈ interval x Z, ‖c n‖ ≤ A) →
      ∀ q : ℕ, ∀ [NeZero q], (q:ℝ) ≤ Z → ∀ σ, 0 < (family q σ).card →
        |mean q σ (fun χ => ‖evalSum (interval x Z) (modulate w c) χ‖^2) - reference x Z c| ≤
          A^2 * C * Z^2 * ((2:ℝ)^q.primeFactors.card*(1+Real.log (Real.log Z))) /
            (family q σ).card := by
  obtain ⟨C,hC,h⟩ := parity_comparison
  refine ⟨C+129,by positivity,?_⟩
  filter_upwards [h,uniform_diagonal,Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))]
    with Z ht hd hl x A w c t hw hc q hq hu σ hσ
  have hσ' : (0:ℝ) < (family q σ).card := Nat.cast_pos.mpr hσ
  have h₁ := ht t hw.bound (modulate_bound hw hc) q hu σ hσ
  have h₂ := hd t hw hc q hu
  apply (abs_sub_le _ (diagonal q (interval x Z) (modulate w c)) _).trans
  apply (add_le_add h₁ h₂).trans
  have hi : ((family q σ).card:ℝ) ≤ Z :=
    (Nat.cast_le.mpr ((card_le_totient _).trans (Nat.totient_le _))).trans hu
  have hz := zero_lt_one.trans t.lt
  have hv : 1 ≤ (2:ℝ)^q.primeFactors.card*(1+Real.log (Real.log Z)) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (le_add_of_nonneg_right (Real.log_nonneg hl))
  have hk := hi.trans (le_mul_of_one_le_right hz.le hv)
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hk (sq_nonneg A)]

end
end PrimeVariance.Endpoints
