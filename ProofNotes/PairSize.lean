module

public import ProofNotes.PairFormula
public import ProofNotes.CountingPowers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The diagonal and the subtraction in (1.3) -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology
noncomputable section
namespace PrimeVariance.Pairs
@[expose] public section

open Unweighted

variable {X Y α δ ε η C : ℝ} {q p : ℕ}

/-- The diagonal for the full Mangoldt weight, and its restriction to primes. -/
def diagonal (q : ℕ) (X : ℝ) :=
  ∑ n ∈ initial X with n.Coprime q, Λ n ^ 2

def reduced (q : ℕ) (X : ℝ) := (primes X).filter (fun n => n.Coprime q)
def weighted (q : ℕ) (X : ℝ) := ∑ p ∈ reduced q X, Real.log p
def primeSquare (q : ℕ) (X : ℝ) := ∑ p ∈ reduced q X, Real.log p ^ 2

theorem reduced_prime (h : p ∈ reduced q X) : p.Prime :=
  (mem_filter.mp (mem_filter.mp h).1).2

theorem reduced_sub (q : ℕ) (X : ℝ) : reduced q X ⊆ {n ∈ initial X | n.Coprime q} := by
  intro p hp
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩

theorem prime_logs (X : ℝ) : ∑ p ∈ primes X, Real.log p = Chebyshev.theta X := by
  rw [primes,← interval_zero]
  simp [Chebyshev.theta,interval]

theorem removed (q : ℕ) [NeZero q] (X : ℝ) :
    Chebyshev.theta X - Real.log q ≤ weighted q X := by
  have hsub : {p ∈ primes X | ¬p.Coprime q} ⊆ q.primeFactors := by
    intro p hp
    obtain ⟨hp,hn⟩ := mem_filter.mp hp
    have h := (mem_filter.mp hp).2
    exact Nat.mem_primeFactors.mpr ⟨h,Classical.byContradiction fun hd => hn (h.coprime_iff_not_dvd.mpr hd),
      NeZero.ne q⟩
  have hm : (∑ p ∈ primes X with ¬p.Coprime q, Real.log p) ≤ Real.log q := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hsub
      (fun p hp _ => Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))) ?_
    have hl := Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q)
    rw [← Real.log_prod,← Nat.cast_prod]
    · refine Real.log_le_log ?_ (by exact_mod_cast hl)
      exact_mod_cast Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd q) (NeZero.pos q)
    · exact fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  have he := sum_filter_add_sum_filter_not (primes X) (fun p => p.Coprime q)
    (fun p => Real.log p)
  rw [prime_logs] at he
  unfold weighted reduced
  linarith

theorem mass_sandwich (q : ℕ) [NeZero q] (X : ℝ) :
    weighted q X ≤ psiUnits q X ∧ psiUnits q X ≤ Chebyshev.psi X := by
  simp only [psiUnits,unitMass,← sum_filter]
  constructor
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (reduced_sub q X)
      (fun _ _ _ => vonMangoldt_nonneg))
    exact (sum_congr rfl fun _ hp => (vonMangoldt_apply_prime (reduced_prime hp)).symm).le
  · rw [← initial_psi]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => vonMangoldt_nonneg)

theorem diagonal_sandwich (q : ℕ) [NeZero q] (hx : 0 ≤ X) :
    primeSquare q X ≤ diagonal q X ∧ diagonal q X ≤ psiUnits q X * Real.log X := by
  constructor
  · unfold diagonal
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (reduced_sub q X)
      (fun p _ _ => sq_nonneg (Λ p)))
    exact (sum_congr rfl fun p hp =>
      congrArg (· ^ 2) (vonMangoldt_apply_prime (reduced_prime hp)).symm).le
  · simp only [diagonal,psiUnits,unitMass,← sum_filter,sum_mul]
    refine sum_le_sum fun n hn => ?_
    obtain ⟨hl,hu⟩ := (in_initial hx n).mp (mem_filter.mp hn).1
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (vonMangoldt_le_log.trans (Real.log_le_log (by positivity) hu)) vonMangoldt_nonneg

/-- Retain only primes greater than Y. The removed primes dividing q cost
at most log q in the first power of the logarithm. -/
theorem square_lower (q : ℕ) [NeZero q] (hy : 1 ≤ Y) (X : ℝ) :
    (Chebyshev.theta X - Real.log q - Chebyshev.theta Y) * Real.log Y ≤ primeSquare q X := by
  let S := (reduced q X).filter (fun p : ℕ => (p:ℝ) ≤ Y)
  let T := (reduced q X).filter (fun p : ℕ => ¬(p:ℝ) ≤ Y)
  have he : (∑ p ∈ S, Real.log p) + (∑ p ∈ T, Real.log p) = weighted q X :=
    sum_filter_add_sum_filter_not (reduced q X) (fun p => (p:ℝ) ≤ Y) (fun p => Real.log p)
  have hs : S ⊆ primes Y := by
    intro p hp
    obtain ⟨hp,hu⟩ := mem_filter.mp hp
    have h := reduced_prime hp
    exact mem_filter.mpr ⟨(in_initial (zero_le_one.trans hy) p).mpr ⟨h.pos,hu⟩,h⟩
  have hh : (∑ p ∈ S, Real.log p) ≤ Chebyshev.theta Y := by
    rw [← prime_logs]
    exact sum_le_sum_of_subset_of_nonneg hs (fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le))
  have hl : Chebyshev.theta X - Real.log q - Chebyshev.theta Y ≤ ∑ p ∈ T, Real.log p :=
    by linarith [removed q X]
  refine le_trans (mul_le_mul_of_nonneg_right hl (Real.log_nonneg hy)) ?_
  unfold primeSquare
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset _ _ : T ⊆ reduced q X)
    (fun p _ _ => sq_nonneg _))
  refine sum_le_sum fun p hp => ?_
  have h := (not_le.mp (mem_filter.mp hp).2).le
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans_le hy) h)
    (Real.log_nonneg (hy.trans h))

theorem log_cost (he : 0 < ε) : ∀ᶠ X : ℝ in atTop, Real.log X ≤ ε * X := by
  filter_upwards [eventually_ge_atTop (1:ℝ),Real.isLittleO_log_id_atTop.def he] with X hx h
  simpa only [Real.norm_eq_abs,id,abs_of_nonneg (Real.log_nonneg hx),
    abs_of_nonneg (zero_le_one.trans hx)] using h

/-- All four quantities have the expected leading term, uniformly up to q=X.
The same proof in fact allows log q to be any sufficiently small multiple of X. -/
theorem main_terms (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q], Real.log q ≤ ε/4*X →
      (1-ε)*X ≤ weighted q X ∧ psiUnits q X ≤ (1+ε)*X ∧
      (1-ε)*X*Real.log X ≤ primeSquare q X ∧ diagonal q X ≤ (1+ε)*X*Real.log X := by
  let η := min (ε/4) (1/4)
  have ha : 0 < η := by unfold η; positivity
  have he₁ : η ≤ ε/4 := min_le_left _ _
  have he₂ : η ≤ 1/4 := min_le_right _ _
  filter_upwards [eventually_ge_atTop (1:ℝ),
    Chebyshev.tendsto_theta_div_atTop.eventually_const_le (show 1-ε/4 < 1 by linarith),
    Chebyshev.tendsto_psi_div_atTop.eventually_le_const (show 1 < 1+ε by linarith),
    small_power (t := 1-η) (B := Real.log 4) (by linarith) (show 0 < ε/4 by positivity)]
    with X hx ht hp hy
  intro q hq hlog
  have hx' := zero_lt_one.trans_le hx
  have hL := Real.log_nonneg hx
  have ht := (le_div_iff₀ hx').mp ht
  have hp := (div_le_iff₀ hx').mp hp
  have hm := (mass_sandwich q X).2.trans hp
  refine ⟨by linarith [removed q X,mul_pos he hx'],hm,?_,
    (diagonal_sandwich q hx'.le).2.trans (mul_le_mul_of_nonneg_right hm hL)⟩
  have hY := Real.one_le_rpow hx (show 0 ≤ 1-η by linarith)
  refine le_trans ?_ (square_lower q hY X)
  rw [Real.log_rpow hx',← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hL
  have hy' := (Chebyshev.theta_le_log4_mul_x (zero_le_one.trans hY)).trans hy
  have hb : (1-3*ε/4)*X ≤ Chebyshev.theta X - Real.log q -
      Chebyshev.theta (X^(1-η)) := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (by linarith : 0 ≤ 1-η))
  rw [mul_right_comm _ X]
  exact mul_le_mul_of_nonneg_right (by nlinarith) hx'.le

/-- The diagonal has leading coefficient one throughout the range of the paper. -/
theorem uniform_main (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ X →
      (1-ε)*X ≤ psiUnits q X ∧ psiUnits q X ≤ (1+ε)*X ∧
      (1-ε)*X*Real.log X ≤ diagonal q X ∧ diagonal q X ≤ (1+ε)*X*Real.log X := by
  filter_upwards [main_terms he,log_cost (show 0 < ε/4 by positivity),
    eventually_ge_atTop (0:ℝ)] with X h hl hx q hq hu
  have hpos := NeZero.pos q
  obtain ⟨hl,hr,hd,hd'⟩ := h (Real.log_le_log (by positivity) hu |>.trans hl)
  exact ⟨hl.trans (mass_sandwich q X).1,hr,hd.trans (diagonal_sandwich q hx).1,hd'⟩

theorem subtract_lower [NeZero q] (hx : 0 ≤ X) (hu : X/2 ≤ psiUnits q X) :
    X^2 / (4*q) ≤ psiUnits q X ^ 2 / q.totient := by
  have ht := totient_pos q
  rw [show X^2/(4*q) = (X/2)^2/q by field_simp; ring]
  exact div_le_div₀ (sq_nonneg _) (by gcongr) ht (by exact_mod_cast Nat.totient_le q)

/-- The subtracted term is at least of order X^(5/4) already for q ≤ C X^(3/4). -/
theorem three_quarters (hc : 0 < C) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ C*X^(3/4:ℝ) →
       X^(5/4:ℝ) / (4*C) ≤ psiUnits q X ^ 2 / q.totient := by
  filter_upwards [uniform_main (show (0:ℝ)<1/2 by norm_num),
    small_power (B := C) (t := 3/4) (by norm_num) zero_lt_one,
    eventually_gt_atTop (0:ℝ)] with X h hs hx q hq hu
  have hpos := NeZero.pos q
  rw [one_mul] at hs
  have hb := (h (hu.trans hs)).1
  refine le_trans ?_ (subtract_lower hx.le (q := q) (by linarith))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he : X^(5/4:ℝ)*X^(3/4:ℝ) = X^2 := by
    rw [← Real.rpow_add hx,show (5/4:ℝ)+3/4 = 2 by norm_num,Real.rpow_two]
  calc
    _ ≤ X^(5/4:ℝ)*(4*(C*X^(3/4:ℝ))) := by gcongr
    _ = _ := by rw [← he]; ring

/-- At every modulus, nonnegative weights give a lower bound just from the diagonal. -/
theorem diagonal_lower [NeZero q] (hx : 0 ≤ X) :
    diagonal q X - psiUnits q X ^ 2 / q.totient ≤ V q X := by
  rw [equation_1_3 q hx]
  exact sub_le_sub (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg))) le_rfl

end
end PrimeVariance.Pairs
