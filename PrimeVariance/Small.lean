module

public import PrimeVariance.ShiftWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Small conductors and the principal term at an arbitrary origin -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

/-- No assumption about the distance of the interval of shifts from zero. -/
structure ShiftRange (X : ℝ) (r : ℕ) (T : Finset ℤ) : Prop where
  pos : 0 < r
  nz : 0 ∉ T
  le : ∀ k ∈ T, ((k*r : ℤ).natAbs : ℝ) ≤ X ^ 2

/-- Fixed data after choosing an outer divisor and the common squarefree factor. -/
structure Block (X K P₀ P : ℝ) (r e u a : ℕ) (T : Finset ℤ) (W : ℤ → ℂ)
    (I : Finset ℕ) (b : ℕ → ℂ) : Prop where
  bounds : Bounds X K
  support : Support I b P₀ P K
  Ppos : 0 < P₀
  Ple : P ≤ X
  ele : (e : ℝ) ≤ X
  local_mem : u ∈ locals e
  factor_mem : a ∈ e.divisors
  shifts : ShiftRange X r T
  weight : ∀ m, ‖W m‖ ≤ K

variable {X K P₀ P : ℝ} {e u a s t r : ℕ} {I N : Finset ℕ} {b A : ℕ → ℂ}
  {W : ℤ → ℂ} {c : Sign} {T : Finset ℤ}

namespace Block

variable (h : Block X K P₀ P r e u a T W I b)
include h

theorem apos : 0 < a := Nat.pos_of_mem_divisors h.factor_mem

theorem epos : 0 < e := Nat.pos_of_ne_zero (Nat.mem_divisors.mp h.factor_mem).2

theorem upos : 0 < u := Nat.pos_of_ne_zero (mem_locals.mp h.local_mem).2.2.ne_zero

theorem ale : a ≤ e := Nat.le_of_dvd h.epos (Nat.dvd_of_mem_divisors h.factor_mem)

theorem ule : u ≤ e := Nat.le_of_dvd h.epos (mem_locals.mp h.local_mem).1

theorem term_le (c : Sign) (N : Finset ℕ) (A : ℕ → ℂ) (s : ℕ) :
    ‖∑ t ∈ partners (slice I e u) P s, term r e u a T c N A W b s t‖ ≤
      (∑ n ∈ N, ‖A n‖) * T.card *
        (K ^ 7 * (a / (e : ℝ)) * (u * (s : ℝ) / P₀)) := by
  have hK := h.bounds.pos
  have hP₀ := h.Ppos
  have hmid (n : ℕ) (k : ℤ) (hk : k ∈ T) :
      ‖W (orient c n + k*r) *
        ∑ t ∈ partners (slice I e u) P s, scalar e u s t b (-(k*r)) *
          primSum (s*a) (orient c n) (-(k*r))‖ ≤
      K ^ 7 * (a / (e : ℝ)) * (u * (s : ℝ) / P₀) := by
    have hk₀ : k ≠ 0 := fun he => h.shifts.nz (he ▸ hk)
    have hr := h.shifts.pos
    have hn : -(k * (r : ℤ)) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hk₀ (by positivity))
    have hh := small_weight h.bounds h.support h.Ple h.epos h.ele h.local_mem h.apos
      h.Ppos s (orient c n) _ hn (by rw [Int.natAbs_neg]; exact h.shifts.le k hk)
    rw [norm_mul]
    apply (mul_le_mul (h.weight _) hh (norm_nonneg _) hK.le).trans_eq
    ring
  rw [term_sum, mul_assoc (∑ n ∈ N, ‖A n‖),sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_sum_le _ _).trans ((sum_le_sum (hmid n)).trans_eq (by rw [sum_const,nsmul_eq_mul]))

/-- The factor u/e does not exceed one when sa=1, for any outer divisor. -/
theorem principal (ha : a = 1) (c : Sign) (N : Finset ℕ) (A : ℕ → ℂ) :
    ‖∑ t ∈ partners (slice I e u) P 1, term r e u a T c N A W b 1 t‖ ≤
      (∑ n ∈ N, ‖A n‖) * T.card * (K ^ 7 / P₀) := by
  have hK := h.bounds.pos
  have he := h.epos
  have hP₀ := h.Ppos
  apply (h.term_le c N A 1).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sum_nonneg fun _ _ => norm_nonneg _)
    (by positivity))
  rw [ha,Nat.cast_one,mul_one,show K ^ 7 * (1 / (e : ℝ)) * (u / P₀) =
    K ^ 7 / P₀ * (u / (e : ℝ)) by ring]
  exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr
    (Nat.cast_le.mpr h.ule))

/-- The same estimate for a short initial segment of the conductor variable. -/
theorem small (c : Sign) (N : Finset ℕ) (A : ℕ → ℂ) {S : ℝ} (hS : 0 ≤ S)
    {F : Finset ℕ} (hF : Within F S) :
    ‖∑ s ∈ F, ∑ t ∈ partners (slice I e u) P s, term r e u a T c N A W b s t‖ ≤
      (∑ n ∈ N, ‖A n‖) * T.card * (K ^ 7 * e * S ^ 2 / P₀) := by
  have hK := h.bounds.pos
  have he := h.epos
  have hP₀ := h.Ppos
  have hn := sum_nonneg (s := N) (f := fun n => ‖A n‖) fun _ _ => norm_nonneg _
  have hx : (a : ℝ)/e ≤ 1 := (div_le_one (by positivity)).mpr (Nat.cast_le.mpr h.ale)
  have hu : (u : ℝ) ≤ e := Nat.cast_le.mpr h.ule
  calc
    _ ≤ ∑ _s ∈ F, (∑ n ∈ N, ‖A n‖) * T.card *
        (K ^ 7 * 1 * (e * S / P₀)) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => (h.term_le c N A s).trans ?_)
      have ht := (hF s hs).2
      gcongr
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (card_within hF hS) (by positivity)).trans_eq (by ring)

end Block

end Mixed

end
end PrimeVariance
