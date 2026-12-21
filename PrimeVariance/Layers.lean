module

public import PrimeVariance.SingleSieve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Partial summation and separation of the two characters -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

/-- A decomposition of a two-variable weight into prefixes on the first variable,
with a uniform total bound for the coefficients on the second variable. -/
def Layers (N : Finset ℕ) (T : Finset ℤ) (F : ℕ → ℤ → ℂ) (V : ℝ) : Prop :=
  ∃ (z : ℕ → ℤ → ℂ) (C : ℕ → ℝ), (∀ j ∈ N, 0 ≤ C j) ∧ (∑ j ∈ N, C j) ≤ V ∧
    (∀ j ∈ N, ∀ k ∈ T, ‖z j k‖ ≤ C j) ∧
    ∀ n ∈ N, ∀ k ∈ T, F n k = ∑ j ∈ N with n ≤ j, z j k

def mangoldtWeight (f : ℕ → ℂ) (n : ℕ) := (Λ n : ℂ) * f n

def joint (c : Sign) (r : ℕ) (f : ℕ → ℂ) (W : ℤ → ℂ) (n : ℕ) (k : ℤ) :=
  f n * W (orient c n + k*r)

/-- The prefix bound needed by the alternative argument. -/
structure PrimeEstimate (N : Finset ℕ) (X B : ℝ) : Prop where
  nonneg : 0 ≤ B
  bound : ∀ {m : ℕ} [NeZero m], m ≠ 1 → (m : ℝ) ≤ X ^ 2 → ∀ χ ∈ primitive m,
    ∀ j ∈ N, ‖twist (N.filter fun n => n ≤ j) Λ χ‖ ≤ B

variable {N : Finset ℕ} {T : Finset ℤ} {m r e u s t a : ℕ} {c : Sign}
  {F z : ℕ → ℤ → ℂ} {f b : ℕ → ℂ} {W : ℤ → ℂ}

theorem separate (h : ∀ n ∈ N, ∀ k ∈ T, F n k = ∑ j ∈ N with n ≤ j, z j k)
    (g : ℕ → ℂ) (U : ℤ → ℂ) :
    ∑ n ∈ N, ∑ k ∈ T, g n * F n k * U k =
      ∑ j ∈ N, (∑ n ∈ N with n ≤ j, g n) * ∑ k ∈ T, z j k * U k := by
  simp only [sum_filter, sum_mul, ite_mul, zero_mul, mul_sum]
  conv_rhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm (s := N) (t := N)]
  refine sum_congr rfl fun n hn => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [h n hn k hk, sum_filter,mul_sum, sum_mul]
  simp [mul_ite,ite_mul,mul_assoc]

def phase (r : ℕ) (c : Sign) (χ : DC m) : ℂ :=
  conj (χ (-(r : ZMod m))) * χ (orient c 1)

theorem phase_le [NeZero m] (χ : DC m) : ‖phase r c χ‖ ≤ 1 := by
  rw [phase,norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (χ.norm_le_one _)

theorem separate_char (χ : DC m) (n : ℕ) (k : ℤ) :
    conj (χ (↑(-(k * (r : ℤ)) : ℤ))) * χ (orient c n) =
    phase r c χ * χ n * conj (χ k) := by
  have he : orient c n = orient c 1 * n := by cases c <;> simp [orient]
  rw [he, Int.cast_mul, Int.cast_natCast, map_mul, neg_mul_eq_mul_neg, Int.cast_mul,
    Int.cast_neg, Int.cast_natCast, map_mul,map_mul, phase]
  ring

theorem term_eq (h : ∀ n ∈ N, ∀ k ∈ T, joint c r f W n k = ∑ j ∈ N with n ≤ j, z j k)
    (e u a s t : ℕ) (b : ℕ → ℂ) :
    term r e u a T c N (mangoldtWeight f) W b s t =
      ∑ χ ∈ primitive (s*a), phase r c χ * ∑ j ∈ N,
        twist (N.filter fun n => n ≤ j) Λ χ *
          ∑ k ∈ T, z j k * scalar e u s t b (-(k*r)) * conj (χ k) := by
  have ht := term_sum r e u a T c N (mangoldtWeight f) W b s {t}
  simp only [sum_singleton] at ht
  rw [ht]
  simp only [primSum,gram,mul_sum]
  conv_rhs =>
    arg 2; ext χ
    simp only [← mul_sum, mul_assoc (z _ _),twist]
    rw [← separate h (fun n => (Λ n : ℂ) * χ n)
      (fun k => scalar e u s t b (-(k*r)) * conj (χ k))]
    rw [mul_sum]
  rw [sum_comm (s := primitive (s*a))]
  refine sum_congr rfl fun n _ => ?_
  simp only [mul_sum]
  rw [sum_comm (s := primitive (s*a))]
  refine sum_congr rfl fun k _ => sum_congr rfl fun χ _ => ?_
  rw [separate_char]
  unfold mangoldtWeight joint
  ring


variable {X B V M C : ℝ}

theorem PrimeEstimate.row [NeZero m] (hp : PrimeEstimate N X B) (hm : m ≠ 1)
    (hx : (m : ℝ) ≤ X ^ 2) (hw : Window T M)
    {j : ℕ} (hj : j ∈ N) {g : ℤ → ℂ} (hC : 0 ≤ C) (hg : ∀ k ∈ T, ‖g k‖ ≤ C) (r : ℕ) (c : Sign) :
    ‖∑ χ ∈ primitive m, phase r c χ * (twist (N.filter fun n => n ≤ j) Λ χ *
      ∑ k ∈ T, g k * conj (χ k))‖ ≤ B * (6 * C * (m * Real.sqrt M + Real.sqrt m * M)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (hw.mean_abs m hC hg) hp.nonneg)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun χ hχ => ?_)
  rw [norm_mul, norm_mul]
  exact (mul_le_of_le_one_left (by positivity) (phase_le χ)).trans
    (mul_le_mul_of_nonneg_right (hp.bound hm hx χ hχ _ hj) (norm_nonneg _))

theorem PrimeEstimate.term [NeZero (s*a)] (hp : PrimeEstimate N X B) (hm : s*a ≠ 1)
    (hx : ((s*a : ℕ) : ℝ) ≤ X ^ 2) (hw : Window T M)
    (hF : Layers N T (joint c r f W) V) (hC : 0 ≤ C)
    (hg : ∀ k ∈ T, ‖scalar e u s t b (-(k*r))‖ ≤ C) :
    ‖Mixed.term r e u a T c N (mangoldtWeight f) W b s t‖ ≤
      B * (6 * (V*C) * ((s*a : ℕ) * Real.sqrt M + Real.sqrt (s*a : ℕ) * M)) := by
  obtain ⟨z,D,hd,hdV,hz,h⟩ := hF
  have hb := hp.nonneg
  have hw₁ := zero_lt_one.trans_le hw.one
  rw [term_eq h]
  conv_lhs => arg 1; arg 2; ext χ; rw [mul_sum]
  rw [sum_comm]
  apply le_trans _ (show B * (6 * ((∑ j ∈ N, D j)*C) *
    ((s*a : ℕ) * Real.sqrt M + Real.sqrt (s*a : ℕ) * M)) ≤ _ by gcongr)
  conv_rhs => simp only [sum_mul, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  refine hp.row (g := fun k => z j k * scalar e u s t b (-(k*r))) hm hx hw hj (mul_nonneg (hd j hj) hC) ?_ r c
  intro k hk
  rw [norm_mul]
  exact mul_le_mul (hz j hj k hk) (hg _ hk) (norm_nonneg _) (hd j hj)
end Mixed

end
end PrimeVariance
