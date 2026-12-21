module

public import PrimeVariance.Reindex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Coefficient and divisor estimates before cancellation -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

open Translate

variable {X K P₀ P : ℝ} {e u v s a t : ℕ} {I N : Finset ℕ}
  {b A : ℕ → ℂ} {W : ℤ → ℂ} {c : Sign} {T : Finset ℤ}

theorem Bounds.totient (h : Bounds X K) {n : ℕ} (hn : 0 < n) (hnX : (n : ℝ) ≤ X) :
    1 / (n.totient : ℝ) ≤ K / n := by
  rw [le_div_iff₀ (by positivity), one_div, mul_comm, ← div_eq_mul_inv]
  exact h.ratio hn hnX

theorem coefficient (h : Bounds X K) (hI : Support I b P₀ P K) (hPX : P ≤ X)
    (hi : u * (s*t) ∈ I) :
    ‖b (u*(s*t)) * u.totient * (s / (s.totient : ℂ))‖ ≤ K ^ 2 / (s * (t : ℝ)) := by
  have hh := (hI.within _ hi).1
  have hu := Nat.pos_of_mul_pos_right hh
  have hst := Nat.pos_of_mul_pos_left hh
  have hs := Nat.pos_of_mul_pos_right hst
  have ht := Nat.pos_of_mul_pos_left hst
  have hK := h.pos
  have hsX : (s : ℝ) ≤ X := (Nat.cast_le.mpr ((Nat.le_mul_of_pos_right s ht).trans
    (Nat.le_mul_of_pos_left _ hu))).trans ((hI.upper _ hi).trans hPX)
  rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast,
    Complex.norm_natCast]
  apply (mul_le_mul (mul_le_mul (hI.coeff _ hi) (Nat.cast_le.mpr (Nat.totient_le _))
    (by positivity) (by positivity)) (h.ratio hs hsX) (by positivity) (by positivity)).trans_eq
  rw [Nat.cast_mul, Nat.cast_mul]
  field_simp

theorem factor_gcd (h : Bounds X K) (ht : Squarefree t) (htX : (t : ℝ) ≤ X) (w : ℤ) :
    ‖factor t w‖ ≤ K * ((t.gcd w.natAbs : ℝ) / t) := by
  apply (factor_norm ht w).trans
  have ht' := Nat.pos_of_ne_zero ht.ne_zero
  have hx := h.totient ht' htX
  rw [show (t.gcd w.natAbs : ℝ) / t.totient =
    (t.gcd w.natAbs : ℝ) * (1/t.totient) by ring]
  exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq (by ring)

def scalar (e u s t : ℕ) (b : ℕ → ℂ) (w : ℤ) :=
  b (u*(s*t)) * u.totient * (s / (s.totient : ℂ)) * (select e w * factor t w)

theorem scalar_le (h : Bounds X K) (hI : Support I b P₀ P K) (hPX : P ≤ X)
    (he : 0 < e) (heX : (e : ℝ) ≤ X) (hi : u * (s*t) ∈ I) (w : ℤ) :
    ‖scalar e u s t b w‖ ≤ K ^ 3 / (s * (e : ℝ) * t) * ‖factor t w‖ := by
  have hK := h.pos
  rw [scalar, norm_mul, norm_mul (select e w)]
  apply (mul_le_mul (coefficient h hI hPX hi)
    (mul_le_mul_of_nonneg_right ((select_le e w).trans (h.totient he heX)) (norm_nonneg (factor t w)))
    (by positivity) (by positivity)).trans_eq
  ring

theorem small_scalar (h : Bounds X K) (hI : Support I b P₀ P K) (hPX : P ≤ X)
    (he : 0 < e) (heX : (e : ℝ) ≤ X) (hi : u * (s*t) ∈ I)
    (ha : 0 < a) (hP₀ : 0 < P₀) (x w : ℤ) :
    ‖scalar e u s t b w * primSum (s*a) x w‖ ≤
      K ^ 4 * ((a : ℝ)/e) * (u * (s : ℝ) / P₀) * ((t.gcd w.natAbs : ℝ) / t) := by
  have hh := (hI.within _ hi).1
  have hu := Nat.pos_of_mul_pos_right hh
  have hst := Nat.pos_of_mul_pos_left hh
  have hs := Nat.pos_of_mul_pos_right hst
  have ht := Nat.pos_of_mul_pos_left hst
  have hK := h.pos
  have htX : (t : ℝ) ≤ X := (Nat.cast_le.mpr ((Nat.le_mul_of_pos_left t hs).trans
    (Nat.le_mul_of_pos_left _ hu))).trans ((hI.upper _ hi).trans hPX)
  have ht' : Squarefree t := (hI.sqfree _ hi).squarefree_of_dvd ((dvd_mul_left _ _).trans (dvd_mul_left _ _))
  have hl : 1 / (t : ℝ) ≤ u * (s : ℝ) / P₀ := by
    rw [div_le_div_iff₀ (by positivity) hP₀, one_mul, mul_assoc]
    simpa only [Nat.cast_mul] using hI.lower _ hi
  have : NeZero (s*a) := ⟨(Nat.mul_pos hs ha).ne'⟩
  have hsa := (primSum_le (s*a) x w).trans (Nat.cast_le.mpr (Nat.totient_le _))
  rw [Nat.cast_mul] at hsa
  rw [norm_mul]
  apply (mul_le_mul (scalar_le h hI hPX he heX hi w) hsa (norm_nonneg _) (by positivity)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (factor_gcd h ht' htX w) (by positivity : 0 ≤ K ^ 3 / (s * (e : ℝ) * t)))
    (by positivity : 0 ≤ (s : ℝ)*a)).trans
  refine le_trans (b := K ^ 4 * ((a : ℝ)/e) * (1/(t : ℝ)) * ((t.gcd w.natAbs : ℝ) / t)) ?_ ?_
  · exact le_of_eq (by field_simp)
  · gcongr

theorem term_sum (r e u a : ℕ) (T : Finset ℤ) (c : Sign) (N : Finset ℕ)
    (A : ℕ → ℂ) (W : ℤ → ℂ) (b : ℕ → ℂ) (s : ℕ) (V : Finset ℕ) :
    ∑ t ∈ V, term r e u a T c N A W b s t =
      ∑ n ∈ N, A n * ∑ k ∈ T, W (orient c n + k*r) *
        ∑ t ∈ V, scalar e u s t b (-(k*r)) * primSum (s*a) (orient c n) (-(k*r)) := by
  simp only [term,cells,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun t _ => by unfold scalar; ring

theorem small_weight (h : Bounds X K) (hI : Support I b P₀ P K) (hPX : P ≤ X)
    (he : 0 < e) (heX : (e : ℝ) ≤ X) (hu : u ∈ locals e) (ha : 0 < a) (hP₀ : 0 < P₀)
    (s : ℕ) (x w : ℤ) (hw : w ≠ 0) (hwX : (w.natAbs : ℝ) ≤ X ^ 2) :
    ‖∑ t ∈ partners (slice I e u) P s, scalar e u s t b w * primSum (s*a) x w‖ ≤
      K ^ 6 * (a / (e : ℝ)) * (u * (s : ℝ) / P₀) := by
  have hK := h.pos
  have hu₀ := Nat.pos_of_ne_zero (mem_locals.mp hu).2.2.ne_zero
  have ht : Within (partners (slice I e u) P s) X := fun j hj =>
    let h' := within_initial P j (mem_filter.mp hj).1
    ⟨h'.1,h'.2.trans hPX⟩
  have h₁ := h.gcd_sum ht (Int.natAbs_pos.mpr hw) hwX
  refine (norm_sum_le _ _).trans ?_
  apply (sum_le_sum (fun t ht => small_scalar h hI hPX he heX
    (((mem_slice hu₀).mp (mem_filter.mp ht).2).2) ha hP₀ x w)).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity :
    0 ≤ K ^ 4 * (a / (e : ℝ)) * (u * (s : ℝ) / P₀))).trans_eq (by ring)

end Mixed

end
end PrimeVariance
