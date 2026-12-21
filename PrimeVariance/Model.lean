module

public import PrimeVariance.OffDiagonal
public import PrimeVariance.WeightBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Extending a translated Ramanujan sum to every integer -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

open Translate

/-- Extension of the translated test for a single squarefree index uv.
The variable w will be the negative shift. -/
def model (e u v : ℕ) (x w : ℤ) := (u.totient : ℂ) * select e w *
    ∑ s ∈ v.divisors, s / (s.totient : ℂ) * factor (v/s) w *
      ∑ a ∈ e.divisors, primSum (s*a) x w

variable {X K P₀ P : ℝ} {e u v s q : ℕ} {I : Finset ℕ} {b : ℕ → ℂ}

theorem primSum_le (q : ℕ) [NeZero q] (x w : ℤ) : ‖primSum q x w‖ ≤ q.totient := by
  calc
    _ ≤ ∑ _χ ∈ primitive q, (1 : ℝ) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
      rw [norm_mul,Complex.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (χ.norm_le_one _)
    _ ≤ _ := by simpa using (Nat.cast_le (α := ℝ)).mpr (card_le_totient (primitive q))

theorem sum_prim_le (_he : 0 < e) (hs : 0 < s) (hc : s.Coprime e) (x w : ℤ) :
    ‖∑ a ∈ e.divisors, primSum (s*a) x w‖ ≤ (s : ℝ) * e := by
  calc
    _ ≤ ∑ a ∈ e.divisors, (s : ℝ) * a.totient := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
      have : NeZero (s*a) := ⟨(Nat.mul_pos hs (Nat.pos_of_mem_divisors ha)).ne'⟩
      apply (primSum_le (s*a) x w).trans
      rw [Nat.totient_mul (hc.coprime_dvd_right (Nat.dvd_of_mem_divisors ha)), Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le _)) (by positivity)
    _ = _ := by rw [← mul_sum, ← Nat.cast_sum,Nat.sum_totient]

theorem select_le (e : ℕ) (w : ℤ) : ‖select e w‖ ≤ 1 / (e.totient : ℝ) := by
  unfold select
  split
  · rw [norm_div, norm_one, Complex.norm_natCast]
  · rw [norm_zero]; positivity

theorem model_bound (h : Bounds X K) (he : 0 < e) (heX : (e : ℝ) ≤ X)
    (huv : Squarefree (u*v)) (hv : (v : ℝ) ≤ X) (hc : v.Coprime e)
    (x w : ℤ) : ‖model e u v x w‖ ≤ (u*v : ℕ) * K ^ 3 := by
  obtain ⟨_,_,hsv⟩ := Nat.squarefree_mul_iff.mp huv
  have hv₀ := Nat.pos_of_ne_zero hsv.ne_zero
  have hK := h.pos
  have hi : ‖∑ s ∈ v.divisors, s / (s.totient : ℂ) * factor (v/s) w *
      ∑ a ∈ e.divisors, primSum (s*a) x w‖ ≤ K ^ 2 * v * e := by
    calc
      _ ≤ ∑ _s ∈ v.divisors, K * ((v : ℝ) * e) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
        have hd := Nat.dvd_of_mem_divisors hs
        have hs₀ := Nat.pos_of_mem_divisors hs
        have hs' : (s : ℝ) ≤ v := Nat.cast_le.mpr (Nat.le_of_dvd hv₀ hd)
        have h₁ := factor_norm_one (hsv.squarefree_of_dvd (Nat.div_dvd_of_dvd hd)) w
        rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
        exact mul_le_mul ((mul_le_of_le_one_right (by positivity) h₁).trans
          (h.ratio hs₀ (hs'.trans hv))) ((sum_prim_le he hs₀ (hc.coprime_dvd_left hd) x w).trans
          (mul_le_mul_of_nonneg_right hs' (by positivity))) (norm_nonneg _) hK.le
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right (h.small hv₀ hv)
          (by positivity : 0 ≤ K * ((v : ℝ) * e))).trans_eq (by ring)
  rw [model,norm_mul, norm_mul, Complex.norm_natCast,Nat.cast_mul]
  calc
    _ ≤ (u * (1 / (e.totient : ℝ))) * (K ^ 2 * v * e) :=
      mul_le_mul (mul_le_mul (Nat.cast_le.mpr (Nat.totient_le _)) (select_le _ _)
        (norm_nonneg _) (by positivity)) hi (norm_nonneg _) (by positivity)
    _ = (u : ℝ) * v * K ^ 2 * (e / (e.totient : ℝ)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (h.ratio he heX)
      (by positivity : 0 ≤ (u : ℝ) * v * K ^ 2)).trans_eq (by ring)

/-- The arithmetic factor before the expansion. -/
def direct (e l : ℕ) (x w : ℤ) :=
  if e ∣ (x-w).natAbs then ramanujan l (x-w) else 0

def extended (e l : ℕ) := model e (l.gcd e) (l / l.gcd e)

theorem extended_eq {l n : ℕ} (hl : Squarefree l) (he : 0 < e) (heq : e ∣ q)
    (hn : n.Coprime (q*l)) (c : Sign) (w : ℤ) :
    extended e l (orient c n) w = direct e l (orient c n) w := by
  let u := l.gcd e
  let v := l / u
  have huv : u*v = l := Nat.mul_div_cancel' (Nat.gcd_dvd_left l e)
  have hc : v.Coprime e := Nat.coprime_div_gcd_of_squarefree hl
  have hd : v*e ∣ q*l := by
    rw [mul_comm]; exact Nat.mul_dvd_mul heq (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left l e))
  have hx := (oriented_unit c n _).mpr (hn.coprime_dvd_right hd)
  have hl' : Squarefree (u*v) := by rwa [huv]
  have h := expand_full hl' he.ne' (Nat.gcd_dvd_right l e) hc hx w
  rw [huv] at h
  exact h.symm

theorem extended_le (h : Bounds X K) (he : 0 < e) (heX : (e : ℝ) ≤ X)
    {l : ℕ} (hl : Squarefree l) (hlX : (l : ℝ) ≤ X) (x w : ℤ) :
    ‖extended e l x w‖ ≤ l * K ^ 3 := by
  have hd := Nat.gcd_dvd_left l e
  have hsf : Squarefree (l.gcd e * (l / l.gcd e)) := by rwa [Nat.mul_div_cancel' hd]
  have hv : ((↑(l / l.gcd e)) : ℝ) ≤ X :=
    (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans hlX
  have he' := model_bound h he heX hsf hv (Nat.coprime_div_gcd_of_squarefree hl) x w
  rwa [Nat.mul_div_cancel' hd] at he'

theorem direct_le {l : ℕ} (hl : Squarefree l) (e : ℕ) (x w : ℤ) :
    ‖direct e l x w‖ ≤ (l : ℝ) := by
  unfold direct
  split
  · exact (ramanujan_norm_le (Nat.pos_of_ne_zero hl.ne_zero) _).trans
      (Nat.cast_le.mpr (Nat.totient_le _))
  · rw [norm_zero]; positivity

/-- A finite family of shifts with a single arithmetic kernel. -/
def cells (r : ℕ) (T : Finset ℤ) (c : Sign) (s : Finset ℕ)
    (A : ℕ → ℂ) (W : ℤ → ℂ) (f : ℤ → ℤ → ℂ) :=
  ∑ n ∈ s, A n * ∑ k ∈ T, W (orient c n+k*r) * f (orient c n) (-(k*r))

theorem direct_eq (q r e : ℕ) (T : Finset ℤ) (c : Sign) (s : Finset ℕ)
    (A : ℕ → ℂ) (W : ℤ → ℂ) (I : Finset ℕ) (b : ℕ → ℂ) :
    shifts r e T c (unitsIn q s) A (fun m => W m * testWeight I b m) =
      ∑ l ∈ I, b l * cells r T c (unitsIn q s) A W (direct e l) := by
  simp only [shifts, cells, off, testWeight, direct, sub_neg_eq_add, mul_sum, ite_sum_zero]
  rw [sum_comm (s := I)]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm (s := I)]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  split <;> ring

def expandCells (r e : ℕ) (T : Finset ℤ) (c : Sign) (s : Finset ℕ)
    (A : ℕ → ℂ) (W : ℤ → ℂ) (I : Finset ℕ) (b : ℕ → ℂ) :=
  ∑ l ∈ I, b l * cells r T c s A W (extended e l)

end Mixed

end
end PrimeVariance
