module

public import PrimeVariance.ScaledGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A short interval for every relevant nonzero shift -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

variable {x X K J Z M y : ℝ} {a : ℝ → ℂ} {n q r : ℕ} {m k : ℤ}

def strip (y Z : ℝ) (r : ℕ) :=
  Icc ⌊y/r⌋ ⌊(y+4*Z)/r⌋

def shortWindow (y Z X : ℝ) (r : ℕ) :=
  (strip y Z r).filter fun k : ℤ => k ≠ 0 ∧ ((k*r : ℤ).natAbs : ℝ) ≤ X^2

theorem strip_window (hr : 0 < r) (hz : (r : ℝ) ≤ Z) (y X : ℝ) :
    Window (shortWindow y Z X r) (6*(Z/r)) := by
  have hr' := Nat.cast_pos (α := ℝ) |>.mpr hr
  have hz' := hr'.trans_le hz
  have hn := (one_le_div hr').mpr hz
  have he : ⌊y/r⌋ ≤ ⌊(y+4*Z)/r⌋ :=
    Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hr'.le)
  have hl := Int.lt_floor_add_one (y/r)
  have hu := Int.floor_le ((y+4*Z)/r)
  conv_rhs at hu => rw [add_div,mul_div_assoc]
  refine ⟨by linarith,?_,⌊y/r⌋,?_⟩
  · have hh := Int.card_Icc_of_le ⌊y/r⌋ ⌊(y+4*Z)/r⌋ (by omega)
    have hc : ((strip y Z r).card : ℝ) = (⌊(y+4*Z)/r⌋ : ℝ) + 1 - ⌊y/r⌋ := by
      unfold strip
      exact_mod_cast hh
    exact (Nat.cast_le.mpr (card_filter_le _ _)).trans (hc.le.trans (by linarith))
  · intro k hk
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hk).1
    exact ⟨h₁,(Int.cast_le.mpr h₂).trans (by linarith)⟩

theorem in_strip (hr : 0 < r) (hl : y ≤ (k : ℝ)*r) (hu : (k : ℝ)*r ≤ y+4*Z) :
    k ∈ strip y Z r := by
  have hr' : 0 < (r : ℝ) := by positivity
  exact mem_Icc.mpr ⟨Int.cast_le (R := ℝ) |>.mp
    ((Int.floor_le _).trans ((div_le_iff₀ hr').mpr hl)),
    Int.le_floor.mpr ((le_div_iff₀ hr').mpr hu)⟩

def offset (c : Sign) (x Z : ℝ) := match c with
  | .even => -2*Z
  | .odd => 2*x

theorem Grid.covers (h : Grid x Z J X) {Φ : ℝ → ℂ} (hΦ : Cutoff Φ J)
    (hn : n ∈ interval x (J*Z)) (c : Sign) (hr : 0 < r) :
    Covers (shortWindow (offset c x Z) Z X r) (orient c n) r (translate Φ x Z) := by
  intro k hk hw
  obtain ⟨hl,hu⟩ := h.loc hΦ hw
  obtain ⟨hl',hu'⟩ := h.mem hn
  have h₁ := mul_le_mul_of_nonneg_right h.two h.pos.le
  have h₂ : 2*X ≤ X^2 := by nlinarith [h.height]
  have hx := h.start
  have he := h.endpt
  have hz := h.pos
  refine mem_filter.mpr ⟨in_strip hr ?_ ?_,hk,?_⟩
  · cases c <;> simp only [offset,orient,Int.cast_add,Int.cast_mul,Int.cast_neg,
      Int.cast_natCast] at * <;> linarith
  · cases c <;> simp only [offset,orient,Int.cast_add,Int.cast_mul,Int.cast_neg,
      Int.cast_natCast] at * <;> linarith
  · rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs, Int.cast_mul,
      Int.cast_natCast,abs_le]
    cases c <;> simp only [orient,Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_natCast] at hl hu
      <;> constructor <;> linarith

theorem window_length (r q : ℕ) (hr : r ∈ q.divisors) (Z : ℝ) :
    (↑(q/r) : ℝ)*(6*(Z/q)) = 6*(Z/r) := by
  have hq := (Nat.mem_divisors.mp hr).2
  have hr' := Nat.pos_of_mem_divisors hr
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hr) (by positivity)]
  field_simp


open scoped SchwartzMap

theorem Grid.scheme (h : Grid x Z J X) (hZX : Z ≤ X) (hK : Bounds X K) (hq : (q : ℝ) ≤ Z)
    (hf : BoundedVariationOn a (Set.Icc 0 J)) {Φ : 𝓢(ℝ, ℂ)} (hΦ : Cutoff Φ J)
    (hfK : radius a J ≤ K) (hwK : cutoffSize Φ ≤ K) (hk : 5 * radius a J * cutoffSize Φ ≤ K) :
    Scheme q X K (6*(Z/q)) (3*Z*K^2) (interval x (J*Z)) (sample a x Z) (translate Φ x Z) := by
  have ha (n : ℕ) (hn : n ∈ interval x (J*Z)) :
      ‖sample a x Z n‖ ≤ K := ((h.samples hf).sup n hn).trans hfK
  have hz := h.pos
  have hqX := hq.trans hZX
  refine ⟨hK,hqX,by positivity,h.within,ha,?_,fun m => (weight_le_size Φ x Z m).trans hwK,
    h.finite hΦ, fun n _ => h.negative hΦ n,?_⟩
  · have hK' := hK.pos
    calc
      _ ≤ ∑ _n ∈ interval x (J*Z), K^2 := by
        refine sum_le_sum fun n hn => ?_
        rw [mangoldt_norm,sq]
        exact mul_le_mul (hK.vonMangoldt_le (h.within n hn).1 (h.within n hn).2)
          (ha n hn) (norm_nonneg _) hK'.le
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right h.card (sq_nonneg _)
  · intro c r hr
    have hrq := (Nat.mem_divisors.mp hr).1
    have hr' := Nat.pos_of_mem_divisors hr
    have hrz := (Nat.cast_le.mpr
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hr).2) hrq)).trans hq
    rw [window_length r q hr]
    refine ⟨shortWindow (offset c x Z) Z X r, ⟨hr', ?_, fun _ hin => (mem_filter.mp hin).2.2⟩,
      strip_window hr' hrz _ _, fun n hn => h.covers hΦ hn c hr', h.layers hf hk c r _⟩
    exact fun hh => (mem_filter.mp hh).2.1 rfl
end Mixed

end
end PrimeVariance
