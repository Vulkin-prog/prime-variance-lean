module

public import PrimeVariance.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The pair identity (1.3) with the strict outer cutoff -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology
noncomputable section
namespace PrimeVariance.Pairs
@[expose] public section

variable {q h m n : ℕ} [NeZero q] {X Z x : ℝ} {s : Finset ℕ} {w : ℕ → ℝ}

/-- Positive integer shifts h with h < Z/q, even when Z/q is integral. -/
def shifts (q : ℕ) (Z : ℝ) :=
  (Icc 1 ⌊Z / q⌋₊).filter (fun h : ℕ => (h:ℝ) < Z / q)

theorem mem_shifts : h ∈ shifts q Z ↔ 0 < h ∧ (h:ℝ)*q < Z := by
  have hq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  simp only [shifts,mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨hl,_⟩,hu⟩
    exact ⟨hl,(lt_div_iff₀ hq).mp hu⟩
  · rintro ⟨hl,hu⟩
    have hu := (lt_div_iff₀ hq).mpr hu
    exact ⟨⟨hl,Nat.le_floor hu.le⟩,hu⟩

/-- Two ordered arguments contribute when they lie in the same unit class. -/
def kernel (q : ℕ) [NeZero q] (w : ℕ → ℝ) (n m : ℕ) : ℝ :=
  if n.Coprime q ∧ (n : ZMod q) = (m : ZMod q) then w n * w m else 0

theorem kernel_eq (n m : ℕ) :
    kernel q w n m = ∑ a : (ZMod q)ˣ,
      (if (n : ZMod q) = a.val then w n else 0) *
        (if (m : ZMod q) = a.val then w m else 0) := by
  simp only [ite_mul,zero_mul]
  rw [sum_units_ite q (n : ZMod q) (fun u =>
    w n * (if (m : ZMod q) = u then w m else 0))]
  simp only [ZMod.isUnit_iff_coprime,kernel,mul_ite,mul_zero,ite_and]
  simp only [eq_comm (a := (m : ZMod q))]

theorem kernel_swap (n m : ℕ) : kernel q w n m = kernel q w m n := by
  rw [kernel_eq,kernel_eq]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem kernel_total (q : ℕ) [NeZero q] (s : Finset ℕ) (w : ℕ → ℝ) :
    (∑ a, classMass q s w a ^ 2) = ∑ n ∈ s, ∑ m ∈ s, kernel q w n m := by
  simp only [classMass,sq,sum_mul,mul_sum,kernel_eq]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

/-- Only the upper triangle remains to be parametrised by the shift. -/
theorem triangle (q : ℕ) [NeZero q] (s : Finset ℕ) (w : ℕ → ℝ) :
    (∑ a, classMass q s w a ^ 2) =
      unitMass q s (fun n => w n ^ 2) +
      2 * ∑ n ∈ s, ∑ m ∈ s with n < m, kernel q w n m := by
  have hsplit (n m : ℕ) :
      kernel q w n m = (if n = m then kernel q w n n else 0) +
        (if n < m then kernel q w n m else 0) +
        (if m < n then kernel q w m n else 0) := by
    rcases lt_trichotomy n m with h|h|h
    · simp [h,h.ne,not_lt.mpr h.le]
    · simp [h]
    · simp [h,h.ne',not_lt.mpr h.le,kernel_swap (q := q) (w := w) m n]
  have hdiag : (∑ n ∈ s, ∑ m ∈ s, if n = m then kernel q w n n else 0) =
      unitMass q s (fun n => w n ^ 2) := by
    refine sum_congr rfl fun n hn => ?_
    simp [hn,kernel,sq]
  have hrev : (∑ n ∈ s, ∑ m ∈ s, if m < n then kernel q w m n else 0) =
      ∑ n ∈ s, ∑ m ∈ s, if n < m then kernel q w n m else 0 := sum_comm
  rw [kernel_total]
  conv_lhs =>
    arg 2
    ext n
    arg 2
    ext m
    rw [hsplit]
  simp only [sum_add_distrib,hdiag,hrev,sum_filter,two_mul,add_assoc]

/-- Reindex the ordered second point by the positive shift. -/
theorem one_row (q : ℕ) [NeZero q] (w : ℕ → ℝ)
    (hs : ∀ i ∈ s, ∀ j ∈ s, (j:ℝ) < i + Z) (hn : n ∈ s) :
    (∑ m ∈ s with n < m, kernel q w n m) =
      ∑ h ∈ shifts q Z with n.Coprime q ∧ n+h*q ∈ s, w n * w (n+h*q) := by
  simp only [kernel,← sum_filter]
  symm
  refine sum_bij (fun h _ => n+h*q) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro h hh
    obtain ⟨hl,hu⟩ := mem_filter.mp hh
    have hpos := (mem_shifts.mp hl).1
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hu.2,?_⟩,hu.1,?_⟩
    · exact lt_add_of_pos_right _ (Nat.mul_pos hpos (NeZero.pos _))
    · simp
  · intro h₁ _ h₂ _ he
    exact Nat.eq_of_mul_eq_mul_right (NeZero.pos q) (Nat.add_left_cancel he)
  · intro m hm
    obtain ⟨hm,hc,he⟩ := mem_filter.mp hm
    obtain ⟨hm,hl⟩ := mem_filter.mp hm
    obtain ⟨h,hh⟩ := (Nat.modEq_iff_dvd' hl.le).mp
      ((ZMod.natCast_eq_natCast_iff n m q).mp he)
    have hnm : n+h*q = m := by rw [mul_comm h q,← hh,Nat.add_sub_of_le hl.le]
    subst m
    have hpos : 0 < h := Nat.pos_of_ne_zero fun he => by simp [he] at hl
    have hx := hs n hn _ hm
    rw [Nat.cast_add,Nat.cast_mul] at hx
    refine ⟨h,mem_filter.mpr ⟨mem_shifts.mpr ⟨hpos,?_⟩,hc,hm⟩,rfl⟩
    linarith

/-- Ordered positive-shift pairs inside the interval. -/
def cross (q : ℕ) (x Z : ℝ) (w : ℕ → ℝ) :=
  ∑ h ∈ shifts q Z, ∑ n ∈ interval x (Z-h*q) with n.Coprime q, w n * w (n+h*q)

theorem mem_interval (hx : 0 ≤ x) (hZ : 0 ≤ Z) :
    n ∈ interval x Z ↔ x < (n:ℝ) ∧ (n:ℝ) ≤ x+Z := by
  simp only [interval,mem_Ioc,Nat.floor_lt hx,Nat.le_floor_iff (add_nonneg hx hZ)]

/-- The diagonal, twice the positive shifts, and the centring term.
The identity is valid for signed real weights and for real endpoints. -/
theorem interval_eq (q : ℕ) [NeZero q] (w : ℕ → ℝ) (hx : 0 ≤ x) (hZ : 0 ≤ Z) :
    variance q (interval x Z) w =
      unitMass q (interval x Z) (fun n => w n ^ 2) + 2 * cross q x Z w -
        unitMass q (interval x Z) w ^ 2 / q.totient := by
  have hs : ∀ i ∈ interval x Z, ∀ j ∈ interval x Z, (j:ℝ) < i + Z := by
    intro i hi j hj
    exact lt_of_le_of_lt ((mem_interval hx hZ).mp hj).2
      (add_lt_add_left ((mem_interval hx hZ).mp hi).1 _)
  have he (h : ℕ) (hh : h ∈ shifts q Z) :
      {n ∈ interval x Z | n.Coprime q ∧ n+h*q ∈ interval x Z} =
      {n ∈ interval x (Z-h*q) | n.Coprime q} := by
    have hu := (mem_shifts.mp hh).2
    ext n
    simp only [mem_filter,mem_interval hx hZ,mem_interval hx (sub_nonneg.mpr hu.le),
      Nat.cast_add,Nat.cast_mul]
    have hn : (0:ℝ) ≤ h*q := by positivity
    constructor
    · rintro ⟨⟨hl,_⟩,hc,_,hr⟩
      exact ⟨⟨hl,by linarith⟩,hc⟩
    · rintro ⟨⟨hl,hr⟩,hc⟩
      exact ⟨⟨hl,by linarith⟩,hc,by linarith,by linarith⟩
  rw [variance_eq,triangle]
  congr 3
  calc
    _ = ∑ n ∈ interval x Z, ∑ h ∈ shifts q Z with n.Coprime q ∧ n+h*q ∈ interval x Z,
          w n * w (n+h*q) := sum_congr rfl fun _ hn => one_row q w hs hn
    _ = cross q x Z w := by
      unfold cross
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun h hh => ?_
      rw [← sum_filter,← sum_filter,he h hh]

theorem interval_zero (X : ℝ) : interval 0 X = initial X := by
  ext
  simp [interval,initial,Nat.succ_le_iff]

/-- Equation (1.3). No rounding of X or X/q is needed in the statement. -/
theorem equation_1_3 (q : ℕ) [NeZero q] (hx : 0 ≤ X) :
    V q X =
      (∑ n ∈ initial X with n.Coprime q, Λ n ^ 2) +
      2 * (∑ h ∈ shifts q X, ∑ n ∈ initial (X-h*q) with n.Coprime q, Λ n * Λ (n+h*q)) -
      psiUnits q X ^ 2 / q.totient := by
  simpa only [V,psiUnits,cross,interval_zero,unitMass,sum_filter] using
    interval_eq q vonMangoldt le_rfl hx

end
end PrimeVariance.Pairs
