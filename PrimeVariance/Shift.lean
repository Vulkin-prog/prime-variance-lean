module

public import PrimeVariance.Translate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The nonzero shifts from primitive orthogonality -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

/-- A finite support witness for sums extended by zero to the integers. -/
def FiniteWeight (B : ℤ → ℂ) : Prop := ∃ t : Finset ℤ, ∀ m ∉ t, B m = 0

def Covers (K : Finset ℤ) (x : ℤ) (r : ℕ) (B : ℤ → ℂ) : Prop :=
  ∀ k : ℤ, k ≠ 0 → B (x + k*r) ≠ 0 → k ∈ K

variable {q r d : ℕ} {x m : ℤ} {B : ℤ → ℂ} {K : Finset ℤ}

theorem primSum_not_unit (hx : ¬ q.Coprime x.natAbs) (m : ℤ) : primSum q x m = 0 := by
  refine sum_eq_zero fun χ _ => ?_
  have hχ : χ x = 0 := by
    by_contra hv
    exact hx (int_char_unit (χ := χ) hv).symm
  rw [hχ,mul_zero]

theorem primSum_eq [NeZero q] (hx : q.Coprime x.natAbs) (m : ℤ) :
    primSum q x m = ∑ r ∈ q.divisors, (moebius (q/r) : ℂ) * r.totient *
      (if r ∣ (m-x).natAbs ∧ q.Coprime m.natAbs then 1 else 0) := by
  by_cases hm : q.Coprime m.natAbs
  · have h := gram_primitive (unit_int hm).unit (unit_int hx).unit
    apply h.trans
    refine sum_congr rfl fun r hr => ?_
    have hd := Nat.dvd_of_mem_divisors hr
    have hcast (n : ℤ) : (ZMod.cast (n : ZMod q) : ZMod r) = n := by
      rw [← ZMod.castHom_apply (h := hd), map_intCast]
    have he : (ZMod.cast (unit_int hm).unit.val : ZMod r) = ZMod.cast (unit_int hx).unit.val ↔
        r ∣ (m-x).natAbs := by rw [IsUnit.unit_spec, IsUnit.unit_spec, hcast,hcast,sub_dvd_iff]
    by_cases hn : r ∣ (m-x).natAbs
    · rw [ite_eq_left (he.mpr hn), ite_eq_left (And.intro hn hm), mul_one]
    · rw [ite_eq_right (mt he.mp hn), ite_eq_right (fun h => hn h.1), mul_zero, mul_zero]
  · have he : primSum q x m = 0 := by
      simpa only [mul_one] using Translate.primSum_zero hm 1 x
    simp [he,hm]

theorem progression (hr : 0 < r) (x : ℤ) (B : ℤ → ℂ) :
    ∑' m : ℤ, (if r ∣ (m-x).natAbs then B m else 0) =
      ∑' k : ℤ, B (x + k*r) := by
  let f (m : ℤ) := if r ∣ (m-x).natAbs then B m else 0
  have hi : Function.Injective (fun k : ℤ => x + k*r) := by
    intro k k' h
    exact mul_right_cancel₀ (by positivity : (r : ℤ) ≠ 0) (add_left_cancel h)
  have hs : Function.support f ⊆ Set.range (fun k : ℤ => x+k*r) := by
    intro m hm
    have hd : (r : ℤ) ∣ m - x := by
      by_contra hn
      exact hm (ite_eq_right (mt Int.natCast_dvd.mpr hn))
    obtain ⟨k,hk⟩ := hd
    exact ⟨k,by dsimp only; rw [mul_comm k, ← hk]; ring⟩
  rw [← hi.tsum_eq hs]
  apply tsum_congr
  intro k
  unfold f
  rw [add_sub_cancel_left, ite_eq_left (Int.natCast_dvd.mp (dvd_mul_left _ _))]

theorem coprime_shift [NeZero q] (hx : q.Coprime x.natAbs)
    (hr : r ∣ q) (k : ℤ) :
    q.Coprime (x+k*r).natAbs ↔ (q/r).Coprime (x+k*r).natAbs := by
  have h : r.Coprime (x+k*r).natAbs := by
    have h' := (coprime_int (hx.coprime_dvd_left hr)).add_mul_right_left k
    simpa only [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Nat.coprime_comm] using h'
  conv_lhs => lhs; rw [← Nat.mul_div_cancel' hr]
  rw [Nat.coprime_mul_iff_left, and_iff_right h]

/-- At every nonzero shift the second unit condition only costs a divisor of q/r. -/
theorem progression_units [NeZero q] (hx : q.Coprime x.natAbs) (hr : r ∣ q)
    (hK : 0 ∉ K) (h : Covers K x r B) :
    ∑' m : ℤ, B m * (if r ∣ (m-x).natAbs ∧ q.Coprime m.natAbs then 1 else 0) =
      B x + ∑ e ∈ (q/r).divisors, (moebius e : ℂ) * ∑ k ∈ K,
        if e ∣ (x+k*r).natAbs then B (x+k*r) else 0 := by
  have hr' := Nat.pos_of_dvd_of_pos hr (NeZero.pos _)
  have hd : q/r ≠ 0 := (Nat.div_ne_zero_iff.mpr ⟨hr'.ne',Nat.le_of_dvd (NeZero.pos _) hr⟩)
  simp only [ite_and, mul_ite, mul_one, mul_zero]
  rw [progression hr' x (fun m => if q.Coprime m.natAbs then B m else 0)]
  rw [tsum_eq_sum (s := insert 0 K), sum_insert hK]
  · simp only [zero_mul, add_zero]
    rw [ite_eq_left hx]
    congr 1
    simp only [mul_sum]
    rw [sum_comm (s := (q/r).divisors)]
    refine sum_congr rfl fun k _ => ?_
    have he := moebius_coprime (R := ℂ) hd (x+k*r).natAbs
    have hu := (coprime_shift hx hr k).trans Nat.coprime_comm
    have he' := congrArg (· * B (x+k*r)) he
    rw [sum_mul, sum_filter] at he'
    simp only [mul_ite, mul_zero]
    refine Eq.trans ?_ he'.symm
    by_cases hh : q.Coprime (x+k*r).natAbs
    · rw [ite_eq_left hh, ite_eq_left (hu.mp hh), one_mul]
    · rw [ite_eq_right hh, ite_eq_right (mt hu.mpr hh), zero_mul]
  · intro k hk
    simp only [mem_insert, not_or] at hk
    have hz : B (x+k*r) = 0 := by_contra fun hn => hk.2 (h k hk.1 hn)
    simp [hz]

def off (r e : ℕ) (K : Finset ℤ) (x : ℤ) (B : ℤ → ℂ) : ℂ :=
  ∑ k ∈ K, if e ∣ (x+k*r).natAbs then B (x+k*r) else 0

def line (q : ℕ) (x : ℤ) (B : ℤ → ℂ) := ∑' m : ℤ, B m * primSum q x m

theorem primitive_size (q : ℕ) [NeZero q] :
    (∑ r ∈ q.divisors, (moebius (q/r) : ℂ) * r.totient) = ((primitive q).card : ℂ) := by
  have he := congrArg (Int.cast : ℤ → ℂ) ((phiStar_eq q).symm.trans (phiStar_eq_card q))
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using he

theorem line_eq [NeZero q] (hx : q.Coprime x.natAbs) (hB : FiniteWeight B)
    {K : ℕ → Finset ℤ} (hK : ∀ r ∈ q.divisors, 0 ∉ K r)
    (h : ∀ r ∈ q.divisors, Covers (K r) x r B) :
    line q x B = (primitive q).card * B x +
      ∑ r ∈ q.divisors, (moebius (q/r) : ℂ) * r.totient *
        ∑ e ∈ (q/r).divisors, (moebius e : ℂ) * off r e (K r) x B := by
  obtain ⟨t,ht⟩ := hB
  let c (r : ℕ) := (moebius (q/r) : ℂ) * r.totient
  let F (r : ℕ) (m : ℤ) := B m * (if r ∣ (m-x).natAbs ∧ q.Coprime m.natAbs then 1 else 0)
  have hs (r : ℕ) (_ : r ∈ q.divisors) : Summable (fun m => c r * F r m) :=
    summable_of_ne_finset_zero (s := t) fun m hm => by simp [F, ht m hm]
  calc
    _ = ∑' m : ℤ, ∑ r ∈ q.divisors, c r * F r m := by
      refine tsum_congr fun m => ?_
      rw [primSum_eq hx, mul_sum]
      exact sum_congr rfl fun r _ => mul_left_comm _ _ _
    _ = _ := by
      rw [Summable.tsum_finsetSum hs, ← primitive_size, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun r hr => ?_
      rw [tsum_mul_left, ← mul_add]
      exact congrArg (c r * ·) (progression_units hx (Nat.dvd_of_mem_divisors hr) (hK r hr) (h r hr))

theorem line_vanish (hx : ¬ q.Coprime x.natAbs) (B : ℤ → ℂ) : line q x B = 0 := by
  simp [line, primSum_not_unit hx]

/-- Reflection with respect to the origin, for the two terms in the parity projection. -/
def orient (b : Sign) (n : ℕ) : ℤ := match b with
  | .even => n
  | .odd => -(n : ℤ)

@[simp] theorem orient_abs (b : Sign) (n : ℕ) : (orient b n).natAbs = n := by
  cases b <;> simp [orient]

theorem oriented_unit (b : Sign) (n : ℕ) (q : ℕ) :
    q.Coprime (orient b n).natAbs ↔ n.Coprime q := by rw [orient_abs,Nat.coprime_comm]

def paired (q : ℕ) (σ : Sign) (s : Finset ℕ) (A : ℕ → ℂ) (B : ℤ → ℂ) : ℂ :=
  ∑ χ ∈ family q σ, (∑ n ∈ s, A n * χ n) * ∑' m : ℤ, B m * conj (χ m)

def oriented (q : ℕ) (b : Sign) (s : Finset ℕ) (A : ℕ → ℂ) (B : ℤ → ℂ) : ℂ :=
  ∑ n ∈ s, A n * line q (orient b n) B

theorem paired_eq (q : ℕ) (σ : Sign) (s : Finset ℕ) (A : ℕ → ℂ) (hB : FiniteWeight B) :
    paired q σ s A B =
      (oriented q .even s A B + σ.val * oriented q .odd s A B) / 2 := by
  obtain ⟨t,ht⟩ := hB
  have hb (χ : DC q) : ∑' m : ℤ, B m * conj (χ m) =
      ∑ m ∈ t, B m * conj (χ m) := tsum_eq_sum fun m hm => by rw [ht m hm,zero_mul]
  have hl (x : ℤ) : line q x B = ∑ m ∈ t, B m * primSum q x m :=
    tsum_eq_sum fun m hm => by rw [ht m hm,zero_mul]
  simp only [paired, hb, oriented, hl]
  simp only [sum_mul]
  rw [sum_comm (s := family q σ), mul_sum (s := s), ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun n _ => ?_
  simp only [mul_sum]
  rw [sum_comm (s := family q σ), ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun m _ => ?_
  calc
    _ = A n * B m * gram (family q σ) m n := by
      rw [gram, mul_sum]
      exact sum_congr rfl fun χ _ => by ring
    _ = _ := by
      rw [gram_family_eq, primSum, primSum]
      simp only [orient, Int.cast_neg,Int.cast_natCast]
      ring

end Mixed

end
end PrimeVariance
