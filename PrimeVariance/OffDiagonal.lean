module

public import PrimeVariance.Shift
public import PrimeVariance.Mangoldt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From the mixed moment to unnormalised sums on nonzero shifts -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

def unitsIn (q : ℕ) (s : Finset ℕ) : Finset ℕ := s.filter fun n => n.Coprime q

def signal (s : Finset ℕ) (A : ℕ → ℂ) (B : ℤ → ℂ) : ℂ := ∑ n ∈ s, A n * B n

def along (b : Sign) (s : Finset ℕ) (A : ℕ → ℂ) (B : ℤ → ℂ) : ℂ :=
  ∑ n ∈ s, A n * B (orient b n)

def shifts (r e : ℕ) (K : Finset ℤ) (b : Sign) (s : Finset ℕ)
    (A : ℕ → ℂ) (B : ℤ → ℂ) : ℂ :=
  ∑ n ∈ s, A n * off r e K (orient b n) B

variable {q r e : ℕ} {s : Finset ℕ} {A : ℕ → ℂ} {B : ℤ → ℂ} {b : Sign}
  {K : ℕ → Finset ℤ}

theorem oriented_eq [NeZero q] (A : ℕ → ℂ) (hB : FiniteWeight B)
    (hK : ∀ r ∈ q.divisors, 0 ∉ K r)
    (h : ∀ n ∈ s, ∀ r ∈ q.divisors, Covers (K r) (orient b n) r B) :
    oriented q b s A B = (primitive q).card * along b (unitsIn q s) A B +
      ∑ r ∈ q.divisors, (moebius (q/r) : ℂ) * r.totient *
        ∑ e ∈ (q/r).divisors, (moebius e : ℂ) * shifts r e (K r) b (unitsIn q s) A B := by
  let u := unitsIn q s
  have he : oriented q b s A B = ∑ n ∈ u, A n * line q (orient b n) B := by
    symm
    refine sum_subset (filter_subset _ _) fun n hn hu => ?_
    have h' : ¬ n.Coprime q := fun c => hu (mem_filter.mpr ⟨hn,c⟩)
    rw [line_vanish (mt (oriented_unit b n q).mp h'),mul_zero]
  let f (n r e : ℕ) := (moebius (q/r) : ℂ) * r.totient *
    ((moebius e : ℂ) * (A n * off r e (K r) (orient b n) B))
  calc
    _ = ∑ n ∈ u, ((primitive q).card * (A n * B (orient b n)) +
        ∑ r ∈ q.divisors, ∑ e ∈ (q/r).divisors, f n r e) := by
      rw [he]
      refine sum_congr rfl fun n hn => ?_
      obtain ⟨hn',hc⟩ := mem_filter.mp hn
      rw [line_eq ((oriented_unit b n q).mpr hc) hB hK (h n hn'), mul_add, mul_left_comm (A n)]
      simp only [mul_sum]
      congr 1
      refine sum_congr rfl fun r _ => sum_congr rfl fun e _ => ?_
      unfold f
      ring
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, sum_comm (s := u) (t := q.divisors)]
      congr 1
      refine sum_congr rfl fun r _ => ?_
      rw [sum_comm]
      simp only [f, shifts, mul_sum, u]

theorem shifts_l1 [NeZero q] (A : ℕ → ℂ) (hB : FiniteWeight B)
    (hK : ∀ r ∈ q.divisors, 0 ∉ K r)
    (h : ∀ n ∈ s, ∀ r ∈ q.divisors, Covers (K r) (orient b n) r B) :
    ‖oriented q b s A B - (primitive q).card * along b (unitsIn q s) A B‖ ≤
      ∑ r ∈ q.divisors, (r : ℝ) *
        ∑ e ∈ (q/r).divisors, ‖shifts r e (K r) b (unitsIn q s) A B‖ := by
  rw [oriented_eq A hB hK h, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
  · exact (mul_le_of_le_one_left (by positivity) (norm_moebius_le _)).trans
      (Nat.cast_le.mpr (Nat.totient_le _))
  · apply (norm_sum_le _ _).trans
    refine sum_le_sum fun e _ => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_moebius_le _)

theorem card_le_totient [NeZero q] (F : Finset (DC q)) : F.card ≤ q.totient := by
  rw [← DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q, Nat.card_eq_fintype_card]
  exact card_le_univ _

theorem shifts_bound [NeZero q] (hB : FiniteWeight B)
    (hK : ∀ r ∈ q.divisors, 0 ∉ K r)
    (h : ∀ n ∈ s, ∀ r ∈ q.divisors, Covers (K r) (orient b n) r B)
    {T : ℝ} (hT : 0 ≤ T)
    (hf : ∀ r ∈ q.divisors, ∀ e ∈ (q/r).divisors,
      ‖shifts r e (K r) b (unitsIn q s) A B‖ ≤ (↑(q/r) : ℝ) * T) :
    ‖oriented q b s A B - (primitive q).card * along b (unitsIn q s) A B‖ ≤
      q * (q.divisors.card : ℝ) ^ 2 * T := by
  apply (shifts_l1 A hB hK h).trans
  calc
    _ ≤ ∑ _r ∈ q.divisors, q.divisors.card * (q * T) := by
      refine sum_le_sum fun r hr => ?_
      have hd := Nat.dvd_of_mem_divisors hr
      have hcard := card_le_card (Nat.divisors_subset_of_dvd (NeZero.ne q) (Nat.div_dvd_of_dvd hd))
      refine (mul_le_mul_of_nonneg_left (sum_le_sum (hf r hr)) (Nat.cast_nonneg r)).trans ?_
      rw [sum_const, nsmul_eq_mul, mul_left_comm (r : ℝ), ← mul_assoc (r : ℝ),
        ← Nat.cast_mul, Nat.mul_div_cancel' hd]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

theorem along_odd (hB : ∀ n ∈ s, B (-(n : ℤ)) = 0) : along .odd s A B = 0 := by
  exact sum_eq_zero fun n hn => by rw [orient, hB n hn, mul_zero]

theorem replace_count [NeZero q] (σ : Sign) (z : ℂ) :
    ‖((primitive q).card : ℂ) * z / 2 - (family q σ).card * z‖ ≤ ‖z‖ := by
  have he : ‖((primitive q).card : ℂ) - 2 * (family q σ).card‖ ≤ 2 := by
    rw [norm_sub_rev]
    have h := card_family_error q σ
    rw [← Real.norm_eq_abs, ← Complex.norm_real] at h
    simpa only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_ofNat] using h
  rw [show ((primitive q).card : ℂ) * z / 2 - (family q σ).card * z =
    (((primitive q).card : ℂ) - 2 * (family q σ).card) * z / 2 by ring, norm_div, norm_mul,
    Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm ‖z‖]
  exact mul_le_mul_of_nonneg_right he (norm_nonneg _)

/-- The only correction to the primitive diagonal comes from the two
small divisors of 2. -/
theorem projection_error [NeZero q] (σ : Sign) (s : Finset ℕ) (A : ℕ → ℂ) (B : ℤ → ℂ)
    {R : ℝ} (hfin : FiniteWeight B) (hB : ∀ n ∈ s, B (-(n : ℤ)) = 0)
    (h : ∀ b : Sign, ‖oriented q b s A B - (primitive q).card * along b (unitsIn q s) A B‖ ≤ R) :
    ‖paired q σ s A B - (family q σ).card * signal s A B‖ ≤
      R + ‖signal (unitsIn q s) A B‖ + q * ‖signal (unitsIn q s) A B - signal s A B‖ := by
  have h₁ := h .even
  change ‖oriented q .even s A B - (primitive q).card * signal (unitsIn q s) A B‖ ≤ R at h₁
  have h₂ := h .odd
  rw [along_odd (s := unitsIn q s) (fun n hn => hB n (mem_filter.mp hn).1), mul_zero, sub_zero] at h₂
  have he : 2 * ((family q σ).card : ℝ) ≤ 2 * q := by
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((card_le_totient _).trans
      (Nat.totient_le _))) (by norm_num)
  have hc : ((family q σ).card : ℝ) ≤ q := by linarith
  have hm := replace_count (q := q) σ (signal (unitsIn q s) A B)
  have hi : ‖paired q σ s A B - (primitive q).card * signal (unitsIn q s) A B / 2‖ ≤ R := by
    rw [paired_eq q σ s A hfin, ← sub_div, add_sub_right_comm,
      norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Sign.norm,one_mul]
    linarith
  rw [show paired q σ s A B - (family q σ).card * signal s A B =
    (paired q σ s A B - (primitive q).card * signal (unitsIn q s) A B / 2) +
    ((primitive q).card * signal (unitsIn q s) A B / 2 -
      (family q σ).card * signal (unitsIn q s) A B) +
    (family q σ).card * (signal (unitsIn q s) A B - signal s A B) by ring]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hi hm)) ?_)
  rw [norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)

end Mixed

end
end PrimeVariance
