module

public import PrimeVariance.Mangoldt
public import PrimeVariance.Diagonal
public import PrimeVariance.Convolution
public import PrimeVariance.DivisorSums
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform bounds on the coefficients and the translated test -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

/-- The arithmetic quantities that may be bounded by an arbitrarily small
power K of X, simultaneously at all smaller scales. -/
structure Bounds (X K : ℝ) : Prop extends Cost.Control X K where
  two : 2 ≤ K
  log : Real.log X ≤ K
  harmonic : ∀ s : Finset ℕ, Within s X → ∑ n ∈ s, 1 / (n : ℝ) ≤ K
  excluded : ∀ {c : ℕ}, 0 < c → (c : ℝ) ≤ X ^ 2 →
    Real.log X / Real.log 2 * Real.log c ≤ K

theorem bounds_range {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, Bounds X (X ^ δ) := by
  filter_upwards [Cost.control_range hδ,
    (tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop 2),
    (isLittleO_log_rpow_atTop hδ).eventuallyLE, harmonic_range hδ, excluded_range hδ]
    with X h h₂ hl hh he
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h.scale),
    abs_of_nonneg (by linarith)] at hl
  exact ⟨h,h₂,hl,hh,he⟩

variable {X K P₀ P : ℝ} {s I : Finset ℕ} {n d : ℕ} {b : ℕ → ℂ}

theorem Bounds.pos (h : Bounds X K) : 0 < K := zero_lt_one.trans_le h.one

theorem Bounds.Xpos (h : Bounds X K) : 0 < X := zero_lt_one.trans_le h.scale

theorem Bounds.vonMangoldt_le (h : Bounds X K) (hn : 0 < n) (hnX : (n : ℝ) ≤ X) :
    Λ n ≤ K := vonMangoldt_le_log.trans ((Real.log_le_log (by positivity) hnX).trans h.log)

theorem card_within (hs : Within s X) (hX : 0 ≤ X) : (s.card : ℝ) ≤ X := by
  have he : s ⊆ Icc 1 ⌊X⌋₊ := fun n hn =>
    mem_Icc.mpr ⟨(hs n hn).1, (Nat.le_floor_iff hX).mpr (hs n hn).2⟩
  have hc := card_le_card he
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hX)

theorem Bounds.multiples (h : Bounds X K) (hs : Within s X) (hd : 0 < d) :
    ∑ i ∈ s with d ∣ i, (d : ℝ) / i ≤ K := by
  let t := s.filter (fun i => d ∣ i)
  let f (i : ℕ) := i / d
  have he (i : ℕ) (hi : i ∈ t) : d * f i = i := Nat.mul_div_cancel' (mem_filter.mp hi).2
  have hw : Within (t.image f) X := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨hi',hdiv⟩ := mem_filter.mp hi
    have hi₀ := (hs i hi').1
    exact ⟨Nat.div_pos (Nat.le_of_dvd hi₀ hdiv) hd,
      (Nat.cast_le.mpr (Nat.div_le_self i d)).trans (hs i hi').2⟩
  apply le_trans _ (h.harmonic _ hw)
  apply le_of_eq
  rw [sum_image (by
    intro i hi j hj hf
    exact (he i hi).symm.trans ((congrArg (d * ·) hf).trans (he j hj)))]
  exact sum_congr rfl fun i hi => by
    rw [show (f i : ℝ) = i / (d : ℝ) from Nat.cast_div (mem_filter.mp hi).2 (by positivity),
      one_div, inv_div]

theorem Bounds.gcd_sum (h : Bounds X K) (hs : Within s X) (hn : 0 < n)
    (hnX : (n : ℝ) ≤ X ^ 2) :
    ∑ i ∈ s, (i.gcd n : ℝ) / i ≤ K ^ 2 := by
  have hK := h.pos
  calc
    _ ≤ ∑ i ∈ s, ∑ d ∈ n.divisors, if d ∣ i then (d : ℝ) / i else 0 := by
      refine sum_le_sum fun i _ => ?_
      have hg := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right i n, hn.ne'⟩
      apply le_trans _ (single_le_sum (f := fun d => if d ∣ i then (d : ℝ) / i else 0)
        (fun j _ => by split <;> positivity) hg)
      rw [ite_eq_left (Nat.gcd_dvd_left i n)]
    _ ≤ ∑ _d ∈ n.divisors, K := by
      rw [sum_comm]
      refine sum_le_sum fun d hd => ?_
      rw [← sum_filter]
      exact h.multiples hs (Nat.pos_of_mem_divisors hd)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul,sq]
      exact mul_le_mul_of_nonneg_right (h.tau hn hnX) hK.le

/-- Only indices with nonzero coefficients need to be retained. -/
structure Support (I : Finset ℕ) (b : ℕ → ℂ) (P₀ P K : ℝ) : Prop where
  sqfree : ∀ l ∈ I, Squarefree l
  lower : ∀ l ∈ I, P₀ ≤ (l : ℝ)
  upper : ∀ l ∈ I, (l : ℝ) ≤ P
  coeff : ∀ l ∈ I, ‖b l‖ ≤ K / l

theorem Support.within (hc : Support I b P₀ P K) : Within I P :=
  fun l hl => ⟨Nat.pos_of_ne_zero (hc.sqfree l hl).ne_zero,hc.upper l hl⟩

theorem weight_le (h : Bounds X K) (hc : Support I b P₀ P K) (hP : P ≤ X) {m : ℤ}
    (hm : m ≠ 0) (hmX : (m.natAbs : ℝ) ≤ X ^ 2) :
    ‖testWeight I b m‖ ≤ K ^ 3 := by
  have hK := h.pos
  have hh : Within I X := fun l hl => ⟨(hc.within l hl).1,(hc.upper l hl).trans hP⟩
  calc
    _ ≤ ∑ l ∈ I, K * ((l.gcd m.natAbs : ℝ) / l) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun l hl => ?_)
      rw [norm_mul]
      exact (mul_le_mul (hc.coeff l hl) (ramanujan_norm_gcd (hc.sqfree l hl) m)
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum, pow_succ' K 2]
      exact mul_le_mul_of_nonneg_left (h.gcd_sum hh (Int.natAbs_pos.mpr hm) hmX) hK.le

end Mixed

end
end PrimeVariance
