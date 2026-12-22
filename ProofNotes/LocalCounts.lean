module

public import ProofNotes.LocalPowers
public import ProofNotes.CountingPowers
public import PrimeVariance.Short
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An interval weight for counting primes

Normalize by the logarithm of the right endpoint Y = x + Z. The weight
has bounded variation independent of x, Z. The error in any single
character sum is of order √Z for Y ≤ 2Z². -/

open Finset Filter ArithmeticFunction
open scoped Real SchwartzMap Classical ComplexConjugate Topology
noncomputable section
namespace PrimeVariance.Unweighted
@[expose] public section

open Mixed Vaughan

variable {x Z Y : ℝ} {q : ℕ}

def localPrimes (x Z : ℝ) : Finset ℕ := (interval x Z).filter Nat.Prime

def moving (x Z t : ℝ) : ℂ := ratio (x+Z) (x+t*Z)

theorem sample_moving (hz : 0 < Z) (x : ℝ) (n : ℕ) :
    sample (moving x Z) x Z n = (ratio (x+Z) n : ℂ) := by
  rw [sample,moving,div_mul_cancel₀ _ hz.ne',add_sub_cancel]

theorem moving_le (hy : 1 < x+Z) (t : ℝ) : ‖moving x Z t‖ ≤ 4 := by
  rw [moving,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (ratio_pos hy _)]
  exact ratio_upper hy _

theorem moving_control (hy : 1 < x+Z) (hz : 0 < Z) :
    BoundedVariationOn (moving x Z) (Set.Icc 0 1) ∧ Mixed.radius (moving x Z) 1 ≤ variationCap := by
  have h : AntitoneOn (fun t => ratio (x+Z) (x+t*Z)) (Set.Icc 0 1) := by
    intro u _ v _ h
    exact ratio_anti hy (by linarith [mul_le_mul_of_nonneg_right h hz.le])
  have he : eVariationOn (moving x Z) (Set.Icc 0 1) ≤
      eVariationOn Complex.ofReal (Set.Icc 0 4) :=
    eVariationOn.comp_le_of_antitoneOn Complex.ofReal _ h
      (fun t _ => ⟨(ratio_pos hy _).le,ratio_upper hy _⟩)
  have hf : BoundedVariationOn Complex.ofReal (Set.Icc 0 4) := by
    simpa only [Set.univ_inter] using
      Complex.isometry_ofReal.lipschitzWith.locallyBoundedVariationOn Set.univ 0 4
        (Set.mem_univ _) (Set.mem_univ _)
  exact ⟨ne_top_of_le_ne_top hf he,add_le_add (moving_le hy _) (ENNReal.toReal_mono hf he)⟩

theorem interval_subset (hx : 0 ≤ x) (hz : 0 ≤ Z) :
    interval x Z ⊆ initial (x+Z) := by
  intro n hn
  obtain ⟨hl,hu⟩ := (mem_interval hx hz _).mp hn
  exact (in_initial (add_nonneg hx hz) n).mpr ⟨Nat.cast_pos.mp (hx.trans_lt hl),hu⟩

theorem interval_excess (x : ℝ) (hz : 0 ≤ Z) :
    ∑ n ∈ interval x Z, excess n =
      (Chebyshev.psi (x+Z) - Chebyshev.theta (x+Z)) - (Chebyshev.psi x - Chebyshev.theta x) := by
  have he : initial (x+Z) = interval x Z ∪ initial x := by
    ext n
    simp only [initial,interval,mem_union,mem_Icc,mem_Ioc]
    have h := Nat.floor_mono (show x ≤ x+Z by linarith)
    omega
  rw [← excess_total,← excess_total,he,sum_union,add_sub_cancel_right]
  exact disjoint_left.mpr fun _ h h' => (mem_Ioc.mp h).1.not_ge (mem_Icc.mp h').2

theorem small_end (hx : 0 ≤ x) (hz : 1 < Z) :
    (∑ n ∈ interval x Z, if n ∈ initial ((x+Z)^(1/4:ℝ)) then Real.log (x+Z) else 0)
      ≤ 8*√Z := by
  have hz' := zero_lt_one.trans hz
  have hy : 1 < x+Z := by linarith
  by_cases hh : x+Z ≤ 4*Z
  · have hs : √(x+Z) ≤ 2*√Z := Real.sqrt_le_iff.mpr ⟨by positivity,by
      nlinarith [Real.sq_sqrt hz'.le]⟩
    refine le_trans (sum_le_sum_of_subset_of_nonneg (interval_subset hx hz'.le)
      (fun _ _ _ => ?_)) ((tiny_primes hy).trans (by linarith))
    split <;> first | exact le_rfl | exact Real.log_nonneg hy.le
  · have hm : (x+Z)^(1/4:ℝ) ≤ x := by
      refine (Real.rpow_le_rpow_of_exponent_le hy.le
        (by norm_num : (1:ℝ)/4 ≤ 1/2)).trans ?_
      rw [← Real.sqrt_eq_rpow,Real.sqrt_le_iff]
      exact ⟨hx,by nlinarith⟩
    rw [sum_eq_zero]
    · positivity
    intro n hn
    rw [ite_eq_right_iff]
    intro hi
    have hu := ((in_initial (by positivity) _).mp hi).2
    exact False.elim (((mem_interval hx hz'.le n).mp hn).1.not_ge (hu.trans hm))

theorem remove_interval (x Z : ℝ) (a w : ℕ → ℝ) (χ : DC q) :
    ‖twist (interval x Z) a χ - twist (localPrimes x Z) w χ‖ ≤
      ∑ n ∈ interval x Z, |a n - if n.Prime then w n else 0| := by
  rw [twist,twist,localPrimes,sum_filter,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro n _
  rw [show (if n.Prime then (w n:ℂ)*χ n else 0) =
      ((if n.Prime then w n else (0:ℝ)):ℂ) * χ n by split_ifs <;> simp,
    ← sub_mul]
  split_ifs <;> rw [← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs] <;>
    exact mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)

theorem moving_twist (hz : 0 < Z) (x : ℝ) (χ : DC q) :
    primeSum (moving x Z) x Z 1 χ = twist (interval x Z) (fun n => Λ n * ratio (x+Z) n) χ := by
  simp only [primeSum,one_mul,twist,mangoldtWeight,sample_moving hz,Complex.ofReal_mul]

theorem local_errors :
    ∃ C : ℝ, 0 < C ∧ ∀ {x Z : ℝ}, 0 ≤ x → 1 < Z → x+Z ≤ 2*Z^2 → ∀ {q : ℕ} (χ : DC q),
      ‖twist (interval x Z) Λ χ - twist (localPrimes x Z) logWeight χ‖ ≤ C * √Z ∧
      ‖primeSum (moving x Z) x Z 1 χ - (Real.log (x+Z):ℂ) * twist (localPrimes x Z) ones χ‖ ≤
        C * √Z := by
  obtain ⟨B,hB,hb⟩ := local_powers
  refine ⟨4*B+8,by positivity,?_⟩
  intro x Z hx hz hu q χ
  have hz' := zero_lt_one.trans hz
  have hy : 1 < x+Z := by linarith
  have h := (interval_excess x hz'.le).le.trans (hb hx hz.le hu)
  have he : 0 ≤ B * √Z := by positivity
  have hs := Real.sqrt_nonneg Z
  constructor
  · refine (remove_interval x Z _ _ _).trans ?_
    change ∑ n ∈ interval x Z, |excess n| ≤ _
    rw [sum_congr rfl fun n (_ : n ∈ interval x Z) => abs_of_nonneg (excess_nonneg n)]
    linarith only [he,h,hs]
  · have eq : twist (localPrimes x Z) (fun _ => Real.log (x+Z)) χ =
        (Real.log (x+Z) : ℂ) * twist (localPrimes x Z) ones χ := by
      simp only [twist,ones,Complex.ofReal_one,one_mul,mul_sum]
    rw [moving_twist hz',← eq]
    refine (remove_interval x Z _ _ _).trans ((sum_le_sum (fun n _ => error_at hy n)).trans ?_)
    rw [sum_add_distrib,← mul_sum]
    linarith only [h,small_end hx hz]

end
end PrimeVariance.Unweighted
