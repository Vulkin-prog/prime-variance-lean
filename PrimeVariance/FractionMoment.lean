module

public import PrimeVariance.Divisors
public import PrimeVariance.GramBound
public import PrimeVariance.Fractions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The second moment of a sum over fractions (Lemma 6.1)

Before normalisation the absolute error is at most 2 U J τ(q) times
the squared coefficient norm, with no restriction on the size of U J.
-/

open Filter Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace PrimeVariance
@[expose] public section

/-- Uniform probability average on a prescribed primitive family.
Any use as a probability assumes positive cardinality. -/
def mean (q : ℕ) (σ : Sign) (g : DC q → ℝ) : ℝ :=
  (∑ χ ∈ family q σ, g χ) / (family q σ).card

namespace FractionBox
variable {ι : Type*} {q : ℕ} {U J : ℝ} (B : FractionBox ι q U J)

theorem gram_le [NeZero q] (σ : Sign) (i j : ι) :
    ‖gram (family q σ) (B.point i).val (B.point j).val‖ ≤
      (∑ r ∈ q.divisors, (r : ℝ) * B.hits r i j) / 2 := by
  rw [gram_family, norm_div, Complex.norm_ofNat]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right (norm_moebius_le _) (norm_nonneg _)).trans ?_
  rw [one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Sign.norm, one_mul]
  unfold hits red
  have ht : (r.totient : ℝ) ≤ r := by exact_mod_cast Nat.totient_le r
  split_ifs <;> simp only [Complex.norm_natCast, norm_zero] <;> linarith

variable [Fintype ι]

theorem row_le [NeZero q] (σ : Sign) (i : ι) :
    ∑ j ∈ univ.erase i, ‖gram (family q σ) (B.point i).val (B.point j).val‖ ≤
      2 * U * J * q.divisors.card := by
  refine (sum_le_sum fun j _ => B.gram_le σ i j).trans ?_
  rw [← sum_div, sum_comm]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  calc
    _ ≤ ∑ _r ∈ q.divisors, 4 * (U * J) := by
      refine sum_le_sum fun r hr => ?_
      have hr0 := Nat.pos_of_mem_divisors hr
      have hrr : (0 : ℝ) < r := by exact_mod_cast hr0
      rw [← mul_sum]
      apply (mul_le_mul_of_nonneg_left (B.offdiag_hits (Nat.dvd_of_mem_divisors hr) hr0 i)
        hrr.le).trans_eq
      field_simp
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- The character evaluated on a fraction d/j is χ(d) times the conjugate of χ(j). -/
def polynomial (c : ι → ℂ) (χ : DC q) : ℂ :=
  ∑ i, c i * (χ (B.num i) * conj (χ (B.den i)))

theorem second_moment [NeZero q] (σ : Sign) (c : ι → ℂ) :
    |(∑ χ ∈ family q σ, ‖B.polynomial c χ‖ ^ 2) -
      (family q σ).card * ∑ i, ‖c i‖ ^ 2| ≤
      2 * U * J * q.divisors.card * ∑ i, ‖c i‖ ^ 2 := by
  simpa only [polynomial, B.eval_point] using
    gram_error_le (family q σ) univ B.point c (2 * U * J * q.divisors.card)
      (fun i _ => B.row_le σ i)

theorem second_moment_mean [NeZero q] (σ : Sign) (hm : 0 < (family q σ).card)
    (c : ι → ℂ) :
    |mean q σ (fun χ => ‖B.polynomial c χ‖ ^ 2) - ∑ i, ‖c i‖ ^ 2| ≤
      2 * U * J * q.divisors.card / (family q σ).card * ∑ i, ‖c i‖ ^ 2 := by
  have hm' : (0 : ℝ) < (family q σ).card := by exact_mod_cast hm
  rw [mean, div_sub' hm'.ne', abs_div, abs_of_pos hm', div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (B.second_moment σ c) hm'.le

end FractionBox

/-- Lemma 6.1 with the subpower loss quantified. This version allows arbitrary
positive U and J, including U J > q, and representations in nonlowest terms. -/
theorem lemma_6_1 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, q % 4 ≠ 2 → ∀ σ : Sign, 0 < (family q σ).card ∧
    ∀ {ι : Type*} [Fintype ι] {U J : ℝ}, 0 < U → 0 < J →
      ∀ (B : FractionBox ι q U J) (c : ι → ℂ),
        |mean q σ (fun χ => ‖B.polynomial c χ‖ ^ 2) - ∑ i, ‖c i‖ ^ 2| ≤
          U * J * (q : ℝ) ^ (-1 + ε) * ∑ i, ‖c i‖ ^ 2 := by
  filter_upwards [eventually_family_lower, divisor_subpower 8 3 hε,
    eventually_gt_atTop 0] with q hf hd hq h σ
  have : NeZero q := ⟨hq.ne'⟩
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨hm,hc⟩ := hf h σ
  have hm' : (0 : ℝ) < (family q σ).card := by exact_mod_cast hm
  refine ⟨hm, ?_⟩
  intro ι _ U J hU hJ B c
  apply (B.second_moment_mean σ hm c).trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  rw [Real.rpow_add hq', Real.rpow_neg_one]
  field_simp
  have hh := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2 * (q.divisors.card : ℝ) by positivity)
  have ht := mul_le_mul_of_nonneg_right hd hm'.le
  linarith

end
end PrimeVariance
