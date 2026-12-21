module

public import PrimeVariance.Count
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Subpower losses and the size of the parity families

The prime-factor argument is inspired by the OpenAI Jacobsthal development
(see NOTICE). Here the constants are individual Euler factors. They equal
one beyond a finite cutoff. The final estimate absorbs all fixed constants.
-/

open Filter Finset
noncomputable section
namespace PrimeVariance
@[expose] public section

private def loss (δ : ℝ) (p : ℕ) : ℝ := max 1 (((p : ℝ) ^ δ - 1)⁻¹)

private theorem local_divisor {p : ℕ} (hp : p.Prime) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    (k : ℝ) + 1 ≤ loss δ p * (((p : ℝ) ^ k) ^ δ) := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  let d := (p : ℝ) ^ δ - 1
  have hd : 0 < d := sub_pos.mpr (Real.one_lt_rpow hp1 hδ)
  have hc : 1 ≤ loss δ p := le_max_left _ _
  have hcd : 1 ≤ loss δ p * d := by
    exact (div_le_iff₀ hd).mp (by rw [one_div]; exact le_max_right _ _)
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ d by linarith) k
  rw [← Real.rpow_natCast_mul (by positivity), mul_comm (k : ℝ),
    Real.rpow_mul_natCast (by positivity)]
  have he : 1 + d = (p : ℝ) ^ δ := by dsimp [d]; ring
  rw [he] at hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (zero_le_one.trans hc))
  nlinarith [mul_le_mul_of_nonneg_left hcd (Nat.cast_nonneg (α := ℝ) k)]

/-- A fixed constant suffices simultaneously for all positive integers. -/
theorem divisor_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ B * (n : ℝ) ^ δ := by
  have ht : Tendsto (fun p : ℕ => (p : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨P, hP⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop 2))
  have hl (p : ℕ) : 1 ≤ loss δ p := le_max_left _ _
  refine ⟨∏ p ∈ range P, loss δ p, one_le_prod₀ (fun p _ => hl p), ?_⟩
  intro n hn
  have hsmall : ∏ p ∈ n.primeFactors, loss δ p ≤ ∏ p ∈ range P, loss δ p := by
    let s := n.primeFactors ∩ range P
    have he : ∏ p ∈ s, loss δ p = ∏ p ∈ n.primeFactors, loss δ p := by
      refine prod_subset (inter_subset_left) ?_
      intro p hp h
      have hlarge := hP p (le_of_not_gt fun hlt => h (mem_inter.mpr ⟨hp, mem_range.mpr hlt⟩))
      exact max_eq_left (inv_le_one_of_one_le₀ (by linarith))
    rw [← he]
    exact prod_le_prod_of_subset_of_one_le₀ inter_subset_right (fun p _ => zero_le_one.trans (hl p)) (fun p _ _ => hl p)
  have hf : (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) = (n : ℝ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  rw [Nat.card_divisors hn, Nat.cast_prod]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, loss δ p * (((p : ℝ) ^ n.factorization p) ^ δ) := by
      refine prod_le_prod₀ (by intros; positivity) (fun p hp => ?_)
      rw [Nat.cast_add, Nat.cast_one]
      exact local_divisor (Nat.prime_of_mem_primeFactors hp) hδ _
    _ = (∏ p ∈ n.primeFactors, loss δ p) * (n : ℝ) ^ δ := by
      rw [prod_mul_distrib, Real.finsetProd_rpow _ _ (by intros; positivity), hf]
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (by positivity)

/-- Any fixed power of the divisor count, including a constant factor. -/
theorem divisor_subpower (C : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * (n.divisors.card : ℝ) ^ k ≤ (n : ℝ) ^ ε := by
  let δ := ε / (k + 1 : ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨B,hB,h⟩ := divisor_bound hd
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (max 0 C * B ^ k)),
    eventually_gt_atTop 0] with n hn hn0
  have hh : 0 ≤ B := zero_le_one.trans hB
  calc
    _ ≤ max 0 C * (B * (n : ℝ) ^ δ) ^ k :=
      mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ (by positivity) (h n hn0.ne') _)
        (by positivity) (le_max_left _ _)
    _ = max 0 C * B ^ k * ((n : ℝ) ^ δ) ^ k := by rw [mul_pow, mul_assoc]
    _ ≤ (n : ℝ) ^ δ * ((n : ℝ) ^ δ) ^ k := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = (n : ℝ) ^ ε := by
      rw [← pow_succ', ← Real.rpow_mul_natCast (by positivity), Nat.cast_add, Nat.cast_one,
        show δ * ((k : ℝ) + 1) = ε from div_mul_cancel₀ _ (by positivity)]

/-- Both parity families are nonempty for all sufficiently large admissible moduli. -/
theorem eventually_family_lower :
    ∀ᶠ q : ℕ in atTop, q % 4 ≠ 2 → ∀ σ : Sign,
      0 < (family q σ).card ∧
        (q : ℝ) ≤ 4 * (family q σ).card * (q.divisors.card : ℝ) ^ 2 := by
  filter_upwards [divisor_subpower 4 2 zero_lt_one, eventually_gt_atTop 0] with q ht hq h σ
  have : NeZero q := ⟨hq.ne'⟩
  have h1 := family_lower q σ h
  have h2 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Real.rpow_one] at ht
  have hb : (q : ℝ) ≤ 4 * (family q σ).card * (q.divisors.card : ℝ) ^ 2 := by
    linarith
  refine ⟨Nat.pos_of_ne_zero fun hz => ?_, hb⟩
  rw [hz, Nat.cast_zero, mul_zero, zero_mul] at hb
  exact h2.not_ge hb

end
end PrimeVariance
