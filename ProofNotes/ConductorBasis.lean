module

public import ProofNotes.CutoffProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The orthogonal model for the conductor sieve -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.ConductorSieve
@[expose] public section

open Pairs BandOverlap
variable {q d e p n m i j : ℕ} {u s t v w : Finset ℕ}
variable {X Y Z R T C D H L B E M N a b c r ρ κ δ ε η : ℝ} {σ : Sign}

variable {f : ℕ → ℝ} {ι : Type*} {S : Finset ι} {P : ι → Finset ℕ} {g : ι → ℝ}

/-- Reciprocals of the probabilities for a missing prime factor. -/
def localBounds (f : ℕ → ℝ) (u : Finset ℕ) :=
  ∀ p ∈ u, 1 ≤ f p ∧ f p ≤ (p:ℝ)

def productLaw (f : ℕ → ℝ) (s : Finset ℕ) := ∏ p ∈ s, (f p)⁻¹
def signed (f : ℕ → ℝ) (s : Finset ℕ) := ∏ p ∈ s, -(f p)

theorem product_step (f : ℕ → ℝ) (s t : Finset ℕ) :
    productLaw f (s ∪ t) = productLaw f s * ∏ p ∈ t, if p ∈ s then 1 else (f p)⁻¹ := by
  rw [productLaw,← prod_sdiff (subset_union_left (s₁ := s) (s₂ := t)),Finset.union_sdiff_left,sdiff_eq_filter,
    prod_filter,mul_comm]
  unfold productLaw
  simp only [ite_not]

theorem inner_product (hf : localBounds f u) (ht : t ⊆ u) (s : Finset ℕ) :
    (∑ j ∈ t.powerset, signed f j * productLaw f (s ∪ j)) =
      productLaw f s * ∏ p ∈ t, (1 + if p ∈ s then -f p else -1) := by
  rw [prod_one_add,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [product_step,mul_left_comm,signed,← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun p hp => ?_
  have hi := zero_lt_one.trans_le (hf p (ht (mem_powerset.mp hj hp))).1
  by_cases h : p ∈ s
  · simp [h]
  · simp [h,hi.ne']

theorem inner_miss (hf : localBounds f u) (ht : t ⊆ u) (h : ¬t ⊆ s) :
    ∑ j ∈ t.powerset, signed f j * productLaw f (s ∪ j) = 0 := by
  obtain ⟨p,hp,hn⟩ := not_subset.mp h
  rw [inner_product hf ht,prod_eq_zero hp (by simp [hn]),mul_zero]

def correlation (f : ℕ → ℝ) (s t : Finset ℕ) :=
  ∑ i ∈ s.powerset, ∑ j ∈ t.powerset, signed f i * signed f j * productLaw f (i ∪ j)

theorem correlation_symm (f : ℕ → ℝ) (s t : Finset ℕ) :
    correlation f s t = correlation f t s := by
  rw [correlation,correlation,sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by
    rw [union_comm,mul_comm (signed f i)]

theorem unpaired (hf : localBounds f u) (ht : t ⊆ u) (hn : ¬t ⊆ s) :
    correlation f s t = 0 := by
  refine sum_eq_zero fun i hi => ?_
  simp only [mul_assoc,← mul_sum]
  rw [inner_miss hf ht (fun h => hn (h.trans (mem_powerset.mp hi))),mul_zero]

theorem paired (hf : localBounds f u) (hs : s ⊆ u) :
    correlation f s s = ∏ p ∈ s, (f p-1) := by
  rw [correlation,sum_eq_single_of_mem s (mem_powerset.mpr (Subset.refl s))]
  · simp only [mul_assoc,← mul_sum]
    rw [inner_product hf hs,productLaw,signed,← prod_mul_distrib,← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    have hi := zero_lt_one.trans_le (hf p (hs hp)).1
    rw [ite_eq_left hp]
    field_simp
    ring
  · intro i hi hn
    simp only [mul_assoc,← mul_sum]
    rw [inner_miss hf hs (fun h => hn (Subset.antisymm (mem_powerset.mp hi) h)),mul_zero]

theorem orthogonal (hf : localBounds f u) (hs : s ⊆ u) (ht : t ⊆ u) :
    correlation f s t = if s=t then ∏ p ∈ s, (f p-1) else 0 := by
  by_cases h : s = t
  · subst t
    rw [ite_eq_left rfl,paired hf hs]
  rw [ite_eq_right h]
  by_cases hi : t ⊆ s
  · rw [correlation_symm]
    exact unpaired hf hs (fun hj => h (Subset.antisymm hj hi))
  exact unpaired hf ht hi

theorem normalized (hu : primeSet u) (hf : localBounds f u) (hs : s ⊆ u) (ht : t ⊆ u) :
    signal 0 s * signal 0 t * correlation f s t ≤ if s=t then signal 0 s else 0 := by
  rw [orthogonal hf hs ht]
  split_ifs with h
  · subst t
    rw [mul_assoc]
    apply mul_le_of_le_one_right (signal_pos _ (subprimes hu hs)).le
    rw [signal,← prod_mul_distrib]
    refine Finset.prod_le_one₀ (fun p hp => mul_nonneg (gain_pos _ (hu _ (hs hp))).le
      (sub_nonneg.mpr (hf p (hs hp)).1)) fun p hp => ?_
    have hi : (1:ℝ) < p := by exact_mod_cast (hu p (hs hp)).one_lt
    rw [gain_zero,one_div,inv_mul_le_iff₀ (sub_pos.mpr hi),mul_one]
    linarith [(hf p (hs hp)).2]
  · rw [mul_zero]

/-- Total variation of the coefficients in one row. -/
theorem row_bound (hu : primeSet u) (hf : localBounds f u) (hs : s ⊆ u) :
    signal 0 s * ∑ i ∈ s.powerset, |signed f i| ≤ (modulus s:ℝ)^2 := by
  have he (i : Finset ℕ) : |signed f i| = ∏ p ∈ i, |f p| := by
    simp only [signed,abs_prod,abs_neg]
  simp only [he]
  rw [← prod_one_add,signal,modulus,Nat.cast_prod,← prod_mul_distrib,← prod_pow]
  refine prod_le_prod₀ (fun p hp => mul_nonneg (gain_pos _ (hu _ (hs hp))).le
    (by positivity)) fun p hp => ?_
  have hi := hu p (hs hp)
  have he' : (2:ℝ) ≤ p := by exact_mod_cast hi.two_le
  have hh : 0 < (p:ℝ)-1 := by linarith
  have ht := hf p (hs hp)
  rw [abs_of_pos (zero_lt_one.trans_le ht.1),gain_zero]
  have ha := div_le_self (by norm_num : (0:ℝ) ≤ 1) (by linarith : 1 ≤ (p:ℝ)-1)
  have hpos := zero_lt_one.trans_le ht.1
  apply (mul_le_of_le_one_left (by positivity) ha).trans
  nlinarith [ht.2]

end
end PrimeVariance.ConductorSieve
