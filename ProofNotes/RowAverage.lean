module

public import ProofNotes.MassLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The total coefficient cost of the conductor rows is linear in the cutoff -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.ConductorSieve
@[expose] public section

open Pairs BandOverlap
variable {q d e p n m i j : ℕ} {u s t v w : Finset ℕ}
variable {X Y Z R T C D H L B E M N a b c r ρ κ δ ε η : ℝ} {σ : Sign}

variable {f : ℕ → ℝ} {ι : Type*} {S : Finset ι} {P : ι → Finset ℕ} {g : ι → ℝ}

def inflation (p : ℕ) := 2*gain 0 p

theorem inflation_pos (hp : p.Prime) : 0 < inflation p :=
  mul_pos (by norm_num) (gain_pos 0 hp)

theorem inflation_sum (hu : primeSet u) :
    ∑ p ∈ u, inflation p / p ≤ 2 := by
  let k := u.sup id + 2
  have hk : 2 ≤ k := by unfold k; omega
  have hs : u ⊆ Icc 2 k := by
    refine fun p hp => mem_Icc.mpr ⟨(hu _ hp).two_le,?_⟩
    exact (le_sup (f := id) hp).trans (Nat.le_add_right _ _)
  let a := fun i : ℕ => -(2:ℝ)/(i-1:ℝ)
  have he (p : ℕ) (hp : p ∈ Icc 2 k) :
      2 * (1/((p:ℝ)-1)) / p = a (p+1)-a p := by
    have hn : (2:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
    have h₀ : (0:ℝ) < p := by linarith
    have h₁ : 0 < (p:ℝ)-1 := by linarith
    simp only [a,Nat.cast_succ,add_sub_cancel_right]
    field_simp
    ring
  simp only [inflation,gain_zero]
  apply le_trans (sum_le_sum_of_subset_of_nonneg hs (fun p hp _ => ?_)) ?_
  · rw [sum_congr rfl he,sum_Icc_sub hk]
    simp only [a,Nat.cast_succ,add_sub_cancel_right]
    have hn : 0 ≤ (2:ℝ)/k := by positivity
    rw [neg_div]
    linarith
  · have hn : (2:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
    have h₀ : 0 < (p:ℝ)-1 := by linarith
    positivity

theorem inflation_product (hu : primeSet u) :
    ∑ t ∈ u.powerset, (∏ p ∈ t, inflation p)/(modulus t:ℝ) ≤ Real.exp 2 := by
  have he (t : Finset ℕ) : (∏ p ∈ t, inflation p)/(modulus t:ℝ) =
      ∏ p ∈ t, inflation p / p := by rw [prod_div_distrib,modulus,Nat.cast_prod]
  simp only [he]
  rw [← prod_one_add]
  apply le_trans _ (Real.exp_monotone (inflation_sum hu))
  rw [Real.exp_sum]
  exact prod_le_prod₀ (fun p hp => add_nonneg zero_le_one
    (div_nonneg (inflation_pos (hu p hp)).le (by positivity))) fun p _ => by
      rw [add_comm]; exact Real.add_one_le_exp _

theorem row_frequency (hu : primeSet u) (ht : t ⊆ u) (hr : 0 ≤ R) :
    (((cutoff u R).filter (fun s => t ⊆ s)).card:ℝ) ≤ R/modulus t := by
  let V := (cutoff u R).filter (fun s => t ⊆ s)
  let a := fun s => modulus s/modulus t
  have hp := modulus_pos (subprimes hu ht)
  have he {s : Finset ℕ} (hs : s ∈ V) : a s * modulus t = modulus s :=
    Nat.div_mul_cancel (prod_dvd_prod_of_subset _ _ (fun n => n) (mem_filter.mp hs).2)
  have hi : Set.InjOn a ↑V := by
    intro s hs w hw h
    exact modulus_unique (subprimes hu (included (mem_filter.mp hs).1))
      (subprimes hu (included (mem_filter.mp hw).1))
      ((he hs).symm.trans ((congrArg (· * modulus t) h).trans (he hw)))
  have hh : Within (V.image a) (R/modulus t) := by
    intro n hn
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hn
    have hh := modulus_pos (subprimes hu (included (mem_filter.mp hs).1))
    have hm := he hs
    refine ⟨Nat.pos_of_ne_zero (fun h => ?_),?_⟩
    · rw [h,zero_mul] at hm
      exact hh.ne hm
    · rw [le_div_iff₀ (by positivity),← Nat.cast_mul,hm]
      exact (mem_filter.mp (mem_filter.mp hs).1).2
  have hk := Mixed.card_within hh (by positivity)
  rwa [card_image_of_injOn hi] at hk

def rowCost (f : ℕ → ℝ) (s : Finset ℕ) :=
  signal 0 s * ∑ i ∈ s.powerset, |signed f i|

theorem row_cost_nonneg (hu : primeSet u) (f : ℕ → ℝ) (hs : s ⊆ u) :
    0 ≤ rowCost f s :=
  mul_nonneg (signal_pos 0 (subprimes hu hs)).le (sum_nonneg fun _ _ => abs_nonneg _)

theorem row_cost (hu : primeSet u) (hf : localBounds f u) (hs : s ⊆ u) :
    rowCost f s ≤ ∑ t ∈ u.powerset, if t ⊆ s then ∏ p ∈ t, inflation p else 0 := by
  have he (i : Finset ℕ) : |signed f i| = ∏ p ∈ i, |f p| := by
    simp only [signed,abs_prod,abs_neg]
  have hi : u.powerset.filter (fun t => t ⊆ s) = s.powerset := by
    ext t
    rw [mem_filter,mem_powerset,mem_powerset]
    exact and_iff_right_of_imp (fun h => h.trans hs)
  rw [rowCost,← sum_filter,hi,← prod_one_add]
  simp only [he]
  rw [← prod_one_add,signal,← prod_mul_distrib]
  refine prod_le_prod₀ (fun p hp => mul_nonneg (gain_pos _ (hu _ (hs hp))).le
    (by positivity)) fun p hp => ?_
  have h := hu p (hs hp)
  have h₀ : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast h.one_lt)
  have h₁ := hf _ (hs hp)
  rw [abs_of_pos (zero_lt_one.trans_le h₁.1),inflation,gain_zero]
  field_simp
  linarith

/-- Summing the divisor expansion costs at most exp(2) per integer
up to the cutoff. The constant is independent of the set of primes. -/
theorem sum_row_cost (hu : primeSet u) (hf : localBounds f u) (hr : 0 ≤ R) :
    ∑ s ∈ cutoff u R, rowCost f s ≤ R*Real.exp 2 := by
  apply (sum_le_sum (s := cutoff u R) (fun _ hs => row_cost hu hf (included hs))).trans
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (inflation_product hu) hr)
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  have hh : 0 ≤ ∏ p ∈ t, inflation p :=
    prod_nonneg (fun p hp => (inflation_pos (hu _ (mem_powerset.mp ht hp))).le)
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (row_frequency hu (mem_powerset.mp ht) hr)
    hh).trans_eq (by ring)

end
end PrimeVariance.ConductorSieve
