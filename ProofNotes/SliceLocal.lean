module

public import ProofNotes.SliceZeros
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An individual bound with multiplicities and both end heights -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.DensityProof
@[expose] public section

open MeasureTheory Mixed
variable {X Y Z K T A B D M R L a b t x y u v τ β η δ ε θ ν : ℝ}
variable {s : ℂ} {g : ℝ → ℝ} {f : ℝ → ℂ}
variable {i j k l m n q : ℕ}
open Zeta23 Zeta23.ThmE
variable {κ : ℕ} {C : ℝ}
variable {U : ℝ} {χ : DC q}

def boxes (U : ℝ) : Finset ℤ := Icc (-⌈U⌉-1) ⌈U⌉

theorem boxes_card (hu : 2 ≤ U) : ((boxes U).card:ℝ) ≤ 4*U := by
  have hh : (0:ℤ) ≤ ⌈U⌉ := by exact_mod_cast
    (by linarith [Int.le_ceil U] : (0:ℝ) ≤ ⌈U⌉)
  rw [boxes,Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.ceil_lt_add_one U]

theorem in_boxes (hy : |y| ≤ U) : ⌈y⌉-1 ∈ boxes U := by
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  rw [boxes,mem_Icc]
  constructor
  · have hh : -(⌈U⌉:ℝ) ≤ ⌈y⌉ := by linarith [Int.le_ceil y,Int.le_ceil U]
    exact sub_le_sub_right (by exact_mod_cast hh) _
  · have hh := Int.ceil_le_ceil hu
    omega

theorem box_log {k : ℤ} (hk : k ∈ boxes U) (hu : 2 ≤ U) :
    |(k:ℝ)|+3 ≤ 4*U := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp hk
  have hl' : -(⌈U⌉:ℝ)-1 ≤ k := by exact_mod_cast hl
  have hr' : (k:ℝ) ≤ ⌈U⌉ := by exact_mod_cast hr
  have hh := Int.ceil_lt_add_one U
  rw [← le_sub_iff_add_le,abs_le]
  constructor <;> linarith

theorem local_boxes (hA : 0 ≤ A) [NeZero q] (hq : 1 < q) (hχ : χ.IsPrimitive)
    (hc : ∀ t : ℝ, (NcountL χ t (t+1) : ℝ) ≤ A*Real.log (q*(|t|+3)))
    (β : ℝ) (hu : 2 ≤ U) :
    countZeros β U χ ≤ 4*U * (A*Real.log (4*q*U)) := by
  let F := (finite_box hq hχ β U).toFinset
  have hp : (1:ℝ) ≤ q := by exact_mod_cast hq.le
  have hf (ρ : ℂ) (hρ : ρ ∈ F) : ρ ∈ zeroBox χ β U :=
    (Set.Finite.mem_toFinset _).mp hρ
  have hi (ρ : ℂ) (hρ : ρ ∈ F) : ⌈ρ.im⌉-1 ∈ boxes U := in_boxes (hf ρ hρ).2.2
  rw [countZeros_eq hq hχ,← sum_fiberwise_of_maps_to hi]
  have hl : 0 ≤ Real.log (4*q*U) := Real.log_nonneg (by nlinarith)
  refine le_trans (b := ∑ _ ∈ boxes U, A*Real.log (4*q*U)) ?_ ?_
  · refine sum_le_sum fun t ht => ?_
    have he (ρ : ℂ) (hρ : ρ ∈ F.filter (fun x => ⌈x.im⌉-1 = t)) :
        IsNontrivialZeroL χ ρ ∧ (t:ℝ) < ρ.im ∧ ρ.im ≤ (t:ℝ)+1 := by
      obtain ⟨hm,rfl⟩ := mem_filter.mp hρ
      refine ⟨(hf ρ hm).1,?_⟩
      push_cast
      constructor <;> linarith [Int.le_ceil ρ.im,Int.ceil_lt_add_one ρ.im]
    refine (window_sub hq hχ _ he).trans ((hc t).trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hA))
    exact (mul_le_mul_of_nonneg_left (box_log ht hu) (Nat.cast_nonneg q)).trans_eq (by ring)
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (boxes_card hu) (by positivity)

/-- The constant is independent of the character and the conductor. -/
theorem individual_boxes (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {q : ℕ} (χ : DC q) (β : ℝ) {U : ℝ}, 2 ≤ U →
      countZeros β U χ ≤ B * (q:ℝ)^ε * U^(1+ε) := by
  obtain ⟨A,hA,h⟩ := localCountChi_uniform_proof
  have ha := zero_lt_one.trans_le hA
  refine ⟨4*A*4^ε/ε,by positivity,?_⟩
  intro q χ β U hu
  have hp : 0 < U := by linarith
  by_cases hh : 1 < q ∧ χ.IsPrimitive
  · have : NeZero q := ⟨by omega⟩
    have hx : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
    have ht := local_boxes ha.le hh.1 hh.2 (h q χ hh.1 hh.2) β hu
    have hl := Real.log_le_rpow_div (by positivity : 0 ≤ 4*q*U) he
    refine ht.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl ha.le)
      (by positivity : 0 ≤ 4*U)).trans_eq ?_)
    rw [Real.mul_rpow (by positivity) hp.le,Real.mul_rpow (by norm_num) hx.le,
      Real.rpow_add hp,Real.rpow_one]
    ring
  · rw [countZeros,dite_eq_right hh]
    positivity

theorem primitive_size (hq : 0 < q) : ((primitive q).card:ℝ) ≤ q := by
  have : NeZero q := ⟨hq.ne'⟩
  exact Nat.cast_le.mpr ((card_le_totient _).trans (Nat.totient_le _))

theorem primitive_total (hm : 0 ≤ M) :
    ∑ m ∈ initial M, ((primitive m).card:ℝ) ≤ M^2 := by
  have he (m : ℕ) (h : m ∈ initial M) : ((primitive m).card:ℝ) ≤ M :=
    (primitive_size (within_initial _ _ h).1).trans (within_initial _ _ h).2
  refine (sum_le_card_nsmul _ _ M he).trans ?_
  rw [nsmul_eq_mul,sq]
  exact mul_le_mul_of_nonneg_right (card_within (within_initial _) hm) hm
end
end PrimeVariance.DensityProof
