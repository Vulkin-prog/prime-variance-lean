module

public import ProofNotes.SliceLocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing the dyadic height costs without truncating the zero sum -/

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

def rate (ε : ℝ) := (2:ℝ)^(-(ε/2))

def heightFactor (ε : ℝ) := (2:ℝ)^(1+ε/2)*(1-rate ε)⁻¹

def dyadicCost (ε : ℝ) (N : ℝ → ℝ) (i : ℕ) :=
  N (2^(i+1)) / ((2:ℝ)^i)^(1+ε)

theorem rate_range (he : 0 < ε) : rate ε ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨by unfold rate; positivity,Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)⟩

theorem heightFactor_pos (he : 0 < ε) : 0 < heightFactor ε := by
  have hh := sub_pos.mpr (rate_range he).2
  unfold heightFactor
  positivity

theorem rate_identity (ε : ℝ) (i : ℕ) :
    ((2:ℝ)^(i+1))^(1+ε/2) / ((2:ℝ)^i)^(1+ε) =
      (2:ℝ)^(1+ε/2) * (rate ε)^i := by
  have hx : (0:ℝ) < 2 := by norm_num
  rw [← Real.rpow_natCast_mul hx.le,← Real.rpow_natCast_mul hx.le,← Real.rpow_sub hx,
    rate,← Real.rpow_mul_natCast hx.le,← Real.rpow_add hx]
  push_cast
  congr 1
  ring

theorem dyadic_bound (he : 0 < ε) {N : ℝ → ℝ} (hn : ∀ U, 0 ≤ N U)
    (hu : ∀ {U : ℝ}, 2 ≤ U → N U ≤ B * U^(1+ε/2)) :
    Summable (dyadicCost ε N) ∧ ∑' i, dyadicCost ε N i ≤ B * heightFactor ε := by
  have hr := rate_range he
  have hs := (summable_geometric_of_lt_one hr.1.le hr.2).mul_left (B*(2:ℝ)^(1+ε/2))
  have h (i : ℕ) : dyadicCost ε N i ≤ B*(2:ℝ)^(1+ε/2)*(rate ε)^i := by
    have hh : (2:ℝ) ≤ 2^(i+1) := le_self_pow₀ (by norm_num) (by omega)
    rw [dyadicCost,mul_assoc,← rate_identity,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hu hh) (by positivity)
  have hc := Summable.of_nonneg_of_le (fun i => div_nonneg (hn _) (by positivity)) h hs
  refine ⟨hc,(hc.tsum_le_tsum h hs).trans_eq ?_⟩
  rw [tsum_mul_left,tsum_geometric_of_lt_one hr.1.le hr.2,heightFactor,mul_assoc]

def weightedLevel (ε β : ℝ) (χ : DC q) (i : ℕ) := dyadicCost ε (fun U => countZeros β U χ) i

def weightedZeros (ε β : ℝ) (χ : DC q) := ∑' i, weightedLevel ε β χ i

theorem weightedLevel_nn (ε β : ℝ) (χ : DC q) (i : ℕ) : 0 ≤ weightedLevel ε β χ i :=
  div_nonneg (countZeros_nn _ _ _) (by positivity)

theorem weightedZeros_nn (ε β : ℝ) (χ : DC q) : 0 ≤ weightedZeros ε β χ :=
  tsum_nonneg fun i => weightedLevel_nn ε β χ i

theorem individual_cost (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {q : ℕ} (χ : DC q) (β : ℝ),
      Summable (weightedLevel ε β χ) ∧ weightedZeros ε β χ ≤ B * (q:ℝ)^(ε/2) := by
  obtain ⟨C,hC,h⟩ := individual_boxes (half_pos he)
  have hp := heightFactor_pos he
  refine ⟨C*heightFactor ε,by positivity,?_⟩
  intro q χ β
  obtain ⟨hs,hb⟩ := dyadic_bound (N := fun U => countZeros β U χ)
    he (countZeros_nn χ β) (h χ β)
  exact ⟨hs,hb.trans_eq (by ring)⟩

theorem weightedLevel_summable (he : 0 < ε) (χ : DC q) (β : ℝ) : Summable (weightedLevel ε β χ) := by
  obtain ⟨_,_,h⟩ := individual_cost he
  exact (h χ β).1

theorem combined_cost (he : 0 < ε) (M β : ℝ) :
    (∑ m ∈ initial M, ∑ χ ∈ primitive m, weightedZeros ε β χ) =
      ∑' i, dyadicCost ε
        (fun U => ∑ m ∈ initial M, ∑ χ ∈ primitive m, countZeros β U χ) i := by
  let F (z : Σ m, DC m) (i : ℕ) := weightedLevel ε β z.2 i
  have hh (z) (_ : z ∈ (initial M).sigma primitive) : Summable (F z) :=
    weightedLevel_summable he _ _
  have hx := Summable.tsum_finsetSum hh
  simp only [sum_sigma, F] at hx
  refine hx.symm.trans ?_
  exact tsum_congr fun i => by simp only [weightedLevel,dyadicCost,sum_div]

theorem grand_cost (gd : GrandDensity) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {β M : ℝ}, β ∈ Set.Icc (1/2:ℝ) 1 → 2 ≤ M →
      ∑ m ∈ initial M, ∑ χ ∈ primitive m, weightedZeros ε β χ ≤
        B * M^(2*ingham β + ε) := by
  obtain ⟨C,hC,h⟩ := gd _ (half_pos he)
  have hc := heightFactor_pos he
  refine ⟨C*heightFactor ε,by positivity,?_⟩
  intro β M hb hm
  let N := fun U => ∑ m ∈ initial M, ∑ χ ∈ primitive m, countZeros β U χ
  have hp : 0 < M := by linarith
  have hN (U : ℝ) : 0 ≤ N U :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => countZeros_nn _ _ _
  have hu {U : ℝ} (hU : 2 ≤ U) : N U ≤ C*M^(2*ingham β + ε)*U^(1+ε/2) := by
    refine (h hb hm hU).trans ?_
    have ht : 1 ≤ U := by linarith
    rw [Real.mul_rpow (sq_nonneg _) (zero_le_one.trans ht),
      ← Real.rpow_natCast_mul hp.le]
    push_cast
    rw [show 2*(ingham β+ε/2) = 2*ingham β + ε by ring,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht
      (add_le_add_left (ingham_range hb).2 _)) (by positivity)
  rw [combined_cost he]
  exact (dyadic_bound he hN hu).2.trans_eq (by ring)

end
end PrimeVariance.DensityProof
