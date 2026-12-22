module

public import ProofNotes.SliceHeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Charge each zero to a dyadic interval of heights -/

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

def dyadicIndex (t : ℝ) := Nat.log 2 ⌊1+|t|⌋₊

theorem dyadicIndex_range (t : ℝ) :
    (2:ℝ)^dyadicIndex t ≤ 1+|t| ∧ 1+|t| < 2^(dyadicIndex t+1) := by
  have hp : 1 ≤ ⌊1+|t|⌋₊ :=
    (Nat.le_floor_iff (by positivity)).mpr (by simp)
  have hl := Nat.pow_log_le_self 2 (show ⌊1+|t|⌋₊ ≠ 0 by omega)
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊1+|t|⌋₊
  unfold dyadicIndex
  exact ⟨le_trans (by exact_mod_cast hl) (Nat.floor_le (by positivity)),
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hu)⟩

theorem height_charge [NeZero q] (hq : 1 < q) (hχ : χ.IsPrimitive) (he : 0 < ε)
    (F : Finset (Root χ)) (hb : ∀ ρ ∈ F, β ≤ (ρ:ℂ).re) :
    ∑ ρ ∈ F, zeroMultL χ ρ * decay ε (ρ:ℂ).im ≤ weightedZeros ε β χ := by
  let index := fun ρ : Root χ => dyadicIndex (ρ:ℂ).im
  let nodes := F.image index
  have hn (ρ) (hr : ρ ∈ F) : index ρ ∈ nodes := mem_image_of_mem _ hr
  rw [← sum_fiberwise_of_maps_to hn]
  refine le_trans ?_ ((weightedLevel_summable he χ β).sum_le_tsum nodes
    fun i _ => weightedLevel_nn _ _ _ _)
  refine sum_le_sum fun i _ => ?_
  let G := F.filter fun ρ => index ρ = i
  have hl (ρ) (hr : ρ ∈ G) :
      (2:ℝ)^i ≤ 1+|(ρ:ℂ).im| ∧ 1+|(ρ:ℂ).im| < 2^(i+1) := by
    rw [← (mem_filter.mp hr).2]
    exact dyadicIndex_range _
  have hx := countZeros_sub (β := β) (U := 2^(i+1)) hq hχ G
    (fun ρ hr => ⟨hb ρ (mem_filter.mp hr).1,by linarith [(hl ρ hr).2]⟩)
  refine le_trans ?_ (div_le_div_of_nonneg_right hx (by positivity : 0 ≤ ((2:ℝ)^i)^(1+ε)))
  rw [sum_div]
  refine sum_le_sum fun ρ hr => ?_
  rw [decay,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (Real.rpow_le_rpow (by positivity) (hl ρ hr).1 (by positivity))

end
end PrimeVariance.DensityProof
