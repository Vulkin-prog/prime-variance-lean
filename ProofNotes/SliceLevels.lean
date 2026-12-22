module

public import ProofNotes.SliceHeightEdge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite partition by real part with a first slice for the whole left half -/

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

/-- A fixed mesh can be chosen after fixing the exponent loss.
This avoids any dependence of the number of cuts on X. -/
def grid (ε : ℝ) :=
  (range (⌊(1/2)/ε⌋₊+1)).image (fun n : ℕ => 1/2+(n:ℝ)*ε)

def level (ε x : ℝ) := 1/2+(⌊(x-1/2)/ε⌋₊:ℝ)*ε

def leftEdge (β : ℝ) := if β = 1/2 then 0 else β

theorem grid_first (ε : ℝ) : (1/2:ℝ) ∈ grid ε :=
  mem_image.mpr ⟨0,mem_range.mpr (Nat.zero_lt_succ _),by simp⟩

theorem grid_range (he : 0 < ε) (hb : β ∈ grid ε) : β ∈ Set.Icc (1/2:ℝ) 1 := by
  obtain ⟨n,h,rfl⟩ := mem_image.mp hb
  have hn := (Nat.cast_le (α := ℝ) |>.mpr
    (Nat.le_of_lt_succ (mem_range.mp h))).trans (Nat.floor_le (by positivity))
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith [(le_div_iff₀ he).mp hn]⟩

theorem level_hit (he : 0 < ε) (hx : x ≤ 1) : level ε x ∈ grid ε := by
  refine mem_image.mpr ⟨⌊(x-1/2)/ε⌋₊,mem_range.mpr (Nat.lt_succ_of_le ?_),rfl⟩
  exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) he.le)

theorem level_lower (he : 0 < ε) (hx : 0 ≤ x) : leftEdge (level ε x) ≤ x := by
  unfold leftEdge
  split
  · exact hx
  rename_i h
  have hl : 1/2 ≤ x := by
    by_contra! hlt
    have hh := Nat.floor_eq_zero.mpr (show (x-1/2)/ε < 1 by rw [div_lt_iff₀ he]; linarith)
    exact h (by rw [level,hh,Nat.cast_zero,zero_mul,add_zero])
  have hh := Nat.floor_le (div_nonneg (sub_nonneg.mpr hl) he.le)
  unfold level
  linarith [(le_div_iff₀ he).mp hh]

theorem level_upper (he : 0 < ε) (x : ℝ) : x ≤ level ε x + ε := by
  have hh := (div_lt_iff₀ he).mp (Nat.lt_floor_add_one ((x-1/2)/ε))
  unfold level
  linarith

theorem one_level [NeZero q] (hx : 1 ≤ X) (hj : 1 ≤ j) (hu : (j:ℝ) ≤ 2*X)
    (hq : 1 < q) (hχ : χ.IsPrimitive) (he : 0 < ε) (he' : ε ≤ 1)
    (F : Finset (Root χ)) (hb : ∀ ρ ∈ F, level ε (ρ:ℂ).re = β) :
    ∑ ρ ∈ F, ‖prefixTerm X j χ ρ‖ ≤
      4*transformCost ε*X^(β+3*ε)*weightedZeros ε (leftEdge β) χ := by
  have hp := zero_lt_one.trans_le hx
  have hc := transformCost_pos he
  have hr (ρ) (hr : ρ ∈ F) : leftEdge β ≤ (ρ:ℂ).re := by
    rw [← hb ρ hr]
    exact level_lower he ρ.property.2.1.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (height_charge hq hχ he F hr)
    (by positivity : 0 ≤ 4*transformCost ε*X^(β+3*ε)))
  rw [mul_sum]
  refine sum_le_sum fun ρ hρ => (prefixTerm_bound hx hj hu he he' χ ρ).trans ?_
  have hi := decay_pos ε (ρ:ℂ).im
  have hv : (ρ:ℂ).re+2*ε ≤ β+3*ε := by
    rw [← hb ρ hρ]
    linarith [level_upper he (ρ:ℂ).re]
  calc
    _ ≤ (zeroMultL χ ρ:ℝ)*(4*transformCost ε*X^(β+3*ε)*decay ε (ρ:ℂ).im) := by
      gcongr
    _ = _ := by ring
end
end PrimeVariance.DensityProof
