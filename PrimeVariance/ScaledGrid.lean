module

public import PrimeVariance.Variation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Discretisation on an interval at arbitrary height -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

open scoped SchwartzMap

variable {x X K J Z : ℝ} {a : ℝ → ℂ} {n : ℕ} {m : ℤ}

def sample (a : ℝ → ℂ) (x Z : ℝ) (n : ℕ) := a ((n - x) / Z)
def translate (Φ : ℝ → ℂ) (x Z : ℝ) (m : ℤ) := Φ ((m - x) / Z)

def radius (a : ℝ → ℂ) (J : ℝ) := ‖a 0‖ + (eVariationOn a (Set.Icc 0 J)).toReal
def cutoffSize (Φ : 𝓢(ℝ, ℂ)) : ℝ :=
  SchwartzMap.seminorm ℝ 0 0 Φ + SchwartzMap.seminorm ℝ 0 1 Φ

/-- Only the bound on the support is needed for the mixed estimate. -/
def Cutoff (Φ : ℝ → ℂ) (J : ℝ) := ∀ t, Φ t ≠ 0 → t ∈ Set.Ioc 0 J

/-- The factor 2 allows both [0,2] and [0,1] after rescaling. -/
structure Grid (x Z J X : ℝ) : Prop where
  start : 0 ≤ x
  scale : 1 ≤ Z
  width : 0 ≤ J
  two : J ≤ 2
  endpt : x + J*Z ≤ X
  height : 2 ≤ X

theorem mem_interval (hx : 0 ≤ x) (hZ : 0 ≤ Z) (n : ℕ) :
    n ∈ interval x Z ↔ x < (n : ℝ) ∧ (n : ℝ) ≤ x + Z := by
  simp only [interval,mem_Ioc,Nat.le_floor_iff (add_nonneg hx hZ), Nat.floor_lt hx]

theorem interval_start (Z : ℝ) : interval 0 Z = initial Z := by
  ext n
  simp [interval,initial,Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero]

namespace Grid

variable (h : Grid x Z J X)
include h

theorem pos : 0 < Z := zero_lt_one.trans_le h.scale

theorem mem (hn : n ∈ interval x (J*Z)) : x < (n : ℝ) ∧ (n : ℝ) ≤ x+J*Z :=
  (mem_interval h.start (mul_nonneg h.width h.pos.le) n).mp hn

theorem within : Within (interval x (J*Z)) X := by
  intro n hn
  obtain ⟨hl,hu⟩ := h.mem hn
  exact ⟨Nat.cast_pos.mp (h.start.trans_lt hl), hu.trans h.endpt⟩

theorem card : ((interval x (J*Z)).card : ℝ) ≤ 3 * Z := by
  have ht := Nat.floor_mono (le_add_of_nonneg_right (a := x) (mul_nonneg h.width h.pos.le))
  rw [interval,Nat.card_Ioc,Nat.cast_sub ht]
  have hl := Nat.lt_floor_add_one x
  have hu := Nat.floor_le (add_nonneg h.start (mul_nonneg h.width h.pos.le))
  linarith [mul_le_mul_of_nonneg_right h.two h.pos.le, h.scale]

theorem samples (hf : BoundedVariationOn a (Set.Icc 0 J)) :
    Samples ⌊x⌋₊ ⌊x+J*Z⌋₊ (sample a x Z) (radius a J) := by
  refine samples_of_grid (y := fun n => (n - x)/Z) hf ?_ ?_ ⟨le_rfl,h.width⟩
  · intro i j hij
    exact div_le_div_of_nonneg_right (by gcongr : (i : ℝ)-x ≤ j-x) h.pos.le
  · intro n hn
    obtain ⟨hl,hu⟩ := h.mem hn
    exact ⟨div_nonneg (sub_nonneg.mpr hl.le) h.pos.le,
      (div_le_iff₀ h.pos).mpr (by linarith)⟩

theorem loc {Φ : ℝ → ℂ} (hΦ : Cutoff Φ J) (hw : translate Φ x Z m ≠ 0) :
    x < (m : ℝ) ∧ (m : ℝ) ≤ x+J*Z := by
  obtain ⟨hl,hu⟩ := hΦ _ hw
  have h₁ := (lt_div_iff₀ h.pos).mp hl
  have h₂ := (div_le_iff₀ h.pos).mp hu
  constructor <;> linarith

theorem finite {Φ : ℝ → ℂ} (hΦ : Cutoff Φ J) : FiniteWeight (translate Φ x Z) := by
  refine ⟨Icc 0 ⌊X⌋,fun m hm => Classical.byContradiction fun hh => hm (mem_Icc.mpr ?_)⟩
  obtain ⟨hl,hu⟩ := h.loc hΦ hh
  exact ⟨by exact_mod_cast h.start.trans hl.le,Int.le_floor.mpr (hu.trans h.endpt)⟩

theorem negative {Φ : ℝ → ℂ} (hΦ : Cutoff Φ J) (n : ℕ) :
    translate Φ x Z (-(n : ℤ)) = 0 := by
  by_contra hw
  have ht := h.start.trans_lt (h.loc hΦ hw).1
  rw [Int.cast_neg,Int.cast_natCast,neg_pos] at ht
  exact (not_lt.mpr (Nat.cast_nonneg _)) ht

end Grid


theorem size_nonneg (Φ : 𝓢(ℝ, ℂ)) : 0 ≤ cutoffSize Φ := by
  unfold cutoffSize
  exact add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)

theorem weight_le_size (Φ : 𝓢(ℝ, ℂ)) (x Z : ℝ) (m : ℤ) :
    ‖translate Φ x Z m‖ ≤ cutoffSize Φ := by
  unfold cutoffSize translate
  apply (SchwartzMap.norm_le_seminorm ℝ Φ _).trans
  exact le_add_of_nonneg_right (apply_nonneg _ _)

theorem lipschitz_size (Φ : 𝓢(ℝ, ℂ)) (s t : ℝ) :
    ‖Φ s - Φ t‖ ≤ cutoffSize Φ * |s-t| := by
  rw [← Real.norm_eq_abs]
  apply (SchwartzMap.norm_sub_le_seminorm_mul_norm ℝ Φ).trans
  unfold cutoffSize
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (apply_nonneg _ _))
    (norm_nonneg _)

theorem step (Φ : 𝓢(ℝ, ℂ)) (x : ℝ) (hZ : 0 < Z) (m n : ℤ) (hm : |m-n| = 1) :
    ‖translate Φ x Z m - translate Φ x Z n‖ ≤ cutoffSize Φ / Z := by
  have he : |(m : ℝ) - n| = 1 := by exact_mod_cast hm
  refine (lipschitz_size Φ ((m-x)/Z) ((n-x)/Z)).trans_eq ?_
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div, he, abs_of_pos hZ, mul_one_div]

theorem Grid.layers (h : Grid x Z J X) (hf : BoundedVariationOn a (Set.Icc 0 J))
    {Φ : 𝓢(ℝ, ℂ)} (hk : 5 * radius a J * cutoffSize Φ ≤ K)
    (c : Sign) (r : ℕ) (T : Finset ℤ) :
    Layers (interval x (J*Z)) T (joint c r (sample a x Z) (translate Φ x Z)) K :=
  (h.samples hf).layers (size_nonneg Φ) h.pos h.card (weight_le_size Φ x Z)
    (step Φ x h.pos) hk c r T
end Mixed

end
end PrimeVariance
