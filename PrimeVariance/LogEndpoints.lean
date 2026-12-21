module

public import PrimeVariance.FejerModes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Logarithmic placement of half-integer endpoints -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Height

open Mixed
open scoped Real SchwartzMap FourierTransform Topology

variable {ι κ : Type*} {F : Finset ι} {G : Finset κ} {s t u v I : Finset ℕ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G₀ V δ ε η ξ θ β a₀ b₀ x y z : ℝ}
variable {d q r e a n m j k p i l o J b₁ b₂ l₁ l₂ r₁ r₂ : ℕ} {χ : DC q} {σ c : Sign}
variable {f g b : ℕ → ℂ} {ω : ι → ℕ → ℂ} {w : ι → ℝ} {Λ₀ : ℕ → ℝ}
variable {W Φ : 𝓢(ℝ, ℂ)} {φ ψ : ℝ → ℂ}
variable {A₀ B₀ C₀ D₀ : ArithmeticFunction ℝ}
variable {E Δ : ℝ} {v₁ τ ρ ν ℓ₀ α : ℝ} {w₁ w₂ : ι → ℂ}
variable {W₀ : ℝ} {a₁ a₂ a₃ : ι → ℂ} {t₀ i₀ j₀ : ℤ}

open MeasureTheory


def coordinate (X x : ℝ) := 1/2 + (Real.log x - Real.log X)/128

def resolution (X : ℝ) := 1/(2^40 * X)

structure Central (X x : ℝ) : Prop where
  pos : 0 < x
  lower : X ≤ 2^31 * x
  upper : x ≤ 2^31 * X

theorem log_translate (hx : 0 < x) (hy : 0 < y) (h : y ≤ 2^31*x) : Real.log y ≤ 31+Real.log x := by
  have hh := Real.log_le_log hy h
  rw [Real.log_mul (by positivity) hx.ne',Real.log_pow] at hh
  norm_num at hh
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem Central.coord (h : Central X x) (hx : 0 < X) :
    coordinate X x ∈ Set.Icc (1/4:ℝ) (3/4) := by
  have h₁ := log_translate h.pos hx h.lower
  have h₂ := log_translate hx h.pos h.upper
  unfold coordinate
  constructor <;> linarith

theorem log_spacing (hx : 0 < x) (hy : 0 < y) : y-x ≤ y*(Real.log y - Real.log x) := by
  have hh := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at hh
  have he := mul_le_mul_of_nonneg_left hh hy.le
  rw [mul_sub y (x/y),mul_div_cancel₀ _ hy.ne'] at he
  linarith

theorem separation (hX : 0 < X) (hx : Central X x) (hy : Central X y) (hd : x+1/2 ≤ y) :
    coordinate X x + resolution X ≤ coordinate X y := by
  have h₁ : 1/2 ≤ y*(Real.log y-Real.log x) := by linarith [log_spacing hx.pos hy.pos]
  have h₂ : y*(128*resolution X) ≤ 1/2 := by
    have hh : 0 < resolution X := by unfold resolution; positivity
    refine (mul_le_mul_of_nonneg_right hy.upper (by positivity : 0 ≤ 128*resolution X)).trans ?_
    unfold resolution
    field_simp
    norm_num
  have he := le_of_mul_le_mul_left (h₂.trans h₁) hy.pos
  unfold coordinate
  linarith

def middle (j : ℕ) := (j:ℝ)+1/2

structure Prefix (X Z : ℝ) (p : ℕ) : Prop where
  length : 1 ≤ Z
  upper : Z ≤ X
  lower : ⌊X⌋₊ < p
  last : (p:ℝ) ≤ X+Z

namespace Prefix
variable (h : Prefix X Z p)
include h

theorem one : 1 ≤ X := h.length.trans h.upper
theorem pos : 0 < X := zero_lt_one.trans_le h.one
theorem zpos : 0 < Z := zero_lt_one.trans_le h.length

omit h in
theorem middle_min (X : ℝ) : X/2 ≤ middle ⌊X⌋₊ := by
  unfold middle
  linarith [Nat.lt_floor_add_one X]

theorem middle_max : middle p ≤ 3*X := by
  unfold middle
  linarith [h.one,h.last,h.upper]

theorem ordered : middle ⌊X⌋₊ ≤ middle p :=
  add_le_add_left (Nat.cast_le.mpr h.lower.le) _

theorem front : Central X (middle ⌊X⌋₊) := by
  have hp := h.pos
  have hl := (middle_min X)
  have hu := h.ordered.trans h.middle_max
  constructor <;> linarith

theorem back : Central X (middle p) := by
  have hp := h.pos
  have hl := (middle_min X).trans h.ordered
  have hu := h.middle_max
  constructor <;> linarith

theorem width : coordinate X (middle p) - coordinate X (middle ⌊X⌋₊) ≤ Z/X := by
  let a := middle ⌊X⌋₊
  let b := middle p
  have ha : 0 < a := h.front.pos
  have hb : 0 < b := h.back.pos
  have hh : Real.log b - Real.log a ≤ b/a-1 := by
    rw [← Real.log_div hb.ne' ha.ne']
    exact Real.log_le_sub_one_of_pos (by positivity)
  have he : a*(Real.log b-Real.log a) ≤ 2*Z := by
    have hc := mul_le_mul_of_nonneg_left hh ha.le
    rw [mul_sub a (b/a),mul_div_cancel₀ _ ha.ne'] at hc
    have hw : b-a ≤ 2*Z := by unfold a b middle; linarith [h.last,Nat.lt_floor_add_one X,h.length]
    linarith
  have hu := mul_le_mul_of_nonneg_right (show X ≤ 2*a by unfold a; linarith [(middle_min X)])
    (sub_nonneg.mpr (Real.log_le_log ha (show a ≤ b from h.ordered)))
  change coordinate X b - coordinate X a ≤ Z/X
  rw [le_div_iff₀ h.pos]
  unfold coordinate
  linarith [h.zpos]

end Prefix

end Height


end
end PrimeVariance
