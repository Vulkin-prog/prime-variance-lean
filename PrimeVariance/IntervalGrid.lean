module

public import PrimeVariance.LogEndpoints
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sampling a short interval on the logarithmic grid -/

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


def indexAt (X : ℝ) (n i : ℕ) := ⌈coordinate X (middle i)*n⌉₊

def intervalGrid (X : ℝ) (p n : ℕ) := Ico (indexAt X n ⌊X⌋₊) (indexAt X n p)

theorem mem_intervalGrid (hn : 0 < n) :
    j ∈ intervalGrid X p n ↔ coordinate X (middle ⌊X⌋₊) ≤ j/(n:ℝ) ∧
      j/(n:ℝ) < coordinate X (middle p) := by
  simp only [intervalGrid,indexAt,mem_Ico,Nat.ceil_le,Nat.lt_ceil,
    le_div_iff₀ (by positivity : 0 < (n:ℝ)),div_lt_iff₀ (by positivity : 0 < (n:ℝ))]

theorem half_gap (h : i < j) : middle i + 1/2 ≤ (j:ℝ) := by
  have hh : (i:ℝ)+1 ≤ j := by exact_mod_cast h
  unfold middle
  linarith

theorem half_before (h : i ≤ j) : (i:ℝ)+1/2 ≤ middle j :=
  add_le_add_left (Nat.cast_le.mpr h) _

namespace Prefix
variable (h : Prefix X Z p)
include h

theorem grid_sub (n : ℕ) : intervalGrid X p n ⊆ range n := by
  have he : indexAt X n p ≤ n := Nat.ceil_le.mpr
    (mul_le_of_le_one_left (by positivity) ((h.back.coord h.pos).2.trans (by norm_num)))
  exact fun _ hj => mem_range.mpr ((mem_Ico.mp hj).2.trans_le he)

theorem grid_width (hn : X ≤ (n:ℝ)) : ((intervalGrid X p n).card:ℝ) ≤ 2*(Z/X)*n := by
  have hx := h.pos
  have hz := h.zpos
  have hh : 1 ≤ Z/X*n := by
    calc
      _ ≤ Z := h.length
      _ = Z/X*X := (div_mul_cancel₀ _ hx.ne').symm
      _ ≤ _ := by gcongr
  rw [intervalGrid,Nat.card_Ico]
  rcases le_total (indexAt X n ⌊X⌋₊) (indexAt X n p) with hl|hl
  · rw [Nat.cast_sub hl]
    have hu := Nat.ceil_lt_add_one
      (mul_nonneg ((by norm_num : (0:ℝ) ≤ 1/4).trans (h.back.coord hx).1) (Nat.cast_nonneg n))
    have he := Nat.le_ceil (coordinate X (middle ⌊X⌋₊)*n)
    unfold indexAt
    linarith only [hu,he,mul_le_mul_of_nonneg_right h.width (Nat.cast_nonneg n),hh]
  · rw [Nat.sub_eq_zero_of_le hl,Nat.cast_zero]
    positivity

theorem off_grid (hn : 0 < n) (hi : Central X i) (hs : i ∉ Ioc ⌊X⌋₊ p)
    (hj : j ∈ intervalGrid X p n) :
    resolution X ≤ |coordinate X i-j/(n:ℝ)| := by
  obtain ⟨hl,hu⟩ := (mem_intervalGrid hn).mp hj
  rw [mem_Ioc] at hs
  rcases le_or_gt i ⌊X⌋₊ with he|he
  · have hh := separation h.pos hi h.front (half_before he)
    exact le_trans (by linarith : resolution X ≤ -(coordinate X i-j/n)) (neg_le_abs _)
  · have hh := separation h.pos h.back hi (half_gap (show p < i by omega))
    exact le_trans (by linarith : resolution X ≤ coordinate X i-j/n) (le_abs_self _)

theorem off_complement (hn : 0 < n) (hi : Central X i) (hs : i ∈ Ioc ⌊X⌋₊ p)
    (hj : j ∈ range n \ intervalGrid X p n) :
    resolution X ≤ |coordinate X i-j/(n:ℝ)| := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hs
  have he := (mem_sdiff.mp hj).2
  rw [mem_intervalGrid hn] at he
  by_cases hh : coordinate X (middle ⌊X⌋₊) ≤ j/(n:ℝ)
  · have hd := separation h.pos hi h.back (half_before hu)
    have hh' : coordinate X (middle p) ≤ j/(n:ℝ) := le_of_not_gt fun h => he ⟨hh,h⟩
    exact le_trans (by linarith : resolution X ≤ -(coordinate X i-j/n)) (neg_le_abs _)
  · have hd := separation h.pos h.front hi (half_gap hl)
    exact le_trans (by linarith : resolution X ≤ coordinate X i-j/n) (le_abs_self _)

theorem fejer (hl : 0 < l) (hn : l ≤ n) (hi : Central X i) :
    |fejerMass l n (intervalGrid X p n) (coordinate X i) -
      (if i ∈ Ioc ⌊X⌋₊ p then 1 else 0)| ≤ 4/(l*resolution X^2) := by
  have hd : 0 < resolution X := by have := h.pos; unfold resolution; positivity
  split
  next hs =>
    rw [abs_sub_comm,← fejer_complement hl hn (h.grid_sub _) _,abs_of_nonneg (fejer_nonneg _ _ _ _)]
    exact fejer_away hl hn sdiff_subset (hi.coord h.pos) hd
      (fun _ hj => h.off_complement (hl.trans_le hn) hi hs hj)
  next hs =>
    rw [sub_zero,abs_of_nonneg (fejer_nonneg _ _ _ _)]
    exact fejer_away hl hn (h.grid_sub _) (hi.coord h.pos) hd
      (fun _ hj => h.off_grid (hl.trans_le hn) hi hs hj)

end Prefix

end Height


end
end PrimeVariance
