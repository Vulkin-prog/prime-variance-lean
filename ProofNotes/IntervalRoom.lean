module

public import ProofNotes.IntervalPairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite size conditions for applying the two bounds -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.IntervalPair
@[expose] public section

open Mixed Vaughan Sift Height
open scoped Moebius SchwartzMap FourierTransform
variable {ι κ : Type*} {F : Finset ι} {G₀ : Finset κ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G V W₀ E Δ z x y u v δ ε θ ν : ℝ}
variable {q a d e i j k l m n p r t₀ u₀ h₀ J : ℕ} {s I : Finset ℕ}
variable {f b : ℕ → ℂ} {F₀ : ℝ → ℂ} {Φ W : 𝓢(ℝ,ℂ)} {c σ : Sign}
variable {ω : ι → ℕ → ℂ} {w : ι → ℝ} {a₁ a₂ a₃ : ι → ℂ}
variable {G₁ G₂ G₃ : List Factor} {p₁ p₂ p₃ : Factor}
variable {A₀ B₀ C₀ : ArithmeticFunction ℝ}

/-- N will be the modulus, P the end of the band, R the saving factor.
The first condition bridges the two estimates at the lower end. -/
structure Room (X Z N R P : ℝ) : Prop where
  height : 1 ≤ X
  length : 0 < Z
  modulus : 0 < N
  unit : 1 ≤ R
  low : (2*X)^(1/6:ℝ)*X*Z*R^10 ≤ (Z/shortThreshold X Z)^2*N^2
  four : X^2*R^4 ≤ √(2*X)*N^2
  five : X*P^2*(2*X)^(4/5:ℝ)*R^4 ≤ 4*Z*N^2
  gap : X*P^2*R^2 ≤ Z*N

def capPrice (X Z N R S : ℝ) := S^2*N^2/(X*Z*R^4)

def capLength (X Z S : ℝ) := max ((2*X)^(1/3:ℝ)) √(S^2*X/Z)

theorem power_capacity (ht : 1 ≤ T) (hw : T^(1/6:ℝ) ≤ W₀)
    (hu : 0 ≤ U) (ha : U^3 ≤ T^2*W₀)
    (hb : U ≤ √T*W₀) (hc : U^2*T^(4/5:ℝ) ≤ T^2*W₀) :
    Capacity T (max (T^(1/3:ℝ)) √U) W₀ := by
  have hp := capacity_power ht le_rfl (by norm_num : (1:ℝ)/3 ≤ 2/5)
  rw [show linearPower (1/3) = 1/6 by unfold linearPower; norm_num] at hp
  have h₁ := mul_le_mul_of_nonneg_left hw (sq_nonneg T)
  have h₂ := mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg T)
  have hmax := le_max_left (T^(1/3:ℝ)) √U
  refine ⟨ht,hp.pos.trans hmax,hp.one.trans hw,
    hp.cube.trans (pow_le_pow_left₀ (zero_le_one.trans hp.pos) hmax 3),?_,?_,?_⟩
  · rcases le_total √U (T^(1/3:ℝ)) with hm|hm
    · rw [max_eq_left hm]; exact hp.flat.trans h₁
    rw [max_eq_right hm]
    rw [show (6:ℕ) = 2*3 by decide,pow_mul,Real.sq_sqrt hu]
    exact ha
  · rcases le_total √U (T^(1/3:ℝ)) with hm|hm
    · rw [max_eq_left hm]; exact hp.four.trans h₂
    rwa [max_eq_right hm,Real.sq_sqrt hu]
  · rcases le_total √U (T^(1/3:ℝ)) with hm|hm
    · rw [max_eq_left hm]; exact hp.five.trans h₁
    rw [max_eq_right hm]
    rw [show √U ^ 4 = (√U ^ 2)^2 by ring,Real.sq_sqrt hu]
    exact hc

theorem scale_long (hx : 0 < X) (hz : 0 < Z) (S : ℝ) :
    S^2 ≤ capLength X Z S ^ 2 * (Z/X) := by
  calc
    _ = √(S^2*X/Z)^2*(Z/X) := by rw [Real.sq_sqrt (by positivity)]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2) (by positivity)

section
variable (h : Room X Z N R P)
include h

theorem Room.xpos : 0 < X := zero_lt_one.trans_le h.height
theorem Room.rpos : 0 < R := zero_lt_one.trans_le h.unit

theorem Room.cost (S : ℝ) :
    capPrice X Z N R S * X * Z * R^4 ≤ S^2*N^2 := by
  have hx := h.xpos
  have hz := h.length
  have hr := h.rpos
  unfold capPrice
  exact le_of_eq (by field_simp)

theorem Room.low_bound (hs : Z / shortThreshold X Z ≤ S*R^3) :
    (2*X)^(1/6:ℝ) ≤ capPrice X Z N R S := by
  have hx := h.xpos
  have hz := h.length
  have hr := h.rpos
  have ht := (cubeThreshold_pos hx hz).trans_le (le_max_right (X^(3/5:ℝ)) _)
  have ht' : 0 < shortThreshold X Z := ht
  unfold capPrice
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < R^6 by positivity)
  calc
    _ = (2*X)^(1/6:ℝ)*X*Z*R^10 := by ring
    _ ≤ (S*R^3)^2 * N^2 := h.low.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs _) (sq_nonneg _))
    _ = _ := by ring

theorem Room.capacity (hs : 1 ≤ S) (hu : S ≤ P) (hl : Z / shortThreshold X Z ≤ S*R^3) :
    Capacity (2*X) (capLength X Z S) (capPrice X Z N R S) := by
  have hx := h.xpos
  have hz := h.length
  have hr := h.rpos
  have hn := h.modulus
  have hs' := zero_lt_one.trans_le hs
  have hs₂ := pow_le_pow_left₀ hs'.le hu 2
  have ha : X*S^2*R^2 ≤ Z*N := le_trans (by gcongr) h.gap
  have hc : X*S^2*(2*X)^(4/5:ℝ)*R^4 ≤ 4*Z*N^2 := le_trans (by gcongr) h.five
  apply power_capacity (by linarith [h.height]) (h.low_bound hl) (U:=S^2*X/Z) (by positivity)
  · calc
      _ = (X*S^2*R^2)^2 * (S^2*X/(R^4*Z^3)) := by field_simp
      _ ≤ (Z*N)^2 * (S^2*X/(R^4*Z^3)) := by gcongr
      _ ≤ (2*X)^2 * capPrice X Z N R S := by
        unfold capPrice
        field_simp
        norm_num
  · calc
      _ = X^2*R^4 * (S^2/(X*Z*R^4)) := by field_simp
      _ ≤ √(2*X)*N^2*(S^2/(X*Z*R^4)) := by have := h.four; gcongr
      _ = _ := by unfold capPrice; ring
  · calc
      _ = X*S^2*(2*X)^(4/5:ℝ)*R^4 * (X*S^2/(Z^2*R^4)) := by field_simp
      _ ≤ 4*Z*N^2 * (X*S^2/(Z^2*R^4)) := by gcongr
      _ = _ := by unfold capPrice; field_simp; ring
end

end
end PrimeVariance.IntervalPair
