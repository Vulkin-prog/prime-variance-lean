module

public import PrimeVariance.LargeUnion
public import PrimeVariance.ExceptionalRange
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A simultaneous direct exponent for all power cutoffs -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Sift

open Mixed Exc
open scoped Real SchwartzMap FourierTransform Topology

variable {ι : Type*} {F : Finset ι} {s t u v I : Finset ℕ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G V δ ε η ξ θ β a₀ b₀ x y z : ℝ}
variable {d q r e a n m j k p i l o : ℕ} {χ : DC q} {σ c : Sign}
variable {f g b : ℕ → ℂ} {ω : ι → ℕ → ℂ} {w : ι → ℝ} {J : ι → ℕ → ℕ → ℂ}
variable {W Φ : 𝓢(ℝ, ℂ)}
variable {A₀ B₀ : ArithmeticFunction ℝ}
variable {E Δ : ℝ}
variable {v₁ τ ρ ν ℓ₀ α : ℝ} {Λ₀ : ℕ → ℝ} {w₁ w₂ : ι → ℂ}
variable {W₀ : ℝ} {a₁ a₂ a₃ : ι → ℂ} {κ : Type*} {G₀ : Finset κ}

open Vaughan
variable {C₀ D₀ : ArithmeticFunction ℝ}
variable {N₀ u₀ t₀ s₀ h₀ l₀ : ℕ} {U₀ : Finset ℕ} {Q : ℝ} {F₀ : ℝ → ℂ}
variable {z₀ z₁ z₂ : ∀ i : ℕ, DC (i*a) → ℂ}

def index (X P : ℝ) : ℝ := max (1/3) (Real.logb X P)

def best (X P : ℝ) : ℝ := min P (X^linearPower (index X P))

theorem index_le (hx : 1 < X) (hp : 0 < P) (hl : 1/3 ≤ v₁) (hv : P ≤ X^v₁) :
    index X P ≤ v₁ :=
  max_le hl ((Real.logb_le_iff_le_rpow hx hp).mpr hv)

theorem index_ge (X P : ℝ) : 1/3 ≤ index X P := le_max_left _ _

theorem index_bound (hx : 1 < X) (hp : 0 < P) : P ≤ X^index X P :=
  (Real.logb_le_iff_le_rpow hx hp).mp (le_max_right _ _)

theorem best_le (X P : ℝ) : best X P ≤ P := min_le_left _ _

theorem best_power (hx : 1 < X) (hp : 0 < P) (hl : 1/3 ≤ v₁) (hv : P ≤ X^v₁) :
    best X P ≤ X^linearPower v₁ := by
  have hh := index_le hx hp hl hv
  apply (min_le_right _ _).trans (Real.rpow_le_rpow_of_exponent_le hx.le ?_)
  unfold linearPower
  exact max_le_max (by linarith) (by linarith)

theorem best_one (hx : 1 ≤ X) (hp : 1 ≤ P) : 1 ≤ best X P := by
  refine le_min hp (Real.one_le_rpow hx ((show 0 ≤ 2*index X P-1/2 by
    linarith [index_ge X P]).trans (le_max_left _ _)))

theorem linear_endpoints :
    linearPower (1/3) = 1/6 ∧ linearPower (2/5) = 2/5 ∧
    TauEq (1/3) (2/3) ∧ TauEq (2/5) (4/5) ∧
    exponent (1/3) (2/3) = 1/6 ∧ exponent (2/5) (4/5) = 2/5 := by
  norm_num [linearPower,max_def,TauEq,exponent]

theorem optimal (hx : 2 ≤ X) (hk : 128 ≤ K) (hb : Bounds ((2*X)^16) K)
    (hc : Bounds (2*X) K) (hp : 1 ≤ P) (hu : P^2 ≤ 2*X) :
    ∃ W, Quality (2*X) P K W ∧ W ≤ 2*best X P := by
  have hx' : 1 < X := by linarith
  have hp' := zero_lt_one.trans_le hp
  by_cases h : P ≤ 2*best X P
  · exact ⟨P,quality_sieve hc.scale hk hc hp hu,h⟩
  let v := index X P
  have hl : 1/3 ≤ v := index_ge X P
  have hv : P ≤ X^v := index_bound hx' hp'
  have ha : X^linearPower v < P := by
    by_contra! h'
    have hh : best X P = P := min_eq_left h'
    exact h (by rw [hh]; linarith)
  have he : best X P = X^linearPower v := min_eq_right ha.le
  have hr : v ≤ 2/5 := by
    by_contra! hh
    have hh' : v ≤ linearPower v :=
      le_trans (by linarith : v ≤ 4*v-6/5) (le_max_right _ _)
    exact ha.not_ge (hv.trans (Real.rpow_le_rpow_of_exponent_le hx'.le hh'))
  have hpt : P ≤ (2*X)^v :=
    hv.trans (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith))
  have ht : P ≤ 2*X := (le_self_pow₀ hp (by decide : 2 ≠ 0)).trans hu
  refine ⟨_,quality_moment (by linarith) hk hb ht hpt (capacity_power hc.scale hl hr),?_⟩
  have hx₀ : 0 ≤ X := by linarith
  rw [Real.mul_rpow (by norm_num) hx₀,he]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num)
    (max_le (by linarith) (by linarith))) (by positivity)

/-- Both bounds apply to the same set. The exponent in the article follows
from the piecewise-linear one, strictly so in the interior. -/
def DirectCount (D : Finset ℕ) (X P ν : ℝ) : Prop :=
  (D.card:ℝ) ≤ X^ν * best X P

namespace DirectCount
variable {D E : Finset ℕ}

theorem first (h : DirectCount D X P ν) (hx : 0 < X) :
    (D.card:ℝ) ≤ P*X^ν :=
  le_trans h ((mul_le_mul_of_nonneg_left (best_le _ _) (by positivity)).trans_eq (mul_comm _ _))

theorem improved (h : DirectCount D X P ν) (hx : 1 < X) (hp : 0 < P) (hl : 1/3 ≤ v₁)
    (hv : P ≤ X^v₁) : (D.card:ℝ) ≤ X^(linearPower v₁+ν) := by
  have hx' := zero_lt_one.trans hx
  rw [add_comm,Real.rpow_add hx']
  exact le_trans h (mul_le_mul_of_nonneg_left (best_power hx hp hl hv) (by positivity))

theorem density (h : DirectCount D X P ν) (hx : 1 < X) (hp : 0 < P) (hl : 1/3 ≤ v₁)
    (hu : v₁ ≤ 2/5) (hv : P ≤ X^v₁) (ht : TauEq v₁ τ) : (D.card:ℝ) ≤ X^(exponent v₁ τ+ν) :=
  (h.improved hx hp hl hv).trans (Real.rpow_le_rpow_of_exponent_le hx.le
    (by linarith only [linear_le hl hu ht]))

theorem union (hD : DirectCount D X P (ν/2)) (hE : DirectCount E X P (ν/2))
    (hx : 1 ≤ X) (hp : 1 ≤ P) (hu : 2 ≤ X^(ν/2)) : DirectCount (D ∪ E) X P ν := by
  have hx' := zero_lt_one.trans_le hx
  unfold DirectCount at *
  apply (Nat.cast_le.mpr (card_union_le D E)).trans
  rw [Nat.cast_add]
  apply (add_le_add hD hE).trans
  rw [← two_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (best_one hx hp))
  exact (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ X^(ν/2))).trans_eq
    (by rw [← Real.rpow_add hx',add_halves])

end DirectCount

end Sift


end
end PrimeVariance
