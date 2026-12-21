module

public import PrimeVariance.LargeCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform bounds across the transition in the conductor range -/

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

structure Grouped (X Q : ℝ) (d : ℕ) (U : Finset ℕ) : Prop where
  pos : 0 < d
  le : (d:ℝ) ≤ 2*Q
  within : Within U (factorLength Q d)
  lower : ∀ r ∈ U, Q ≤ (d:ℝ)*r
  upper : ∀ r ∈ U, (d:ℝ)*r ≤ X

def charge (K W : ℝ) (d : ℕ) (U : Finset ℕ) :=
  d*((U.card:ℝ)/K^40) + √d*(K^420*√W*√(U.card))

theorem charge_nn (K W : ℝ) (d : ℕ) (U : Finset ℕ) : 0 ≤ charge K W d U := by
  unfold charge
  positivity

theorem charge_bound (hd : 0 < d) (he : e ∈ d.divisors) :
    √e * penalty K W₀ U₀ ≤ charge K W₀ d U₀ := by
  have he' : (e:ℝ) ≤ d := Nat.cast_le.mpr (Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors he))
  have h := Real.sqrt_le_sqrt he'
  have hu : √(d:ℝ) ≤ d := Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ (by exact_mod_cast hd) (by decide)⟩
  rw [penalty,charge,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (h.trans hu) (by positivity))
    (mul_le_mul_of_nonneg_right h (by positivity))

open Translate

namespace Setup
variable (ob : Setup X P₀ P Q A K W₀ I b F₀ Φ)
include ob
variable (rr : Grouped X Q d U₀)
include rr

theorem row_setting (hr : r ∈ U₀) :
    Setting (2*X) X (cubeRoot (2*X)) (X/(d*r:ℝ)) K (K^40) P₀ P A d r ⌊2*X⌋₊ I b
      (sample F₀ 0 X) Φ := by
  have hx := ob.regime.Xpos
  have hq := ob.regime.start
  have hd := rr.pos
  have hr' := (rr.within _ hr).1
  have hY := (one_le_div (by positivity)).mpr (rr.upper _ hr)
  have hc : X/(d*r:ℝ) ≤ X/Q := div_le_div_of_nonneg_left hx.le hq (rr.lower _ hr)
  have := ob.stage.control.pos
  exact ⟨ob.stage.control,ob.stage.allowance,rfl,Real.rpow_inv_natCast_pow (by positivity)
    (by decide : 3 ≠ (0:ℕ)),ob.regime.one,hY,
    (mul_le_mul_of_nonneg_right hc (by positivity)).trans ob.regime.low,ob.regime.Ppos.le,
    ob.upper,ob.support,by exact_mod_cast hd,by field_simp,
    precise_box ob.stage.one hr',ob.stage.indices,fun _ => (weight_le_size _ _ _ _).trans ob.stage.size,
    ob.stage.cutoff,ob.stage.shifts,ob.stage.samples,ob.stage.mass⟩

theorem row_block (hr : r ∈ U₀) (he : e ∈ d.divisors) (hu : u₀ ∈ locals e) (ha : a ∈ e.divisors) :
    Block (2*X) K P₀ P r e u₀ a (shiftsBox (4*(X/r))) (translate Φ 0 X) I b :=
  ⟨ob.stage.control,ob.support,zero_lt_one.trans_le ob.regime.P₀one,ob.upper,
    ob.ele rr.pos rr.le he,hu,ha,(ob.row_setting rr hr).range,(ob.row_setting rr hr).smooth⟩

theorem endpoint (hr : r ∈ U₀) (hQ : K^480*S^2 ≤ Q) :
    X/(d*r:ℝ) * S^2 * (K^40)^12 ≤ 2*X := by
  have hx := ob.regime.Xpos
  have hd := rr.pos
  have hr' := (rr.within _ hr).1
  calc
    _ = X/(d*r:ℝ) * (K^480*S^2) := by ring
    _ ≤ X/(d*r:ℝ) * (d*r:ℝ) :=
      mul_le_mul_of_nonneg_left (hQ.trans (rr.lower _ hr)) (by positivity)
    _ = X := div_mul_cancel₀ _ (by positivity)
    _ ≤ _ := by linarith


omit rr in
theorem row_total (h : ∀ r ∈ U₀, ‖f r‖ ≤ 32*K^23*(2*X)*d/K^40) :
    (∑ r ∈ U₀, ‖f r‖) ≤ K^24*(2*X) * charge K W₀ d U₀ := by
  have hx := ob.regime.Xpos
  have hk := ob.stage.control.pos
  have hK : 32*K^23 ≤ K^24 :=
    (mul_le_mul_of_nonneg_right (by linarith [ob.large] : 32 ≤ K)
      (by positivity : 0 ≤ K^23)).trans_eq (by ring)
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul,charge]
  calc
    _ = 32*K^23*(2*X) * (d*((U₀.card:ℝ)/K^40)) := by ring
    _ ≤ K^24*(2*X) * (d*((U₀.card:ℝ)/K^40)) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem principal (he : e ∈ d.divisors) (hu : u₀ ∈ locals e) (ha : a ∈ e.divisors) (c : Sign) :
    (∑ r ∈ U₀, ‖subtotal r e u₀ a X P ⌊2*X⌋₊ I (sample F₀ 0 X) b Φ c
      ((initial P).filter fun i => i*a = 1)‖) ≤ K^24*(2*X) * charge K W₀ d U₀ :=
  ob.row_total fun _ hr =>
    (ob.row_setting rr hr).principal_bound (ob.row_block rr hr he hu ha) c

theorem single_band (he : e ∈ d.divisors) (hu : u₀ ∈ locals e) (ha : a ∈ e.divisors)
    (hs : Band s S a e) (hS : S ≤ P) (c : Sign) :
    (∑ r ∈ U₀, ‖subtotal r e u₀ a X P ⌊2*X⌋₊ I (sample F₀ 0 X) b Φ c s‖) ≤
      K^24*(2*X) * charge K W₀ d U₀ := by
  rcases le_total (K^480*S^2) Q with hQ|hQ
  · have hd : (e:ℝ) ≤ d := Nat.cast_le.mpr (Nat.le_of_dvd rr.pos (Nat.dvd_of_mem_divisors he))
    exact ob.row_total fun _ hr => (ob.row_setting rr hr).dyadic_bound
      (ob.row_block rr hr he hu ha) hd hs hS (ob.endpoint rr hr hQ) c
  have hu' := Nat.pos_of_ne_zero (mem_locals.mp hu).2.2.ne_zero
  have hx := ob.regime.Xpos
  have hk := ob.stage.control.pos
  have hK := pow_le_pow_right₀ ob.stage.control.one (by decide : 12 ≤ 24)
  refine (ob.large_band rr.pos rr.le he hs hS hQ hu' rr.within rr.lower c).trans ?_
  rw [mul_assoc (K^12*(2*X))]
  have hp := penalty_nonneg K W₀ U₀
  exact mul_le_mul (mul_le_mul_of_nonneg_right hK (by positivity)) (charge_bound rr.pos he)
    (by positivity) (by positivity)

end Setup

end Sift


end
end PrimeVariance
