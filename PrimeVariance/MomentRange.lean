module

public import PrimeVariance.PhaseTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The scales in the smooth moment problem -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Gaussian

open Complex (I exp)
open scoped Topology Real
variable {H Y L X C D A B x y u v r a b : ℝ} {w W Φ : 𝓢(ℝ, ℂ)} {k n p q : ℕ}
variable {σ τ : Equiv.Perm (Fin k)}
variable {ι : Type*} {δ : ℝ} {a₁ a₂ b₁ b₂ z t : ℂ}
variable {m : ℕ} [NeZero m] {V : Box k} {i₀ j₀ : Fin k}
variable {S : Finset Nat.Primes} {α ε : ℝ}
variable {d j e f l r₀ : ℕ} {P J : ℝ} {p₀ : Nat.Primes} {Z : ℕ → ℂ}
variable {s T : Finset ℕ} {a₀ : ℕ} {χ : DC q} {sign : Sign}

def edgeLength (X : ℝ) (q : ℕ) (H : ℝ) := X/q * Real.exp H
def gain (X α : ℝ) (k : ℕ) := X^(α/(3*k:ℝ))
def freqLimit (X H α : ℝ) (k : ℕ) := Real.exp H * gain X α k
def order (k n : ℕ) := 3+k+n*k

instance order_nonzero (k n : ℕ) : NeZero (order k n) := ⟨by unfold order; omega⟩

theorem order_gt (k n : ℕ) : 2 < order k n := by unfold order; omega
theorem order_sufficient (k n : ℕ) : k+n*k < order k n := by unfold order; omega

def primesFor (k n : ℕ) (H : ℝ) :=
  if h : 0 < H then (cover.exists_large k n h).choose else ∅

theorem primesFor_spec (k n : ℕ) (hH : 0 < H) :
    cover (primesFor k n H) n ∧ Adequate k H (primesFor k n H) := by
  rw [primesFor,dite_eq_left hH]
  exact (cover.exists_large k n hH).choose_spec

/-- Conditions for the smooth moment. The upper bound on the width will
already follow from the last inequality in the asymptotic range. -/
structure Admissible (k q : ℕ) (X H C α : ℝ) : Prop where
  positive : 0 < q
  parity : q % 4 ≠ 2
  upper : (q:ℝ) ≤ X
  lower : (Real.log X)^α ≤ H
  logarithm : Real.log (X/q) ≤ C*H
  gap : (edgeLength X q H ^ 2 / (X/q))^k ≤ q * X^(-α)

structure MomentRange (k q : ℕ) (X H C α : ℝ) : Prop extends Admissible k q X H C α where
  even : 0 < k
  exponent : 0 < α
  large : 1 ≤ Real.log X
  height : 2 ≤ H

namespace MomentRange
variable (h : MomentRange k q X H C α)
include h

theorem divisors : DivisorRange q X H α :=
  ⟨h.positive,h.upper,h.large,h.exponent,h.lower⟩

theorem xone : 1 ≤ X :=
  le_trans (show (1:ℝ) ≤ q by exact_mod_cast h.positive) h.upper

theorem xpos : 0 < X := zero_lt_one.trans_le h.xone

theorem yone : 1 ≤ X/q := (one_le_div (by exact_mod_cast h.positive : 0 < (q:ℝ))).mpr h.upper
theorem ypos : 0 < X/q := zero_lt_one.trans_le h.yone

theorem edge_large : X/q ≤ edgeLength X q H :=
  le_mul_of_one_le_right h.ypos.le (Real.one_le_exp_iff.mpr (by linarith [h.height]))

theorem pone : 1 ≤ edgeLength X q H := h.yone.trans h.edge_large
theorem ppos : 0 < edgeLength X q H := zero_lt_one.trans_le h.pone

theorem gain_one : 1 ≤ gain X α k :=
  Real.one_le_rpow h.xone (by have := h.exponent; positivity)
theorem jone : 1 ≤ freqLimit X H α k :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr (by linarith [h.height])) h.gain_one
theorem jpos : 0 < freqLimit X H α k := zero_lt_one.trans_le h.jone

theorem width_upper : H ≤ Real.log X := by
  have he : edgeLength X q H ≤ edgeLength X q H^2/(X/q) := by
    rw [le_div_iff₀ h.ypos,sq]
    exact mul_le_mul_of_nonneg_left h.edge_large h.ppos.le
  have hu := (le_self_pow₀ (h.pone.trans he) h.even.ne').trans h.gap
  have hx := Real.rpow_le_one_of_one_le_of_nonpos h.xone (neg_nonpos.mpr h.exponent.le)
  have hc : edgeLength X q H ≤ X := he.trans (hu.trans ((mul_le_of_le_one_right
    (by positivity) hx).trans h.upper))
  exact (Real.le_log_iff_exp_le h.xpos).mpr
    ((le_mul_of_one_le_left (Real.exp_pos _).le h.yone).trans hc)

theorem conductor : X^α ≤ q := by
  have he : edgeLength X q H ≤ edgeLength X q H^2/(X/q) := by
    rw [le_div_iff₀ h.ypos,sq]
    exact mul_le_mul_of_nonneg_left h.edge_large h.ppos.le
  have hu := (one_le_pow₀ (h.pone.trans he) (n := k)).trans h.gap
  rw [Real.rpow_neg h.xpos.le,← div_eq_mul_inv,one_le_div (by have := h.xpos; positivity)] at hu
  exact hu

theorem product :
    (edgeLength X q H * freqLimit X H α k)^k ≤ q * X^(-(2*α/3)) := by
  have hk := h.even
  have hx := h.xpos
  have hy := h.ypos
  have e : edgeLength X q H * freqLimit X H α k =
      edgeLength X q H ^ 2 / (X/q) * gain X α k := by
    rw [freqLimit,sq,mul_div_assoc,show edgeLength X q H / (X/q) = Real.exp H from
      mul_div_cancel_left₀ _ hy.ne']
    ring
  rw [e,mul_pow,gain,← Real.rpow_mul_natCast hx.le,show α/(3*k:ℝ)*(k:ℝ)=α/3 by field_simp]
  apply (mul_le_mul_of_nonneg_right h.gap (by positivity : 0 ≤ X^(α/3))).trans_eq
  rw [mul_assoc,← Real.rpow_add hx,show -α+α/3 = -(2*α/3) by ring]

theorem lengths : edgeLength X q H ≤ X ∧ freqLimit X H α k ≤ X := by
  have he := (le_self_pow₀ (one_le_mul_of_one_le_of_one_le h.pone h.jone)
    h.even.ne').trans h.product
  have hx := Real.rpow_le_one_of_one_le_of_nonpos h.xone
    (by have := h.exponent; linarith : -(2*α/3) ≤ 0)
  have hu := he.trans ((mul_le_of_le_one_right (by positivity) hx).trans h.upper)
  exact ⟨(le_mul_of_one_le_right h.ppos.le h.jone).trans hu,
    (le_mul_of_one_le_left h.jpos.le h.pone).trans hu⟩

theorem window : WindowRange X (X/q) (edgeLength X q H) (freqLimit X H α k) (gain X α k) :=
  ⟨h.yone,h.edge_large,h.lengths.1,h.jpos.le,
    by unfold edgeLength freqLimit; exact le_of_eq (by ring),h.gain_one⟩
end MomentRange



theorem MomentRange.relative (h : MomentRange k q X H C α) :
    (edgeLength X q H * freqLimit X H α k)^k * (q:ℝ)^(-1+α/3) ≤ X^(-(α/3)) := by
  have hq : (0:ℝ) < q := by exact_mod_cast h.positive
  have hx := h.xpos
  apply (mul_le_mul_of_nonneg_right h.product (by positivity : 0 ≤ (q:ℝ)^(-1+α/3))).trans
  rw [Real.rpow_add hq,Real.rpow_neg_one,show (q:ℝ) * X^(-(2*α/3)) *
    ((q:ℝ)⁻¹ * (q:ℝ)^(α/3)) = X^(-(2*α/3)) * (q:ℝ)^(α/3) by field_simp]
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hq.le h.upper
    (by linarith [h.exponent] : 0 ≤ α/3)) (by positivity : 0 ≤ X^(-(2*α/3)))).trans_eq
  rw [← Real.rpow_add hx,show -(2*α/3)+α/3= -(α/3) by ring]

theorem MomentRange.model (h : MomentRange k q X H C α) (hn : 2 ≤ n) :
    ModelData k (order k n) q n (primesFor k n H) X H (Real.log (X/q)) C α :=
  ⟨h.divisors,h.height,Real.log_nonneg h.yone,h.logarithm,order_gt _ _,hn,
    (primesFor_spec _ _ h.divisors.height).2⟩

theorem choose_cost (hk : 0 < k) (hα : 0 < α) :
    ∃ r : ℕ, ∀ {X : ℝ}, 1 ≤ X → ∀ w W : 𝓢(ℝ, ℂ), cost w W k r X (gain X α k) ≤
      powerCost w W k r / X := by
  have he : 0 < α/(3*k:ℝ) := by positivity
  obtain ⟨r,hr⟩ := exists_nat_ge (((powerOrder k+1:ℕ):ℝ) / (α/(3*k:ℝ)))
  rw [div_le_iff₀ he,mul_comm (r:ℝ)] at hr
  refine ⟨r,fun {X} hx w W => ?_⟩
  have hh := zero_lt_one.trans_le hx
  have hu := Real.rpow_le_rpow_of_exponent_le hx hr
  rw [Real.rpow_natCast,Real.rpow_mul_natCast hh.le,pow_succ] at hu
  rw [cost,gain,div_le_div_iff₀ (by positivity) hh,mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (powerCost_nonneg _ _ _ _)

def modelAt (k q : ℕ) (X H : ℝ) (w W : 𝓢(ℝ, ℂ)) :=
  randomMoment k (order k ⌈X⌉₊) q ⌈X⌉₊ (primesFor k ⌈X⌉₊ H) H (X/q) w W

theorem MomentRange.transfer (h : MomentRange k q X H C α)
    (he : FractionEstimate q sign (α/3)) (hw : Mixed.Cutoff w 1)
    (W : 𝓢(ℝ, ℂ)) (r : ℕ) :
    |fullMoment k q sign H (X/q) (edgeLength X q H) w W - modelAt k q X H w W| ≤
      2 * cost w W k r X (gain X α k) + X^(-(α/3)) *
        (modelAt k q X H w W + cost w W k r X (gain X α k)) := by
  have : NeZero q := ⟨h.positive.ne'⟩
  have hx := Nat.le_ceil X
  have hs := (primesFor_spec k ⌈X⌉₊ h.divisors.height).1
  have hq : q ≤ ⌈X⌉₊ := by exact_mod_cast h.upper.trans hx
  apply (Gaussian.transfer h.window h.lengths.2 h.jpos hs (h.lengths.1.trans hx)
    hq (h.lengths.2.trans hx) (order_sufficient _ _) h.height rfl hw he W r).trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right h.relative
  refine add_nonneg (averageMoment_nonneg _ _) ?_
  have := powerCost_nonneg w W k r
  have := h.xpos
  have := h.window.dpos
  unfold cost
  positivity

end Gaussian

end
end PrimeVariance
