module

public import PrimeVariance.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Dividing by the size of the parity family in the mixed estimate -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

open MeasureTheory
open scoped SchwartzMap

variable {q : ℕ} {X Z H K P₀ P : ℝ} {σ : Sign}

namespace Gap

variable (h : Gap q X Z H P₀ P)
include h

theorem upper_length : P*H ≤ Z := h.Ple.trans h.below

theorem sqrt_length : Real.sqrt X * H ≤ Z := by
  have hp := h.Hpos
  have hz := h.Zpos
  have hq := h.qpos
  have hlo : Real.sqrt X * H ≤ Real.sqrt X * P * Real.sqrt (Z/q) * H := by
    have hh := Real.one_le_sqrt.mpr h.Yge
    gcongr
    exact (le_mul_of_one_le_right (Real.sqrt_nonneg X) h.Pge).trans
      (le_mul_of_one_le_right (by have := h.Pge; positivity) hh)
  exact hlo.trans h.combined

theorem q_large : Real.sqrt X ≤ q := by
  have hx := h.Xpos
  have hz := h.Zpos
  have hq := h.qpos
  have hh : Z/q ≤ P := (le_mul_of_one_le_right (by positivity) h.Hge).trans
    (h.low.trans h.ordered)
  have hp := zero_le_one.trans h.Pge
  have ht : Real.sqrt X * (Z/q) ≤ Z := by
    apply le_trans _ h.combined
    exact (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)).trans
      ((le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr h.Yge)).trans
        (le_mul_of_one_le_right (by positivity) h.Hge))
  rw [← mul_div_assoc,div_le_iff₀ hq,mul_comm Z] at ht
  exact le_of_mul_le_mul_right ht hz

end Gap

structure Large (q : ℕ) (σ : Sign) (K : ℝ) : Prop where
  pos : 0 < (family q σ).card
  le : (q : ℝ) ≤ (family q σ).card * K^3

theorem large_range {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ}, Real.sqrt X ≤ q → (q : ℝ) ≤ X → q % 4 ≠ 2 →
      ∀ σ, Large q σ (X^δ) := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 eventually_family_lower
  filter_upwards [eventually_ge_atTop ((n:ℝ)^2), eventually_gt_atTop 0, bounds_range hd,
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop 4)] with X hx hx' h hK q hq hqX h4 σ
  have hle : n ≤ q := Nat.cast_le (α := ℝ) |>.mp
    ((Real.le_sqrt (Nat.cast_nonneg n) hx'.le).2 hx |>.trans hq)
  have hpos : 0 < q := Nat.cast_pos.mp ((Real.sqrt_pos.mpr hx').trans_le hq)
  obtain ⟨hp,he⟩ := hn q hle h4 σ
  refine ⟨hp,he.trans ?_⟩
  have ht := h.small hpos hqX
  rw [pow_succ (X^δ) 2]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (family q σ).card))
    (pow_le_pow_left₀ (by positivity) ht 2) (by positivity) (by positivity)).trans_eq (by ring)

theorem Large.normalize (hm : Large q σ K) (_hk : 0 ≤ K) (hz : 0 ≤ Z) (hH : 0 < H)
    {U : ℝ} (hu : 0 ≤ U) (hslack : K^3 * U ≤ H)
    (F : DC q → ℂ) (z : ℂ)
    (he : ‖(∑ χ ∈ family q σ, F χ) - (family q σ).card * z‖ ≤ q*Z*(U/H)) :
    ‖average q σ F - z‖ ≤ Z := by
  apply average_bound hm.pos
  refine he.trans ?_
  calc
    _ ≤ ((family q σ).card * K^3)*Z*(U/H) := by have := hm.le; gcongr
    _ = (family q σ).card * Z * (K^3*U/H) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hH).mpr hslack)


theorem power_gap {L : ℝ} (hL : 0 < L) :
    ∀ᶠ X : ℝ in atTop,
      10 ≤ X^(L/2) ∧ (X^(L/2/15))^3 * X^(L/2) ≤ X^L := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (half_pos hL)).eventually (eventually_ge_atTop 10)]
    with X hx h₁
  have hx' := zero_lt_one.trans_le hx
  refine ⟨h₁,?_⟩
  rw [← Real.rpow_mul_natCast hx'.le,← Real.rpow_add hx']
  apply Real.rpow_le_rpow_of_exponent_le hx
  push_cast
  linarith

theorem Gap.signal_cost (h : Gap q X Z H P₀ P) (hK : 1 ≤ K) (hs : 10*K^3 ≤ H)
    (hx : 1 ≤ X) {T D : ℝ} (ht : T ≤ K) (hd : 0 ≤ D) (hd' : D ≤ K) :
    2*P*K^2 + T * (4*(Real.sqrt X*K+1)*D) ≤ Z := by
  have hp := zero_le_one.trans h.Pge
  have hz := h.Zpos
  have hh := h.Hpos
  have hk := zero_lt_one.trans_le hK
  have h₁ := (le_div_iff₀ hh).mpr h.upper_length
  have h₂ := (le_div_iff₀ hh).mpr h.sqrt_length
  have h₃ : Real.sqrt X*K+1 ≤ 2*(Z/H)*K := by
    have hh := one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hx) hK
    linarith [mul_le_mul_of_nonneg_right h₂ hk.le]
  calc
    _ ≤ 2*(Z/H)*K^3 + K * (4*(2*(Z/H)*K)*K) := by
      have hh := pow_le_pow_right₀ hK (by decide : 2 ≤ 3)
      exact add_le_add (by gcongr)
        (mul_le_mul ht (by gcongr) (by positivity) hk.le)
    _ = Z*(10*K^3/H) := by ring
    _ ≤ _ := mul_le_of_le_one_right hz.le ((div_le_one hh).mpr hs)

theorem Gap.sharp (h : Gap q X Z H P₀ P) (hk : Bounds (2*X) K) :
    Support (band P₀ P) sharp P₀ P K :=
  Support.bandSharp hk (zero_le_one.trans h.Pge) h.upper

theorem Gap.mass_le (h : Gap q X Z H P₀ P) (hk : Bounds (2*X) K) :
    bandMass (band P₀ P) ≤ K :=
  hk.mass _ fun n hn => ⟨((h.sharp hk).within n hn).1, ((h.sharp hk).upper n hn).trans h.upper⟩
end Mixed

end
end PrimeVariance
