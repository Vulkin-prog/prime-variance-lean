module

public import PrimeVariance.PrimeDivisors
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Combining the local errors at primes dividing the modulus -/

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
variable {m : ℕ} [NeZero m] {V : Box k} {i j : Fin k}
variable {S : Finset Nat.Primes} {α ε : ℝ}

def modulusError (m q n : ℕ) [NeZero m] (H : ℝ) (U : Box k) (S : Finset Nat.Primes) :=
  ∑ p ∈ S, ‖correction m q p n H U - 1‖

def modulusCost (k : ℕ) (α : ℝ) :=
  2 * variation k * (tiny (α/(8*variation k)) + 2*(α/(8*variation k)))

def modulusSlope (k : ℕ) (α : ℝ) := 80 * variation k * (2+2/α)

theorem modulusCost_nonneg (k : ℕ) (hα : 0 < α) : 0 ≤ modulusCost k α := by
  have := variation_pos k
  have := tiny_nonneg (α/(8*variation k))
  unfold modulusCost
  positivity

theorem modulusSlope_pos (k : ℕ) (hα : 0 < α) : 0 < modulusSlope k α := by
  have := variation_pos k
  unfold modulusSlope
  positivity

theorem bad_sum_bound (h : DivisorRange q X H α) (hd : ∀ p ∈ S, (p:ℕ) ∣ q)
    (m n : ℕ) [NeZero m] (σ : Equiv.Perm (Fin k)) (V : Box k) :
    modulusError m q n H (chart H σ V) S ≤ modulusCost k α + Real.log H / 4 := by
  have hv := variation_pos k
  have hα := h.exponent
  let ε := α/(8*variation k)
  have he : 0 < ε := by unfold ε; positivity
  calc
    _ ≤ 2*variation k * ∑ p ∈ S, 1 / ((p:ℕ):ℝ) := by
      rw [modulusError,mul_sum]
      apply sum_le_sum
      intro p hp
      apply (bad_bound p.2.two_le (hd p hp) h.height m n σ V).trans
      apply le_trans (b := variation k * (2/(p:ℕ)))
      · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (min_le_left _ _) (by positivity)) hv.le
      · exact le_of_eq (by ring)
    _ ≤ 2*variation k * (tiny ε + ε * (2+Real.log H/α)) :=
      mul_le_mul_of_nonneg_left (h.reciprocal hd he) (by positivity)
    _ = _ := by unfold modulusCost ε; field_simp; ring

theorem bad_sum_rate (h : DivisorRange q X H α) (hd : ∀ p ∈ S, (p:ℕ) ∣ q)
    (m n : ℕ) [NeZero m] (σ : Equiv.Perm (Fin k)) (V : Box k) :
    modulusError m q n H (chart H σ V) S ≤ modulusSlope k α * volumeSize V / √H := by
  have hv := variation_pos k
  have hα := h.exponent
  have hh := h.height
  have hu := volume_pos V
  have hw : 2 + Real.log H / α ≤ (2+2/α)*√H := by
    have hc := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos hh)
    rw [Real.log_sqrt hh.le] at hc
    have hs := Real.one_le_sqrt.mpr h.one
    rw [add_mul,div_mul_eq_mul_div]
    exact add_le_add (by linarith) (div_le_div_of_nonneg_right (by linarith) hα.le)
  calc
    _ ≤ (80*variation k*volumeSize V/H) * ∑ p ∈ S, Real.log (p:ℕ)/(p:ℕ) := by
      rw [modulusError,mul_sum]
      apply sum_le_sum
      intro p hp
      apply (bad_bound p.2.two_le (hd p hp) hh m n σ V).trans
      apply le_trans (b := variation k * ((80*volumeSize V*Real.log (p:ℕ)/H)/(p:ℕ)))
      · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (rate_upper _ _ _)
          (by positivity)) hv.le
      · exact le_of_eq (by ring)
    _ ≤ (80*variation k*volumeSize V/H) * ((2+2/α)*√H) :=
      mul_le_mul_of_nonneg_left ((h.log_sum hd).trans hw) (by positivity)
    _ = _ := by
      unfold modulusSlope
      field_simp
      rw [Real.sq_sqrt hh.le]

def primeBlock (S : Finset Nat.Primes) (m q n : ℕ) [NeZero m] (H : ℝ) (V : Box k) :=
  ∏ p ∈ S, correction m q p n H V

theorem prod_error (s : Finset ι) (f : ι → ℂ) :
    ‖∏ i ∈ s, f i - 1‖ ≤ Real.exp (∑ i ∈ s, ‖f i - 1‖) - 1 := by
  simpa only [add_sub_cancel] using s.norm_prod_one_add_sub_one_le (fun i => f i - 1)

theorem prod_bound (s : Finset ι) (f : ι → ℂ) :
    ‖∏ i ∈ s, f i‖ ≤ Real.exp (∑ i ∈ s, ‖f i - 1‖) := by
  have he := norm_sub_norm_le (∏ i ∈ s, f i) 1
  rw [norm_one] at he
  linarith [prod_error s f]



theorem exp_sub_sq (hx : 0 ≤ x) : (Real.exp x - 1)^2 ≤ Real.exp (2*x) * x := by
  have he : Real.exp x - 1 ≤ Real.exp x * x := by
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hh
    linarith
  rw [sq, two_mul,Real.exp_add,mul_assoc]
  exact mul_le_mul (by linarith) he (by linarith [Real.add_one_le_exp x]) (Real.exp_pos _).le

def badCost (k : ℕ) (α : ℝ) :=
  1 + √(Real.exp (2*modulusCost k α) * modulusSlope k α)

theorem one_le_badCost (k : ℕ) (α : ℝ) : 1 ≤ badCost k α :=
  le_add_of_nonneg_right (Real.sqrt_nonneg _)

theorem bad_product_bound (h : DivisorRange q X H α) (hd : ∀ p ∈ S, (p:ℕ) ∣ q)
    (m n : ℕ) [NeZero m] (σ : Equiv.Perm (Fin k)) (V : Box k) :
    ‖primeBlock S m q n H (chart H σ V)‖ ≤ badCost k α * √(volumeSize V) := by
  let δ := modulusError m q n H (chart H σ V) S
  have hd0 : 0 ≤ δ := sum_nonneg (fun _ _ => norm_nonneg _)
  have hc : δ ≤ modulusCost k α + Real.log H / 4 := bad_sum_bound h hd m n σ V
  have hi : δ ≤ modulusSlope k α * volumeSize V / √H := bad_sum_rate h hd m n σ V
  have he : Real.exp (2*δ) ≤ Real.exp (2*modulusCost k α) * √H := by
    rw [← Real.exp_log (Real.sqrt_pos_of_pos h.height),Real.log_sqrt h.height.le,
      ← Real.exp_add,Real.exp_le_exp]
    linarith
  have hs : (Real.exp δ - 1)^2 ≤ Real.exp (2*modulusCost k α) * modulusSlope k α * volumeSize V := by
    apply (exp_sub_sq hd0).trans
    apply (mul_le_mul he hi hd0 (by positivity)).trans_eq
    have hh := h.height
    field_simp
  have hv := volume_pos V
  have hj := Real.le_sqrt_of_sq_le hs
  rw [Real.sqrt_mul' _ hv.le] at hj
  apply (prod_bound S (fun p => correction m q p n H (chart H σ V))).trans
  change Real.exp δ ≤ _
  rw [badCost,add_mul,one_mul]
  linarith [Real.one_le_sqrt.mpr (volume_one V)]

theorem bad_product_limit {l : Filter ι} {h x : ι → ℝ} {M N Q : ι → ℕ} [∀ i, NeZero (M i)]
    {U : ι → Finset Nat.Primes} (hh : Tendsto h l atTop)
    (hr : ∀ᶠ i in l, DivisorRange (Q i) (x i) (h i) α ∧ ∀ p ∈ U i, (p:ℕ) ∣ Q i)
    (σ : Equiv.Perm (Fin k)) (V : Box k) :
    Tendsto (fun i => primeBlock (U i) (M i) (Q i) (N i) (h i) (chart (h i) σ V))
      l (𝓝 1) := by
  have he : Tendsto (fun i => modulusError (M i) (Q i) (N i) (h i) (chart (h i) σ V) (U i))
      l (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun _ => sum_nonneg (fun _ _ => norm_nonneg _))) _
      (tendsto_const_nhds.div_atTop (a := modulusSlope k α * volumeSize V)
        (Real.tendsto_sqrt_atTop.comp hh))
    filter_upwards [hr] with i hi using bad_sum_rate hi.1 hi.2 (M i) (N i) σ V
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hw := he.rexp.sub_const 1
  rw [Real.exp_zero,sub_self] at hw
  exact squeeze_zero (fun _ => norm_nonneg _) (fun i => prod_error (U i)
    (fun p => correction (M i) (Q i) p (N i) (h i) (chart (h i) σ V))) hw

end Gaussian

end
end PrimeVariance
