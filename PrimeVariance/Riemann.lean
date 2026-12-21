module

public import PrimeVariance.Signal
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Riemann sums with arbitrary real origins and exact endpoint values -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

open MeasureTheory
open scoped SchwartzMap

variable {f : ℝ → ℂ} {a b J Z x X : ℝ} {i j : ℕ}

theorem riemann_cell (hf : BoundedVariationOn f (Set.Icc a b))
    (hZ : 0 < Z) (hl : b-a = 1/Z) :
    ‖f a - Z * ∫ t in a..b, f t‖ ≤ (eVariationOn f (Set.Icc a b)).toReal := by
  have hab : a ≤ b := sub_nonneg.mp (hl.ge.trans' (by positivity))
  have hi : IntervalIntegrable f volume a b := hf.intervalIntegrable (by rw [Set.uIcc_of_le hab])
  have he : f a = Z * ∫ _t in a..b, f a := by
    rw [intervalIntegral.integral_const,hl,Complex.real_smul,Complex.ofReal_div,
      Complex.ofReal_one]
    field_simp
  have hv := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => f a - f t) (a := a) (b := b) (C := (eVariationOn f (Set.Icc a b)).toReal)
    (fun t ht => by
      rw [Set.uIoc_of_le hab] at ht
      rw [← dist_eq_norm]
      exact hf.dist_le (Set.left_mem_Icc.mpr hab) (Set.Ioc_subset_Icc_self ht))
  conv_lhs => arg 1; lhs; rw [he]
  rw [← mul_sub,← intervalIntegral.integral_sub intervalIntegrable_const hi,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hZ]
  apply (mul_le_mul_of_nonneg_left hv hZ.le).trans_eq
  rw [hl,abs_of_pos (by positivity)]
  field_simp

theorem riemann_grid (hf : BoundedVariationOn f (Set.Icc 0 J))
    (hZ : 0 < Z) (u : ℕ → ℝ) (hu : Monotone u) (hs : ∀ i, u (i+1)-u i = 1/Z)
    (hij : i ≤ j) (hi : 0 ≤ u i) (hj : u j ≤ J) :
    ‖(∑ k ∈ Ico i j, f (u k)) - Z * ∫ t in u i..u j, f t‖ ≤
      (eVariationOn f (Set.Icc 0 J)).toReal := by
  have hsub {k : ℕ} (hk : k ∈ Set.Ico i j) :
      Set.Icc (u k) (u (k+1)) ⊆ Set.Icc 0 J :=
    Set.Icc_subset_Icc (hi.trans (hu hk.1)) ((hu hk.2).trans hj)
  have he := intervalIntegral.sum_integral_adjacent_intervals_Ico (f := f)
    («μ» := volume) (a := u) hij (fun k hk => hf.intervalIntegrable (by
      rw [Set.uIcc_of_le (hu (Nat.le_succ k))]
      exact hsub hk))
  rw [← he,mul_sum,← sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ Ico i j, (eVariationOn f (Set.Icc (u k) (u (k+1)))).toReal := by
      exact (norm_sum_le _ _).trans (sum_le_sum fun k hk =>
        riemann_cell (hf.mono (hsub (mem_Ico.mp hk))) hZ (hs k))
    _ ≤ _ := by
      rw [← ENNReal.toReal_sum (fun k hk => hf.mono (hsub (mem_Ico.mp hk)))]
      apply ENNReal.toReal_mono hf
      have hh := eVariationOn.sum_Ico' f hij (hu.monotoneOn _)
      exact hh.le.trans (eVariationOn.mono _ (Set.Icc_subset_Icc hi hj))

theorem riemann_end (hf : BoundedVariationOn f (Set.Icc 0 J)) (hZ : 0 < Z)
    (ha : 0 ≤ a) (hb : b ≤ J) (hab : a ≤ b) (h : b-a ≤ 1/Z) :
    ‖(Z : ℂ) * ∫ t in a..b, f t‖ ≤ radius f J := by
  have hs : Set.Icc a b ⊆ Set.Icc 0 J := Set.Icc_subset_Icc ha hb
  have h₀ : (0 : ℝ) ∈ Set.Icc 0 J := ⟨le_rfl,ha.trans (hab.trans hb)⟩
  have hD : 0 ≤ radius f J := by unfold radius; positivity
  have hv := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := f) (a := a) (b := b) (C := radius f J) (fun t ht => by
      rw [Set.uIoc_of_le hab] at ht
      exact variation_norm hf (hs (Set.Ioc_subset_Icc_self ht)) h₀)
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hv
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hZ]
  apply (mul_le_mul_of_nonneg_left
    (hv.trans (mul_le_mul_of_nonneg_left h hD)) hZ.le).trans_eq
  field_simp


theorem radius_nonneg (f : ℝ → ℂ) (J : ℝ) : 0 ≤ radius f J := by unfold radius; positivity

theorem Grid.riemann (g : Grid x Z J X) (hJ : 1 ≤ J)
    (hf : BoundedVariationOn f (Set.Icc 0 J)) :
    ‖(∑ n ∈ interval x (J*Z), sample f x Z n) - Z * ∫ t in (0:ℝ)..J, f t‖ ≤
      4 * radius f J := by
  let u := fun n : ℕ => ((n : ℝ)-x)/Z
  let i := ⌊x⌋₊+1
  let j := ⌊x+J*Z⌋₊
  have hx := g.start
  have hz := g.pos
  have hu : Monotone u := by
    intro i j hij
    unfold u
    gcongr
  have hs (k : ℕ) : u (k+1)-u k = 1/Z := by
    simp only [u,Nat.cast_add,Nat.cast_one]
    ring
  have h₀ := Nat.floor_le hx
  have h₁ := Nat.lt_floor_add_one x
  have h₂ := Nat.floor_le (add_nonneg hx (mul_nonneg g.width hz.le))
  have h₃ := Nat.lt_floor_add_one (x+J*Z)
  have hij : i ≤ j := by
    apply Nat.le_floor
    simp only [i,Nat.cast_succ]
    linarith [one_le_mul_of_one_le_of_one_le hJ g.scale]
  have hi : 0 ≤ u i := div_nonneg (sub_nonneg.mpr (by simpa [i] using h₁.le)) hz.le
  have hi' : u i - 0 ≤ 1/Z := by
    rw [sub_zero]
    apply div_le_div_of_nonneg_right _ hz.le
    simp only [i,Nat.cast_succ]
    linarith
  have hj : u j ≤ J := (div_le_iff₀ hz).mpr (by unfold j; linarith)
  have hj' : J - u j ≤ 1/Z := by
    unfold u j
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hz]
    linarith
  have hui := hu hij
  have hiJ := hui.trans hj
  have hj₀ := hi.trans hui
  have hl := riemann_end hf hz le_rfl hiJ hi hi'
  have hr := riemann_end hf hz hj₀ le_rfl hj hj'
  have hc := (riemann_grid hf hz u hu hs hij hi hj).trans
    (le_add_of_nonneg_left (norm_nonneg (f 0)))
  have hb : ‖f (u j)‖ ≤ radius f J :=
    variation_norm hf ⟨hj₀,hj⟩ ⟨le_rfl,g.width⟩
  have hin {a b : ℝ} (ha : 0 ≤ a) (hh : a ≤ b) (hb : b ≤ J) :
      IntervalIntegrable f volume a b :=
    hf.intervalIntegrable (by rw [Set.uIcc_of_le hh]; exact Set.Icc_subset_Icc ha hb)
  have he : interval x (J*Z) = Ico i (j+1) := by
    ext; simp [interval,i,j]
  rw [he,sum_Ico_succ_top hij,← intervalIntegral.integral_add_adjacent_intervals
    (hin le_rfl hi hiJ) (hin hi hiJ le_rfl), ← intervalIntegral.integral_add_adjacent_intervals
    (hin hi hui hj) (hin hj₀ hj le_rfl)]
  change ‖(∑ k ∈ Ico i j, f (u k)) + f (u j) - Z * _‖ ≤ _
  rw [mul_add,mul_add,show ∀ a b c d e : ℂ, a+b-(c+(d+e))=(a-d)+(b-c)-e by intros; ring]
  exact (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add hc ((norm_sub_le _ _).trans (add_le_add hb hl))))
    hr).trans_eq (by unfold radius; ring))
end Mixed

end
end PrimeVariance
