module

public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform bound for the contribution of the proper prime powers

If 0 ≤ x and √X ≤ Z ≤ X with x + Z ≤ 2X, the total von Mangoldt
weight of the proper powers in (x,x+Z] is O(√Z). We apply the two
Costa–Pereira inequalities at different endpoints, and a binomial estimate
to the two short intervals that remain. -/

open Finset Filter
open scoped Real
noncomputable section
namespace PrimeVariance.Unweighted
@[expose] public section

open Chebyshev
variable {n m : ℕ} {x y X Y Z C : ℝ}

theorem log_choose_cost (h : m ≤ n) :
    Real.log (n.choose m : ℝ) ≤ 3 * √((n:ℝ) * m) := by
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · simp
  have hn := hm.trans_le h
  have hn' : 0 < (n:ℝ) := by positivity
  have hm' : 0 < (m:ℝ) := by positivity
  have hi : (m:ℝ) ≤ n := by exact_mod_cast h
  let t := (m:ℝ) / n
  have ht : 0 < t := by unfold t; positivity
  have he : t^m * (n.choose m : ℝ) ≤ (t+1)^n := by
    rw [add_pow]
    simpa only [one_pow,mul_one] using single_le_sum
      (f := fun j => t^j * 1^(n-j) * (n.choose j : ℝ))
      (s := range (n+1)) (fun j _ => by positivity) (mem_range.mpr (Nat.lt_succ_iff.mpr h))
  have hc : 0 < (n.choose m : ℝ) := by exact_mod_cast Nat.choose_pos h
  have hl := Real.log_le_log (by positivity) he
  rw [Real.log_mul (by positivity) hc.ne',Real.log_pow,Real.log_pow] at hl
  have h₁ : (n:ℝ)*Real.log (t+1) ≤ m := by
    refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hn'.le).trans_eq ?_
    rw [add_sub_cancel_right]
    exact mul_div_cancel₀ _ hn'.ne'
  have h₂ : (m:ℝ)*(-Real.log t) ≤ 2 * √((n:ℝ)*m) := by
    have hh := Real.log_le_rpow_div (by positivity : 0 ≤ (n:ℝ)/m)
      (by norm_num : (0:ℝ)<1/2)
    rw [← Real.sqrt_eq_rpow,Real.sqrt_div hn'.le,
      show (n:ℝ)/m = t⁻¹ by simp only [t,inv_div],Real.log_inv] at hh
    refine (mul_le_mul_of_nonneg_left hh hm'.le).trans_eq ?_
    rw [Real.sqrt_mul hn'.le]
    have hs : 0 < √(m:ℝ) := by positivity
    field_simp
    rw [Real.sq_sqrt hm'.le]
  have h₃ : (m:ℝ) ≤ √((n:ℝ)*m) :=
    (Real.le_sqrt hm'.le (by positivity)).mpr (by nlinarith)
  linarith

theorem primorial_increment (h : m ≤ n) :
    Real.log (primorial n : ℝ) - Real.log (primorial m : ℝ) ≤
      6 * √((n:ℝ) * (n-m:ℕ)) := by
  have hp (k : ℕ) : 0 < (primorial k : ℝ) := by exact_mod_cast primorial_pos k
  have hn : n-m ≤ n := Nat.sub_le _ _
  have hs : 0 ≤ √((n:ℝ)*(n-m:ℕ)) := Real.sqrt_nonneg _
  by_cases hm : n-m ≤ m
  · have hb := primorial_add_le hm
    rw [Nat.add_sub_of_le h,← Nat.choose_symm h] at hb
    have hc : 0 < (n.choose (n-m) : ℝ) := by exact_mod_cast Nat.choose_pos hn
    have ht := Real.log_le_log (hp n)
      (by exact_mod_cast hb : (primorial n:ℝ) ≤ (primorial m:ℝ)*(n.choose (n-m):ℝ))
    rw [Real.log_mul (hp _).ne' hc.ne'] at ht
    linarith only [ht,hs,log_choose_cost hn]
  · have hd : (n:ℝ) ≤ 2*(n-m:ℕ) := by exact_mod_cast (show n ≤ 2*(n-m) by omega)
    have h₁ := Real.log_le_log (hp n)
      (by exact_mod_cast primorial_le_four_pow n : (primorial n:ℝ) ≤ 4^n)
    rw [Real.log_pow] at h₁
    have h₂ : (n:ℝ)/2 ≤ √((n:ℝ)*(n-m:ℕ)) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      nlinarith [show 0 ≤ (n:ℝ) by positivity]
    have h₃ := Real.log_nonneg (by exact_mod_cast primorial_pos m : (1:ℝ) ≤ primorial m)
    have h₄ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4))
      (show 0 ≤ (n:ℝ) by positivity)
    linarith

theorem theta_increment (hy : 0 ≤ y) (h : y ≤ Y) (hz : 0 ≤ Z)
    (hu : Y ≤ 2*Z) (hw : Y*(Y-y) ≤ Z) :
    theta Y - theta y ≤ 12 * √Z := by
  have hi := Nat.floor_mono h
  have ht := Nat.floor_le (hy.trans h)
  have he : (⌊Y⌋₊:ℝ) * (⌊Y⌋₊-⌊y⌋₊:ℕ) ≤ 4*Z := by
    refine le_trans (b := Y*(Y-y+1)) ?_ (by linarith)
    refine mul_le_mul ht ?_ (by positivity) (hy.trans h)
    rw [Nat.cast_sub hi]
    linarith [Nat.lt_floor_add_one y]
  rw [theta_eq_log_primorial,theta_eq_log_primorial]
  refine (primorial_increment hi).trans ?_
  have h₁ : √((⌊Y⌋₊:ℝ)*(⌊Y⌋₊-⌊y⌋₊:ℕ)) ≤ 2*√Z := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith [Real.sq_sqrt hz]⟩
  linarith

theorem psi_increment :
    ∃ B : ℝ, 0 < B ∧ ∀ {y Y Z : ℝ}, 0 ≤ y → y ≤ Y → 0 ≤ Z →
      Y ≤ 2*Z → Y*(Y-y) ≤ Z → psi Y - psi y ≤ B*√Z := by
  obtain ⟨C,hC⟩ := psi_sub_theta_le_mul_sqrt
  refine ⟨12 + 2*|C|, by positivity, ?_⟩
  intro y Y Z hy h hz hu hw
  have hh : √Y ≤ 2*√Z :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [Real.sq_sqrt hz]⟩
  have ht := (hC Y).trans (mul_le_mul (le_abs_self C) hh (Real.sqrt_nonneg _) (abs_nonneg _))
  linarith only [ht,theta_increment hy h hz hu hw,theta_le_psi y]

theorem root_two (hx : 0 ≤ x) (h : x ≤ Y) (hz : 1 ≤ Z) (hu : Y ≤ 2*Z^2)
    (hw : Y-x ≤ Z) :
    Y^((2:ℝ)⁻¹) ≤ 2*Z ∧ Y^((2:ℝ)⁻¹)*(Y^((2:ℝ)⁻¹)-x^((2:ℝ)⁻¹)) ≤ Z := by
  rw [← one_div,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
  have hh := Real.sqrt_le_sqrt h
  refine ⟨Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩,?_⟩
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt (hx.trans h), Real.sqrt_nonneg x]

theorem root_three (hx : 0 ≤ x) (h : x ≤ Y) (hy : 1 ≤ Y) (hz : 1 ≤ Z) (hu : Y ≤ 2*Z^2)
    (hw : Y-x ≤ Z) :
    Y^((3:ℝ)⁻¹) ≤ 2*Z ∧ Y^((3:ℝ)⁻¹)*(Y^((3:ℝ)⁻¹)-x^((3:ℝ)⁻¹)) ≤ Z := by
  refine ⟨(Real.rpow_le_rpow_of_exponent_le hy (by norm_num : (3:ℝ)⁻¹ ≤ 2⁻¹)).trans
    (root_two hx h hz hu hw).1,?_⟩
  let A := Y^((3:ℝ)⁻¹)
  let a := x^((3:ℝ)⁻¹)
  have hA : 1 ≤ A := Real.one_le_rpow hy (by norm_num)
  have ha : 0 ≤ a := by unfold a; positivity
  have hh : a ≤ A := Real.rpow_le_rpow hx h (by norm_num)
  have he : A^3 = Y := by
    unfold A
    rw [← Real.rpow_mul_natCast (hx.trans h)]
    norm_num
  have he' : a^3 = x := by
    unfold a
    rw [← Real.rpow_mul_natCast hx]
    norm_num
  have hf : A ≤ A^2 + A*a + a^2 := by nlinarith
  change A*(A-a) ≤ Z
  exact (mul_le_mul_of_nonneg_right hf (sub_nonneg.mpr hh)).trans (by linarith)

/-- In a translated interval of length at least the square root of half
its right endpoint, the sum of log p over proper powers is O(√Z).
The constant is uniform in both the origin and the length. -/
theorem local_powers :
    ∃ B : ℝ, 0 < B ∧ ∀ {x Z : ℝ}, 0 ≤ x → 1 ≤ Z → x+Z ≤ 2*Z^2 →
      (psi (x+Z)-theta (x+Z)) - (psi x-theta x) ≤ B * √Z := by
  obtain ⟨B,hB,hb⟩ := psi_increment
  refine ⟨2*B + 2*(Real.log 4 + 4),by positivity,?_⟩
  intro x Z hx hz hu
  let Y := x+Z
  have hh : x ≤ Y := by unfold Y; linarith
  have hy : 1 ≤ Y := by unfold Y; linarith
  have hy' := hx.trans hh
  have hw : Y-x ≤ Z := by unfold Y; linarith
  have hz' := zero_le_one.trans hz
  obtain ⟨ha,ha'⟩ := root_two hx hh hz hu hw
  obtain ⟨hc,hc'⟩ := root_three hx hh hy hz hu hw
  have h₂ := hb (by positivity) (Real.rpow_le_rpow hx hh (by norm_num)) hz' ha ha'
  have h₃ := hb (by positivity) (Real.rpow_le_rpow hx hh (by norm_num)) hz' hc hc'
  have hi : Y^((5:ℝ)⁻¹) ≤ 2 * √Z := by
    refine le_trans (b := √(Y^((2:ℝ)⁻¹))) ?_ ?_
    · rw [Real.sqrt_eq_rpow,← Real.rpow_mul hy']
      exact Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
    · exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [Real.sq_sqrt hz']⟩
  have h₅ := (psi_le_const_mul_self (by positivity : 0 ≤ Y^((5:ℝ)⁻¹))).trans
    (mul_le_mul_of_nonneg_left hi (by positivity))
  change (psi Y-theta Y)-(psi x-theta x) ≤ _
  linarith only [h₂,h₃,h₅,psi_sub_theta_le_psi_add_psi_add_psi Y,
    psi_sub_theta_ge_psi_add_psi_add_psi hx,psi_nonneg (x^((7:ℝ)⁻¹))]

end
end PrimeVariance.Unweighted
