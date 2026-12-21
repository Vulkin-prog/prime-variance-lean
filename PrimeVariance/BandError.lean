module

public import PrimeVariance.BandFormula
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An absolutely summable remainder for the band mass -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace BandEstimate

open Mixed

variable {X Y : ℝ} {d k : ℕ}

theorem sum_mu (d : ℕ) :
    ∑ k ∈ d.divisors, (moebius k : ℝ) = if d = 1 then 1 else 0 := by
  have he := DFunLike.congr_fun moebius_mul_coe_zeta d
  rw [coe_mul_zeta_apply,ArithmeticFunction.one_apply] at he
  by_cases hd : d = 1 <;> simp [hd] at he ⊢
  exact_mod_cast he

theorem har_bounds (hX : 1 ≤ X) (hY : 1 ≤ Y) :
    |har (X/Y) - Real.log X| ≤ 1 + Real.log Y := by
  have hx := zero_lt_one.trans_le hX
  have hy := zero_lt_one.trans_le hY
  have hlo := log_le_harmonic_floor (X/Y) (by positivity)
  have hhi := harmonic_floor_le_one_add_log X hX
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hlo hhi
  rw [Real.log_div hx.ne' hy.ne'] at hlo
  have hh : har (X/Y) ≤ har X := by
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    exact fun n hn => (mem_initial hx.le _).mpr ⟨(within_initial _ _ hn).1,
      (within_initial _ _ hn).2.trans (div_le_self hx.le hY)⟩
  have h₁ : Real.log X - Real.log Y ≤ har (X/Y) := by
    simpa only [har,initial,one_div] using hlo
  have h₂ : har X ≤ 1 + Real.log X := by
    simpa only [har,initial,one_div] using hhi
  rw [abs_le]
  constructor <;> linarith [Real.log_nonneg hY]

theorem row_main (d : ℕ) (X : ℝ) :
    row X d - (if d = 1 then Real.log X else 0) =
      1 / ((d : ℝ)*d.totient) * ∑ k ∈ d.divisors,
        (moebius k : ℝ)*(har (X/(d*k : ℝ)) - Real.log X) := by
  simp only [mul_sub,sum_sub_distrib,← sum_mul, sum_mu, row]
  by_cases hd : d = 1 <;> simp [hd]

def error (d : ℕ) :=
  (d.divisors.card : ℝ)^2 * (1+2*Real.log d) / (d : ℝ)^2

theorem error_nonneg (d : ℕ) : 0 ≤ error d := by
  by_cases h : d = 0
  · simp [error,h]
  have hl := Real.log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast Nat.pos_of_ne_zero h)
  unfold error
  positivity

theorem row_error (hX : 1 ≤ X) (hd : 0 < d) :
    |row X d - (if d = 1 then Real.log X else 0)| ≤ error d := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hl := Real.log_nonneg hd'
  have ht := Nat.totient_pos.mpr hd
  rw [row_main,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1 / ((d : ℝ)*d.totient))]
  calc
    _ ≤ 1 / ((d : ℝ)*d.totient) * ∑ _k ∈ d.divisors, (1+2*Real.log d) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
      have hk₀ := Nat.pos_of_mem_divisors hk
      have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hk₀
      have hk₂ : (k : ℝ) ≤ d := Nat.cast_le.mpr (Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors hk))
      have hh := har_bounds hX (one_le_mul_of_one_le_of_one_le hd' hk₁)
      rw [Real.log_mul (by positivity) (by positivity)] at hh
      rw [abs_mul]
      apply (mul_le_of_le_one_left (abs_nonneg _)
        (show |(moebius k : ℝ)| ≤ 1 by exact_mod_cast abs_moebius_le_one (n := k))).trans
      linarith [Real.log_le_log (by positivity) hk₂]
    _ = (d / (d.totient : ℝ)) * ((d.divisors.card : ℝ)*(1+2*Real.log d) / (d:ℝ)^2) := by
      rw [sum_const,nsmul_eq_mul]
      field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right (totient_ratio hd) (by positivity :
      0 ≤ (d.divisors.card : ℝ)*(1+2*Real.log d) / (d:ℝ)^2)).trans_eq (by unfold error; ring)


theorem error_summable : Summable error := by
  apply Summable.of_norm_bounded_eventually
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2))
  rw [Nat.cofinite_eq_atTop]
  have h₀ : (0:ℝ) < 1/4 := by norm_num
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (bounds_range h₀)
  filter_upwards [ht, divisor_subpower 3 2 h₀] with d h h'
  have dh := h.scale
  have hd := h.Xpos
  have hl := Real.log_nonneg dh
  have h₁ : 1+2*Real.log d ≤ 3*(d:ℝ)^(1/4 : ℝ) := by linarith [h.one,h.log]
  rw [Real.norm_eq_abs,abs_of_nonneg (error_nonneg d)]
  calc
    _ ≤ (d.divisors.card : ℝ)^2 * (3*(d:ℝ)^(1/4 : ℝ)) / (d : ℝ)^2 := by
      unfold error
      gcongr
    _ = (3*(d.divisors.card : ℝ)^2) * (d:ℝ)^(1/4 : ℝ) / (d : ℝ)^2 := by ring
    _ ≤ (d:ℝ)^(1/4 : ℝ) * (d:ℝ)^(1/4 : ℝ) / (d : ℝ)^2 := by gcongr
    _ = _ := by
      rw [div_eq_div_iff (by positivity) (by positivity),one_mul,
        ← Real.rpow_add hd,← Real.rpow_add hd, show (1:ℝ)/4+1/4+3/2 = 2 by norm_num,
        Real.rpow_two]

theorem initial_error (hX : 1 ≤ X) :
    |bandMass (band 1 X) - Real.log X| ≤ ∑' d, error d := by
  have hx := zero_le_one.trans hX
  have hone : 1 ∈ band 1 X := (mem_band hx _).mpr ⟨by simpa using hX, squarefree_one⟩
  have he : ∑ d ∈ band 1 X, (if d = 1 then Real.log X else 0) = Real.log X := by
    rw [sum_ite_eq', ite_eq_left hone]
  rw [formula hx,← he,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun d hd =>
    row_error hX (Nat.pos_of_ne_zero (band_sqfree hd).ne_zero))).trans
      (error_summable.sum_le_tsum _ (fun d _ => error_nonneg d)))

theorem junction {Y : ℝ} (hY : 1 ≤ Y) (hYX : Y ≤ X) :
    bandMass (band 1 Y) + bandMass (band Y X) =
      bandMass (band 1 X) + bandMass (band 1 Y ∩ band Y X) := by
  have hy := zero_le_one.trans hY
  have hx := hy.trans hYX
  have hu : band 1 Y ∪ band Y X = band 1 X := by
    ext d
    simp only [mem_union,mem_band hy,mem_band hx]
    constructor
    · rintro (⟨⟨h₁,h₂⟩,hs⟩|⟨⟨h₁,h₂⟩,hs⟩)
      · exact ⟨⟨h₁,h₂.trans hYX⟩,hs⟩
      · exact ⟨⟨hY.trans h₁,h₂⟩,hs⟩
    · rintro ⟨⟨h₁,h₂⟩,hs⟩
      rcases le_total (d:ℝ) Y with h|h
      · exact Or.inl ⟨⟨h₁,h⟩,hs⟩
      · exact Or.inr ⟨⟨h,h₂⟩,hs⟩
  unfold bandMass
  rw [← sum_union_inter,hu]

theorem endpoint {Y : ℝ} (hY : 1 ≤ Y) (hYX : Y ≤ X) :
    bandMass (band 1 Y ∩ band Y X) ≤ 1 := by
  let s := band 1 Y ∩ band Y X
  have hy := zero_le_one.trans hY
  have hx := hy.trans hYX
  have he (d : ℕ) (hd : d ∈ s) : (d : ℝ) = Y := by
    obtain ⟨ha,hb⟩ := mem_inter.mp hd
    exact le_antisymm ((mem_band hy d).mp ha).1.2 ((mem_band hx d).mp hb).1.1
  have hc : s.card ≤ 1 := card_le_one.mpr fun i hi j hj =>
    Nat.cast_injective (R := ℝ) ((he i hi).trans (he j hj).symm)
  calc
    _ ≤ ∑ _d ∈ s, (1:ℝ) := by
      refine sum_le_sum fun d hd => ?_
      have ht := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (band_sqfree (mem_inter.mp hd).1).ne_zero)
      exact div_le_self zero_le_one (by exact_mod_cast ht)
    _ ≤ _ := by simpa using (Nat.cast_le (α := ℝ)).mpr hc

end BandEstimate

/-- Uniform O(1) remainder for the closed band of §2. -/
theorem band_asymptotic : ∃ C : ℝ, 1 ≤ C ∧ ∀ {Y X : ℝ}, 1 ≤ Y → Y ≤ X →
    |bandMass (band Y X) - Real.log (X/Y)| ≤ C := by
  have he : 0 ≤ ∑' d, BandEstimate.error d := tsum_nonneg BandEstimate.error_nonneg
  refine ⟨1 + 2 * ∑' d, BandEstimate.error d,by linarith,?_⟩
  intro Y X hY hYX
  have hy := zero_lt_one.trans_le hY
  have hx := hy.trans_le hYX
  obtain ⟨a,b⟩ := abs_le.mp (BandEstimate.initial_error hY)
  obtain ⟨c,d⟩ := abs_le.mp (BandEstimate.initial_error (hY.trans hYX))
  rw [Real.log_div hx.ne' hy.ne',abs_le]
  have h₁ := BandEstimate.junction hY hYX
  have h₂ := BandEstimate.endpoint hY hYX
  have h₃ := bandMass_nonneg (band 1 Y ∩ band Y X)
  constructor <;> linarith


end
end PrimeVariance
