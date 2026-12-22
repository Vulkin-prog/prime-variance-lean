module

public import PrimeVariance.DirectLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A bounded weight for counting primes

Multiply the von Mangoldt function by log X / log n above the fourth root
of X, and by four below it. The resulting weight equals log X on every
prime above the cutoff. Its total variation is bounded uniformly in X. -/

open Finset Filter ArithmeticFunction
open scoped Real SchwartzMap Classical ComplexConjugate Topology
noncomputable section
namespace PrimeVariance.Unweighted
@[expose] public section

open Mixed Vaughan

variable {X ξ ε η B T u t : ℝ} {n : ℕ}
variable {Φ : 𝓢(ℝ, ℂ)}

/-- A real weight on the original integer scale. -/
def ratio (X t : ℝ) : ℝ := Real.log X / Real.log (max (X^(1/4:ℝ)) t)

/-- The function sampled at n/X in the mixed estimate. -/
def clipped (X t : ℝ) : ℂ := ratio X (t*X)

theorem ratio_den (hx : 1 < X) (t : ℝ) :
    0 < Real.log (max (X^(1/4:ℝ)) t) := by
  apply Real.log_pos
  exact (Real.one_lt_rpow hx (by norm_num : (0:ℝ)<1/4)).trans_le (le_max_left _ _)

theorem ratio_lower (hx : 1 < X) (ht : t ≤ X) : 1 ≤ ratio X t := by
  rw [ratio,le_div_iff₀ (ratio_den hx _),one_mul]
  have h : X^(1/4:ℝ) ≤ X :=
    (Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num : (1:ℝ)/4 ≤ 1)).trans_eq (Real.rpow_one X)
  exact Real.log_le_log ((show 0 < X^(1/4:ℝ) by positivity).trans_le (le_max_left _ _))
    (max_le h ht)

theorem ratio_upper (hx : 1 < X) (t : ℝ) : ratio X t ≤ 4 := by
  have hp : 0 < X := zero_lt_one.trans hx
  have h := Real.log_le_log (by positivity : 0 < X^(1/4:ℝ)) (le_max_left (X^(1/4:ℝ)) t)
  rw [Real.log_rpow hp] at h
  rw [ratio,div_le_iff₀ (ratio_den hx _)]
  linarith

theorem ratio_pos (hx : 1 < X) (t : ℝ) : 0 < ratio X t :=
  div_pos (Real.log_pos hx) (ratio_den hx t)

theorem ratio_anti (hx : 1 < X) : Antitone (ratio X) := by
  intro t u h
  have hp : 0 < X := zero_lt_one.trans hx
  exact div_le_div_of_nonneg_left (Real.log_pos hx).le (ratio_den hx _) (Real.log_le_log
    ((show 0 < X^(1/4:ℝ) by positivity).trans_le (le_max_left _ _)) (max_le_max le_rfl h))

theorem sample_clipped (hx : 1 < X) (n : ℕ) :
    sample (clipped X) 0 X n = (ratio X n : ℂ) := by
  rw [sample,sub_zero,clipped,div_mul_cancel₀ _ (zero_lt_one.trans hx).ne']

theorem clipped_le (hx : 1 < X) (t : ℝ) : ‖clipped X t‖ ≤ 4 := by
  rw [clipped,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (ratio_pos hx _)]
  exact ratio_upper hx _

def variationCap : ℝ := 4 + (eVariationOn Complex.ofReal (Set.Icc (0:ℝ) 4)).toReal

theorem clipped_control (hx : 1 < X) :
    BoundedVariationOn (clipped X) (Set.Icc 0 1) ∧ Mixed.radius (clipped X) 1 ≤ variationCap := by
  have h : AntitoneOn (fun t => ratio X (t*X)) (Set.Icc 0 1) := by
    intro x _ y _ hxy
    exact ratio_anti hx (mul_le_mul_of_nonneg_right hxy (zero_lt_one.trans hx).le)
  have he : eVariationOn (clipped X) (Set.Icc 0 1) ≤
      eVariationOn Complex.ofReal (Set.Icc 0 4) :=
    eVariationOn.comp_le_of_antitoneOn Complex.ofReal _ h
      (fun t _ => ⟨(ratio_pos hx _).le,ratio_upper hx _⟩)
  have hf : BoundedVariationOn Complex.ofReal (Set.Icc 0 4) := by
    simpa only [Set.univ_inter] using
      Complex.isometry_ofReal.lipschitzWith.locallyBoundedVariationOn Set.univ 0 4
        (Set.mem_univ _) (Set.mem_univ _)
  exact ⟨ne_top_of_le_ne_top hf he,add_le_add (clipped_le hx _) (ENNReal.toReal_mono hf he)⟩

theorem ratio_close (hx : 1 < X) (he : 0 < ε) (ht : X^(1/(1+ε)) ≤ t) :
    ratio X t ≤ 1 + ε := by
  have hp : 0 < X := zero_lt_one.trans hx
  have h := Real.log_le_log (by positivity : 0 < X^(1/(1+ε))) (ht.trans (le_max_right (X^(1/4:ℝ)) t))
  rw [Real.log_rpow hp] at h
  rw [ratio,div_le_iff₀ (ratio_den hx _)]
  rw [div_mul_eq_mul_div,one_mul] at h
  exact (div_le_iff₀' (by positivity)).mp h

theorem initial_psi (X : ℝ) : ∑ n ∈ initial X, Λ n = Chebyshev.psi X := by
  rw [← interval_start]
  simp [interval,Chebyshev.psi]

theorem in_initial (hx : 0 ≤ X) (n : ℕ) :
    n ∈ initial X ↔ 0 < n ∧ (n:ℝ) ≤ X := by
  rw [initial,mem_Icc,Nat.le_floor_iff hx]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.1,h.2⟩⟩

theorem weighted_error (hx : 1 < X) (he : 0 < ε) :
    ∑ n ∈ initial X, Λ n * (ratio X n - 1) ≤
      ε * Chebyshev.psi X + 4 * Chebyshev.psi (X^(1/(1+ε))) := by
  let T := X^(1/(1+ε))
  have hp : 0 < X := zero_lt_one.trans hx
  have ht : 0 < T := by unfold T; positivity
  have hsmall : T ≤ X :=
    (Real.rpow_le_rpow_of_exponent_le hx.le
      ((div_le_iff₀ (by positivity : 0 < 1+ε)).mpr (by linarith))).trans_eq (Real.rpow_one X)
  have hi : initial T ⊆ initial X := Icc_subset_Icc le_rfl (Nat.floor_mono hsmall)
  rw [← initial_psi,← initial_psi T,← inter_eq_right.mpr hi,show initial X ∩ initial T =
      (initial X).filter (· ∈ initial T) by ext; simp,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  have hΛ : 0 ≤ Λ n := vonMangoldt_nonneg
  split_ifs with h
  · have hh := mul_le_mul_of_nonneg_left (ratio_upper hx n) hΛ
    nlinarith [mul_nonneg he.le hΛ]
  · have hm := ((in_initial hp.le _).mp hn).1
    have hu : T < (n : ℝ) := lt_of_not_ge fun z => h ((in_initial ht.le _).mpr ⟨hm,z⟩)
    rw [mul_zero,add_zero,mul_comm ε]
    exact mul_le_mul_of_nonneg_left (by linarith [ratio_close hx he hu.le]) hΛ

theorem small_power (ht : t < 1) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, B*X^t ≤ ε*X := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr ht)).eventually (eventually_ge_atTop (B/ε))]
    with X hx h
  rw [Real.rpow_sub hx,Real.rpow_one,div_le_div_iff₀ he (by positivity)] at h
  exact h.trans_eq (mul_comm _ _)

theorem weighted_small (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∑ n ∈ initial X, Λ n * (ratio X n - 1) ≤ ε * X := by
  let C := Real.log 4 + 4
  have hc : 0 < C := add_pos (Real.log_pos (by norm_num)) (by norm_num)
  let ξ := ε/(2*C)
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hu : 1/(1+ξ) < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  filter_upwards [eventually_gt_atTop (1:ℝ),small_power (B := 4*C) hu
    (half_pos he)] with X hx hm
  have hp := zero_lt_one.trans hx
  have ha : ξ*(C*X) = ε/2*X := by unfold ξ; field_simp
  have hb : Chebyshev.psi X ≤ C*X := Chebyshev.psi_le_const_mul_self hp.le
  have hd : Chebyshev.psi (X^(1/(1+ξ))) ≤ C*X^(1/(1+ξ)) :=
    Chebyshev.psi_le_const_mul_self (by positivity)
  refine (weighted_error hx hξ).trans ?_
  linarith only [hm,ha,hd,mul_le_mul_of_nonneg_left hb hξ.le]

theorem phi_le (Φ : 𝓢(ℝ,ℂ)) (t : ℝ) : ‖Φ t‖ ≤ cutoffSize Φ := by
  apply (SchwartzMap.norm_le_seminorm ℝ Φ _).trans
  exact le_add_of_nonneg_right (apply_nonneg _ _)

theorem sample_product (hx : 1 < X) (Φ : 𝓢(ℝ,ℂ)) (n : ℕ) :
    ‖sample (product (clipped X) Φ) 0 X n‖ ≤ 4 * cutoffSize Φ := by
  simp only [sample,product,norm_mul,RCLike.norm_conj]
  exact mul_le_mul (clipped_le hx _) (phi_le Φ _) (norm_nonneg _) (by norm_num)

theorem clipped_signal (hx : 1 < X) (Φ : 𝓢(ℝ,ℂ)) :
    ‖Vaughan.raw (clipped X) Φ X 1 - Vaughan.raw (fun _ => 1) Φ X 1‖ ≤
      (∑ n ∈ initial X, Λ n * (ratio X n - 1)) * cutoffSize Φ := by
  simp only [Vaughan.raw,one_mul,interval_start,← sum_sub_distrib,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro n hn
  have hp := zero_lt_one.trans hx
  have h := (in_initial hp.le n).mp hn
  have hΛ : 0 ≤ Λ n := vonMangoldt_nonneg
  have he : 0 ≤ ratio X n - 1 := sub_nonneg.mpr (ratio_lower hx h.2)
  have heq : clipped X ((n:ℝ)/X) = (ratio X n : ℂ) := by
    rw [clipped,div_mul_cancel₀ _ hp.ne']
  simp only [mangoldtWeight,sample,sub_zero,product,heq,← mul_sub,← sub_mul,
    ← Complex.ofReal_one,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hΛ,abs_of_nonneg he,RCLike.norm_conj]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (phi_le Φ _) (by positivity)

/-- Although the weight moves with X, its limiting diagonal is the one for f = 1. -/
theorem clipped_limit (Φ : 𝓢(ℝ,ℂ)) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      ‖Vaughan.raw (clipped X) Φ X 1 - X * pairingIntegral (fun _ => 1) Φ 1‖ ≤ ε*X := by
  have hc := size_nonneg Φ
  let η := ε/(2*(cutoffSize Φ+1))
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [eventually_gt_atTop (1:ℝ),weighted_small hη,
    raw_limit le_rfl (by norm_num) one_bv Φ (half_pos he)] with X hx hw h
  have hp := zero_lt_one.trans hx
  rw [← sub_add_sub_cancel _ (Vaughan.raw (fun _ => 1) Φ X 1) _]
  refine (norm_add_le _ _).trans ((add_le_add ((clipped_signal hx Φ).trans
    (mul_le_mul_of_nonneg_right hw hc)) h).trans ?_)
  have ha : η * X * (cutoffSize Φ + 1) = ε/2*X := by unfold η; field_simp
  nlinarith only [ha,mul_pos hη hp]

end
end PrimeVariance.Unweighted
