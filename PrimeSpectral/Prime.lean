module

public import PrimeSpectral.Transform
public import PrimeVariance.DirectLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The one-sided prime sum for a translated Mellin test -/

open Finset Filter MeasureTheory
open scoped Classical Real ComplexConjugate ArithmeticFunction Topology
noncomputable section
namespace PrimeVariance.Spectral
@[expose] public section

open Complex (I)
open Zeta23
variable {F k : ℝ → ℂ} {X C a b u δ ε : ℝ} {q n : ℕ}

open Mixed

/-- Dilating the fixed weight puts the test into the range of Theorem 1.2. -/
def shrink (F : ℝ → ℂ) (C t : ℝ) : ℂ := F (C*t)

theorem shrink_bv (hf : ContDiff ℝ 2 F) (C : ℝ) :
    BoundedVariationOn (shrink F C) (Set.Icc 0 2) := by
  have hc : ContDiff ℝ 2 (shrink F C) := hf.comp (contDiff_const.mul contDiff_id)
  obtain ⟨K,hK⟩ := hc.contDiffOn.exists_lipschitzOnWith
    (by norm_num) (convex_Icc 0 2) isCompact_Icc
  simpa only [Set.inter_self] using hK.locallyBoundedVariationOn 0 2
    (by norm_num) (by norm_num)

structure Bounds (F : ℝ → ℂ) (a C : ℝ) : Prop where
  lower : 0 < a
  upper : 1 ≤ C
  band : ∀ t, F t ≠ 0 → t ∈ Set.Icc a (2*C)

theorem bounds_of_compact (hf : HasCompactSupport F) (hp : tsupport F ⊆ Set.Ioi 0) :
    ∃ a C, Bounds F a C := by
  have h : IsCompact (tsupport F) := hf
  obtain ⟨a,ha,ha'⟩ := h.exists_forall_le' continuousOn_id (a := 0)
    (fun _ hx => hp hx)
  obtain ⟨b,hb⟩ := h.bddAbove
  refine ⟨a,max 1 b,ha,le_max_left _ _,fun t ht => ?_⟩
  have ht' := subset_tsupport F (show t ∈ Function.support F from ht)
  exact ⟨ha' _ ht', (hb ht').trans (by linarith [le_max_left (1:ℝ) b,le_max_right (1:ℝ) b])⟩

namespace Bounds

variable (h : Bounds F a C)
include h

theorem pos : 0 < C := zero_lt_one.trans_le h.upper

theorem energy :
    C * energyOn 2 (shrink F C) = ∫ t : ℝ, ‖F t‖ ^ 2 := by
  have hc := h.pos
  have eq : energyOn 2 (shrink F C) = ∫ t : ℝ, ‖F (C*t)‖^2 := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    have hh : F (C*t) = 0 := by
      by_contra hn
      obtain ⟨hl,hu⟩ := h.band _ hn
      apply ht
      exact ⟨pos_of_mul_pos_right (h.lower.trans_le hl) hc.le,
        le_of_mul_le_mul_left (hu.trans_eq (mul_comm _ _)) hc⟩
    simp [shrink,hh]
  rw [eq,Measure.integral_comp_mul_left (fun t => ‖F t‖^2) C,
    abs_of_pos (inv_pos.mpr hc),smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul]

/-- For large X the translated test vanishes on the entire nonpositive half-line. -/
theorem move_nonpos (hx : 0 < X) (hax : 1 < a*X) (hu : u ≤ 0) :
    move (profile F) (Real.log X) u = 0 := by
  have he : Real.exp (u - Real.log X) < a := by
    rw [Real.exp_sub,Real.exp_log hx,div_lt_iff₀ hx]
    exact (Real.exp_le_one_iff.mpr hu).trans_lt hax
  have hz : F (Real.exp (u - Real.log X)) = 0 :=
    by_contra fun hn => he.not_ge (h.band _ hn).1
  simp [move,profile,hz]

end Bounds

theorem move_log (F : ℝ → ℂ) (hx : 0 < X) (hn : 0 < n) :
    move (profile F) (Real.log X) (Real.log n) =
      (↑(√(n:ℝ) / √X) : ℂ) * F (n / X) := by
  rw [move,profile,Real.exp_half,Real.exp_sub,Real.exp_log hx,Real.exp_log (by positivity),
    Real.sqrt_div (by positivity)]

/-- Prime-power term in the explicit formula, with both signs of log n. -/
def primePair (χ : DC q) (k : ℝ → ℂ) (n : ℕ) : ℂ :=
  ((Λ n / Real.sqrt n : ℝ) : ℂ) *
    (χ n * k (Real.log n) + conj (χ n) * k (-Real.log n))

namespace Bounds

variable (h : Bounds F a C)
include h

theorem primePair_eq (hx : 0 < X) (hax : 1 < a*X) (χ : DC q) (n : ℕ) :
    primePair χ (move (profile F) (Real.log X)) n =
      (↑(√X) : ℂ)⁻¹ * (mangoldtWeight (sample (shrink F C) 0 (C*X)) n * χ n) := by
  by_cases hn : n = 0
  · subst n
    simp [primePair,mangoldtWeight]
  have hn' := Nat.pos_of_ne_zero hn
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hc := h.pos
  have he : C * ((n:ℝ)/(C*X)) = n/X := by field_simp
  have hp : (↑(√(n:ℝ)):ℂ) ≠ 0 := by positivity
  rw [primePair,h.move_nonpos hx hax (neg_nonpos.mpr (Real.log_nonneg hh)),
    move_log _ hx hn',mangoldtWeight,sample,sub_zero,shrink,he]
  push_cast
  field_simp
  ring

theorem primePair_sum (hx : 0 < X) (hax : 1 < a*X) (χ : DC q) :
    ∑' n : ℕ, primePair χ (move (profile F) (Real.log X)) n =
      (↑(√X) : ℂ)⁻¹ * primeSum (shrink F C) 0 (C*X) 2 χ := by
  simp_rw [h.primePair_eq hx hax]
  rw [primeSum,mul_sum,tsum_eq_sum (s := interval 0 (2*(C*X)))]
  intro n hn
  by_cases hn' : n = 0
  · subst n
    simp [mangoldtWeight]
  have hc := h.pos
  have hzero : shrink F C (((n:ℝ)-0)/(C*X)) = 0 := by
    rw [shrink,sub_zero,show C * ((n:ℝ)/(C*X)) = n/X by field_simp]
    by_contra ht
    have hu := (div_le_iff₀ hx).mp (h.band _ ht).2
    rw [interval,mem_Ioc,Nat.floor_zero,zero_add] at hn
    exact hn ⟨Nat.pos_of_ne_zero hn',Nat.le_floor (hu.trans_eq (mul_assoc _ _ _))⟩
  rw [mangoldtWeight,sample,hzero,mul_zero,zero_mul,mul_zero]

end Bounds

end
end PrimeVariance.Spectral
