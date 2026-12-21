module

public import PrimeVariance.ExceptionalData
import PrimeVariance.SmoothMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Combining nonprincipal conductors in the second sieve -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

namespace Exc

open Translate
open scoped SchwartzMap
variable {X K P₀ P B R H A Z C D : ℝ} {a e u t h N j r s q : ℕ} {S U I : Finset ℕ}
  {b f : ℕ → ℂ} {Φ : 𝓢(ℝ, ℂ)} {c p : Sign}

def shiftsBox (H : ℝ) := side .even H ∪ side .odd H

theorem sides_disjoint (H : ℝ) : Disjoint (side .even H) (side .odd H) := by
  apply disjoint_left.mpr
  intro k hk hk'
  obtain ⟨i,hi,he⟩ := mem_image.mp hk
  obtain ⟨j,hj,hj'⟩ := mem_image.mp hk'
  have := (within_initial H i hi).1
  simp only [orient] at he hj'
  omega

theorem box_mem {k : ℤ} (hH : 0 ≤ H) :
    k ∈ shiftsBox H ↔ k ≠ 0 ∧ (k.natAbs:ℝ) ≤ H := by
  simp only [shiftsBox,side,mem_union,mem_image,mem_initial hH]
  constructor
  · intro h
    rcases h with ⟨i,⟨hi,hb⟩,rfl⟩ | ⟨i,⟨hi,hb⟩,rfl⟩ <;>
      rw [orient_abs] <;> exact ⟨by simp [orient,hi.ne'],hb⟩
  · rintro ⟨hk,hu⟩
    have hh := And.intro (Int.natAbs_pos.mpr hk) hu
    rcases le_total 0 k with h|h
    · exact .inl ⟨_,hh,by simp [orient,abs_of_nonneg h]⟩
    · exact .inr ⟨_,hh,by simp [orient,abs_of_nonpos h]⟩

theorem box_card (hH : 0 ≤ H) : ((shiftsBox H).card:ℝ) ≤ 2*H := by
  rw [shiftsBox,card_union_of_disjoint (sides_disjoint _),Nat.cast_add,side,side,
    card_image_of_injective _ (side_inj _),card_image_of_injective _ (side_inj _),two_mul]
  exact add_le_add (card_within (within_initial _) hH) (card_within (within_initial _) hH)

def part (r e u a : ℕ) (T : Finset ℤ) (c : Sign) (N : ℕ) (f : ℕ → ℂ)
    (Φ : 𝓢(ℝ, ℂ)) (Z P : ℝ) (I : Finset ℕ) (b : ℕ → ℂ) :=
  ∑ s ∈ initial P with s*a ≠ 1, ∑ t ∈ partners (slice I e u) P s,
    term r e u a T c (Icc 1 N) (mangoldtWeight f) (translate Φ 0 Z) b s t

theorem part_split (r e u a : ℕ) (H : ℝ) (c : Sign) (N : ℕ) (f : ℕ → ℂ)
    (Φ : 𝓢(ℝ, ℂ)) (Z P : ℝ) (I : Finset ℕ) (b : ℕ → ℂ) :
    part r e u a (shiftsBox H) c N f Φ Z P I b =
    part r e u a (side .even H) c N f Φ Z P I b +
      part r e u a (side .odd H) c N f Φ Z P I b := by
  simp only [part,term,cells,shiftsBox,sum_union (sides_disjoint H),mul_add,sum_add_distrib]

/-- The nonprincipal part is the only term needing an exceptional set. -/
def remainder (H : ℝ) (c : Sign) (N : ℕ) (f : ℕ → ℂ) (Φ : 𝓢(ℝ, ℂ))
    (Z P : ℝ) (I : Finset ℕ) (b : ℕ → ℂ) (e r : ℕ) :=
  ∑ u ∈ locals e, ∑ a ∈ e.divisors, part r e u a (shiftsBox H) c N f Φ Z P I b

namespace Data
variable (d : Data X K P₀ P B Z R H N I b f Φ)
include d

theorem squared (he : 0 < e) (heX : (e:ℝ) ≤ X) (hU : Within U R) (c : Sign) :
    (∑ r ∈ U, ‖remainder H c N f Φ Z P I b e r‖^2) ≤
      96000000*K^19*B^2*H*(R+P^2) := by
  have hk := d.control.pos
  have hn := d.nn
  have hd := d.control.small he heX
  have hl : ((locals e).card:ℝ) ≤ K := (Nat.cast_le.mpr (card_filter_le _ _)).trans hd
  unfold remainder
  apply le_trans (b := K^2*(K^2*(4*(K^2*levelCost K B P R H))))
  · refine sum_sq_const (by positivity) hl (fun u hu => ?_)
    refine sum_sq_const (by positivity) hd (fun a ha => ?_)
    have hu' := Nat.pos_of_ne_zero (mem_locals.mp hu).2.2.ne_zero
    simp_rw [part_split]
    apply (sum_le_sum (fun r _ => Paired.norm_sq_split (part r e u a (side .even H) c N f Φ Z P I b)
      (part r e u a (side .odd H) c N f Φ Z P I b))).trans
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    apply (add_le_add (mul_le_mul_of_nonneg_left (d.side_bound he heX hu' ha hU c .even)
      (by norm_num : (0:ℝ) ≤ 2)) (mul_le_mul_of_nonneg_left (d.side_bound he heX hu' ha hU c .odd)
      (by norm_num : (0:ℝ) ≤ 2))).trans_eq
    ring
  · unfold levelCost
    exact le_of_eq (by ring)
theorem part_difference (heX : (e:ℝ) ≤ X) (hu : u ∈ locals e) (ha : a ∈ e.divisors)
    (hr : ShiftRange X r (shiftsBox H)) (c : Sign) :
    ‖(∑ s ∈ initial P, ∑ t ∈ partners (slice I e u) P s,
      term r e u a (shiftsBox H) c (Icc 1 N) (mangoldtWeight f) (translate Φ 0 Z) b s t) -
        part r e u a (shiftsBox H) c N f Φ Z P I b‖ ≤
      X*K^2*(2*H)*(K^7/P₀) := by
  have hh := zero_lt_one.trans_le d.H_one
  have hK := d.control.pos
  have hp := d.positive
  have hx := d.control.Xpos
  have h : Block X K P₀ P r e u a (shiftsBox H) (translate Φ 0 Z) I b :=
    ⟨d.control,d.support,d.positive,d.upper,heX,hu,ha,hr,
      fun m => (weight_le_size Φ 0 Z m).trans d.cutoff⟩
  unfold part
  rw [← sum_filter_add_sum_filter_not (s := initial P) (fun s => s*a = 1),add_sub_cancel_right]
  by_cases hv : ∃ s ∈ initial P, s*a = 1
  · obtain ⟨s,hs,hh'⟩ := hv
    have hs₁ := Nat.eq_one_of_dvd_one (show s ∣ 1 from hh' ▸ dvd_mul_right s a)
    subst s
    rw [one_mul] at hh'
    subst a
    have he : (initial P).filter (fun s => s*1 = 1) = {1} := by
      ext i
      simp only [mem_filter,mul_one,mem_singleton,and_iff_right_iff_imp]
      exact fun he => he.symm ▸ hs
    rw [he,sum_singleton]
    apply (h.principal rfl c (Icc 1 N) _).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul d.total (box_card hh.le)
      (by positivity) (by positivity)) (by positivity)
  · rw [filter_eq_empty_iff.mpr (fun s hs hsa => hv ⟨s,hs,hsa⟩), sum_empty, norm_zero]
    positivity

theorem remove_principal (he : 0 < e) (heX : (e:ℝ) ≤ X)
    (hr : ShiftRange X r (shiftsBox H)) (c : Sign) :
    ‖expandCells r e (shiftsBox H) c (Icc 1 N) (mangoldtWeight f) (translate Φ 0 Z) I b -
      remainder H c N f Φ Z P I b e r‖ ≤ 2*X*K^11*H/P₀ := by
  have : NeZero e := ⟨he.ne'⟩
  have hd := d.control.small he heX
  have hl : ((locals e).card:ℝ) ≤ K := (Nat.cast_le.mpr (card_filter_le _ _)).trans hd
  have hh := zero_lt_one.trans_le d.H_one
  have hK := d.control.pos
  have hp := d.positive
  have hx := d.control.Xpos
  rw [expanded _ _ _ _ _ _ d.support,remainder,← sum_sub_distrib]
  let L := X*K^2*(2*H)*(K^7/P₀)
  apply le_trans (b := ∑ _u ∈ locals e, ∑ _a ∈ e.divisors, L)
  · apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro u hu
    rw [← sum_sub_distrib]
    exact (norm_sum_le _ _).trans (sum_le_sum (fun a ha => d.part_difference heX hu ha hr c))
  · rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    unfold L
    apply le_trans (b := K*(K*(X*K^2*(2*H)*(K^7/P₀)))) (by gcongr)
    exact le_of_eq (by ring)

end Data

end Exc

end Mixed

end
end PrimeVariance
