module

public import ProofNotes.SliceWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absolute savings for all high slices at one conductor factor -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.DensityProof
@[expose] public section

open Mixed Exc Vaughan Sift
open scoped Moebius SchwartzMap FourierTransform
variable {X Q K S T A B D M R W₀ P P₀ L H z x y u v τ β η δ ε θ ν : ℝ}
variable {s I U : Finset ℕ} {a d e i j k l m n q r t₀ u₀ h₀ : ℕ}
variable {f b : ℕ → ℂ} {F₀ : ℝ → ℂ} {Φ : 𝓢(ℝ,ℂ)}

/-- Embed a single band in the family of all conductors up to 2Sa. -/
theorem one_factor_mass {D : ℕ → ℝ} (hd : ∀ m, 0 ≤ D m)
    (hs : Band s S a e) (ha : 0 < a) :
    ∑ i ∈ s, D (i*a) ≤ ∑ m ∈ initial (2*S*a), D m := by
  have hp := zero_lt_one.trans_le hs.lower
  refine le_trans (b := ∑ m ∈ s.image (fun i => i*a), D m)
    (sum_image (f := D) (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right ha h)).symm.le
    (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hd _))
  intro m hm
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
  have hi' := Nat.cast_pos.mp (hp.trans_le (hs.bounds _ hi).1)
  exact (mem_initial (by positivity) _).mpr ⟨mul_pos hi' ha, by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (hs.bounds _ hi).2 (by positivity)⟩

section
variable (h : Parameters X K P v τ z)
include h

theorem Parameters.single_level (hb : β ∈ Set.Icc (1/2:ℝ) 1) (hβ : τ+384*z ≤ β)
    (hs : X^((1:ℝ)/5) ≤ S) (hu : S ≤ P) (ha : 0 < a) (he : a ≤ e) :
    K*X^β*(2*S*a)^(2*ingham β) ≤
      K * 4 * (X/K^48 * √S) * (e*√(e:ℝ)) := by
  have hx := h.pos
  have hk := h.kpos
  have hr := ingham_sparse (by linarith [h.root.1.1,h.positive] : 2/3 ≤ β) hb.2
  have hp : 0 < S := (by positivity : 0 < X^((1:ℝ)/5)).trans_le hs
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have h₁ : (a:ℝ)^(2*ingham β) ≤ e*√(e:ℝ) := by
    refine (Real.rpow_le_rpow_of_exponent_le ha' hr).trans ?_
    have he' : (a:ℝ) ≤ e := Nat.cast_le.mpr he
    refine (Real.rpow_le_rpow (by positivity) he' (by norm_num : (0:ℝ) ≤ 3/2)).trans_eq ?_
    rw [show (3:ℝ)/2=1+1/2 by norm_num,Real.rpow_add (by linarith : 0 < (e:ℝ)),
      Real.rpow_one,Real.sqrt_eq_rpow]
  have h₂ : (2:ℝ)^(2*ingham β) ≤ 4 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by push_cast; linarith : 2*ingham β ≤ (↑(2:ℕ) : ℝ))).trans_eq ?_
    rw [Real.rpow_natCast]
    norm_num
  rw [Real.mul_rpow (by positivity : 0 ≤ 2*S) (by positivity),
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp.le]
  calc
    _ = K * (2:ℝ)^(2*ingham β) * (X^β * S^(2*ingham β)) * (a:ℝ)^(2*ingham β) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h₂ hk.le)
      (h.sparse_scale hb.2 hβ hs hu) (by positivity) (by positivity)) h₁
      (by positivity) (by positivity)

end

section

variable (c : Slices X K)

open Slices

theorem Slices.sparse (h : Parameters X K P v τ z) (hs : Band s S a e) (hS : X^((1:ℝ)/5) ≤ S)
    (hu : S ≤ P) (ha : 0 < a) (he : 0 < e) (he' : (e:ℝ) ≤ 2*X) :
    ∑ i ∈ s, ∑ χ ∈ primitive (i*a), c.high (τ+384*z) (i*a) χ ≤
      (2*X)*√S*e*√(e:ℝ)/K^40 := by
  have hx := h.pos
  have hk := h.kpos
  have hp := zero_lt_one.trans_le hs.lower
  have hae := Nat.le_of_dvd he hs.divides
  have h₁ : 2 ≤ 2*S*a := by
    exact (by linarith [hs.lower] : 2 ≤ 2*S).trans
      (le_mul_of_one_le_right (by positivity) (by exact_mod_cast ha))
  have h₂ : 2*S*a ≤ 4*X^2 := by
    have hu' := mul_le_mul ((mul_le_mul_of_nonneg_left hu
      (by norm_num : (0:ℝ) ≤ 2)).trans h.half) ((Nat.cast_le.mpr hae).trans he')
      (by positivity) hx.le
    nlinarith
  let L := K * 4 * (X/K^48 * √S) * (e*√(e:ℝ))
  have hn : 0 ≤ L := by unfold L; positivity
  let F := c.levels.filter fun β => τ+384*z < β
  have hh (β : ℝ) (hβ : β ∈ F) :
      ∑ i ∈ s, ∑ χ ∈ primitive (i*a), c.cost β (i*a) χ ≤ L := by
    obtain ⟨hl,hr⟩ := mem_filter.mp hβ
    have hd (m : ℕ) : 0 ≤ ∑ χ ∈ primitive m, c.cost β m χ :=
      sum_nonneg fun χ _ => c.nn β hl m χ
    exact (one_factor_mass hd hs ha).trans ((c.mass β hl h₁ h₂).trans
      (h.single_level (c.range β hl) hr.le hS hu ha hae))
  have hi (i : ℕ) : (∑ χ ∈ primitive (i*a), c.high (τ+384*z) (i*a) χ) =
      ∑ β ∈ F, ∑ χ ∈ primitive (i*a), c.cost β (i*a) χ := sum_comm
  simp_rw [hi]
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ L hh).trans ?_
  rw [nsmul_eq_mul]
  have hc : (F.card:ℝ) ≤ K := (Nat.cast_le.mpr (card_filter_le _ _)).trans c.size
  refine (mul_le_mul_of_nonneg_right hc hn).trans ?_
  have h₃ : 2 ≤ K^6 :=
    (by linarith [h.big] : 2 ≤ K).trans (le_self_pow₀ h.control.one (by decide))
  unfold L
  calc
    _ = (2*X)*√S*e*√(e:ℝ)/K^40 * (2/K^6) := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr h₃)

end
end
end PrimeVariance.DensityProof
