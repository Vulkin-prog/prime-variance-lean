module

public import PrimeVariance.DirectExceptional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two exponent inequalities in Section 9 -/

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

/-- The Ingham branch in the grand density estimate. -/
def ingham (β : ℝ) : ℝ := 3 * (1-β) / (2-β)

def sparsePower (v β : ℝ) : ℝ := β + (2*ingham β - 1/2)*v

def densePower (v β : ℝ) : ℝ := 2*β + (1+2*ingham β)*v

theorem ingham_range (hb : β ∈ Set.Icc (1/2:ℝ) 1) : ingham β ∈ Set.Icc (0:ℝ) 1 := by
  have hd : 0 < 2-β := by linarith [hb.2]
  unfold ingham
  exact ⟨div_nonneg (by linarith [hb.2]) hd.le, (div_le_iff₀ hd).mpr (by linarith [hb.1])⟩

theorem ingham_sparse (hβ : 2/3 ≤ β) (hb : β ≤ 1) : 2*ingham β ≤ 3/2 := by
  have hd : 0 < 2-β := by linarith
  unfold ingham
  rw [← mul_div_assoc,div_le_iff₀ hd]
  linarith

/-- Two detection lengths used after the hybrid large sieve. -/
theorem detection_balance (hb : β ≤ 1) :
    1 + (3/(4-2*β))*((2-4*β)/3) = ingham β ∧
    (3/(4-2*β))*(2-2*β) = ingham β := by
  have hd : 0 < 2-β := by linarith
  unfold ingham
  rw [show 4-2*β = 2*(2-β) by ring]
  constructor <;> field_simp
  ring

theorem ingham_diff (hx : x ≤ 1) (hy : y ≤ 1) :
    ingham x - ingham y = 3*(y-x)/((2-x)*(2-y)) := by
  have ha : 0 < 2-x := by linarith
  have hb : 0 < 2-y := by linarith
  unfold ingham
  field_simp
  ring

theorem ingham_anti (hxy : x ≤ y) (hy : y ≤ 1) : ingham y ≤ ingham x := by
  have ha : 0 < 2-x := by linarith
  have hb : 0 < 2-y := by linarith
  refine sub_nonneg.mp ?_
  rw [ingham_diff (hxy.trans hy) hy]
  exact div_nonneg (by linarith) (by positivity)

theorem sparse_gap (hv : 1/3 ≤ v) (hx : 2/3 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    sparsePower v y ≤ sparsePower v x - (y-x)/8 := by
  have ha : 0 < 2-x := by linarith
  have hb : 0 < 2-y := by linarith
  have h : 9/8 ≤ 6*v/((2-x)*(2-y)) := by
    rw [le_div_iff₀ (by positivity : 0 < (2-x)*(2-y))]
    nlinarith only [hv, mul_le_mul (by linarith : 2-x ≤ 4/3)
      (by linarith : 2-y ≤ 4/3) hb.le (by norm_num)]
  have he : (y-x) * (6*v/((2-x)*(2-y))) = 2*(ingham x-ingham y)*v := by
    rw [ingham_diff (hxy.trans hy) hy]
    ring
  unfold sparsePower
  linarith only [he,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hxy)]

/-- The factor of S ceases to be increasing at β = 10/11. -/
theorem reversed_gap (hc : 2*ingham β ≤ 1/2) (hb : β ≤ 1) :
    sparsePower (1/5) β ≤ 10/11 := by
  have hd : 0 < 2-β := by linarith
  have hl : 10/11 ≤ β := by
    unfold ingham at hc
    rw [← mul_div_assoc,div_le_iff₀ hd] at hc
    linarith
  unfold sparsePower ingham
  field_simp
  nlinarith only [sq_nonneg (β-10/11),hl]

theorem dense_gain (hv : v ≤ 2/5) (hxy : x ≤ y) (hy : y ≤ 4/5) :
    densePower v x + (y-x)/3 ≤ densePower v y := by
  have ha : 0 < 2-x := by linarith
  have hb : 0 < 2-y := by linarith
  have h : 6*v/((2-x)*(2-y)) ≤ 5/3 := by
    rw [div_le_iff₀ (by positivity : 0 < (2-x)*(2-y))]
    nlinarith only [hv, mul_le_mul (by linarith : 6/5 ≤ 2-x)
      (by linarith : 6/5 ≤ 2-y) (by norm_num) ha.le]
  have he : (y-x)*(6*v/((2-x)*(2-y))) = 2*(ingham x-ingham y)*v := by
    rw [ingham_diff (by linarith) (by linarith)]
    ring
  unfold densePower
  linarith only [he,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hxy)]

theorem join_powers (ht : TauEq v τ) :
    sparsePower v τ = 1 ∧ densePower v τ = 2 + exponent v τ := by
  have h : sparsePower v τ = 1 := by
    unfold sparsePower ingham
    rw [← mul_div_assoc,← mul_assoc,show (2:ℝ)*3=6 by norm_num]
    exact ht.2
  refine ⟨h,?_⟩
  unfold densePower exponent
  unfold sparsePower at h
  linarith

theorem dense_end (hl : 1/3 ≤ v) (hu : v ≤ 2/5) (ht : TauEq v τ)
    (hz : 0 ≤ η) (hb : β ≤ 1) (hs : β ≤ τ+η) :
    densePower v β ≤ 2 + exponent v τ + 2*η := by
  have he := (join_powers ht).2
  rcases le_total β τ with h|h
  · linarith only [dense_gain hu h ht.1.2,he,h,hz]
  unfold densePower at he ⊢
  linarith only [he,hs,mul_le_mul_of_nonneg_right (ingham_anti h hb) (by linarith : 0 ≤ v)]

theorem sparse_end (hl : 1/3 ≤ v) (ht : TauEq v τ)
    (hz : 0 ≤ η) (hb : β ≤ 1) (hs : τ+η ≤ β) :
    sparsePower v β ≤ 1 - η/8 := by
  linarith only [sparse_gap hl ht.1.1 (by linarith : τ ≤ β) hb,(join_powers ht).1,hs]

end
end PrimeVariance.DensityProof
