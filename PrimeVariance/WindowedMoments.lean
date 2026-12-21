module

public import PrimeVariance.WindowHeathBrown
public import PrimeVariance.IntervalModes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recombining the height ranges with the interval multiplier -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Height

open Mixed
open scoped Real SchwartzMap FourierTransform Topology

variable {ι κ : Type*} {F : Finset ι} {G : Finset κ} {s t u v I : Finset ℕ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G₀ V δ ε η ξ θ β a₀ b₀ x y z : ℝ}
variable {d q r e a n m j k p i l o J b₁ b₂ l₁ l₂ r₁ r₂ : ℕ} {χ : DC q} {σ c : Sign}
variable {f g b : ℕ → ℂ} {ω : ι → ℕ → ℂ} {w : ι → ℝ} {Λ₀ : ℕ → ℝ}
variable {W Φ : 𝓢(ℝ, ℂ)} {φ ψ : ℝ → ℂ}
variable {A₀ B₀ C₀ D₀ : ArithmeticFunction ℝ}
variable {E Δ : ℝ} {v₁ τ ρ ν ℓ₀ α : ℝ} {w₁ w₂ : ι → ℂ}
variable {W₀ : ℝ} {a₁ a₂ a₃ : ι → ℂ} {t₀ i₀ j₀ : ℤ}

open Vaughan
open Sift (Factor degree volume product bundle product_cons volume_cons degree_cons volume_one bundle_valid)

variable {p₁ p₂ p₃ p₄ : Factor} {G₁ G₂ G₃ G₄ L₀ L₁ L₂ : List Factor}

variable {γ : ℝ → ℝ} {β₀ : ℝ}

def intervalTerm (H D u : ℝ) := D*√(H^5) + 2*√(u*D)*H^4 + u*H^5

theorem interval_pos (hh : 1 ≤ H) (hd : 0 ≤ D) (hu : 0 ≤ U) : D ≤ intervalTerm H D U := by
  have hp := zero_lt_one.trans_le hh
  have he : 1 ≤ √(H^5) := Real.one_le_sqrt.mpr (one_le_pow₀ hh)
  unfold intervalTerm
  exact ((le_mul_of_one_le_right hd he).trans (le_add_of_nonneg_right (by positivity))).trans
    (le_add_of_nonneg_right (by positivity))

theorem cost_scale (hh : 0 ≤ H) (hd : 0 ≤ D) (hu : 0 ≤ U) (hy : 0 < Y) :
    min U (1/Y) * boxTerm H (Y*D) ≤ intervalTerm H D U := by
  let v := min U (1/Y)
  have hv : 0 ≤ v := le_min hu (by positivity)
  have hvu : v ≤ U := min_le_left _ _
  have hvy : v*Y ≤ 1 := (le_div_iff₀ hy).mp (min_le_right _ _)
  have h₁ : v*(Y*D) ≤ D := by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hd hvy
  have h₂ : v*√(Y*D) ≤ √(U*D) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt (by positivity),sq,mul_assoc]
    exact mul_le_mul hvu h₁ (by positivity) hu
  calc
    _ = v*(Y*D)*√(H^5) + 2*(v*√(Y*D))*H^4 + v*H^5 := by unfold boxTerm v; ring
    _ ≤ _ := by unfold intervalTerm; gcongr

structure HybridData (F : Finset ι) (ω : ι → ℕ → ℂ) (D X H T K : ℝ) (l : ℕ) : Prop where
  parts : PartitionBounds H T K
  family : FamilyBounds F ω D (T^16) K
  root : H^5 = 2*X
  base : 1 ≤ X
  lower : (2*X)^10 ≤ l
  upper : ((l+1:ℕ):ℝ) ≤ T^16
  room : (32*((2*(l+1):ℕ):ℝ)*D^2)^2 ≤ T^16

namespace HybridData
variable (h : HybridData F ω D X H T K l)
include h

theorem pos : 0 < X := zero_lt_one.trans_le h.base
theorem dpos : 0 < D := zero_lt_one.trans_le h.family.sieve.one
theorem lower' : X ≤ (l:ℝ) := by
  have := h.base
  exact le_trans (by linarith : X ≤ 2*X)
    ((le_self_pow₀ (by linarith) (by decide : 10 ≠ 0)).trans h.lower)
theorem lpos : 0 < l := Nat.cast_pos.mp (h.pos.trans_le h.lower')

theorem height (hj : 0 < J) (hJ : J ≤ 2*(l+1)) : AtHeight F ω D H T K J :=
  ⟨h.parts.range,h.family,hj,le_trans (by gcongr) h.room⟩

theorem index_lt (ht : t₀ ∈ heights l) : octave t₀ ∈ range (depth (T^16)) := by
  have hh := (mem_heights _ _).mp ht
  rw [← Int.natCast_natAbs] at hh
  have hl : t₀.natAbs + 1 ≤ l+1 := by omega
  exact depth_index (within_initial (T^16)) ((mem_initial (by positivity) _).mpr
    ⟨by omega,(Nat.cast_le.mpr hl).trans h.upper⟩)

theorem term (hz : 0 ≤ Z) : D ≤ intervalTerm H D (Z/X) :=
  interval_pos h.parts.range.one h.dpos.le (div_nonneg hz h.pos.le)

theorem octave_sum (hs : Prefix X Z p) (hg : ProductBox G₁ H T K) (i : ℕ) :
    (∑ t ∈ heights l with octave t = i, ‖prefixCoeff X p l t‖ *
      ∑ r ∈ F, ‖complete T (product G₁) (film ω (t,r))‖) ≤
      K^145 * intervalTerm H D (Z/X) := by
  let s := (heights l).filter (fun t => octave t = i)
  have hb := h.parts.budget
  have hk := hb.pos
  have hd := h.dpos
  have hx := h.pos
  have hz := hs.zpos
  have h₀ := hd.trans_le (h.term hz.le)
  by_cases hn : s.Nonempty
  · obtain ⟨t,ht⟩ := hn
    obtain ⟨ht',he⟩ := mem_filter.mp ht
    have hu : cap i ≤ 2*(l+1) := he ▸ octave_upper ht'
    have hw := (h.height (cap_pos _) hu).box hg
    rw [sum_product] at hw
    have hv : s ⊆ heights (cap i) := by
      intro t ht
      rw [← (mem_filter.mp ht).2]
      exact octave_mem t
    let v := 8*min (Z/X) (1/(cap i:ℝ))
    have hj := cap_pos i
    have hv' : 0 ≤ v := by unfold v; positivity
    calc
      _ ≤ ∑ t ∈ s, v * ∑ r ∈ F, ‖complete T (product G₁) (film ω (t,r))‖ := by
        exact sum_le_sum fun t ht => mul_le_mul_of_nonneg_right
          (octave_estimate hs h.lower' (mem_filter.mp ht).1 (mem_filter.mp ht).2)
          (sum_nonneg fun _ _ => norm_nonneg _)
      _ ≤ v*(K^144*boxTerm H (cap i*D)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hv
          (fun _ _ _ => sum_nonneg fun _ _ => norm_nonneg _)).trans hw) hv'
      _ = 8*(K^144*(min (Z/X) (1/(cap i:ℝ))*boxTerm H (cap i*D))) := by unfold v; ring
      _ ≤ 8*(K^144*intervalTerm H D (Z/X)) := by
        have hh := cost_scale h.parts.range.pos.le hd.le (div_pos hz hx).le (Nat.cast_pos.mpr hj)
        gcongr
      _ ≤ _ := hb.inflate_mul (by norm_num) (by decide) h₀.le
  · rw [show (heights l).filter (fun t => octave t = i) = ∅ from not_nonempty_iff_eq_empty.mp hn,
      sum_empty]
    positivity

end HybridData

end Height


end
end PrimeVariance
