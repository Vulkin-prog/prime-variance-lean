module

public import PrimeVariance.WindowPartition
public import PrimeVariance.DyadicFactors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Elementary variables in the convolution expansion -/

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

def weightedSlice (γ : ℝ → ℝ) (N β₀ : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else β₀ * γ (n/N), by simp⟩

def smoothFactor (γ : ℝ → ℝ) (N β₀ : ℝ) : Factor :=
  ⟨weightedSlice γ N β₀,max 1 (N/2),2⟩

theorem weighted_apply (γ : ℝ → ℝ) (N β₀ : ℝ) (hn : 0 < n) :
    (smoothFactor γ N β₀).fn n = β₀ * γ (n/N) := ite_eq_right hn.ne'

theorem weighted_eq (hnw : Narrow (scalarFun γ)) (N β₀ : ℝ) (i : ℕ) :
    lift (smoothFactor γ N β₀).fn i = β₀ * evaluation (scalarFun γ) N i := by
  by_cases hi : i = 0
  · have hh : scalarFun γ 0 = 0 := by
      by_contra h
      have := (hnw.loc h).1
      norm_num at this
    simp [hi,lift,evaluation,hh]
  simp [lift,weighted_apply _ _ _ (Nat.pos_of_ne_zero hi),evaluation,scalarFun]

theorem smooth_piece (hnw : Narrow (scalarFun γ)) (hf : Profile (scalarFun γ) K)
    (hn : 1 ≤ N) (hu : |β₀| ≤ K) : WindowPiece (smoothFactor γ N β₀) H T K := by
  have hn' := zero_lt_one.trans_le hn
  have hk := hf.basic.nn
  have he (i : ℕ) (hi : (smoothFactor γ N β₀).fn i ≠ 0) :
      0 < i ∧ N/2 ≤ (i:ℝ) ∧ (i:ℝ) ≤ 2*N := by
    have hi' : 0 < i := Nat.pos_of_ne_zero (fun he => hi (by simp [he]))
    rw [weighted_apply _ _ _ hi'] at hi
    have hy : scalarFun γ (i/N) ≠ 0 := by simpa [scalarFun] using right_ne_zero_of_mul hi
    obtain ⟨hl,hh⟩ := hnw.loc hy
    rw [lt_div_iff₀ hn'] at hl
    exact ⟨hi',by linarith,((div_lt_iff₀ hn').mp hh).le⟩
  have hl : N ≤ 2*(smoothFactor γ N β₀).scale := by
    change N ≤ 2*max 1 (N/2)
    linarith [le_max_right (1:ℝ) (N/2)]
  refine ⟨⟨le_max_left _ _,?_,?_,?_⟩,le_rfl,fun _ =>
    ⟨scalarFun γ,N,(β₀:ℂ),hnw,hf,hn,hl,by simpa using hu,weighted_eq hnw N β₀⟩⟩
  · intro i hi
    by_contra h
    obtain ⟨hp,hl',_⟩ := he i h
    exact hi.not_ge (max_le (by exact_mod_cast hp) hl')
  · intro i hi
    by_contra h
    have hu' := (he i h).2.2
    change 2^2*(smoothFactor γ N β₀).scale < (i:ℝ) at hi
    linarith
  · intro i hi _
    by_cases h : (smoothFactor γ N β₀).fn i = 0
    · rw [h,abs_zero]; positivity
    obtain ⟨hp,hl',hh⟩ := he i h
    have hc := hf.bounded hn' i ((pieces_mem hn').mpr ⟨hp,hh,hl'⟩)
    simp only [evaluation,scalarFun,Complex.norm_real,Real.norm_eq_abs] at hc
    rw [weighted_apply _ _ _ hi,abs_mul]
    exact (mul_le_mul hu hc (abs_nonneg _) hk).trans_eq (sq K).symm

def Expansion (A : ArithmeticFunction ℝ) (H T K : ℝ) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (p : ι → Factor), (s.card:ℝ) ≤ K^3 ∧
    (∀ i ∈ s, WindowPiece (p i) H T K) ∧
    ∀ n : ℕ, 0 < n → (n:ℝ) ≤ H^5 → ∑ i ∈ s, (p i).fn n = A n

structure PartitionBounds (H T K : ℝ) : Prop where
  range : WindowRange H T
  budget : Budget (T^16) K
  base : Profile (scalarFun sliceWeight) K
  logs : Profile (scalarFun logSlice) K

namespace PartitionBounds
variable (h : PartitionBounds H T K)
include h

theorem depth_upper (hu : Y ≤ T) : (depth Y : ℝ)+1 ≤ K^2 := by
  have he : Y ≤ T^16 := hu.trans (le_self_pow₀ h.range.oneT (by decide))
  have hl : depth Y ≤ depth (T^16) :=
    Nat.succ_le_succ (Nat.log_mono_right (Nat.floor_mono he))
  exact le_trans (add_le_add_left (Nat.cast_le.mpr hl) _) h.budget.depth_max

theorem scale (hi : i ∈ Finset.range (depth (H^5)+1)) : 1 ≤ (2:ℝ)^i ∧ (2:ℝ)^i ≤ T := by
  have hu := two_depth (one_le_pow₀ h.range.one (n:=5))
  exact ⟨one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2),
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.lt_succ_iff.mp
      (mem_range.mp hi))).trans (hu.trans (by
        simpa using h.range.expand (j:=1) (by decide) (le_refl (H^5))))⟩

end PartitionBounds

end Height


end
end PrimeVariance
