module

public import ProofNotes.IntervalSupport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact polynomial and coefficient mass for one sign -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.IntervalPair
@[expose] public section

open Mixed Vaughan Sift Height
open scoped Moebius SchwartzMap FourierTransform
variable {ι κ : Type*} {F : Finset ι} {G₀ : Finset κ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G V W₀ E Δ z x y u v δ ε θ ν : ℝ}
variable {q a d e i j k l m n p r t₀ u₀ h₀ J : ℕ} {s I : Finset ℕ}
variable {f b : ℕ → ℂ} {F₀ : ℝ → ℂ} {Φ W : 𝓢(ℝ,ℂ)} {c σ : Sign}
variable {ω : ι → ℕ → ℂ} {w : ι → ℝ} {a₁ a₂ a₃ : ι → ℂ}
variable {G₁ G₂ G₃ : List Factor} {p₁ p₂ p₃ : Factor}
variable {A₀ B₀ C₀ : ArithmeticFunction ℝ}
open Smooth Paired Exc Translate
variable {χ : DC q} {t₁ o N₀ s₀ l₀ v₀ p₀ : ℕ} {k₀ : ℤ} {φ ψ : ℝ → ℂ}
variable {η ξ ρ α β γ : ℝ}

def sampled (W : 𝓢(ℝ,ℂ)) (H : ℝ) (i : ℕ) := W (i/H)

theorem sample_poly (hc : Compact W) (hH : 0 < H) (f : ℕ → ℂ) :
    positive W H f = poly (initial (4*H)) (sampled W H) f := by
  unfold positive poly initial
  rw [← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  rw [tsum_eq_sum (s:=range ⌊4*H⌋₊)]
  · exact sum_congr rfl fun i _ => by
      simp only [Paired.sample,sampled,add_comm 1 i,Nat.cast_add,Nat.cast_one,mul_comm]
  · intro i hi
    have hh := (Nat.floor_lt (by positivity : 0 ≤ 4*H)).mp
      (show ⌊4*H⌋₊ < i+1 from by rw [mem_range] at hi; omega)
    rw [Nat.cast_add,Nat.cast_one] at hh
    rw [Paired.sample,hc _ ((lt_div_iff₀ hH).mpr hh |>.trans_le (le_abs_self _)),mul_zero]

theorem short_support_card (hs : ∀ i ∈ s, ∀ j ∈ s, (i:ℝ)-j ≤ 4*Y) (hy : 1 ≤ Y) :
    (s.card:ℝ) ≤ 5*Y := by
  rcases s.eq_empty_or_nonempty with rfl|hn
  · simp; linarith
  let m := s.min' hn
  have hh : s ⊆ Icc m (m+⌊4*Y⌋₊) := by
    intro i hi
    have hl := s.min'_le i hi
    have ht := hs i hi m (s.min'_mem hn)
    have hu : i-m ≤ ⌊4*Y⌋₊ := Nat.le_floor (by rwa [Nat.cast_sub hl])
    exact mem_Icc.mpr ⟨hl,by omega⟩
  have hu := card_le_card hh
  rw [Nat.card_Icc,show m+⌊4*Y⌋₊+1-m = ⌊4*Y⌋₊+1 by omega] at hu
  refine (Nat.cast_le (α:=ℝ) |>.mpr hu).trans ?_
  rw [Nat.cast_add,Nat.cast_one]
  linarith [Nat.floor_le (show 0 ≤ 4*Y by linarith)]

theorem short_mass (hc : Compact W) (hw : GridVariation W A) (hl : Concentrated W u)
    (hH : 0 < H) (hy : 1 ≤ Y) (hu : H*u ≤ Y) :
    mass (initial (4*H)) (sampled W H) ≤ 5*Y*A^2 := by
  let s := (initial (4*H)).filter fun i => sampled W H i ≠ 0
  have hh : (s.card:ℝ) ≤ 5*Y := by
    refine short_support_card (fun i hi j hj => ?_) hy
    have ht := hl _ _ (show W (i/H) ≠ 0 from (mem_filter.mp hi).2)
      (show W (j/H) ≠ 0 from (mem_filter.mp hj).2)
    rw [← sub_div] at ht
    exact ((div_le_iff₀ hH).mp ht).trans (by linarith)
  calc
    _ = ∑ n ∈ s, ‖sampled W H n‖^2 := by
      symm
      exact sum_subset (filter_subset _ _) fun n hn hn' => by
        have hz : sampled W H n = 0 := by
          by_contra ht
          exact hn' (mem_filter.mpr ⟨hn,ht⟩)
        simp [hz]
    _ ≤ ∑ _n ∈ s, A^2 := sum_le_sum fun _ _ =>
      pow_le_pow_left₀ (norm_nonneg _) (uniform_grid hc hw _) 2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)

end
end PrimeVariance.IntervalPair
