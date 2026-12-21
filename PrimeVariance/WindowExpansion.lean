module

public import PrimeVariance.WindowDecomposition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separating variables of a convolution, including empty and discarded products -/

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

def restricted (s : Finset ℕ) (f : ℕ → ℂ) : ArithmeticFunction ℝ →+ ℂ where
  toFun A := poly s (lift A) f
  map_zero' := by simp [poly,lift]
  map_add' A B := by simp [poly,lift,add_mul,sum_add_distrib]

theorem restricted_eq (s : Finset ℕ) (f : ℕ → ℂ) (A : ArithmeticFunction ℝ) :
    restricted s f A = ∑ n ∈ s, lift A n * f n := rfl

def firstSum (s : Finset ℕ) (F : Finset ι) (ω : ι → ℕ → ℂ) (A : ArithmeticFunction ℝ) :=
  ∑ r ∈ F, ‖restricted s (ω r) A‖

theorem first_zero (h : ∀ i ∈ s, A₀ i = 0) : firstSum s F ω A₀ = 0 := by
  refine sum_eq_zero fun i _ => ?_
  rw [restricted_eq,sum_eq_zero (fun j hj => by simp [lift,h j hj]),norm_zero]

theorem drop_large (hb : PartitionBounds H T K) (hs : Within s (H^5))
    (hg : ∀ p ∈ G₁, WindowPiece p H T K) (hl : H^5 < volume G₁) :
    firstSum s F ω (product G₁) = 0 := by
  have hh := bundle_valid (G:=G₁) hb.range.oneT hb.budget.control
    (fun p hp => (hg p hp).valid)
  exact first_zero (fun i hi => hh.below i ((hs i hi).2.trans_lt hl))

theorem restricted_conv {p : κ → Factor} (hs : Within s (H^5))
    (he : ∀ n : ℕ, 0 < n → (n:ℝ) ≤ H^5 → ∑ i ∈ G, (p i).fn n = A₀ n)
    (B₀ : ArithmeticFunction ℝ) (f : ℕ → ℂ) :
    restricted s f (A₀*B₀) = ∑ i ∈ G, restricted s f ((p i).fn*B₀) := by
  simp only [restricted_eq,lift,ArithmeticFunction.mul_apply]
  rw [sum_comm (s:=G)]
  refine sum_congr rfl fun n hn => ?_
  rw [← sum_mul,← Complex.ofReal_sum,sum_comm (s:=G)]
  congr 2
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hl,hu⟩ := hs n hn
  have hh := Nat.mem_divisorsAntidiagonal.mp hd
  rw [← sum_mul,he _ (Nat.pos_of_ne_zero (left_ne_zero_of_mul (hh.1 ▸ hl.ne' : d.1*d.2 ≠ 0)))
    ((Nat.cast_le.mpr (Nat.le_of_dvd hl ⟨_,hh.1.symm⟩)).trans hu)]

theorem first_conv {p : κ → Factor} (hs : Within s (H^5))
    (he : ∀ n : ℕ, 0 < n → (n:ℝ) ≤ H^5 → ∑ i ∈ G, (p i).fn n = A₀ n)
    (B₀ : ArithmeticFunction ℝ) :
    firstSum s F ω (A₀*B₀) ≤ ∑ i ∈ G, firstSum s F ω ((p i).fn*B₀) := by
  unfold firstSum
  rw [sum_comm (s:=G)]
  exact sum_le_sum fun r _ => by rw [restricted_conv hs he]; exact norm_sum_le _ _

theorem expand_list (hb : PartitionBounds H T K) (hs : Within s (H^5))
    (hc : 0 ≤ C) (h : ∀ G, ProductBox G H T K → firstSum s F ω (product G) ≤ C)
    (L : List (ArithmeticFunction ℝ)) (hl : ∀ A ∈ L, Expansion A H T K)
    (hg : ∀ p ∈ G₁, WindowPiece p H T K) (hd : degree G₁ + 3*L.length ≤ 30) :
    firstSum s F ω (L.prod * product G₁) ≤ (K^3)^L.length * C := by
  induction L generalizing G₁ with
  | nil =>
    simp only [List.length_nil,mul_zero,add_zero] at hd
    rw [List.prod_nil,one_mul,List.length_nil,pow_zero,one_mul]
    rcases le_or_gt (volume G₁) (H^5) with hv|hv
    · exact h G₁ ⟨hg,hd,hv⟩
    · exact le_trans (drop_large hb hs hg hv).le hc
  | cons A L ih =>
    obtain ⟨κ,G,p,hc',hp,he⟩ := hl A (by simp)
    rw [List.prod_cons,mul_assoc,List.length_cons,pow_succ',mul_assoc]
    refine (first_conv hs he _).trans ?_
    calc
      _ ≤ ∑ _ ∈ G, (K^3)^L.length * C := by
        refine sum_le_sum fun i hi => ?_
        rw [mul_left_comm]
        refine ih (G₁:=p i::G₁) (fun _ hm => hl _ (.tail _ hm)) ?_ ?_
        · intro q hq
          rcases List.mem_cons.mp hq with rfl|hq
          · exact hp i hi
          · exact hg _ hq
        · rw [degree_cons]
          rw [List.length_cons] at hd
          have := (hp i hi).small
          omega
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        have := hb.budget.pos
        exact mul_le_mul_of_nonneg_right hc' (by positivity)

end Height


end
end PrimeVariance
