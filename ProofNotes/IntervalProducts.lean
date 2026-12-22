module

public import ProofNotes.IntervalMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Apply the translated large sieve to the support of a square -/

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

/-- Diameter of the product set. The factors need not start at one. -/
theorem product_diameter (hs : Within s M) (hu : 0 ≤ U)
    (ht : ∀ i ∈ s, ∀ j ∈ s, (i:ℝ)-j ≤ U) :
    ∀ x ∈ Product.support s s, ∀ y ∈ Product.support s s, (x:ℝ)-y ≤ 2*M*U := by
  intro x hx y hy
  obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨⟨c,d⟩,hq,rfl⟩ := mem_image.mp hy
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  obtain ⟨hc,hd⟩ := mem_product.mp hq
  change ((a*b:ℕ):ℝ)-((c*d:ℕ):ℝ) ≤ _
  rw [Nat.cast_mul,Nat.cast_mul]
  have h₁ := (mul_le_mul_of_nonneg_right (ht a ha c hc) (Nat.cast_nonneg b : (0:ℝ) ≤ b)).trans
    (mul_le_mul_of_nonneg_left (hs b hb).2 hu)
  have h₂ := (mul_le_mul_of_nonneg_left (ht b hb d hd) (Nat.cast_nonneg c : (0:ℝ) ≤ c)).trans
    (mul_le_mul_of_nonneg_right (hs c hc).2 hu)
  linarith only [h₁,h₂]

theorem local_diameter (hs : LocalSieve F ω D) (hl : 1 ≤ L)
    (ht : ∀ i ∈ s, ∀ j ∈ s, (i:ℝ)-j ≤ L) (f : ℕ → ℂ) :
    ∑ i ∈ F, ‖poly s f (ω i)‖^2 ≤ (28*L+16*D)*mass s f := by
  rcases s.eq_empty_or_nonempty with rfl|hn
  · simp [poly,mass]
  have hu (i : ℕ) (hi : i ∈ s) : s.min' hn ≤ i ∧ (i:ℝ) ≤ (s.min' hn:ℝ)+L :=
    ⟨s.min'_le i hi,by linarith only [ht i hi _ (s.min'_mem hn)]⟩
  exact hs.bound hl hu f

/-- A character sum supported in a sparse portion of [1,4H] costs
D + H^2 u in the fourth moment, with u the relative width. -/
theorem local_fourth (hs : LocalSieve F ω D) (hb : Budget B K)
    (ht : Within s (4*H)) (hu : 0 ≤ u) (hh : 0 ≤ H)
    (hd : ∀ i ∈ s, ∀ j ∈ s, (i:ℝ)-j ≤ 4*u*H) (hB : (4*H)^2 ≤ B) (f : ℕ → ℂ) :
    ∑ i ∈ F, ‖poly s f (ω i)‖^4 ≤ K^2*(D+H^2*u)*(mass s f)^2 := by
  have hk := hb.pos
  have h₁ := hs.one
  have h₂ := zero_lt_one.trans_le h₁
  have he (r : ι) : ‖poly s f (ω r)‖^4 =
      ‖poly (Product.support s s) (Product.coeff s s f f) (ω r)‖^2 := by
    rw [← Product.eval s s f f _ (hs.mul r),norm_mul]
    ring
  simp_rw [he]
  have hp := product_diameter ht (by positivity) hd
  have hv := local_diameter hs (s:=Product.support s s)
    (h₁.trans (le_add_of_nonneg_right (by positivity : 0 ≤ 2*(4*H)*(4*u*H))))
    (fun i hi j hj => (hp i hi j hj).trans (le_add_of_nonneg_left h₂.le)) (Product.coeff s s f f)
  rw [sq] at hB
  have hq := Product.mass_coeff ht ht f f K (fun _ hz h => hb.control.small hz (h.trans hB))
  have hr : 28*(D+2*(4*H)*(4*u*H))+16*D ≤ K*(D+H^2*u) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb.large
      (by positivity : 0 ≤ D+H^2*u))
    linarith only [h₂,show 0 ≤ H^2*u by positivity]
  exact hv.trans ((mul_le_mul hr hq (mass_nonneg _ _) (by positivity)).trans_eq (by ring))

end
end PrimeVariance.IntervalPair
