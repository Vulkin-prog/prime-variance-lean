module

public import ProofNotes.IntervalRegroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Combining three second moments at one frequency scale -/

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

/-- The factor E may grow linearly with the frequency scale.
The remaining two length parameters are independent of frequency. -/
structure HeightCost (F : Finset ι) (ω : ι → ℕ → ℂ) (D H T K : ℝ) (J : ℕ)
    (V W₀ E : ℝ) : Prop extends AtHeight F ω D H T K J where
  cap : Capacity (H^5) V W₀
  level_bound : (J:ℝ)*D ≤ V^2*E
  extra : 1 ≤ E

def momentCost (K B E M : ℝ) (n : ℕ) := K^n*(B*E*M)

def atPoly (T : ℝ) (ω : ι → ℕ → ℂ) (G₁ : List Factor) (r : ℤ × ι) : ℂ :=
  complete T (Sift.product G₁) (film ω r)

section
variable (h : HeightCost F ω D H T K J V W₀ E)
include h

theorem HeightCost.k_one : 1 ≤ K := h.fam.budget.one

theorem HeightCost.bounds (hb : V^2 ≤ B) (hm : 0 ≤ M) (hu : M ≤ B) (n : ℕ) :
    K^n * (((J:ℝ)*D+M)*M) ≤ momentCost K B E M (n+1) := by
  have he := zero_lt_one.trans_le h.extra
  have hb₀ := (sq_nonneg _).trans hb
  have hk := h.fam.budget.pos
  have hj := h.level_bound.trans (mul_le_mul_of_nonneg_right hb he.le)
  have hl := hu.trans (le_mul_of_one_le_right hb₀ h.extra)
  have hv : (J:ℝ)*D+M ≤ K*(B*E) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (show 2 ≤ K by linarith [h.fam.budget.large])
      (by positivity : 0 ≤ B*E))
    linarith only [hj,hl]
  unfold momentCost
  rw [pow_succ,mul_assoc (K^n),← mul_assoc K]
  gcongr

theorem HeightCost.second_cost (hg : ProductBox G₁ H T K) (hb : V^2 ≤ B) (hu : volume G₁ ≤ B) :
    ∑ r ∈ heights J ×ˢ F, ‖atPoly T ω G₁ r‖^2 ≤ momentCost K B E (volume G₁) 73 :=
  (h.toAtHeight.second hg).trans (h.bounds hb hg.pos.le hu _)

theorem HeightCost.fourth_cost (hg : ProductBox G₁ H T K) (hv : volume G₁ ≤ V) :
    ∑ r ∈ heights J ×ˢ F, ‖atPoly T ω G₁ r ^ 2‖^2 ≤
      momentCost K (V^2) E (volume G₁ ^ 2) 145 := by
  simp_rw [norm_pow,← pow_mul]
  exact (h.toAtHeight.fourth hg).trans
    (h.bounds le_rfl (sq_nonneg _) (pow_le_pow_left₀ hg.pos.le hv _) _)

theorem HeightCost.long_cost (hg : ProductBox [p₁] H T K) (hp : H < p₁.scale) :
    ∑ r ∈ heights J ×ˢ F, ‖atPoly T ω [p₁] r ^ 2‖^2 ≤
      momentCost K (V^2) E (volume [p₁] ^ 2) 145 := by
  have he := zero_lt_one.trans_le h.extra
  have hk := h.fam.budget.pos
  have hd := h.positive
  simp only [atPoly,Sift.product,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    volume,norm_pow,← pow_mul]
  refine (h.toAtHeight.smooth_fourth hg hp).trans ?_
  unfold momentCost
  exact mul_le_mul (pow_le_pow_right₀ h.k_one (by decide))
    (mul_le_mul_of_nonneg_right h.level_bound (sq_nonneg _)) (by positivity) (by positivity)

theorem HeightCost.combined (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (ht : x*y*z ≤ (H^5)^2) (hu : A*B*C ≤ (H^5)^2*W₀)
    (n : ℕ) (hn : n ≤ 145) :
    momentCost K A E x n * momentCost K B E y 73 * momentCost K C E z 73 ≤
      K^291*(H^5)^4*W₀*E^3 := by
  have he := zero_lt_one.trans_le h.extra
  have hk := h.fam.budget.pos
  have hw := zero_lt_one.trans_le h.cap.one
  calc
    _ = K^n*K^146*E^3*(x*y*z)*(A*B*C) := by unfold momentCost; ring
    _ ≤ K^n*K^146*E^3*(H^5)^2*((H^5)^2*W₀) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity)) hu
        (by positivity) (by positivity)
    _ ≤ K^145*K^146*E^3*(H^5)^2*((H^5)^2*W₀) := by
      have := h.k_one
      gcongr
    _ = _ := by ring

theorem HeightCost.two_products (hg : ProductBox (G₁++G₂) H T K)
    (ht : ∑ r ∈ heights J ×ˢ F, ‖atPoly T ω G₁ r ^ 2‖^2 ≤
      momentCost K (V^2) E (volume G₁ ^ 2) 145)
    (hs : volume G₂ ≤ V^2) :
    FourthDual (heights J ×ˢ F) (atPoly T ω (G₁++G₂)) (K^291*(H^5)^4*W₀*E^3) := by
  have hh := h.second_cost hg.right le_rfl hs
  have hu := hg.vol
  rw [volume_append] at hu
  have he := pow_le_pow_left₀ (mul_nonneg hg.left.pos.le hg.right.pos.le) hu 2
  refine (three_tests ?_ ht hh hh).mono (h.combined (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
    (by linarith only [he]) (le_trans (le_of_eq (by ring)) h.cap.flat) _ le_rfl)
  intro r _
  unfold atPoly
  rw [hg.multiply h.range h.fam.budget (h.fam.sieve.film_mul r),norm_mul,norm_pow]
  ring

theorem HeightCost.max_cost (hg : ProductBox (G₁++G₂) H T K) :
    ∑ r ∈ heights J ×ˢ F, ‖atPoly T ω (G₁++G₂) r‖^2 ≤
      momentCost K (max (V^2) (volume G₁*volume G₂)) E (volume G₁*volume G₂) 73 := by
  rw [← volume_append]
  exact h.second_cost hg (le_max_left _ _) (le_max_right _ _)
end

end
end PrimeVariance.IntervalPair
