module

public import PrimeVariance.HybridFamily
public import PrimeVariance.Regroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Convolution and localization of complete products -/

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


def complete (T : ℝ) (A : ArithmeticFunction ℝ) (f : ℕ → ℂ) :=
  poly (initial T) (lift A) f

theorem floor_init (T : ℝ) : initial (⌊T⌋₊:ℝ) = initial T := by simp [initial]

theorem complete_mul (ht : 0 ≤ T) (ha : Short A₀ M) (hb : Short B₀ N)
    (hu : M*N ≤ T) (hω : ∀ i j, f (i*j) = f i * f j) :
    complete T (A₀*B₀) f = complete T A₀ f * complete T B₀ f := by
  have he := congrFun (conv_eq A₀ B₀ (fun _ : Unit => f) ⌊T⌋₊) ()
  simp only [twistAt,floor_init,boxSum,cut,hyperbola,tensor] at he
  unfold complete poly
  rw [he,sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  split
  · rw [hω]
    ring
  next h =>
    by_cases hm : A₀ m = 0
    · simp [lift,hm]
    by_cases hn : B₀ n = 0
    · simp [lift,hn]
    have hm' : (m:ℝ) ≤ M := le_of_not_gt fun h => hm (ha m h)
    have hn' : (n:ℝ) ≤ N := le_of_not_gt fun h => hn (hb n h)
    exact (h ((Nat.le_floor_iff ht).mpr (by
      rw [Nat.cast_mul]
      exact (mul_le_mul hm' hn' (by positivity) ((Nat.cast_nonneg _).trans hm')).trans hu))).elim

theorem complete_at (h : Short A₀ M) (hm : 0 ≤ M) (hu : M ≤ T) (f : ℕ → ℂ) :
    complete T A₀ f = poly (initial M) (lift A₀) f := by
  have hsub : initial M ⊆ initial T := by
    intro i hi
    have hh := within_initial _ _ hi
    exact (mem_initial (hm.trans hu) i).mpr ⟨hh.1,hh.2.trans hu⟩
  refine (sum_subset hsub ?_).symm
  intro i hi hn
  have hn' : M < i := lt_of_not_ge
    fun h => hn ((mem_initial hm _).mpr ⟨(within_initial _ _ hi).1,h⟩)
  simp [lift,h i hn']

theorem complete_window {u : ℂ} (hnw : Narrow φ) (hn : 0 < N) (hu : 2*N ≤ T)
    (hf : ∀ i, lift A₀ i = u * evaluation φ N i) (f : ℕ → ℂ) :
    complete T A₀ f = u * poly (pieces N) (evaluation φ N) f := by
  have hsub : pieces N ⊆ initial T := by
    intro i hi
    have hh := pieces_within N i hi
    exact (mem_initial (by linarith) i).mpr ⟨hh.1,hh.2.trans hu⟩
  simp only [complete,poly,hf,mul_sum,← mul_assoc]
  refine (sum_subset hsub ?_).symm
  intro i hi hn'
  have he : φ (i/N) = 0 := by
    by_contra he
    obtain ⟨hl,hh⟩ := hnw.loc he
    rw [lt_div_iff₀ hn] at hl
    exact hn' ((pieces_mem hn).mpr ⟨(within_initial _ _ hi).1,
      ((div_lt_iff₀ hn).mp hh).le,by linarith⟩)
  simp [evaluation,he]

theorem volume_append (G₁ G₂ : List Factor) :
    volume (G₁ ++ G₂) = volume G₁ * volume G₂ := by simp [volume]
theorem product_append (G₁ G₂ : List Factor) :
    product (G₁ ++ G₂) = product G₁ * product G₂ := by simp [Sift.product]
theorem degree_append (G₁ G₂ : List Factor) :
    degree (G₁ ++ G₂) = degree G₁ + degree G₂ := by simp [degree]

theorem volume_perm (hp : G₁.Perm G₂) : volume G₁ = volume G₂ :=
  (hp.map Factor.scale).prod_eq
theorem product_perm (hp : G₁.Perm G₂) : product G₁ = product G₂ :=
  (hp.map Factor.fn).prod_eq
theorem degree_perm (hp : G₁.Perm G₂) : degree G₁ = degree G₂ :=
  (hp.map (fun p : Factor => p.degree+1)).sum_eq

end Height


end
end PrimeVariance
