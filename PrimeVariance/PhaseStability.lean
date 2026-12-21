module

public import PrimeVariance.SquareMean
public import PrimeVariance.Grid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Perturbing a finite large sieve by a separated exponential -/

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
variable {d q r e a n m j k p i l o J h b₁ b₂ l₁ l₂ r₁ r₂ : ℕ} {χ : DC q} {σ c : Sign}
variable {f g b : ℕ → ℂ} {ω : ι → ℕ → ℂ} {w : ι → ℝ} {Λ₀ : ℕ → ℝ}
variable {W Φ : 𝓢(ℝ, ℂ)} {φ ψ : ℝ → ℂ}
variable {A₀ B₀ C₀ D₀ : ArithmeticFunction ℝ}
variable {E Δ : ℝ} {v₁ τ ρ ν ℓ₀ α : ℝ} {w₁ w₂ : ι → ℂ}
variable {W₀ : ℝ} {a₁ a₂ a₃ : ι → ℂ} {t₀ i₀ j₀ : ℤ}

variable {A₁ : ι → κ → ℂ} {a₂' : κ → ℂ}

theorem sieve_scaled (h : SieveBound F G A₁ C) (hc : 0 ≤ C)
    (hu : ∀ i ∈ F, ‖a₁ i‖ ≤ B) (hv : ∀ j ∈ G, ‖a₂' j‖ ≤ 1) (z : κ → ℂ) :
    ∑ i ∈ F, ‖∑ j ∈ G, z j * (A₁ i j * (a₁ i * a₂' j))‖^2 ≤
      B^2 * (C * ∑ j ∈ G, ‖z j‖^2) := by
  let f := fun j => z j * a₂' j
  have hh : ∑ j ∈ G, ‖f j‖^2 ≤ ∑ j ∈ G, ‖z j‖^2 := by
    refine sum_le_sum fun j hj => pow_le_pow_left₀ (norm_nonneg _) ?_ _
    rw [show f j = _ from rfl,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hv j hj)
  refine Exc.scale_sq ?_ ((h f).trans (mul_le_mul_of_nonneg_left hh hc))
  intro i hi
  rw [show ∑ j ∈ G, z j * (A₁ i j * (a₁ i * a₂' j)) =
      a₁ i * ∑ j ∈ G, f j * A₁ i j by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by unfold f; ring,norm_mul]
  exact mul_le_mul_of_nonneg_right (hu i hi) (norm_nonneg _)

/-- A perturbation factored into one bounded coordinate in each index.
The price does not depend on either size of the matrix. -/
theorem sieve_exp (h : SieveBound F G A₁ C) (hc : 0 ≤ C) (hb : 0 ≤ B)
    (hu : ∀ i ∈ F, ‖a₁ i‖ ≤ B) (hv : ∀ j ∈ G, ‖a₂' j‖ ≤ 1) :
    SieveBound F G (fun i j => A₁ i j * Complex.exp (a₁ i * a₂' j)) (Real.exp B ^ 2*C) := by
  intro z
  let M := C * ∑ j ∈ G, ‖z j‖^2
  have hM : 0 ≤ M := mul_nonneg hc (sum_nonneg fun _ _ => sq_nonneg _)
  let f := fun (l : ℕ) (i : ι) (j : κ) => (a₁ i * a₂' j)^l / (l.factorial:ℂ)
  have he (i j) : Tendsto (fun n => ∑ l ∈ range n, f l i j) atTop
      (𝓝 (Complex.exp (a₁ i * a₂' j))) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp _).tendsto_sum_nat
  have he' : Tendsto (fun n => ∑ l ∈ range n, B^l / (l.factorial:ℝ)) atTop
      (𝓝 (Real.exp B)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp _).tendsto_sum_nat
  have ht := tendsto_finsetSum F (fun i _ =>
    ((tendsto_finsetSum G fun j _ =>
      ((he i j).const_mul (A₁ i j)).const_mul (z j)).norm.pow 2))
  rw [mul_assoc (Real.exp B ^ 2)]
  apply le_of_tendsto_of_tendsto ht ((he'.pow 2).mul_const M)
  filter_upwards with n
  simp only [mul_sum]
  have hs (i : ι) : ∑ j ∈ G, ∑ l ∈ range n, z j * (A₁ i j * f l i j) =
      ∑ l ∈ range n, ∑ j ∈ G, z j * (A₁ i j * f l i j) := sum_comm
  simp_rw [hs]
  refine Exc.sum_sq hM (fun l _ => by positivity) fun l _ => ?_
  have hi (i : ι) (hi : i ∈ F) : ‖a₁ i ^ l / (l.factorial:ℂ)‖ ≤ B^l / (l.factorial:ℝ) := by
    rw [norm_div,norm_pow,Complex.norm_natCast]
    gcongr
    exact hu i hi
  have hj (j : κ) (hj : j ∈ G) : ‖a₂' j ^ l‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hv _ hj)
  simpa only [f,mul_pow,div_mul_eq_mul_div] using sieve_scaled h hc hi hj z

end Height


end
end PrimeVariance
