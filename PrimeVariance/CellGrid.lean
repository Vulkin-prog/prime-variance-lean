module

public import PrimeVariance.PhaseStability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An extra Fourier coordinate at arbitrary real ordinates -/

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

variable {β : ℕ → ℝ} {a : ℕ → ℕ}

theorem grid_sq (hn : 0 < n) (f : ℕ → ℂ) :
    (∑ m ∈ range n, ‖∑ j ∈ range n, f j * phase (m * (j / (n:ℝ)))‖^2) =
      n * ∑ j ∈ range n, ‖f j‖^2 := by
  refine phase_orthogonal (range n) (fun j : ℕ => j/(n:ℝ)) n ?_ ?_ f
  · intro j _
    exact ⟨j,by simp [mul_div_cancel₀ _ (show (n:ℝ) ≠ 0 by positivity)]⟩
  intro i hi j hj k he
  have h₁ : i/(n:ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast mem_range.mp hi)
  have h₂ : j/(n:ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast mem_range.mp hj)
  have hk : |(k:ℝ)| < 1 := by
    rw [← he,abs_lt]
    constructor <;> linarith [show 0 ≤ i/(n:ℝ) by positivity,show 0 ≤ j/(n:ℝ) by positivity]
  have hk' : |k| < 1 := by exact_mod_cast hk
  rw [abs_lt] at hk'
  rw [show k = 0 by omega,Int.cast_zero,sub_eq_zero,div_left_inj₀ (by positivity)] at he
  exact_mod_cast he

def bucket (s : Finset ℕ) (a : ℕ → ℕ) (j : ℕ) := s.filter fun i => a i = j

theorem grid_sieve (hn : 0 < n) (ha : ∀ i ∈ s, a i < n)
    (hs : ∀ j ∈ range n, SieveBound F (bucket s a j) ω C) :
    SieveBound (range n ×ˢ F) s (fun r i => ω r.2 i * phase (r.1 * (a i / (n:ℝ))))
      (n*C) := by
  intro z
  let f := fun u j => ∑ i ∈ bucket s a j, z i * ω u i
  have he (m : ℕ) (u : ι) :
      ∑ i ∈ s, z i * (ω u i * phase (m * (a i / (n:ℝ)))) =
      ∑ j ∈ range n, f u j * phase (m * (j / (n:ℝ))) := by
    rw [← sum_fiberwise_of_maps_to (g := a) (fun i hi => mem_range.mpr (ha i hi)) _]
    refine sum_congr rfl fun j _ => ?_
    unfold f bucket
    rw [sum_mul]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2,mul_assoc]
  rw [sum_product,sum_comm]
  simp_rw [he,grid_sq hn]
  rw [← mul_sum,sum_comm,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← sum_fiberwise_of_maps_to (g := a) (fun i hi => mem_range.mpr (ha i hi))
    (fun i => ‖z i‖ ^ 2),mul_sum]
  exact sum_le_sum fun j hj => hs j hj z

def binNumber (n : ℕ) (β : ℕ → ℝ) (i : ℕ) := ⌊n * β i⌋₊

theorem cell_sieve (hn : 0 < n) (hc : 0 ≤ C) (hβ : ∀ i ∈ s, 0 ≤ β i ∧ β i < 1)
    (hs : ∀ j ∈ range n, SieveBound F (bucket s (binNumber n β) j) ω C) :
    SieveBound (range n ×ˢ F) s (fun r i => ω r.2 i * phase (r.1 * β i))
      (Real.exp (2*π)^2*(n*C)) := by
  let a := binNumber n β
  have ha (i : ℕ) (hi : i ∈ s) : a i < n :=
    (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) (hβ _ hi).1)).mpr
      (mul_lt_of_lt_one_right (by positivity) (hβ _ hi).2)
  let u := fun r : ℕ × ι => (↑((r.1:ℝ)/n):ℂ) * (2*π*Complex.I)
  let v := fun i : ℕ => (↑(n * β i - a i):ℂ)
  have hu (r : ℕ × ι) (hr : r ∈ range n ×ˢ F) : ‖u r‖ ≤ 2*π := by
    have hh := mem_range.mp (mem_product.mp hr).1
    have he : (r.1:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hh.le)
    simp only [u,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity :
      0 ≤ (r.1:ℝ)/n),Complex.norm_ofNat,abs_of_pos Real.pi_pos,Complex.norm_I,mul_one]
    exact mul_le_of_le_one_left (by positivity) he
  have hv (i : ℕ) (hi : i ∈ s) : ‖v i‖ ≤ 1 := by
    have h := mul_nonneg (Nat.cast_nonneg n) (hβ _ hi).1
    rw [show v i = _ from rfl,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (show (a i:ℝ) ≤ n * β i from Nat.floor_le h))]
    linarith only [show n*β i < (a i:ℝ)+1 from Nat.lt_floor_add_one _]
  have hh := sieve_exp (grid_sieve hn ha hs) (by positivity) (by positivity) hu hv
  have he : (fun r : ℕ × ι => fun i =>
      ω r.2 i * phase (r.1 * (a i / (n:ℝ))) * Complex.exp (u r * v i)) =
      (fun r => fun i => ω r.2 i * phase (r.1 * β i)) := by
    funext r i
    rw [mul_assoc,phase,phase,← Complex.exp_add]
    unfold u v
    push_cast
    congr 2
    field_simp
    ring
  rwa [he] at hh

end Height


end
end PrimeVariance
