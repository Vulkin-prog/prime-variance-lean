module

public import PrimeVariance.WindowSize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removal of the auxiliary scales in the hybrid first moment -/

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

def hybridTarget (X Z D : ℝ) :=
  D*√X + √D * X^((4:ℝ)/5) * √(Z/X) + Z

theorem hybrid_nonneg (hx : 0 ≤ X) (hz : 0 ≤ Z) (hd : 0 ≤ D) :
    0 ≤ hybridTarget X Z D := by unfold hybridTarget; positivity

theorem fifth_four (hx : 0 ≤ X) : fifth X ^ 4 ≤ 2*X^((4:ℝ)/5) := by
  rw [fifth,← Real.rpow_mul_natCast (by positivity),
    show (1:ℝ)/5*↑(4:ℕ) = 4/5 by norm_num,Real.mul_rpow (by norm_num) hx]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)

theorem interval_comparison (hx : 0 < X) (hz : 0 ≤ Z) (hd : 0 ≤ D) :
    intervalTerm (fifth X) D (Z/X) ≤ 4*hybridTarget X Z D := by
  have hh : √(2*X) ≤ 2*√X := by
    rw [Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
      (by positivity)
  rw [intervalTerm,fifth_pow hx.le,show Z/X*(2*X) = 2*Z by field_simp,hybridTarget]
  calc
    _ ≤ D*(2*√X)+2*√((Z/X)*D)*(2*X^((4:ℝ)/5))+2*Z := by
      have := fifth_four hx.le
      gcongr
    _ ≤ _ := by
      rw [Real.sqrt_mul (div_nonneg hz hx.le)]
      linarith only [mul_nonneg hd (Real.sqrt_nonneg X),hz]

theorem hybrid_scale (hx : 0 ≤ X) (hz : 0 ≤ Z)
    (hu : E ≤ 4*D) : hybridTarget X Z E ≤ 4*hybridTarget X Z D := by
  have hh : √E ≤ 2*√D := by
    refine (Real.sqrt_le_sqrt hu).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num),show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  unfold hybridTarget
  calc
    _ ≤ 4*D*√X + (2*√D) * X^((4:ℝ)/5) * √(Z/X) + Z := by gcongr
    _ ≤ _ := by linarith only [hz,show 0 ≤ √D*X^((4:ℝ)/5)*√(Z/X) by positivity]

theorem estimate_band [NeZero a] [NeZero e] (hx : 2 ≤ X)
    (hp : PartitionBounds (fifth X) (X^32) K) (hs : Band s S a e) (hu : S^2*e ≤ X^8)
    (ha : Samples ⌊X⌋₊ ⌊X+Z⌋₊ f A) (hz : 1 ≤ Z) (hz' : Z ≤ X) :
    ∑ i ∈ s, ∑ χ ∈ primitive (i*a), ‖∑ n ∈ interval X Z, mangoldtWeight f n * χ n‖ ≤
      K^180 * (A * hybridTarget X Z (S^2*e)) := by
  have ha' := ha.nonneg
  have hx' : 0 < X := by linarith
  have hz₀ := zero_le_one.trans hz
  have hk := hp.budget.pos
  have ht := hybrid_nonneg hx'.le hz₀ (by positivity : 0 ≤ S^2*e)
  refine (band_twists (data_of_band hx hp hs hu) ha hz hz').trans ?_
  calc
    _ ≤ K^179 * (4*hybridTarget X Z (S^2*e)) * (2*A) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (interval_comparison hx' hz₀ (by positivity)) (by positivity)) (by positivity)
    _ = 8 * (K^179 * (A * hybridTarget X Z (S^2*e))) := by ring
    _ ≤ _ := hp.budget.inflate_mul (by norm_num) (by decide) (by positivity)

theorem uniform_band (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ {s : Finset ℕ} {S : ℝ} {a e : ℕ}, ∀ [NeZero a] [NeZero e],
      Band s S a e → S^2*e ≤ X^8 → ∀ {Z : ℝ}, 1 ≤ Z → Z ≤ X →
      ∀ {f : ℕ → ℂ} {A : ℝ}, Samples ⌊X⌋₊ ⌊X+Z⌋₊ f A →
      ∑ i ∈ s, ∑ χ ∈ primitive (i*a), ‖∑ n ∈ interval X Z, mangoldtWeight f n * χ n‖ ≤
        X^δ * (A * hybridTarget X Z (S^2*e)) := by
  filter_upwards [eventually_ge_atTop (2:ℝ),window_eventually (by positivity : 0 < δ/180)]
    with X hx hh s S a e ha he hs hu Z hz hz' f A hf
  have h := estimate_band hx hh hs hu hf hz hz'
  rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ X),show δ/180*(↑(180:ℕ):ℝ) = δ by
    norm_num] at h
  exact h

end Height


end
end PrimeVariance
