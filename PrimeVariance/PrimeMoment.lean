module

public import PrimeVariance.HeathBrown
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A four-thirds moment of the von Mangoldt polynomial without zero-density estimates -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Sift

open Mixed Exc
open scoped Real SchwartzMap FourierTransform Topology

variable {ι : Type*} {F : Finset ι} {s t u v I : Finset ℕ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G V δ ε η ξ θ β a₀ b₀ x y z : ℝ}
variable {d q r e a n m j k p i l o : ℕ} {χ : DC q} {σ c : Sign}
variable {f g b : ℕ → ℂ} {ω : ι → ℕ → ℂ} {w : ι → ℝ} {J : ι → ℕ → ℕ → ℂ}
variable {W Φ : 𝓢(ℝ, ℂ)}
variable {A₀ B₀ : ArithmeticFunction ℝ}
variable {E Δ : ℝ}
variable {v₁ τ ρ ν ℓ₀ α : ℝ} {Λ₀ : ℕ → ℝ} {w₁ w₂ : ι → ℂ}
variable {W₀ : ℝ} {a₁ a₂ a₃ : ι → ℂ} {κ : Type*} {G₀ : Finset κ}

open Vaughan
variable {C₀ D₀ : ArithmeticFunction ℝ}

variable {p₁ p₂ p₃ p₄ p₅ p₆ : Factor} {G H₀ G₁ G₂ : List Factor}

theorem FourthDual.moment (h : FourthDual F a₁ B) (hb : 0 ≤ B) :
    (∑ i ∈ F, ‖a₁ i‖^((4:ℝ)/3))^3 ≤ B := by
  let w := fun i => ‖a₁ i‖^((1:ℝ)/3)
  have he (i : ι) : w i * ‖a₁ i‖ = ‖a₁ i‖^((4:ℝ)/3) := by
    unfold w
    rw [show (4:ℝ)/3 = 1/3+1 by norm_num,Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num)
      (by norm_num),Real.rpow_one]
  have hw (i : ι) : w i ^ 4 = ‖a₁ i‖^((4:ℝ)/3) := by
    unfold w
    rw [← Real.rpow_mul_natCast (norm_nonneg _)]
    norm_num
  have hh := h w (fun _ _ => by unfold w; positivity)
  simp only [total,he,hw] at hh
  have hp := sum_nonneg (s := F) (fun i _ =>
    Real.rpow_nonneg (norm_nonneg (a₁ i)) ((4:ℝ)/3))
  rcases hp.eq_or_lt with hz|hz
  · rw [← hz]
    simpa using hb
  rw [pow_succ] at hh
  exact le_of_mul_le_mul_right hh hz

theorem bounds_sixteen (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, Bounds (T^16) (T^δ) := by
  have h := (tendsto_pow_atTop (by decide : (16:ℕ) ≠ 0) (α := ℝ)).eventually
    (bounds_range (show 0 < δ / 16 by positivity))
  filter_upwards [h,eventually_gt_atTop 0] with T ht hp
  rw [← Real.rpow_natCast_mul hp.le] at ht
  rw [show (16:ℕ)*(δ/16) = δ by push_cast; ring] at ht
  exact ht

open LargeSieve

theorem prime_moment_finite [NeZero a] [NeZero e] (hs : Band s S a e)
    (hcap : Capacity T V W₀) (ht : 4 ≤ T) (hk : 128 ≤ K) (hb : Bounds (T^16) K)
    (hv : S ≤ V) (hu : S*(e:ℝ) ≤ T^2) (hj : (j:ℝ) ≤ T) :
    (∑ i ∈ s, ∑ χ ∈ primitive (i*a), ‖twist (initial j) Λ χ‖^((4:ℝ)/3))^3 ≤
      K^252*T^4*W₀*e^3 := by
  have fr := frame_band hs hcap ht hk hb hv hu
  have hn := fr.wpos
  have hp := fr.kpos
  have h := (fr.prime hj).moment (by positivity)
  rw [Fintype.sum_sigma] at h
  refine le_trans (le_of_eq ?_) h
  rw [← sum_coe_sort s]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_coe_sort (primitive (i.val*a))]
  rfl

/-- Uniform in the dyadic range, the exponent v, the two fixed factors with
a ∣ e, and the sharp prefix j. No hypothesis about zeros. -/
theorem prime_moment (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ {v S : ℝ}, 1/3 ≤ v → v ≤ 2/5 →
      ∀ {a e : ℕ} [NeZero a] [NeZero e] {s : Finset ℕ}, Band s S a e →
      S ≤ T^v → S*(e:ℝ) ≤ T^2 → ∀ {j : ℕ}, (j:ℝ) ≤ T →
      (∑ i ∈ s, ∑ χ ∈ primitive (i*a), ‖twist (initial j) Λ χ‖^((4:ℝ)/3))^3 ≤
        T^(4+linearPower v+ε)*e^3 := by
  have hd : 0 < ε/252 := by positivity
  filter_upwards [bounds_sixteen hd,eventually_ge_atTop 4,
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop 128)]
    with T hb ht hk v S hl hr a e _ _ s hs hv hu j hj
  have ht' : 0 < T := by linarith
  refine (prime_moment_finite hs (capacity_power (by linarith) hl hr) ht hk hb hv hu hj).trans_eq ?_
  rw [← Real.rpow_mul_natCast ht'.le,← Real.rpow_natCast (T) 4,
    ← Real.rpow_add ht',← Real.rpow_add ht']
  congr 2
  push_cast
  ring

end Sift


end
end PrimeVariance
