module

public import PrimeVariance.SmoothFourth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Moment hypotheses for the family of primitive twists -/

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
variable {h b₁ b₂ l₁ l₂ r₁ r₂ : ℕ}

open Vaughan

structure Frame {ι : Type*} (F : Finset ι) (ω : ι → ℕ → ℂ) (T V E K W : ℝ) : Prop where
  size : Capacity T V W
  height : 4 ≤ T
  large : 128 ≤ K
  fixed : 1 ≤ E
  control : Bounds (T^16) K
  sieve : PolynomialSieve F ω (V^2*E)
  fourth : ∀ {s : Finset ℕ} {A : ArithmeticFunction ℝ},
    Solid s → Within s T → Simple A T K →
    ∑ i ∈ F, ‖poly s (lift A) (ω i)‖^4 ≤ K^16*V^2*E*s.card^2

open LargeSieve

/-- The factor e in the fourth moment is linear, just as in the sieve. -/
theorem frame_band [NeZero a] [NeZero e] (hs : Band s S a e) (hcap : Capacity T V W₀)
    (ht : 4 ≤ T) (hk : 128 ≤ K) (hb : Bounds (T^16) K)
    (hv : S ≤ V) (hu : S*(e:ℝ) ≤ T^2) :
    Frame univ (values (fun i : ↥s => i.val*a)) T V e K W₀ := by
  have : ∀ i : ↥s, NeZero i.val := hs.pos
  have hvp : 0 < V := zero_lt_one.trans_le hcap.pos
  have hsp : 0 < S := zero_lt_one.trans_le hs.lower
  have hep := NeZero.pos e
  have hap := NeZero.pos a
  have hkp := hb.pos
  refine ⟨hcap,ht,hk,by exact_mod_cast hep,hb,
    fixedFactor_sieve (fun i : ↥s => i.val) Subtype.val_injective hvp.le
      (fun i => (hs.bounds _ i.property).2.trans (by gcongr)) hs.divides univ,?_⟩
  intro t A hsig htu hsimple
  have hc : (s.card:ℝ) ≤ 2*V := by
    refine card_within ?_ (by positivity)
    exact fun i hi => ⟨by exact_mod_cast (hs.lower.trans (hs.bounds _ hi).1),
      (hs.bounds _ hi).2.trans (by gcongr)⟩
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ _ : ↥s, 131072*K^13*(2*V*e)*t.card^2 := by
      refine sum_le_sum fun i _ => ?_
      have hd : ((i.val*a:ℕ):ℝ) ≤ 2*S*e := by
        rw [Nat.cast_mul]
        exact mul_le_mul (hs.bounds _ i.property).2 hs.ae (by positivity) (by positivity)
      have hd' : ((i.val*a:ℕ):ℝ) ≤ 2*V*e := hd.trans (by gcongr)
      have hi : 2*((i.val*a:ℕ):ℝ) ≤ T^16 := by
        have hle : 4*T^2 ≤ T^3 := by rw [pow_succ' T 2]; gcongr
        exact (show 2*((i.val*a:ℕ):ℝ) ≤ T^3 from by linarith).trans
          (pow_le_pow_right₀ hcap.height (by decide))
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ 131072*K^13))
          (sq_nonneg (t.card:ℝ)))
      have hy := smooth_fourth hb (by linarith) hi (hs.conductor i.val i.property) (by linarith)
        hsig htu hsimple
      rw [← sum_coe_sort (primitive (i.val*a))] at hy
      exact hy
    _ = (s.card:ℝ)*(131072*K^13*(2*V*e)*t.card^2) := by simp
    _ ≤ 2*V*(131072*K^13*(2*V*e)*t.card^2) := by gcongr
    _ = 524288*K^13*V^2*e*t.card^2 := by ring
    _ ≤ K^3*K^13*V^2*e*t.card^2 := by
      have h : 524288 ≤ K^3 := (by norm_num : (524288:ℝ) ≤ 128^3).trans
        (pow_le_pow_left₀ (by norm_num) hk 3)
      gcongr
    _ = _ := by ring

namespace Frame
variable (fr : Frame F ω T V E K W₀)
include fr

theorem kpos : 0 < K := fr.control.pos
theorem tpos : 0 < T := by linarith [fr.height]
theorem vpos : 0 < V := zero_lt_one.trans_le fr.size.pos
theorem epos : 0 < E := zero_lt_one.trans_le fr.fixed
theorem wpos : 0 < W₀ := zero_lt_one.trans_le fr.size.one
theorem depth_maximum : (depth T:ℝ)+1 ≤ K^2 :=
  depth_le fr.size.height (by linarith [fr.large])
    ((Real.log_le_log fr.tpos (le_self_pow₀ fr.size.height (by decide))).trans fr.control.log)

theorem big : 4096^2*T^2 ≤ T^16 := by
  have hx : 4096^2 ≤ T^14 := (by norm_num : (4096:ℝ)^2 ≤ 4^14).trans
    (pow_le_pow_left₀ (by norm_num) fr.height _)
  exact (mul_le_mul_of_nonneg_right hx (sq_nonneg _)).trans_eq (by ring)
end Frame

end Sift


end
end PrimeVariance
