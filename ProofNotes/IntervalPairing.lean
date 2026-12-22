module

public import ProofNotes.IntervalFourth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pairing the two weighted estimates on a conductor band -/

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

theorem price_pair (hx : 0 < X) (hz : 0 < Z) (hr : 0 < R) (he : 1 ≤ E) (hk : 0 < K)
    (hy : Y*N = Z) (hn : 0 < N) (hu : W₀*X*Z*R^4 ≤ S^2*N^2) :
    K^432*(2*X)^4 * W₀ * (E*(Z/X))^3 * (K^12*x^4*S^2*Δ^4*Y^2) ≤
      (2*K^111*x*S*E*Δ*Z/R)^4 := by
  have he' := zero_lt_one.trans_le he
  have hy' : Y = Z/N := (eq_div_iff hn.ne').mpr hy
  rw [hy']
  calc
    _ = (W₀*X*Z*R^4)*(16*K^444*E^3*x^4*S^2*Δ^4*Z^4/(R^4*N^2)) := by
      field_simp
      ring
    _ ≤ (S^2*N^2)*(16*K^444*E^3*x^4*S^2*Δ^4*Z^4/(R^4*N^2)) := by
      exact mul_le_mul_of_nonneg_right hu (by positivity)
    _ ≤ (S^2*N^2)*(16*K^444*E^4*x^4*S^2*Δ^4*Z^4/(R^4*N^2)) := by
      gcongr
      decide
    _ = _ := by field_simp; ring

theorem short_pair_eq :
    shortPair s a j W H X = total univ (strain s a W H)
      (fun r => restricted (Ioc ⌊X⌋₊ j) (LargeSieve.values (fun i : ↥s => i.val*a) r) Λ) := by
  rw [shortPair,total,Fintype.sum_sigma,← sum_coe_sort s]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_coe_sort (primitive (i.val*a))]
  exact sum_congr rfl fun χ _ => mul_comm _ _

theorem pair_short [NeZero a] [NeZero e] (hx : 2 ≤ X)
    (hp : PartitionBounds (fifth X) (X^32) K) (hs : Band s S a e) (hu : S^2*e ≤ X^8)
    (hz : 1 ≤ Z) (hzx : Z ≤ X) (hj : j ∈ interval X Z)
    (he : (e:ℝ) ≤ Δ) (hd : 1 ≤ Δ) (hy : 1 ≤ Y)
    (ha : 0 ≤ A) (ha' : A ≤ K) (hx' : 0 ≤ x)
    (hc : Compact W) (hw : GridVariation W (A*x)) (hl : Concentrated W (Z/X))
    (hH : 0 < H) (hu' : H*(Z/X) ≤ Y*Δ) (hv : H*N ≤ X*Δ) (hB : (4*H)^2 ≤ (X^32)^16)
    (hr : 1 ≤ R) (hY : Y*N = Z) (hn : 0 < N)
    (hsz : Capacity (2*X) V W₀) (hV : S^2 ≤ V^2*(Z/X)) (hl' : W₀*X*Z*R^4 ≤ S^2*N^2) :
    shortPair s a j W H X ≤ 2*K^111*x*S*e*Δ*Z/R := by
  have hx₀ : 0 < X := by linarith
  have hz₀ := zero_lt_one.trans_le hz
  have he₀ : 1 ≤ (e:ℝ) := by exact_mod_cast NeZero.pos e
  have hk := hp.budget.pos
  have hS := zero_lt_one.trans_le hs.lower
  have hΔ := zero_lt_one.trans_le hd
  have hh : WidthCost univ (LargeSieve.values (fun i : ↥s => i.val*a)) (S^2*e) X Z
      (fifth X) (X^32) K (resolutionLength X) V W₀ e := by
    refine ⟨data_of_band hx hp hs hu,by rwa [fifth_pow hx₀.le],?_,he₀,hz⟩
    exact (mul_le_mul_of_nonneg_right hV (by positivity : 0 ≤ (e:ℝ))).trans_eq (by ring)
  obtain ⟨hj₁,hj₂⟩ := mem_Ioc.mp hj
  have hh' : Prefix X Z j :=
    ⟨hz,hzx,hj₁,(Nat.cast_le.mpr hj₂).trans (Nat.floor_le (by positivity))⟩
  have hr' := zero_lt_one.trans_le hr
  have ha₁ : X*Z ≤ S^2*N^2 := by
    refine le_trans ?_ hl'
    have h₁ := hsz.one
    calc
      _ = 1*X*Z*(1:ℝ) := by ring
      _ ≤ _ := by gcongr; exact one_le_pow₀ hr
  have ha₂ : H^2*(Z/X) ≤ (S*Δ)^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < N^2 by positivity)
    calc
      _ = (H*N)^2*(Z/X) := by ring
      _ ≤ (X*Δ)^2*(Z/X) := by gcongr
      _ = X*Z*Δ^2 := by field_simp
      _ ≤ (S^2*N^2)*Δ^2 := by gcongr
      _ = _ := by ring
  have ht := weight_moment hs hp.budget he hd hy ha ha' hx' hc hw hl (by positivity) hH hu' ha₂ hB
  have hwt (i) (_ : i ∈ (univ : Finset (rows s a))) : 0 ≤ strain s a W H i := norm_nonneg _
  rw [short_pair_eq]
  exact (pow_le_pow_iff_left₀ (total_nonneg hwt _) (by positivity : 0 ≤ 2*K^111*x*S*e*Δ*Z/R)
    (by decide : (4:ℕ) ≠ 0)).mp ((hh.sharp_prime hh' _ hwt).trans
      ((mul_le_mul_of_nonneg_left ht (by have := hh.wpos; positivity)).trans
        (price_pair hx₀ hz₀ hr' he₀ hk hY hn hl')))

end
end PrimeVariance.IntervalPair
