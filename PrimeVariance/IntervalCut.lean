module

public import PrimeVariance.MomentFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A fourth-dual estimate with one interval variable -/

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

theorem Solid.left (t : Finset ℕ) (h : Solid t) (b : ℕ) : Solid (t.filter (· < b)) := by
  intro i hi j hj k hil hlj
  exact mem_filter.mpr ⟨h i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 k hil hlj,
    hlj.trans_lt (mem_filter.mp hj).2⟩

theorem Solid.right (t : Finset ℕ) (h : Solid t) (b : ℕ) :
    Solid (t.filter fun n => ¬n < b) := by
  intro i hi j hj k hil hlj
  exact mem_filter.mpr ⟨h i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 k hil hlj,
    fun hz => (mem_filter.mp hi).2 (hil.trans_lt hz)⟩

theorem sqrtpow4 (hx : 0 ≤ x) : (√x)^4 = x^2 := by
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hx]

theorem interval_cut (hs : Within s T) (ht : Within t T) (hsol : Solid t) (hb : 0 ≤ B)
    (hK : (depth T:ℝ)+1 ≤ K) (j : ℕ)
    (h : ∀ u ⊆ s, ∀ v ⊆ t, Solid v →
      FourthDual F (boxSum u v J) (B*u.card^2*v.card^2)) :
    FourthDual F (boxSum s t (hyperbola j J)) (K^4*B*s.card^2*t.card^2) := by
  intro w hw
  let C := √(√(B * ∑ i ∈ F, w i ^ 4))
  have hnn := fourth_nonneg w F
  have hc : 0 ≤ C := by unfold C; positivity
  have he : C^4 = B * ∑ i ∈ F, w i ^ 4 := sqrt4 _ (by positivity)
  have hr (u : Finset ℕ) (hu : u ⊆ s) (v : Finset ℕ) (hv : v ⊆ t) (hsv : Solid v) :
      total F w (boxSum u v J) ≤ C*√(u.card)*√(v.card) := by
    apply (pow_le_pow_iff_left₀ (total_nonneg hw _) (by positivity : 0 ≤ C*√(u.card)*√(v.card))
      (by decide : (4:ℕ) ≠ 0)).mp
    rw [mul_pow,mul_pow,he,sqrtpow4 (by positivity),sqrtpow4 (by positivity)]
    exact (h u hu v hv hsv w hw).trans_eq (by ring)
  have hp : boxSum s t (hyperbola j J) = prefixSum s t (fun m => j/m) J := by
    ext1 i
    refine sum_congr rfl fun m hm => ?_
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    simp only [hyperbola,Nat.le_div_iff_mul_le (hs _ hm).1,mul_comm m]
  rw [hp]
  have hx := cut_columns Solid.left Solid.right hr hw hc hsol (fun m => j/m)
    (depth T) 0 (fun n hn => ⟨Nat.zero_le _,by rw [zero_add]; exact depth_max ht hn⟩)
  have hx' := hx.trans (mul_le_mul_of_nonneg_right hK (by positivity))
  refine (pow_le_pow_left₀ (total_nonneg hw _) hx' 4).trans_eq ?_
  rw [mul_pow,mul_pow,mul_pow,he,sqrtpow4 (by positivity),sqrtpow4 (by positivity)]
  ring

namespace Frame
variable (fr : Frame F ω T V E K W₀)
include fr

theorem complement (hu : Within u (4096*N)) (hn : 1 ≤ N) (hn' : N ≤ V^2)
    (hf : Bounded f u (K^12)) :
    ∑ i ∈ F, ‖poly u f (ω i)‖^2 ≤ K^27*V^2*E*u.card := by
  have hk := fr.kpos
  have he := fr.epos
  have hv := fr.vpos
  have hu' := fr.sieve.bound (by linarith : 1 ≤ 4096*N) hu f
  have ht : 28*(4096*N)+16*(V^2*E) ≤ K^3*V^2*E := by
    have hh := hn'.trans (le_mul_of_one_le_right (sq_nonneg _) fr.fixed)
    have h' : (114704:ℝ) ≤ K^3 :=
      (by norm_num : (114704:ℝ) ≤ 128^3).trans (pow_le_pow_left₀ (by norm_num) fr.large _)
    linarith only [hh,mul_le_mul_of_nonneg_right h' (show 0 ≤ V^2*E by positivity)]
  have he' := mul_le_mul ht hf.mass (mass_nonneg _ _) (by positivity)
  exact (hu'.trans he').trans_eq (by ring)

theorem one_interval (hu : Within u (4096*N)) (hn : 1 ≤ N) (hn' : N ≤ V^2)
    (hf : Bounded f u (K^12)) (hv : Within v T) (hsol : Solid v) (hs : Simple A₀ T K) :
    FourthDual F (boxSum u v (tensor ω f (lift A₀))) (K^70*V^6*E^3*u.card^2*v.card^2) := by
  let z (i : ι) := poly v (lift A₀) (ω i)
  have hh : ∑ i ∈ F, ‖z i ^ 2‖^2 ≤ K^16*V^2*E*v.card^2 := by
    simp only [norm_pow,← pow_mul]
    exact fr.fourth hsol hv hs
  have ht := fr.complement hu hn hn' hf
  refine (three_tests (a₁ := fun i => z i ^ 2) ?_ hh ht ht).mono (by exact le_of_eq (by ring))
  intro i _
  rw [box_product fr.sieve,norm_mul,norm_pow,mul_pow]
  unfold z
  ring

end Frame


/-- A common fourth-dual budget for a single product before the sum of boxes. -/
def budget (T W E K : ℝ) : ℝ := K^200*T^4*W*E^3

namespace Frame
variable (fr : Frame F ω T V E K W₀)
include fr

theorem budget_nonneg : 0 ≤ budget T W₀ E K := by
  have := fr.kpos
  have := fr.wpos
  have := fr.epos
  unfold budget
  positivity

theorem long_box (hs : Within s T) (ht : Within t T) (hsol : Solid t)
    (hu : Within s (4096*N)) (hv : Within t (4096*M)) (hn : 1 ≤ N) (hm : V ≤ M)
    (hprod : N*M ≤ T) (hf : Bounded f s (K^12)) (hg : Simple A₀ T K) (j : ℕ) :
    FourthDual F (boxSum s t (cut ω f (lift A₀) j)) (budget T W₀ E K) := by
  have hk := fr.kpos
  have hvp := fr.vpos
  have he := fr.epos
  have hw := fr.wpos
  have htp := fr.tpos
  have hm' := hvp.trans_le hm
  have hn' := zero_lt_one.trans_le hn
  have hc : N ≤ V^2 := by
    apply (mul_le_mul_iff_left₀ hvp).mp
    rw [← pow_succ]
    exact (mul_le_mul_of_nonneg_left hm hn'.le).trans (hprod.trans fr.size.cube)
  refine (interval_cut (F := F) (J := tensor ω f (lift A₀)) hs ht hsol
    (by positivity : 0 ≤ K^70*V^6*E^3) fr.depth_maximum j (fun u hus v hvt hv' =>
      fr.one_interval (fun _ hx => hu _ (hus hx)) hn hc (hf.subset hus)
        (fun _ hx => ht _ (hvt hx)) hv' hg)).mono ?_
  have hh : (s.card:ℝ)*t.card ≤ 4096^2*T := by
    refine (mul_le_mul (card_within hu (by positivity)) (card_within hv (by positivity))
      (by positivity) (by positivity)).trans ?_
    linarith only [hprod]
  have hsize : (4096:ℝ)^4 ≤ K^8 :=
    (by norm_num : (4096:ℝ)^4 ≤ 128^8).trans (pow_le_pow_left₀ (by norm_num) fr.large _)
  calc
    _ = K^78*V^6*E^3*((s.card:ℝ)*t.card)^2 := by ring
    _ ≤ K^78*(T^2*W₀)*E^3*(4096^2*T)^2 := by have := fr.size.flat; gcongr
    _ = K^78*4096^4*T^4*W₀*E^3 := by ring
    _ ≤ K^78*K^8*T^4*W₀*E^3 := by gcongr
    _ ≤ _ := by
      unfold budget
      rw [← pow_add]
      have := fr.control.one
      gcongr
      norm_num
end Frame

end Sift

end
end PrimeVariance
