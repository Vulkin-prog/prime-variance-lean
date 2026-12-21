module

public import PrimeVariance.TripleCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Second moment cost of two grouped factors -/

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
variable {C₀ D₀ : ArithmeticFunction ℝ}

structure Packed (A : ArithmeticFunction ℝ) (T K M : ℝ) : Prop where
  lower : 1 ≤ M
  length : M ≤ T
  short : Short A (4096*M)
  bound : Extend A T (K^12)

def price (K V E M : ℝ) := K^58*max (V^2) M*E*M

theorem Packed.trim (h : Packed A₀ T K M) (hj : (j:ℝ) ≤ T) (u : ZMod (modulus T))
    (ω : ι → ℕ → ℂ) :
    ∃ (s : Finset ℕ) (f : ℕ → ℂ), Within s (4096*M) ∧ Bounded f s (K^12) ∧
      ∀ i, modulated T j ω u A₀ i = poly s f (ω i) := by
  let s := (initial j).filter fun n : ℕ => (n:ℝ) ≤ 4096*M
  have hh : Within s T := fun _ h => ⟨(within_initial _ _ (mem_filter.mp h).1).1,
    (within_initial _ _ (mem_filter.mp h).1).2.trans hj⟩
  refine ⟨s,fun n => tone T u n * lift A₀ n,fun n hn => ⟨(hh n hn).1,(mem_filter.mp hn).2⟩,?_,?_⟩
  · intro n hn
    rw [norm_mul,tone_norm,one_mul]
    exact h.bound.lift_bound hh n hn
  · intro i
    unfold modulated poly
    symm
    refine sum_subset (filter_subset _ _) fun n hn hn' => ?_
    have hl : 4096*M < (n:ℝ) := lt_of_not_ge (fun hx => hn' (mem_filter.mpr ⟨hn,hx⟩))
    simp [lift,h.short _ hl]

namespace Frame
variable (fr : Frame F ω T V E K W₀)
include fr

theorem price_limit (hm : 1 ≤ M) (hn : 1 ≤ N) :
    (28*(4096*M*(4096*N))+16*(V^2*E))*
      (K*(4096*M*(K^12)^2*(4096*N*(K^12)^2))) ≤ price K V E (M*N) := by
  have hmp := zero_lt_one.trans_le hm
  have hnp := zero_lt_one.trans_le hn
  have hk := fr.kpos
  have he := fr.epos
  have hv := fr.vpos
  let R := max (V^2) (M*N)
  have hr : 0 ≤ R := le_trans (sq_nonneg _) (le_max_left _ _)
  have ha : M*N ≤ R*E := (le_max_right _ _).trans (le_mul_of_one_le_right hr fr.fixed)
  have hb : V^2*E ≤ R*E := mul_le_mul_of_nonneg_right (le_max_left _ _) he.le
  have h₁ : 28*(4096*M*(4096*N))+16*(V^2*E) ≤ K^5*R*E := by
    have hc : 469762064 ≤ K^5 := (by norm_num : (469762064:ℝ) ≤ 128^5).trans
      (pow_le_pow_left₀ (by norm_num) fr.large _)
    linarith only [ha,hb,mul_le_mul_of_nonneg_right hc (show 0 ≤ R*E by positivity)]
  have h₂ : (4096:ℝ)^2 ≤ K^4 := (by norm_num : (4096:ℝ)^2 ≤ 128^4).trans
    (pow_le_pow_left₀ (by norm_num) fr.large _)
  calc
    _ ≤ K^5*R*E*(K*(4096*M*(K^12)^2*(4096*N*(K^12)^2))) := by gcongr
    _ = 4096^2 * (K^54*R*E*(M*N)) := by ring
    _ ≤ K^4 * (K^54*R*E*(M*N)) := by gcongr
    _ = _ := by unfold price R; ring

theorem pair_cost (hj : (j:ℝ) ≤ T) (u : ZMod (modulus T))
    (ha : Packed A₀ T K M) (hb : Packed B₀ T K N) :
    ∑ i ∈ F, ‖modulated T j ω u A₀ i * modulated T j ω u B₀ i‖^2 ≤
      price K V E (M*N) := by
  obtain ⟨s,f,hs,hf,he⟩ := ha.trim hj u ω
  obtain ⟨t,g,ht,hg,he'⟩ := hb.trim hj u ω
  simp_rw [he,he']
  have hm := ha.lower
  have hn := hb.lower
  have hmp := zero_lt_one.trans_le hm
  have hnp := zero_lt_one.trans_le hn
  have hk := fr.kpos
  have hp := fr.epos
  have hd (k : ℕ) (h : 0 < k) (hle : (k : ℝ) ≤ 4096*M*(4096*N)) :
      (k.divisors.card : ℝ) ≤ K := by
    apply fr.control.small h
    refine hle.trans (le_trans ?_ fr.big)
    have h' := mul_le_mul ha.length hb.length hnp.le fr.tpos.le
    linarith only [h']
  have h₁ := hf.mass.trans (mul_le_mul_of_nonneg_right (card_within hs (by positivity))
    (sq_nonneg _))
  have h₂ := hg.mass.trans (mul_le_mul_of_nonneg_right (card_within ht (by positivity))
    (sq_nonneg _))
  refine (fr.sieve.product (by linarith) (by linarith) hs ht f g hd).trans
    (le_trans ?_ (fr.price_limit hm hn))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ h₂ (mass_nonneg _ _) (by positivity)) hk.le) (by positivity)
end Frame


/-- The two ways of using the three second moments. -/
def Fits (T V W M N L : ℝ) :=
  (M ≤ V ∧ N*L ≤ V^2) ∨
    max (V^2) (M*N) * max (V^2) (M*L) * max (V^2) (N*L) ≤ T^2*W

namespace Frame
variable (fr : Frame F ω T V E K W₀)
include fr

theorem prices
    (ht : x*y*z ≤ T^2)
    (hu : max (V^2) x * max (V^2) y * max (V^2) z ≤ T^2*W₀) :
    price K V E x * price K V E y * price K V E z ≤ K^174*T^4*W₀*E^3 := by
  have hk := fr.kpos
  have he := fr.epos
  have hw := fr.wpos
  calc
    _ = K^174*E^3*(x*y*z)*(max (V^2) x * max (V^2) y * max (V^2) z) := by
      unfold price
      ring
    _ ≤ K^174*E^3*T^2*(T^2*W₀) := by gcongr
    _ = _ := by ring

theorem triple_test (hj : (j:ℝ) ≤ T) (u : ZMod (modulus T))
    (ha : Packed A₀ T K M) (hb : Packed B₀ T K N) (hc : Packed C₀ T K L)
    (hp : M*N*L ≤ T) (hs : Fits T V W₀ M N L) :
    FourthDual F (fun i =>
      modulated T j ω u A₀ i * modulated T j ω u B₀ i * modulated T j ω u C₀ i)
        (K^174*T^4*W₀*E^3) := by
  have hm := zero_lt_one.trans_le ha.lower
  have hn := zero_lt_one.trans_le hb.lower
  have hl := zero_lt_one.trans_le hc.lower
  have he := pow_le_pow_left₀ (by positivity) hp 2
  rcases hs with ⟨h₁,h₂⟩|hs
  · have h₃ : max (V^2) (M*M) * max (V^2) (N*L) * max (V^2) (N*L) ≤ T^2*W₀ := by
      have := fr.vpos
      rw [max_eq_left (by rw [sq]; gcongr : M*M ≤ V^2),max_eq_left h₂]
      exact le_trans (le_of_eq (by ring)) fr.size.flat
    refine (three_tests ?_ (fr.pair_cost hj u ha ha) (fr.pair_cost hj u hb hc)
      (fr.pair_cost hj u hb hc)).mono (fr.prices
        (by linarith only [he]) h₃)
    intro i _
    simp only [norm_mul]
    ring
  · refine (three_tests ?_ (fr.pair_cost hj u ha hb) (fr.pair_cost hj u ha hc)
      (fr.pair_cost hj u hb hc)).mono (fr.prices
        (by linarith only [he]) hs)
    intro i _
    simp only [norm_mul]
    ring

theorem small_box (hj₀ : 0 < j) (hj : (j:ℝ) ≤ T)
    (ha : Packed A₀ T K M) (hb : Packed B₀ T K N) (hc : Packed C₀ T K L)
    (hp : M*N*L ≤ T) (hs : Fits T V W₀ M N L) :
    FourthDual F (twistAt (A₀*(B₀*C₀)) j ω) (budget T W₀ E K) := by
  have hk := fr.kpos
  have he := fr.epos
  have hw := fr.wpos
  refine (FourthDual.cut fr.sieve fr.height fr.control hj₀ hj (by positivity)
    (fun u => fr.triple_test hj u ha hb hc hp hs)).mono ?_
  have hK : 2*K ≤ K^2 := by rw [sq]; nlinarith [fr.large]
  calc
    _ ≤ (K^2)^4*(K^174*T^4*W₀*E^3) := by gcongr
    _ = K^182*T^4*W₀*E^3 := by ring
    _ ≤ _ := by
      unfold budget
      have := fr.control.one
      gcongr
      norm_num
end Frame

end Sift

end
end PrimeVariance
