module

public import PrimeVariance.GroupCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Dyadic pieces of smooth or short factors -/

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

structure Admitted (p : Factor) (T K V : ℝ) : Prop extends p.Valid T K where
  regular : V < p.scale → ∃ (A : ArithmeticFunction ℝ) (s : Finset ℕ),
    Solid s ∧ Within s (4096*p.scale) ∧ Simple A T K ∧
    ∀ n : ℕ, p.fn n = if n ∈ s then A n else 0

def part (T : ℝ) (A : ArithmeticFunction ℝ) (i : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ∈ dyad (initial T) i then A n else 0,by simp⟩

def dyadic (T : ℝ) (A : ArithmeticFunction ℝ) (i : ℕ) : Factor :=
  ⟨part T A i,2^i,1⟩

def Elementary (A : ArithmeticFunction ℝ) (T K V : ℝ) :=
  Extend A T K ∧ (Short A V ∨ Simple A T K)

theorem part_apply (T : ℝ) (A : ArithmeticFunction ℝ) (i n : ℕ) :
    part T A i n = if n ∈ dyad (initial T) i then A n else 0 := rfl

theorem dyad_solid (T : ℝ) (i : ℕ) : Solid (dyad (initial T) i) := by
  intro m hm n hn k hmk hkn
  obtain ⟨hm,he⟩ := mem_filter.mp hm
  obtain ⟨hn,he'⟩ := mem_filter.mp hn
  have ht := (within_initial T _ hn).2
  have hx := (Nat.cast_nonneg _).trans ht
  exact mem_filter.mpr ⟨(mem_initial hx _).mpr ⟨(within_initial T _ hm).1.trans_le hmk,
    (Nat.cast_le.mpr hkn).trans ht⟩,le_antisymm
    ((Nat.log_mono_right hkn).trans_eq he') (he.symm.le.trans (Nat.log_mono_right hmk))⟩

theorem Elementary.piece (h : Elementary A₀ T K V) (hk : 1 ≤ K) (i : ℕ) :
    Admitted (dyadic T A₀ i) T K V := by
  have hs := dyad_range (within_initial T) i
  have he (n : ℕ) : (dyadic T A₀ i).fn n =
      if n ∈ dyad (initial T) i then A₀ n else 0 := rfl
  refine ⟨⟨one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2),?_,?_,?_⟩,?_⟩
  · intro n hn
    rw [he,ite_eq_right (fun h => not_lt.mpr (hs _ h).2.1 hn)]
  · intro n hn
    have hu : 2*(2:ℝ)^i < (n:ℝ) := by simpa [Sift.dyadic] using hn
    rw [he,ite_eq_right (fun h => not_lt.mpr (hs _ h).2.2 hu)]
  · intro n hn ht
    rw [he]
    split_ifs
    · simpa only [Sift.dyadic,pow_one] using h.1 n hn ht
    · simp [Sift.dyadic,zero_le_one.trans hk]
  · intro hx
    rcases h.2 with hlow|hsimple
    · refine ⟨ones,∅,by simp [Solid],by simp [Within],simple_ones _ hk,?_⟩
      intro n
      simp only [he,notMem_empty,ite_false]
      split
      · next hm => exact hlow _ (hx.trans_le (hs _ hm).2.1)
      · rfl
    · refine ⟨A₀,dyad (initial T) i,dyad_solid _ _,?_,hsimple,he⟩
      intro n hn
      refine ⟨(hs n hn).1,(hs n hn).2.2.trans ?_⟩
      change 2*(2:ℝ)^i ≤ 4096*2^i
      gcongr
      norm_num

theorem part_sum (ht : 0 ≤ T) (A : ArithmeticFunction ℝ) (hn : 0 < n) (hu : (n:ℝ) ≤ T) :
    (∑ i ∈ range (depth T), part T A i n) = A n := by
  have hh := (mem_initial ht n).mpr ⟨hn,hu⟩
  simp only [part_apply,dyad,mem_filter,hh,true_and,sum_ite_eq,
    depth_index (within_initial T) hh,ite_true]

theorem trimmed_product (j : ℕ) (h : Packed A₀ T K M)
    (he : ∀ n, B₀ n = if n ∈ t then C₀ n else 0) (ω : ι → ℕ → ℂ) :
    twistAt (A₀*B₀) j ω = boxSum ((initial j).filter fun n : ℕ => (n:ℝ) ≤ 4096*M)
      (t.filter (· ≤ j)) (cut ω (lift A₀) (lift C₀) j) := by
  have hp : (initial j).filter (· ∈ t) = t.filter (fun n => 0 < n ∧ n ≤ j) := by
    ext n
    simp [mem_prefix,and_comm]
  have ha (m : ℕ) : lift A₀ m = if (m:ℝ) ≤ 4096*M then lift A₀ m else 0 := by
    split
    · rfl
    · next hu => simp [lift,h.short m (lt_of_not_ge hu)]
  ext1 i
  rw [conv_eq,boxSum,boxSum,sum_filter]
  refine sum_congr rfl fun m _ => ?_
  rw [ite_sum_zero]
  have hsub : t.filter (fun n => 0 < n ∧ n ≤ j) ⊆ t.filter (· ≤ j) := by
    intro n hn
    exact mem_filter.mpr ⟨(mem_filter.mp hn).1,(mem_filter.mp hn).2.2⟩
  refine Eq.trans ?_ (sum_subset hsub ?_)
  · rw [← hp,sum_filter]
    refine sum_congr rfl fun n hn => ?_
    have he' : lift B₀ n = if n ∈ t then lift C₀ n else 0 := by simp only [lift,he n]; split <;> simp
    simp only [cut,hyperbola,tensor,he']
    conv_lhs => rw [ha m]
    split_ifs <;> simp
  · intro n hn hn'
    have hz : n = 0 := by
      by_contra! h
      exact hn' (mem_filter.mpr ⟨(mem_filter.mp hn).1,h.bot_lt,(mem_filter.mp hn).2⟩)
    simp [hz,cut,hyperbola,tensor,lift]


namespace Frame
variable (fr : Frame F ω T V E K W₀)
include fr

theorem has_long (hj : (j:ℝ) ≤ T) (ha : Admitted p₁ T K V)
    (hu : V < p₁.scale) (hg : ∀ p ∈ G, p.Valid T K)
    (hd : degree G ≤ 12) (hp : p₁.scale*volume G ≤ T) :
    FourthDual F (twistAt (p₁.fn * product G) j ω) (budget T W₀ E K) := by
  obtain ⟨A,t,hsol,hwt,hsimple,he⟩ := ha.regular hu
  have hn := volume_one hg
  have hu' := le_mul_of_one_le_left (zero_le_one.trans hn) ha.one
  have hpack : Packed (product G) T K (volume G) :=
    (bundle_valid fr.size.height fr.control hg).packed fr.control.one (hu'.trans hp) hd
  rw [mul_comm,trimmed_product j hpack he]
  let s := (initial j).filter fun n : ℕ => (n:ℝ) ≤ 4096*volume G
  have hs : Within s T := fun _ h => ⟨(within_initial _ _ (mem_filter.mp h).1).1,
    (within_initial _ _ (mem_filter.mp h).1).2.trans hj⟩
  have ht : Within (t.filter (· ≤ j)) T := fun n h =>
    ⟨(hwt n (mem_filter.mp h).1).1,(Nat.cast_le.mpr (mem_filter.mp h).2).trans hj⟩
  exact fr.long_box hs ht (hsol.init j)
    (fun n h => ⟨(hs n h).1,(mem_filter.mp h).2⟩) (fun n h => hwt n (mem_filter.mp h).1)
    hn hu.le (by rw [mul_comm]; exact hp) (hpack.bound.lift_bound hs) hsimple j

theorem all_pieces (hj₀ : 0 < j) (hj : (j:ℝ) ≤ T)
    (h : ∀ p ∈ G, Admitted p T K V) (hd : degree G ≤ 12) :
    FourthDual F (twistAt (product G) j ω) (budget T W₀ E K) := by
  have hg (p : Factor) (hp : p ∈ G) := (h p hp).toValid
  by_cases hv : volume G ≤ T
  swap
  · have hb := bundle_valid fr.size.height fr.control hg
    have hz (n : ℕ) (hn : n ∈ initial j) : product G n = 0 := hb.below n
      (((within_initial _ _ hn).2.trans hj).trans_lt (lt_of_not_ge hv))
    have ht (i : ι) : twistAt (product G) j ω i = 0 :=
      sum_eq_zero fun n hn => by simp [lift,hz _ hn]
    intro w _
    simp [total,ht]
    exact mul_nonneg fr.budget_nonneg (fourth_nonneg _ _)
  by_cases hs : ∀ p ∈ G, p.scale ≤ V
  · exact fr.reduced_box hj₀ hj ⟨hg,hs,hd,hv⟩
  push Not at hs
  obtain ⟨p,hp,hu⟩ := hs
  obtain ⟨G₁,G₂,rfl⟩ := List.mem_iff_append.mp hp
  have he : (G₁ ++ p::G₂).Perm (p::(G₁++G₂)) := List.perm_middle
  have hc : degree (p::(G₁++G₂)) ≤ 12 :=
    (he.map (fun p => p.degree+1)).sum_eq.symm.le.trans hd
  have hvol : volume (p::(G₁++G₂)) ≤ T := (he.map Factor.scale).prod_eq.symm.le.trans hv
  rw [show product (G₁++p::G₂) = product (p::(G₁++G₂)) from (he.map Factor.fn).prod_eq,product_cons]
  refine fr.has_long hj (h p (by simp)) hu
    (fun _ hx => hg _ (he.mem_iff.mpr (.tail _ hx))) ?_ ?_
  · rw [degree_cons] at hc
    omega
  · rwa [volume_cons] at hvol
end Frame

end Sift

end
end PrimeVariance
