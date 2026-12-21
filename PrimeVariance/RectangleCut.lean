module

public import PrimeVariance.Paired
public import PrimeVariance.MainPairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact separation of a variable prefix, without Perron inversion -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Vaughan

open Mixed
open scoped Real SchwartzMap FourierTransform Topology

variable {ι : Type*} {F : Finset ι} {s t u v I : Finset ℕ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G V δ ε η ξ θ β a₀ b₀ x y z : ℝ}
variable {d q r e a n m j k p i l o : ℕ} {χ : DC q} {σ c : Sign}
variable {f g b : ℕ → ℂ} {ω : ι → ℕ → ℂ} {w : ι → ℝ} {J : ι → ℕ → ℕ → ℂ}
variable {W Φ : 𝓢(ℝ, ℂ)}

def total (F : Finset ι) (w : ι → ℝ) (J : ι → ℂ) :=
  ∑ i ∈ F, w i * ‖J i‖

theorem total_nonneg (hw : ∀ i ∈ F, 0 ≤ w i) (J : ι → ℂ) :
    0 ≤ total F w J := sum_nonneg fun i hi => mul_nonneg (hw i hi) (norm_nonneg _)

theorem total_add (hw : ∀ i ∈ F, 0 ≤ w i) (A B : ι → ℂ) :
    total F w (fun i => A i + B i) ≤ total F w A + total F w B := by
  unfold total
  rw [← sum_add_distrib]
  exact sum_le_sum fun i hi => by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw i hi)

theorem total_triangle {κ : Type*} (hw : ∀ i ∈ F, 0 ≤ w i) (s : Finset κ)
    (J : κ → ι → ℂ) :
    total F w (fun i => ∑ n ∈ s, J n i) ≤ ∑ n ∈ s, total F w (J n) := by
  unfold total
  rw [sum_comm (s := s)]
  exact sum_le_sum fun i hi => by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hw i hi)

def boxSum (s t : Finset ℕ) (J : ι → ℕ → ℕ → ℂ) (i : ι) :=
  ∑ m ∈ s, ∑ n ∈ t, J i m n

def prefixSum (s t : Finset ℕ) (k : ℕ → ℕ) (J : ι → ℕ → ℕ → ℂ) (i : ι) :=
  ∑ m ∈ s, ∑ n ∈ t with n ≤ k m, J i m n

def rectangle (F : Finset ι) (w : ι → ℝ) (s t : Finset ℕ) (J : ι → ℕ → ℕ → ℂ) (C : ℝ) :=
  ∀ u ⊆ s, ∀ v ⊆ t, total F w (boxSum u v J) ≤ C * √(u.card) * √(v.card)

theorem rectangle.subset (h : rectangle F w s t J C) (hu : u ⊆ s) (hv : v ⊆ t) :
    rectangle F w u v J C :=
  fun _ hu' _ hv' => h _ (Subset.trans hu' hu) _ (Subset.trans hv' hv)

theorem rectangle.bound (h : rectangle F w s t J C) (hc : 0 ≤ C)
    (hu : u ⊆ s) (hv : v ⊆ t) :
    total F w (boxSum u v J) ≤ C * √(s.card) * √(t.card) := by
  refine (h u hu v hv).trans ?_
  gcongr

theorem root_pair {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hy₁ : 0 ≤ y₁)
    (hy₂ : 0 ≤ y₂) :
    √x₁*√y₁ + √x₂*√y₂ ≤ √(x₁+x₂)*√(y₁+y₂) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [add_sq,mul_pow,mul_pow,mul_pow,Real.sq_sqrt hx₁,Real.sq_sqrt hx₂,
    Real.sq_sqrt hy₁,Real.sq_sqrt hy₂,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have he := sq_nonneg (√x₁*√y₂-√x₂*√y₁)
  rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt hx₁,Real.sq_sqrt hx₂,Real.sq_sqrt hy₁,
    Real.sq_sqrt hy₂] at he
  linarith


theorem step_prefix (s t : Finset ℕ) (d : ℕ → ℕ) (J : ι → ℕ → ℕ → ℂ) (i : ι) (h : ℕ) :
    prefixSum s t d J i =
      boxSum (s.filter fun m => ¬d m < h) (t.filter (· < h)) J i +
      (prefixSum (s.filter fun m => d m < h) (t.filter (· < h)) d J i +
      prefixSum (s.filter fun m => ¬d m < h) (t.filter fun n => ¬n < h) d J i) := by
  simp only [prefixSum,boxSum,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  by_cases hm : d m < h
  · simp only [hm,ite_true,not_true_eq_false,ite_false,add_zero,zero_add]
    refine sum_congr rfl fun n _ => ?_
    split_ifs <;> first | rfl | omega
  · simp only [hm,ite_true,not_false_eq_true,ite_false,zero_add,← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    split_ifs <;> first | omega | ring

theorem root_partition (s t : Finset ℕ) (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q] :
    √((s.filter p).card)*√((t.filter q).card) +
    √((s.filter fun m => ¬p m).card)*√((t.filter fun n => ¬q n).card) ≤
    √(s.card)*√(t.card) := by
  refine (root_pair (by positivity) (by positivity) (by positivity) (by positivity)).trans_eq ?_
  rw [← Nat.cast_add,← Nat.cast_add,card_filter_add_card_filter_not,card_filter_add_card_filter_not]


/-- The column estimate need only hold on sets satisfying a condition
that survives splitting a column interval into two consecutive pieces. -/
theorem cut_columns {P : Finset ℕ → Prop}
    (hleft : ∀ t, P t → ∀ b : ℕ, P (t.filter (· < b)))
    (hright : ∀ t, P t → ∀ b : ℕ, P (t.filter fun n => ¬n < b))
    (h : ∀ u ⊆ s, ∀ v ⊆ t, P v →
      total F w (boxSum u v J) ≤ C * √(u.card) * √(v.card))
    (hw : ∀ i ∈ F, 0 ≤ w i) (hc : 0 ≤ C) (hp : P t)
    (d : ℕ → ℕ) (k o : ℕ) (ht : ∀ n ∈ t, o ≤ n ∧ n < o + 2^k) :
    total F w (prefixSum s t d J) ≤
      (k+1:ℝ) * (C * √(s.card) * √(t.card)) := by
  induction k generalizing s t o with
  | zero =>
    have he : prefixSum s t d J = boxSum (s.filter fun m => o ≤ d m) t J := by
      ext1 i
      unfold prefixSum boxSum
      rw [sum_filter]
      refine sum_congr rfl fun m _ => ?_
      rw [sum_filter,ite_sum_zero]
      exact sum_congr rfl fun n hn => by simp only [show n = o by have := ht n hn; simp at this; omega]
    rw [he,Nat.cast_zero,zero_add,one_mul]
    refine (h _ (filter_subset _ _) t (Subset.refl _) hp).trans ?_
    gcongr
    exact filter_subset _ _
  | succ k ih =>
    let b := o+2^k
    let s₁ := s.filter (fun m => d m < b)
    let s₂ := s.filter (fun m => ¬d m < b)
    let t₁ := t.filter (fun n => n < b)
    let t₂ := t.filter (fun n => ¬n < b)
    have h₁ : ∀ n ∈ t₁, o ≤ n ∧ n < o+2^k := fun n hn =>
      ⟨(ht n (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩
    have h₂ : ∀ n ∈ t₂, b ≤ n ∧ n < b+2^k := by
      intro n hn
      obtain ⟨hn,hb⟩ := mem_filter.mp hn
      have hh := ht n hn
      rw [pow_succ] at hh
      unfold b at *
      omega
    have hs₁ : s₁ ⊆ s := filter_subset _ _
    have hs₂ : s₂ ⊆ s := filter_subset _ _
    have ht₁ : t₁ ⊆ t := filter_subset _ _
    have ht₂ : t₂ ⊆ t := filter_subset _ _
    rw [show prefixSum s t d J =
      (fun i => boxSum s₂ t₁ J i + (prefixSum s₁ t₁ d J i + prefixSum s₂ t₂ d J i)) from
        funext fun i => step_prefix s t d J i b]
    have hp₁ : P t₁ := hleft _ hp _
    have hp₂ : P t₂ := hright _ hp _
    have hmain : total F w (boxSum s₂ t₁ J) ≤ C * √(s.card) * √(t.card) := by
      refine (h s₂ hs₂ t₁ ht₁ hp₁).trans ?_
      gcongr
    refine (total_add hw _ _).trans ((add_le_add hmain
      ((total_add hw _ _).trans (add_le_add
        (ih (fun u hu v hv => h u (Subset.trans hu hs₁) v (Subset.trans hv ht₁)) hp₁ o h₁)
        (ih (fun u hu v hv => h u (Subset.trans hu hs₂) v (Subset.trans hv ht₂)) hp₂ b h₂)))).trans ?_)
    have hp : √(s₁.card)*√(t₁.card) + √(s₂.card)*√(t₂.card) ≤ √(s.card)*√(t.card) :=
      root_partition s t (fun m => d m < b) (fun n => n < b)
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ (k+1:ℝ)*C by positivity)]

/-- A rectangle estimate on all subsets survives any row-wise prefix
restriction. At each bisection the two residual problems have disjoint
row sets and disjoint column sets. -/
theorem rectangle.cut (h : rectangle F w s t J C) (hw : ∀ i ∈ F, 0 ≤ w i) (hc : 0 ≤ C)
    (d : ℕ → ℕ) (k o : ℕ) (ht : ∀ n ∈ t, o ≤ n ∧ n < o + 2^k) :
    total F w (prefixSum s t d J) ≤
      (k+1:ℝ) * (C * √(s.card) * √(t.card)) := by
  exact cut_columns (P := fun _ => True) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (fun u hu v hv _ => h u hu v hv) hw hc trivial d k o ht

end Vaughan

end
end PrimeVariance
