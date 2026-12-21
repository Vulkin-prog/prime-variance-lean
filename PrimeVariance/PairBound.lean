module

public import PrimeVariance.EulerLocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform bound on differences of finite products -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Gaussian

open Complex (I exp)
open scoped Topology Real
variable {H Y L X C D A B x y u v r a b : ℝ} {w W Φ : 𝓢(ℝ, ℂ)} {k n p q : ℕ}
variable {σ τ : Equiv.Perm (Fin k)}
variable {ι : Type*} {δ : ℝ} {a₁ a₂ b₁ b₂ z t : ℂ}
variable {m : ℕ} [NeZero m] {V : Box k} {i j : Fin k}

structure PairBound (δ A : ℝ) (x y : ℂ) : Prop where
  left : ‖x‖ ≤ A
  right : ‖y‖ ≤ A
  diff : ‖x-y‖ ≤ A*δ

namespace PairBound
variable {x x' y y' : ℂ}

theorem one (h : 0 ≤ δ) : PairBound δ 1 1 1 := ⟨le_of_eq (norm_one), le_of_eq norm_one,by simpa⟩

theorem mono (h : PairBound δ A x y) (hd : 0 ≤ δ) (ha : A ≤ B) :
    PairBound δ B x y :=
  ⟨h.left.trans ha,h.right.trans ha,h.diff.trans (by gcongr)⟩

theorem scale (h : PairBound δ A x y) (ha : δ ≤ B) : PairBound B A x y :=
  ⟨h.left,h.right,h.diff.trans (mul_le_mul_of_nonneg_left ha ((norm_nonneg _).trans h.left))⟩

theorem conjugate (h : PairBound δ A x y) : PairBound δ A (conj x) (conj y) :=
  ⟨by simpa using h.left,by simpa using h.right,by simpa [← map_sub] using h.diff⟩

theorem mul (h : PairBound δ A x y) (h' : PairBound δ B x' y') :
    PairBound δ (2*A*B) (x*x') (y*y') := by
  have ha := (norm_nonneg _).trans h.left
  have hb := (norm_nonneg _).trans h'.left
  refine ⟨?_,?_,?_⟩
  · rw [norm_mul]
    exact (mul_le_mul h.left h'.left (norm_nonneg _) ha).trans (by nlinarith)
  · rw [norm_mul]
    exact (mul_le_mul h.right h'.right (norm_nonneg _) ha).trans (by nlinarith)
  · rw [show x*x' - y*y' = (x-y)*x' + y*(x'-y') by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    apply (add_le_add (mul_le_mul h.diff h'.left (norm_nonneg _) ((norm_nonneg _).trans h.diff))
      (mul_le_mul h.right h'.diff (norm_nonneg _) ha)).trans_eq
    ring

theorem prod {X Y : ι → ℂ} (s : Finset ι) (h : 0 ≤ δ)
    (he : ∀ i ∈ s, PairBound δ A (X i) (Y i)) :
    PairBound δ ((2*A)^s.card) (∏ i ∈ s, X i) (∏ i ∈ s, Y i) := by
  induction s using Finset.induction_on with
  | empty => simpa using one h
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,pow_succ',prod_insert hi,prod_insert hi]
    exact (he i (mem_insert_self _ _)).mul (ih fun j hj => he j (mem_insert_of_mem hj))

theorem rect {X Y : Fin k → Fin k → ℂ} (h : 0 ≤ δ)
    (he : ∀ i j, PairBound δ A (X i j) (Y i j)) :
    PairBound δ ((2*(2*A)^k)^k) (rectProd X) (rectProd Y) := by
  simpa only [rectProd,card_univ,Fintype.card_fin] using
    prod univ h (fun i _ => prod univ h (fun j _ => he i j))

theorem off {X Y : Fin k → Fin k → ℂ} (h : 0 ≤ δ)
    (he : ∀ i j, PairBound δ A (X i j) (Y i j)) :
    PairBound δ ((2*(2*A)^(k-1))^k) (offProd X) (offProd Y) := by
  have he' (i : Fin k) := prod (univ.erase i) h (fun j _ => he i j)
  simp only [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at he'
  simpa only [offProd,card_univ,Fintype.card_fin] using prod univ h fun i _ => he' i

theorem mean [Fintype ι] [Nonempty ι] {X Y : ι → ℂ}
    (h : ∀ i, PairBound δ A (X i) (Y i)) : PairBound δ A (avg X) (avg Y) :=
  ⟨avg_norm (fun i => (h i).left),avg_norm (fun i => (h i).right),
    by rw [← avg_sub]; exact avg_norm fun i => (h i).diff⟩

theorem inv (h : PairBound δ A x y) (hx : x ≠ 0) (hy : y ≠ 0)
    (hx' : ‖x⁻¹‖ ≤ 4) (hy' : ‖y⁻¹‖ ≤ 4) (ha : 1 ≤ A) : PairBound δ (16*A) x⁻¹ y⁻¹ := by
  refine ⟨hx'.trans (by linarith),hy'.trans (by linarith),?_⟩
  rw [show x⁻¹-y⁻¹ = -(x⁻¹*y⁻¹)*(x-y) by field_simp; ring,
    norm_mul,norm_neg,norm_mul]
  exact (mul_le_mul (mul_le_mul hx' hy' (norm_nonneg _) (by norm_num)) h.diff (norm_nonneg _)
    (by norm_num)).trans_eq (by ring)
end PairBound


end Gaussian

end
end PrimeVariance
