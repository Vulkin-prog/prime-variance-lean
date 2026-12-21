module

public import PrimeVariance.RootAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The quadratic term of a finite phase average -/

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

theorem Expansion.mean [Fintype ι] [Nonempty ι] {X L Q : ι → ℂ}
    (h : ∀ i, Expansion δ A (X i) (L i) (Q i)) :
    Expansion δ A (avg X) (avg L) (avg Q) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨(h i).scale,(h i).one,avg_norm fun j => (h j).linear,
    avg_norm fun j => (h j).quadratic,?_⟩
  have he := avg_norm (f := fun j => X j - (1+L j+Q j)) (fun j => (h j).error)
  rwa [avg_sub,avg_add,avg_add,avg_const] at he

def linearTerm (a b z : ℂ) := conj z*b - z*a
def squareTerm (b z : ℂ) := (conj z*b)^2

theorem linear_mean (hm : 2 < m) (a b : ℂ) :
    avg (fun x : ZMod m => linearTerm a b (root x)) = 0 := by
  simp only [linearTerm,avg_sub,avg_right,avg_conj,root_mean hm,map_zero,zero_mul,sub_zero]

theorem square_mean (hm : 2 < m) (b : ℂ) :
    avg (fun x : ZMod m => squareTerm b (root x)) = 0 := by
  simp only [squareTerm,mul_pow,← map_pow,avg_right,avg_conj,root_square_mean hm,map_zero,zero_mul]

theorem linear_linear_mean (hm : 2 < m) (a b c d : ℂ) :
    avg (fun x : ZMod m => linearTerm a b (root x) * linearTerm c d (root x)) =
      -(a*d+b*c) := by
  have he (x : ZMod m) : linearTerm a b (root x) * linearTerm c d (root x) =
      root x^2 * (a*c) + conj (root x^2) * (b*d) - (a*d+b*c) := by
    unfold linearTerm
    rw [map_pow]
    linear_combination -(a*d+b*c) * root_conj x
  simp only [he,avg_sub,avg_add,avg_right,avg_conj,root_square_mean hm,avg_const,
    map_zero,zero_mul,add_zero,zero_sub]

theorem linear_conj_mean (hm : 2 < m) (a b c d : ℂ) :
    avg (fun x : ZMod m => linearTerm a b (root x) * conj (linearTerm c d (root x))) =
      a*conj c+b*conj d := by
  have he (x : ZMod m) : conj (linearTerm c d (root x)) =
      linearTerm (-conj d) (-conj c) (root x) := by simp [linearTerm,sub_eq_add_neg,add_comm]
  simp_rw [he,linear_linear_mean hm]
  ring

def offSum (f : Fin k → Fin k → ℂ) := ∑ i, ∑ j ∈ univ.erase i, f i j
def rectSum (f : Fin k → Fin k → ℂ) := ∑ i, ∑ j, f i j

theorem offSum_eq (f : Fin k → Fin k → ℂ) :
    offSum f = rectSum f - ∑ i, f i i := by
  rw [offSum,rectSum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [← sum_erase_add _ _ (mem_univ i),add_sub_cancel_right]



def firstPart (a b : Fin k → ℂ) (z : ℂ) := ∑ i, linearTerm (a i) (b i) z
def secondPart (a b : Fin k → ℂ) (z : ℂ) :=
  (∑ i, squareTerm (b i) z) + (firstPart a b z ^ 2 -
    (∑ i, linearTerm (a i) (b i) z ^ 2))/2

theorem firstPart_eq (a b : Fin k → ℂ) (z : ℂ) :
    firstPart a b z = linearTerm (∑ i, a i) (∑ i, b i) z := by
  simp only [firstPart,linearTerm,sum_sub_distrib,mul_sum]

theorem firstPart_mean (hm : 2 < m) (a b : Fin k → ℂ) :
    avg (fun x : ZMod m => firstPart a b (root x)) = 0 := by
  simp only [firstPart_eq,linear_mean hm]

theorem secondPart_mean (hm : 2 < m) (a b : Fin k → ℂ) :
    avg (fun x : ZMod m => secondPart a b (root x)) = -offSum (fun i j => a i * b j) := by
  have he (u v : ℂ) : avg (fun x : ZMod m => linearTerm u v (root x)^2) = -2*(u*v) := by
    simp_rw [sq,linear_linear_mean hm]
    ring
  simp only [secondPart,firstPart_eq,avg_add,avg_div,avg_sub,avg_sum,square_mean hm,
    sum_const_zero,zero_add,he,← mul_sum,offSum_eq,rectSum]
  simp only [← sum_mul]
  ring

theorem mixed_mean (hm : 2 < m) (a b c d : Fin k → ℂ) :
    avg (fun x : ZMod m => firstPart a b (root x) * conj (firstPart c d (root x))) =
      rectSum (fun i j => a i * conj (c j) + b i * conj (d j)) := by
  simp only [firstPart_eq,linear_conj_mean hm,rectSum,map_sum,
    sum_add_distrib,← mul_sum,← sum_mul]

def quadraticPart (a b : Freq → ℂ) (V : Box k) :=
  rectSum (fun i j => a (V.1 i) * conj (a (V.2 j)) + b (V.1 i) * conj (b (V.2 j))) -
    offSum (fun i j => a (V.1 i) * b (V.1 j) + conj (a (V.2 i) * b (V.2 j)))

theorem bundle_expansion (hm : 2 < m) (hs : δ ∈ Set.Icc (0:ℝ) 1)
    {F : ZMod m → Freq → ℂ} {a b : Freq → ℂ}
    (hf : ∀ x v, Expansion δ A (F x v) (linearTerm (a v) (b v) (root x))
      (squareTerm (b v) (root x))) (V : Box k) :
    Expansion δ (12*(12*A)^k*(12*A)^k) (avg fun x => bundle (F x) V) 0 (quadraticPart a b V) := by
  have ha (x : ZMod m) (v : Points k) :
      Expansion δ ((12*A)^k) (∏ i, F x (v i))
        (firstPart (a ∘ v) (b ∘ v) (root x)) (secondPart (a ∘ v) (b ∘ v) (root x)) := by
    simpa only [firstPart,secondPart,Function.comp_apply,card_univ,Fintype.card_fin] using
      Expansion.prod (ι := Fin k) univ hs (fun i _ => hf x (v i))
  have he := Expansion.mean (fun x => (ha x V.1).mul (ha x V.2).conjugate)
  rw [avg_add,avg_conj,firstPart_mean hm,firstPart_mean hm,map_zero,add_zero,
    avg_add,avg_add,avg_conj,secondPart_mean hm,secondPart_mean hm,mixed_mean hm] at he
  unfold bundle
  convert he using 1
  simp only [quadraticPart,offSum,Function.comp_apply,sum_add_distrib,map_neg,map_sum]
  ring

end Gaussian

end
end PrimeVariance
