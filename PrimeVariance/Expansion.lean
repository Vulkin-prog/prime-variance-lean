module

public import PrimeVariance.Comparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Products with a controlled third-order remainder -/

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

/-- The linear and quadratic parts are recorded before taking the average. -/
structure Expansion (δ A : ℝ) (x l b : ℂ) : Prop where
  scale : δ ∈ Set.Icc (0:ℝ) 1
  one : 1 ≤ A
  linear : ‖l‖ ≤ A*δ
  quadratic : ‖b‖ ≤ A*δ^2
  error : ‖x - (1+l+b)‖ ≤ A*δ^3

namespace Expansion
variable {x x' l l' b b' : ℂ}

theorem trivial (hs : δ ∈ Set.Icc (0:ℝ) 1) : Expansion δ 1 1 0 0 :=
  ⟨hs,le_rfl,by simpa using hs.1,by simpa using sq_nonneg δ,
    by have := hs.1; simp; positivity⟩

theorem mono (h : Expansion δ A x l b) (ha : A ≤ B) : Expansion δ B x l b := by
  have := h.scale.1
  exact ⟨h.scale,h.one.trans ha,h.linear.trans (by gcongr),h.quadratic.trans (by gcongr),
    h.error.trans (by gcongr)⟩

theorem conjugate (h : Expansion δ A x l b) : Expansion δ A (conj x) (conj l) (conj b) := by
  refine ⟨h.scale,h.one,by simpa using h.linear,by simpa using h.quadratic,?_⟩
  simpa only [map_sub,map_add,map_one,Complex.norm_conj] using
    (show ‖conj (x - (1+l+b))‖ ≤ A*δ^3 by rw [Complex.norm_conj]; exact h.error)

theorem main_bound (h : Expansion δ A x l b) : ‖1+l+b‖ ≤ 3*A := by
  have ha := zero_le_one.trans h.one
  have hl := h.linear.trans (mul_le_of_le_one_right ha h.scale.2)
  have hb := h.quadratic.trans (mul_le_of_le_one_right ha (pow_le_one₀ h.scale.1 h.scale.2))
  linarith only [h.one,norm_one (α := ℂ),hl,hb,norm_add_le (1:ℂ) l,norm_add_le (1+l) b]

theorem bound (h : Expansion δ A x l b) : ‖x‖ ≤ 4*A := by
  have he := h.error.trans (mul_le_of_le_one_right (zero_le_one.trans h.one)
    (pow_le_one₀ h.scale.1 h.scale.2))
  linarith only [he,h.main_bound,norm_le_norm_sub_add x (1+l+b)]

theorem mul (h : Expansion δ A x l b) (h' : Expansion δ B x' l' b') :
    Expansion δ (12*A*B) (x*x') (l+l') (b+b'+l*l') := by
  have hs := h.scale.1
  have ha := h.one
  have hb := h'.one
  have he : A + B ≤ 2*A*B := by
    linarith [le_mul_of_one_le_left (zero_le_one.trans hb) ha,
      le_mul_of_one_le_right (zero_le_one.trans ha) hb]
  have hp := mul_pos (zero_lt_one.trans_le ha) (zero_lt_one.trans_le hb)
  refine ⟨h.scale,by linarith,?_,?_,?_⟩
  · linarith only [norm_add_le l l',h.linear,h'.linear,mul_le_mul_of_nonneg_right he hs,
      mul_nonneg hp.le hs]
  · have hl := mul_le_mul h.linear h'.linear (norm_nonneg _) (by positivity)
    rw [← norm_mul] at hl
    linarith only [norm_add_le b b',norm_add_le (b+b') (l*l'),hl,h.quadratic,h'.quadratic,
      mul_le_mul_of_nonneg_right he (sq_nonneg δ),mul_nonneg hp.le (sq_nonneg δ)]
  · have heq : x*x' - (1+(l+l')+(b+b'+l*l')) =
        (x-(1+l+b))*x' + (1+l+b)*(x'-(1+l'+b')) + l*b' + b*l' + b*b' := by ring
    rw [heq]
    have hn (a b c d e : ℂ) : ‖a+b+c+d+e‖ ≤ ‖a‖+‖b‖+‖c‖+‖d‖+‖e‖ := by
      linarith only [norm_add_le a b,norm_add_le (a+b) c,norm_add_le (a+b+c) d,
        norm_add_le (a+b+c+d) e]
    apply (hn _ _ _ _ _).trans
    simp only [norm_mul]
    have h₁ := mul_le_mul h.error h'.bound (norm_nonneg _) (by positivity)
    have h₂ := mul_le_mul h.main_bound h'.error (norm_nonneg _) (by positivity)
    have h₃ := mul_le_mul h.linear h'.quadratic (norm_nonneg _) (by positivity)
    have h₄ := mul_le_mul h.quadratic h'.linear (norm_nonneg _) (by positivity)
    have h₅ := mul_le_mul h.quadratic h'.quadratic (norm_nonneg _) (by positivity)
    linarith only [h₁,h₂,h₃,h₄,h₅,mul_le_mul_of_nonneg_left h.scale.2
      (show 0 ≤ A*B*δ^3 by positivity),show 0 ≤ A*B*δ^3 by positivity]

theorem prod {X L Q : ι → ℂ} (s : Finset ι) (hs : δ ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ i ∈ s, Expansion δ A (X i) (L i) (Q i)) :
    Expansion δ ((12*A)^s.card) (∏ i ∈ s, X i) (∑ i ∈ s, L i)
      ((∑ i ∈ s, Q i) + ((∑ i ∈ s, L i)^2 - (∑ i ∈ s, (L i)^2))/2) := by
  induction s using Finset.induction_on with
  | empty => simpa using trivial hs
  | @insert i s hi ih =>
    have h := (he i (mem_insert_self _ _)).mul (ih fun j hj => he j (mem_insert_of_mem hj))
    rw [card_insert_of_notMem hi,pow_succ',prod_insert hi,sum_insert hi,sum_insert hi,sum_insert hi]
    convert h using 1
    ring

theorem prod_zero {X Q : ι → ℂ} (s : Finset ι) (hs : δ ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ i ∈ s, Expansion δ A (X i) 0 (Q i)) :
    Expansion δ ((12*A)^s.card) (∏ i ∈ s, X i) 0 (∑ i ∈ s, Q i) := by
  simpa only [sum_const_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,zero_div,add_zero] using
    prod (L := fun _ => 0) s hs he

end Expansion


end Gaussian

end
end PrimeVariance
