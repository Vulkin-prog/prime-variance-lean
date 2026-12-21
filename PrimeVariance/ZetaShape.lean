module

public import PrimeVariance.Frequency
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The zeta quotient and its comparison with the matching kernel -/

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
variable {v₁ v₂ : Freq} {T g : ℝ} {z : ℂ}

def cross (F : ℂ → ℂ) (H : ℝ) (v w : Freq) :=
  F (aH H v + conj (aH H w)) * F (bH H v + conj (bH H w))

def side (F : ℂ → ℂ) (H : ℝ) (V : Box k) (i j : Fin k) :=
  (F (aH H (V.1 i) + bH H (V.1 j)))⁻¹ *
    (F (conj (aH H (V.2 i) + bH H (V.2 j))))⁻¹

/-- The polar factors join opposite sides. The regularizing factors join
distinct indices on the same side. -/
def shape (F : ℂ → ℂ) (H : ℝ) (V : Box k) :=
  rectProd (fun i j => cross F H (V.1 i) (V.2 j)) * offProd (side F H V)

def quotient (H : ℝ) (V : Box k) := shape zValue H V

variable {ι : Type*} [Fintype ι]

theorem rectProd_const {M : Type*} [CommMonoid M] (a : M) :
    rectProd (fun _ _ : Fin k => a) = a^(k*k) := by
  simp only [rectProd,prod_const,card_univ,Fintype.card_fin,pow_mul]

theorem offProd_const {M : Type*} [CommMonoid M] (a : M) :
    offProd (fun _ _ : Fin k => a) = a^((k-1)*k) := by
  simp only [offProd,prod_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,pow_mul]

theorem norm_rectProd (f : ι → ι → ℂ) : ‖rectProd f‖ = rectProd (fun i j => ‖f i j‖) := by
  simp only [rectProd,norm_prod]

theorem norm_offProd [DecidableEq ι] (f : ι → ι → ℂ) :
    ‖offProd f‖ = offProd (fun i j => ‖f i j‖) := by simp only [offProd,norm_prod]

theorem rect_quotient {f : ι → ι → ℂ} {g : ι → ι → ℝ}
    (hk : ∀ i j, ‖f i j‖ ≤ C / g i j * (C / g i j)) :
    ‖rectProd f‖ ≤ (C^2)^(Fintype.card ι * Fintype.card ι) / (rectProd g)^2 := by
  rw [norm_rectProd]
  apply (rectProd_le (fun _ _ => norm_nonneg _) hk).trans_eq
  simp only [rectProd,← sq,div_pow, prod_div_distrib,prod_const,card_univ,
    prod_pow]
  rw [← pow_mul (C^2),sq (Fintype.card ι)]

theorem off_quotient {f : Fin k → Fin k → ℂ} {g r : Fin k → Fin k → ℝ}
    (hk : ∀ i j, ‖f i j‖ ≤ C*g i j * (C*r i j)) :
    ‖offProd f‖ ≤ (C^2)^((k-1)*k) * (offProd g * offProd r) := by
  rw [norm_offProd]
  apply (offProd_le (fun _ _ => norm_nonneg _) (fun i j _ => hk i j)).trans_eq
  simp_rw [show ∀ x y : ℝ, C*x*(C*y) = C^2 * (x*y) from fun _ _ => by ring]
  rw [offProd_mul,offProd_mul,offProd_const]

theorem shape_bound (hH : 1 ≤ H) (V : Box k)
    (hc : ∀ {g : ℝ} {z : ℂ}, Located (spanBox V) g z →
      ‖zValue z‖ ≤ C/g ∧ ‖(zValue z)⁻¹‖ ≤ C*g) :
    ‖quotient H V‖ ≤ (C^2)^(k*k+(k-1)*k) * (matchConst k * total H V) := by
  have hh := zero_lt_one.trans_le hH
  have hi := span_one V
  have h₁ (i j : Fin k) : ‖cross zValue H (V.1 i) (V.2 j)‖ ≤
      C / sep H (V.1 i) (V.2 j) * (C / sep H (V.1 i) (V.2 j)) := by
    rw [cross,norm_mul]
    have hl := (hc (locate_a hH hi (left_span V i) (right_span V j))).1
    have hr := (hc (locate_b hH hi (left_span V i) (right_span V j))).1
    exact mul_le_mul hl hr (norm_nonneg _) ((norm_nonneg _).trans hl)
  have h₂ (i j : Fin k) : ‖side zValue H V i j‖ ≤
      C*sep H (V.1 i) (V.1 j) * (C*sep H (V.2 i) (V.2 j)) := by
    rw [side,norm_mul]
    have hl := (hc (locate_ab hH hi (left_span V i) (left_span V j))).2
    have hr := (hc (locate_ab hH hi (right_span V i) (right_span V j)).conjugate).2
    exact mul_le_mul hl hr (norm_nonneg _) ((norm_nonneg _).trans hl)
  have he := rect_quotient h₁
  rw [Fintype.card_fin] at he
  rw [quotient,shape,norm_mul]
  apply (mul_le_mul he (off_quotient h₂) (norm_nonneg _) ((norm_nonneg _).trans he)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (matching_bound hh V) (by positivity))
  rw [pow_add]
  unfold mesh across
  exact le_of_eq (by ring)


theorem poles_bound (hH : 1 ≤ H) (V : Box k)
    (hc : ∀ {g : ℝ} {z : ℂ}, Located (spanBox V) g z → ‖z⁻¹‖ ≤ C/g)
    (σ : Equiv.Perm (Fin k)) :
    ‖poles H σ V‖ ≤ (C^2)^k * along H σ V := by
  have ht := span_one V
  have hh (i : Fin k) : ‖pole H (V.1 i) (V.2 (σ i))‖ ≤
      C^2 * (sep H (V.1 i) (V.2 (σ i)))⁻¹^2 := by
    have hl := hc (locate_a hH ht (left_span V i) (right_span V (σ i)))
    have hr := hc (locate_b hH ht (left_span V i) (right_span V (σ i)))
    rw [pole,norm_mul]
    exact (mul_le_mul hl hr (norm_nonneg _) ((norm_nonneg _).trans hl)).trans_eq (by ring)
  rw [poles,norm_prod]
  apply (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hh i)).trans_eq
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rfl

theorem global_bound (k : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ {H : ℝ}, 1 ≤ H → ∀ V : Box k,
      ‖quotient H V‖ + ‖allPoles H V‖ ≤ C * spanBox V ^ N * total H V := by
  obtain ⟨B,hB,hb⟩ := zValue_bounds
  have hp : 0 < B := by linarith
  let m := k*k+(k-1)*k
  let n := 46*m
  let r := 46*k
  have := matchConst_pos k
  refine ⟨B^n * matchConst k + B^r,n+r,by positivity,?_⟩
  intro H hh V
  have ht := span_one V
  have hz := total_pos (zero_lt_one.trans_le hh) V
  have h₁ : ‖quotient H V‖ ≤ (((B*spanBox V)^23)^2)^m * (matchConst k * total H V) := by
    apply shape_bound hh V
    exact fun h => ⟨(hb h).1,(hb h).2.1⟩
  have h₂ : ‖allPoles H V‖ ≤ (((B*spanBox V)^23)^2)^k * total H V := by
    apply (norm_sum_le _ _).trans
    rw [total,mul_sum]
    exact sum_le_sum fun σ _ => poles_bound hh V (fun h => (hb h).2.2) σ
  have he (x : ℝ) (a : ℕ) : ((x^23)^2)^a = x^(46*a) := by
    rw [pow_mul x 46, ← pow_mul x 23]
  rw [he, mul_pow, show 46*m = n from rfl] at h₁
  rw [he, mul_pow, show 46*k = r from rfl] at h₂
  apply (add_le_add h₁ h₂).trans
  rw [add_mul,add_mul]
  apply add_le_add
  · rw [show B^n * matchConst k * spanBox V ^ (n + r) * total H V =
      B^n * spanBox V ^ (n+r) * (matchConst k * total H V) by ring]
    have := pow_le_pow_right₀ ht (Nat.le_add_right n r)
    gcongr
  · have := pow_le_pow_right₀ ht (Nat.le_add_left r n)
    gcongr

end Gaussian

end
end PrimeVariance
