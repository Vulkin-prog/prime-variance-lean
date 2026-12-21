module

public import PrimeVariance.DensityScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An elementary criterion for a four-thirds moment -/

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

def FourthDual (F : Finset ι) (a : ι → ℂ) (B : ℝ) : Prop :=
  ∀ w : ι → ℝ, (∀ i ∈ F, 0 ≤ w i) → (total F w a)^4 ≤ B * ∑ i ∈ F, w i ^ 4

theorem fourth_nonneg (w : ι → ℝ) (F : Finset ι) : 0 ≤ ∑ i ∈ F, w i ^ 4 :=
  sum_nonneg fun _ _ => by positivity

theorem FourthDual.mono (h : FourthDual F a₁ B) (hb : B ≤ C) :
    FourthDual F a₁ C :=
  fun w hw => (h w hw).trans (mul_le_mul_of_nonneg_right hb (fourth_nonneg _ _))

theorem sqrt4 (b : ℝ) (hb : 0 ≤ b) : (√(√b))^4 = b := by
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hb]

theorem root_criterion (ha : 0 ≤ A) (hb : 0 ≤ B) :
    A^4 ≤ B ↔ A ≤ √(√B) := by
  have he := pow_le_pow_iff_left₀ ha
    (by positivity : 0 ≤ √(√B)) (by decide : (4:ℕ) ≠ 0)
  rw [sqrt4 _ hb] at he
  exact he

theorem FourthDual.sum {a : κ → ι → ℂ} {c : κ → ℝ} (hb : 0 ≤ B)
    (hc : ∀ j ∈ G₀, 0 ≤ c j)
    (h : ∀ j ∈ G₀, FourthDual F (a j) ((c j)^4*B)) :
    FourthDual F (fun i => ∑ j ∈ G₀, a j i) ((∑ j ∈ G₀, c j)^4*B) := by
  intro w hw
  let L := B * ∑ i ∈ F, w i ^ 4
  have hl : 0 ≤ L := mul_nonneg hb (fourth_nonneg _ _)
  have he : total F w (fun i => ∑ j ∈ G₀, a j i) ≤ (∑ j ∈ G₀, c j)*√(√L) := by
    refine (total_triangle hw _ _).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    have := hc j hj
    apply (pow_le_pow_iff_left₀ (total_nonneg hw _) (by positivity : 0 ≤ c j*√(√L))
      (by decide : (4:ℕ) ≠ 0)).mp
    rw [mul_pow,sqrt4 L hl]
    exact (h j hj w hw).trans_eq (by unfold L; ring)
  refine (pow_le_pow_left₀ (total_nonneg hw _) he _).trans_eq ?_
  rw [mul_pow,sqrt4 _ hl]
  unfold L
  ring

theorem FourthDual.sum_uniform {a : κ → ι → ℂ} (hb : 0 ≤ B)
    (h : ∀ j ∈ G₀, FourthDual F (a j) B) :
    FourthDual F (fun i => ∑ j ∈ G₀, a j i) ((G₀.card:ℝ)^4*B) := by
  simpa only [sum_const,nsmul_eq_mul,mul_one] using
    FourthDual.sum (a := a) (G₀ := G₀) (c := fun _ => 1) hb (fun _ _ => zero_le_one)
      (fun j hj => by simpa using h j hj)

theorem FourthDual.scale (h : FourthDual F a₁ B) (z : ℂ) :
    FourthDual F (fun i => z*a₁ i) (‖z‖^4*B) := by
  intro w hw
  have he : total F w (fun i => z*a₁ i) = ‖z‖ * total F w a₁ := by
    simp only [total,mul_sum,norm_mul,mul_left_comm]
  rw [he,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h w hw) (by positivity)

/-- Each variable occurs twice among the three tests. The two
occurrences may be in the same polynomial. -/
theorem three_tests {a : ι → ℂ}
    (he : ∀ i ∈ F, ‖a i‖^2 = ‖a₁ i‖ * ‖a₂ i‖ * ‖a₃ i‖)
    (h₁ : ∑ i ∈ F, ‖a₁ i‖^2 ≤ A) (h₂ : ∑ i ∈ F, ‖a₂ i‖^2 ≤ B)
    (h₃ : ∑ i ∈ F, ‖a₃ i‖^2 ≤ C) : FourthDual F a (A*B*C) := by
  intro w hw
  have ha := (sum_nonneg (fun _ _ => sq_nonneg _)).trans h₁
  have hb := (sum_nonneg (fun _ _ => sq_nonneg _)).trans h₂
  have hc := (sum_nonneg (fun _ _ => sq_nonneg _)).trans h₃
  have he' : total F w a = ∑ i ∈ F, √(w i ^ 2 * ‖a₁ i‖) * √(‖a₂ i‖ * ‖a₃ i‖) := by
    refine sum_congr rfl fun i hi => ?_
    have := hw i hi
    rw [← Real.sqrt_mul (by positivity),mul_assoc (w i^2),← mul_assoc ‖a₁ i‖,← he i hi,
      ← mul_pow,Real.sqrt_sq (by positivity)]
  have hs := sum_mul_sq_le_sq_mul_sq F (fun i => √(w i ^ 2 * ‖a₁ i‖))
    (fun i => √(‖a₂ i‖ * ‖a₃ i‖))
  simp only [(fun i : ι => Real.sq_sqrt (by positivity : 0 ≤ w i^2 * ‖a₁ i‖)),
    (fun i : ι => Real.sq_sqrt (by positivity : 0 ≤ ‖a₂ i‖ * ‖a₃ i‖))] at hs
  rw [he',show (4:ℕ) = 2*2 by decide,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) hs _).trans ?_
  rw [mul_pow]
  have hw' := sum_mul_sq_le_sq_mul_sq F (fun i => w i^2) (fun i => ‖a₁ i‖)
  simp only [← pow_mul] at hw'
  have hu := sum_mul_sq_le_sq_mul_sq F (fun i => ‖a₂ i‖) (fun i => ‖a₃ i‖)
  refine (mul_le_mul hw' hu (sq_nonneg _) ((sq_nonneg _).trans hw')).trans ?_
  have hn := fourth_nonneg w F
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hn)
    (mul_le_mul h₂ h₃ (by positivity) hb) (by positivity) (by positivity)).trans_eq (by ring)


theorem FourthDual.subset (h : FourthDual F a₁ B) {G : Finset ι} (hg : G ⊆ F) :
    FourthDual G a₁ B := by
  intro w hw
  have he : F.filter (· ∈ G) = G := filter_mem_eq_inter.trans (inter_eq_right.mpr hg)
  have ht := h (fun i => if i ∈ G then w i else 0)
    (fun i _ => by split; exact hw _ ‹_›; exact le_rfl)
  simpa only [total,ite_mul,zero_mul,ite_pow,zero_pow (by decide : (4:ℕ) ≠ 0),
    ← sum_filter,he] using ht

theorem cube_cancel (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^4 ≤ x*y^3) :
    x ≤ y := by
  rcases hx.eq_or_lt with he|he
  · exact he.symm.trans_le hy
  exact (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp
    (le_of_mul_le_mul_left ((show x*x^3 = x^4 by ring).le.trans h) he)

theorem FourthDual.high (h : FourthDual F a₁ B)
    (hh : ∀ i ∈ F, L ≤ ‖a₁ i‖) (hc : 0 ≤ C) (hB : B ≤ C^3*L) :
    ∑ i ∈ F, ‖a₁ i‖ ≤ C := by
  have he := h (fun _ => 1) (fun _ _ => zero_le_one)
  simp only [total,one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at he
  have ht : L*(F.card : ℝ) ≤ ∑ i ∈ F, ‖a₁ i‖ := by
    simpa only [sum_const,nsmul_eq_mul,mul_comm L] using sum_le_sum hh
  apply cube_cancel (by positivity) hc
  apply (he.trans (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _))).trans
  rw [mul_assoc,mul_comm (C^3)]
  exact mul_le_mul_of_nonneg_right ht (by positivity)

theorem FourthDual.low (h : FourthDual F a₁ B) (hb : 0 ≤ B)
    (hh : ∀ i ∈ F, ‖a₁ i‖ ≤ L) (hc : 0 ≤ C) (hB : B*L^2 ≤ C^3) :
    ∑ i ∈ F, ‖a₁ i‖^2 ≤ C := by
  have he := h (fun i => ‖a₁ i‖) (fun _ _ => norm_nonneg _)
  simp only [total,← sq] at he
  have ht : ∑ i ∈ F, ‖a₁ i‖^4 ≤ (∑ i ∈ F, ‖a₁ i‖^2) * L^2 := by
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [show (4:ℕ) = 2+2 by decide,pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hh i hi) 2) (sq_nonneg _)
  apply cube_cancel (by positivity) hc
  refine (he.trans (mul_le_mul_of_nonneg_left ht hb)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hB (by positivity)


/-- Truncating at a common height leaves a sparse part estimated in absolute
value and a second moment to which one can apply the adjoint sieve. -/
theorem split_values (hs : 0 < S) (he : 0 < E) (hw : 0 < W₀)
    (ht : 0 < T) (hk : 0 < K) (hr : 0 < R)
    (h : FourthDual F a₁ (K*T^4*W₀*E^3)) :
    ∃ L : ℝ, 0 < L ∧
      (∑ i ∈ F with L < ‖a₁ i‖, ‖a₁ i‖) ≤ T*√S*E/R ∧
      (∑ i ∈ F with ‖a₁ i‖ ≤ L, ‖a₁ i‖^2) ≤ K*R^2*T^2*W₀*E/S := by
  let L := K*R^3*T*W₀ / (S*√S)
  refine ⟨L,by unfold L; positivity,?_,?_⟩
  · have hh := h.subset (filter_subset (fun i => L < ‖a₁ i‖) F)
    apply hh.high (fun _ hi => (mem_filter.mp hi).2.le) (by positivity)
    apply le_of_eq
    unfold L
    field_simp
    exact (Real.sq_sqrt hs.le).symm
  · have hh := h.subset (filter_subset (fun i => ‖a₁ i‖ ≤ L) F)
    apply hh.low (by positivity) (fun _ hi => (mem_filter.mp hi).2) (by positivity)
    apply le_of_eq
    unfold L
    field_simp
    exact (Real.sq_sqrt hs.le).symm

end Sift

end
end PrimeVariance
