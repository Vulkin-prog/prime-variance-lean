module

public import PrimeVariance.Vaughan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two prices of a rectangular block -/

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
variable {A₀ B₀ : ArithmeticFunction ℝ}
variable {E Δ : ℝ}

/-- The factor on the second polynomial may be measured in mean square. -/
def Weighted (F : Finset ι) (w : ι → ℝ) (ω : ι → ℕ → ℂ) (N A : ℝ) : Prop :=
  ∀ {s : Finset ℕ}, Within s (2*N) → ∀ f : ℕ → ℂ,
    ∑ i ∈ F, (w i * ‖poly s f (ω i)‖)^2 ≤ A * PrimeVariance.mass s f

theorem plain (h : PolynomialSieve F ω D) (hm : 1 ≤ M)
    (hs : Within s (2*M)) (f : ℕ → ℂ) :
    ∑ i ∈ F, ‖poly s f (ω i)‖^2 ≤ 64*(M+D) * PrimeVariance.mass s f := by
  refine (h.bound (by linarith : 1 ≤ 2*M) hs f).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith [h.nonneg]) (mass_nonneg _ _)

theorem weighted_of_max (h : PolynomialSieve F ω D) (hn : 1 ≤ N)
    (hw : ∀ i ∈ F, 0 ≤ w i) (hp : ∀ i ∈ F, w i ≤ B) :
    Weighted F w ω N (B^2*(64*(N+D))) := by
  intro s hs f
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (plain h hn hs f) (sq_nonneg _))
  rw [mul_sum]
  exact sum_le_sum fun i hi => by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hw _ hi) (hp _ hi) 2) (sq_nonneg _)

theorem box_norm (h : PolynomialSieve F ω D) (hm : 1 ≤ M) (hA : 0 ≤ A)
    (hw : Weighted F w ω N A)
    (hs : Within s (2*M)) (ht : Within t (2*N)) (hf : Bounded f s K) (hg : Bounded g t K) :
    total F w (boxSum s t (tensor ω f g)) ^ 2 ≤
      64*(M+D)*A*K^4 * ((s.card:ℝ)*t.card) := by
  have hd := h.nonneg
  have hm' := zero_le_one.trans hm
  have he : total F w (boxSum s t (tensor ω f g)) =
      ∑ i ∈ F, ‖poly s f (ω i)‖ * (w i * ‖poly t g (ω i)‖) := by
    exact sum_congr rfl fun i _ => by rw [box_product h,norm_mul,mul_left_comm]
  rw [he]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  have h₁ := (plain h hm hs f).trans (mul_le_mul_of_nonneg_left hf.mass (by positivity))
  have h₂ := (hw ht g).trans (mul_le_mul_of_nonneg_left hg.mass hA)
  exact (mul_le_mul h₁ h₂ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq (by ring)

theorem boxes_of_weighted (h : PolynomialSieve F ω D) (hc : 0 ≤ C)
    (hprice : ∀ {M N : ℝ}, 1 ≤ N → N ≤ M → M ≤ T/U → M*N ≤ T →
      ∃ A : ℝ, 0 ≤ A ∧ Weighted F w ω N A ∧ 64*(M+D)*A*K^4 ≤ C^2) :
    Boxes F w ω T U K C := by
  intro M N hn hm hu hp s t f g hs ht hf hg
  obtain ⟨A,ha,hw,he⟩ := hprice hn hm hu hp
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _),mul_assoc]
  exact (box_norm h (hn.trans hm) ha hw hs ht hf hg).trans
    (mul_le_mul_of_nonneg_right he (by positivity))

theorem weight_sum
    (hone : ∀ i ∈ F, ω i 1 = 1) (hw : Weighted F w ω 1 A) :
    (∑ i ∈ F, w i)^2 ≤ F.card * A := by
  have hh := hw (s := {1}) (by simp [Within]) (fun _ => 1)
  have he : ∑ i ∈ F, w i^2 ≤ A := by
    refine le_trans ?_ (hh.trans_eq ?_)
    · exact le_of_eq (sum_congr rfl fun i hi => by simp [poly,hone i hi])
    · simp [PrimeVariance.mass]
  have hc := sum_mul_sq_le_sq_mul_sq F (fun _ => (1:ℝ)) w
  exact le_trans (by simpa using hc) (mul_le_mul_of_nonneg_left he
    (Nat.cast_nonneg (α := ℝ) F.card))

end Vaughan


end
end PrimeVariance
