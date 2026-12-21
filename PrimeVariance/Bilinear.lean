module

public import PrimeVariance.Bisection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Type II from two weighted large sieve estimates -/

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

def tensor (ω : ι → ℕ → ℂ) (f g : ℕ → ℂ) (i : ι) (m n : ℕ) :=
  f m * g n * ω i (m*n)

def cut (ω : ι → ℕ → ℂ) (f g : ℕ → ℂ) (j : ℕ) :=
  hyperbola j (tensor ω f g)

theorem cut_swap (ω : ι → ℕ → ℂ) (f g : ℕ → ℂ) (j : ℕ) (s t : Finset ℕ) :
    boxSum s t (cut ω f g j) = boxSum t s (cut ω g f j) := by
  ext1 i
  rw [boxSum,boxSum,sum_comm]
  exact sum_congr rfl fun n _ => sum_congr rfl fun m _ => by
    rw [cut,cut,hyperbola,hyperbola,tensor,tensor,mul_comm m,mul_comm (f m)]

def Bounded (f : ℕ → ℂ) (s : Finset ℕ) (K : ℝ) := ∀ n ∈ s, ‖f n‖ ≤ K

theorem Bounded.subset (hf : Bounded f s K) (hu : u ⊆ s) : Bounded f u K :=
  fun _ hn => hf _ (hu hn)

theorem Bounded.mass (hf : Bounded f s K) : PrimeVariance.mass s f ≤ (s.card:ℝ)*K^2 :=
  (sum_le_sum (fun n hn => pow_le_pow_left₀ (norm_nonneg _) (hf n hn) 2)).trans_eq (by simp)

theorem box_product (hs : PolynomialSieve F ω D) (s t : Finset ℕ) (f g : ℕ → ℂ) (i : ι) :
    boxSum s t (tensor ω f g) i = poly s f (ω i) * poly t g (ω i) := by
  rw [boxSum,poly,poly,sum_mul]
  simp only [tensor,hs.mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Only the coefficient bounds and the lengths of the two polynomial
supports enter. The character family can have arbitrary nonnegative weights. -/
def Boxes (F : Finset ι) (w : ι → ℝ) (ω : ι → ℕ → ℂ) (T U K C : ℝ) :=
  ∀ {M N : ℝ}, 1 ≤ N → N ≤ M → M ≤ T/U → M*N ≤ T →
    ∀ {s t : Finset ℕ} {f g : ℕ → ℂ}, Within s (2*M) → Within t (2*N) →
    Bounded f s K → Bounded g t K →
    total F w (boxSum s t (tensor ω f g)) ≤ C*√(s.card)*√(t.card)

theorem Boxes.rectangle_of (h : Boxes F w ω T U K C)
    (hn : 1 ≤ N) (hm : N ≤ M) (hu : M ≤ T/U) (hp : M*N ≤ T)
    (hs : InScale s M) (ht : InScale t N) (hf : Bounded f s K) (hg : Bounded g t K) :
    rectangle F w s t (tensor ω f g) C := by
  intro u hus v hvt
  exact h hn hm hu hp (fun _ hx => hs.within _ (hus hx)) (fun _ hx => ht.within _ (hvt hx))
    (hf.subset hus) (hg.subset hvt)

theorem Boxes.dyadic (h : Boxes F w ω T U K C) (hw : ∀ i ∈ F, 0 ≤ w i)
    (hc : 0 ≤ C) (hk : (depth T:ℝ)+1 ≤ K^2)
    (hT : 1 ≤ T) (hu : 1 ≤ U)
    (hn : 1 ≤ N) (hm : N ≤ M) (hM : M ≤ T/U)
    (hs : InScale s M) (ht : InScale t N) (hs' : Within s (T/U)) (ht' : Within t (T/U))
    (hf : Bounded f s K) (hg : Bounded g t K) (hj : (j:ℝ) ≤ T) :
    total F w (boxSum s t (cut ω f g j)) ≤ K^2 * (C * (2*√T)) := by
  by_cases hp : T < M*N
  · rw [cut,big_product hs ht (by linarith) hj hp]
    positivity
  have he := le_of_not_gt hp
  have hr := h.rectangle_of hn hm hM he hs ht hf hg
  have hu' := div_le_self (zero_le_one.trans hT) hu
  have es : Within s T := fun m h => ⟨(hs' m h).1,(hs' m h).2.trans hu'⟩
  have et : Within t T := fun m h => ⟨(ht' m h).1,(ht' m h).2.trans hu'⟩
  refine (hyperbola_cut es et hr hw hc hk j).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  rw [← Real.sqrt_mul (by positivity)]
  have hn' := zero_le_one.trans hn
  have hm' := hn'.trans hm
  have hb := mul_le_mul (card_within hs.within (by positivity))
    (card_within ht.within (by positivity)) (by positivity) (by positivity)
  have hc' : (s.card:ℝ)*t.card ≤ 2^2*T := by linarith
  apply (Real.sqrt_le_sqrt hc').trans_eq
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by norm_num)]


theorem Boxes.typeII (h : Boxes F w ω T U K C) (hw : ∀ i ∈ F, 0 ≤ w i)
    (hc : 0 ≤ C) (hk : (depth T:ℝ)+1 ≤ K^2)
    (hT : 1 ≤ T) (hu : 1 ≤ U) (hs : Within s (T/U)) (ht : Within t (T/U))
    (hf : Bounded f s K) (hg : Bounded g t K) (hj : (j:ℝ) ≤ T) :
    total F w (boxSum s t (cut ω f g j)) ≤ 2*K^6*C*√T := by
  have h₀ := zero_le_one.trans hT
  have hle := div_le_self h₀ hu
  have es : Within s T := fun m h => ⟨(hs m h).1,(hs m h).2.trans hle⟩
  have et : Within t T := fun m h => ⟨(ht m h).1,(ht m h).2.trans hle⟩
  refine le_trans (total_dyad₂ hw es et (by linarith : (depth T:ℝ) ≤ K^2)
    (cut ω f g j) (C := K^2 * (C * (2*√T))) ?_ (by positivity)) (by apply le_of_eq; ring)
  intro i _ l _
  have hs₁ := dyad_range hs i
  have ht₁ := dyad_range ht l
  have hs₂ := dyad_within hs i
  have ht₂ := dyad_within ht l
  have hf' : Bounded f (dyad s i) K := hf.subset (filter_subset _ _)
  have hg' : Bounded g (dyad t l) K := hg.subset (filter_subset _ _)
  rcases (dyad s i).eq_empty_or_nonempty with h₁ | h₁
  · simp [total,boxSum,h₁]
    positivity
  rcases (dyad t l).eq_empty_or_nonempty with h₂ | h₂
  · simp [total,boxSum,h₂]
    positivity
  rcases le_total ((2:ℝ)^i) ((2:ℝ)^l) with he | he
  · rw [cut_swap]
    exact h.dyadic hw hc hk hT hu (one_le_pow₀ (by norm_num)) he
      (ht₁.upper ht₂ h₂) ht₁ hs₁ ht₂ hs₂ hg' hf' hj
  exact h.dyadic hw hc hk hT hu (one_le_pow₀ (by norm_num)) he
    (hs₁.upper hs₂ h₁) hs₁ ht₁ hs₂ ht₂ hf' hg' hj

end Vaughan

end
end PrimeVariance
