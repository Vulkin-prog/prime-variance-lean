module

public import PrimeVariance.VaughanIdentity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pruning the supports of a Dirichlet convolution -/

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

def lift (A : ArithmeticFunction ℝ) (n : ℕ) : ℂ := A n

def twistAt (A : ArithmeticFunction ℝ) (j : ℕ) (ω : ι → ℕ → ℂ) (i : ι) :=
  ∑ n ∈ initial j, lift A n * ω i n

theorem mem_prefix (n j : ℕ) : n ∈ initial j ↔ 0 < n ∧ n ≤ j := by
  rw [mem_initial (by positivity)]
  simp

theorem init_eq (j : ℕ) : initial j = Icc 1 j := by simp [initial]

theorem conv_eq (A B : ArithmeticFunction ℝ) (ω : ι → ℕ → ℂ) (j : ℕ) :
    twistAt (A*B) j ω = boxSum (initial j) (initial j) (cut ω (lift A) (lift B) j) := by
  ext1 i
  have he (n : ℕ) (_hn : n ∈ initial j) :
      lift (A*B) n * ω i n = ∑ d ∈ n.divisors, tensor ω (lift A) (lift B) i d (n/d) := by
    rw [lift,ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal
      (fun d j => A d * B j),Complex.ofReal_sum,sum_mul]
    refine sum_congr rfl fun d hd => ?_
    rw [tensor,lift,lift,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd),Complex.ofReal_mul]
  rw [twistAt,sum_congr rfl he, sum_pairs (within_initial (j:ℝ))
    (tensor ω (lift A) (lift B) i),boxSum]
  refine sum_congr rfl fun d hd => ?_
  rw [partners,sum_filter]
  refine sum_congr rfl fun n hn => ?_
  have hi := Nat.mul_pos ((mem_prefix _ _).mp hd).1 ((mem_prefix _ _).mp hn).1
  simp only [mem_prefix,hi,true_and,cut,hyperbola]

theorem twistAt_add (A B : ArithmeticFunction ℝ) (j : ℕ) (ω : ι → ℕ → ℂ) (i : ι) :
    twistAt (A+B) j ω i = twistAt A j ω i + twistAt B j ω i := by
  rw [twistAt,twistAt,twistAt,← sum_add_distrib]
  exact sum_congr rfl fun n _ => by
    rw [← add_mul]
    congr 1
    exact Complex.ofReal_add _ _

theorem twistAt_sub (A B : ArithmeticFunction ℝ) (j : ℕ) (ω : ι → ℕ → ℂ) (i : ι) :
    twistAt (A-B) j ω i = twistAt A j ω i - twistAt B j ω i := by
  rw [twistAt,twistAt,twistAt,← sum_sub_distrib]
  exact sum_congr rfl fun n _ => by
    rw [← sub_mul]
    congr 1
    exact Complex.ofReal_sub _ _

theorem total_sub (hw : ∀ i ∈ F, 0 ≤ w i) (A B : ι → ℂ) :
    total F w (fun i => A i - B i) ≤ total F w A + total F w B := by
  unfold total
  rw [← sum_add_distrib]
  exact sum_le_sum fun i hi => by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (hw i hi)

def Short (A : ArithmeticFunction ℝ) (Z : ℝ) := ∀ n : ℕ, Z < (n:ℝ) → A n = 0

def Long (A : ArithmeticFunction ℝ) (Z : ℝ) := ∀ n : ℕ, (n:ℝ) ≤ Z → A n = 0

theorem low_short (A : ArithmeticFunction ℝ) (U : ℝ) : Short (low U A) U :=
  fun _ hn => ite_eq_right (not_le.mpr hn)
theorem high_long (A : ArithmeticFunction ℝ) (U : ℝ) : Long (high U A) U :=
  fun _ hn => by rw [high_apply,ite_eq_right (not_lt.mpr hn)]

theorem Short.mono (h : Short A₀ x) (hxy : x ≤ y) : Short A₀ y :=
  fun n hn => h n (hxy.trans_lt hn)

theorem Long.mono (h : Long A₀ y) (hxy : x ≤ y) : Long A₀ x :=
  fun n hn => h n (hn.trans hxy)

theorem Long.left (h : Long A₀ U) (hu : 0 < U)
    (hj : (j:ℝ) ≤ T) (hm : A₀ m ≠ 0) (hn : m*n ≤ j) :
    (n:ℝ) ≤ T/U := by
  rw [le_div_iff₀ hu,mul_comm]
  have h₀ : U ≤ m := le_of_not_gt fun he => hm (h _ he.le)
  exact (mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg n)).trans
    (by rw [← Nat.cast_mul]; exact (Nat.cast_le.mpr hn).trans hj)

def Extend (A : ArithmeticFunction ℝ) (T K : ℝ) :=
  ∀ n : ℕ, 0 < n → (n:ℝ) ≤ T → |A n| ≤ K

theorem Extend.lift_bound (h : Extend A₀ T K) (hs : Within s T) :
    Bounded (lift A₀) s K := by
  intro n hn
  rw [lift,Complex.norm_real,Real.norm_eq_abs]
  exact h n (hs n hn).1 (hs n hn).2

theorem Extend.high (h : Extend A₀ T K) (hK : 0 ≤ K) (U : ℝ) :
    Extend (high U A₀) T K := by
  intro n hn ht
  rw [high_apply]
  split
  · exact h n hn ht
  · rwa [abs_zero]


theorem twistAt_trim (_hx : 0 ≤ x) (h : ∀ m n : ℕ, m*n ≤ j → A₀ m ≠ 0 → B₀ n ≠ 0 →
    (m:ℝ) ≤ x ∧ (n:ℝ) ≤ x) (ω : ι → ℕ → ℂ) :
    twistAt (A₀*B₀) j ω = boxSum ((initial j).filter fun m => (m:ℝ) ≤ x)
      ((initial j).filter fun m => (m:ℝ) ≤ x) (cut ω (lift A₀) (lift B₀) j) := by
  ext1 i
  rw [conv_eq,boxSum,boxSum,sum_filter]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_filter,ite_sum_zero]
  refine sum_congr rfl fun n _ => ?_
  by_cases hm : A₀ m = 0
  · simp [cut,hyperbola,tensor,lift,hm]
  by_cases hn : B₀ n = 0
  · simp [cut,hyperbola,tensor,lift,hn]
  by_cases hp : m*n ≤ j
  · rw [ite_eq_left (h _ _ hp hm hn).1,ite_eq_left (h _ _ hp hm hn).2]
  · simp [cut,hyperbola,hp]

theorem Boxes.convolution (h : Boxes F w ω T U K C) (hw : ∀ i ∈ F, 0 ≤ w i)
    (hc : 0 ≤ C) (hk : (depth T:ℝ)+1 ≤ K^2)
    (hT : 1 ≤ T) (hu : 1 ≤ U) (ha : Extend A₀ T K) (hb : Extend B₀ T K)
    (hs : Short A₀ (T/U) ∨ Long B₀ U) (ht : Short B₀ (T/U) ∨ Long A₀ U)
    (hj : (j:ℝ) ≤ T) :
    total F w (twistAt (A₀*B₀) j ω) ≤ 2*K^6*C*√T := by
  have ht' := zero_lt_one.trans_le hT
  have hu' := zero_lt_one.trans_le hu
  let s := (initial j).filter fun m : ℕ => (m:ℝ) ≤ T/U
  have h₁ : Within s (T/U) := by
    intro n hn
    obtain ⟨hl,hr⟩ := mem_filter.mp hn
    exact ⟨(within_initial _ _ hl).1,hr⟩
  have h₂ : Within s T := fun n hn =>
    ⟨(h₁ n hn).1,(h₁ n hn).2.trans (div_le_self ht'.le hu)⟩
  refine le_trans (le_of_eq (congrArg (total F w) (twistAt_trim (by positivity : 0 ≤ T/U)
    ?_ ω))) (h.typeII hw hc hk hT hu h₁ h₁ (ha.lift_bound h₂) (hb.lift_bound h₂) hj)
  intro m n hp hm hn
  constructor
  · rcases hs with hs | hs
    · exact le_of_not_gt fun he => hm (hs _ he)
    · exact hs.left hu' hj hn (by rwa [mul_comm])
  · rcases ht with ht | ht
    · exact le_of_not_gt fun he => hn (ht _ he)
    · exact ht.left hu' hj hm hp

end Vaughan

end
end PrimeVariance
