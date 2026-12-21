module

public import PrimeVariance.LogCode
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A separated sharp cutoff for three Dirichlet polynomials -/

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
variable {h b₁ b₂ l₁ l₂ r₁ r₂ : ℕ}

open Vaughan
variable {C₀ D₀ : ArithmeticFunction ℝ}

theorem padded_cut (h : k ≤ j) (A B : ArithmeticFunction ℝ) (ω : ι → ℕ → ℂ) (i : ι) :
    twistAt (A*B) k ω i = boxSum (initial j) (initial j) (cut ω (lift A) (lift B) k) i := by
  have hs : initial k ⊆ initial j := fun n hn =>
    (mem_prefix _ _).mpr ⟨((mem_prefix _ _).mp hn).1,((mem_prefix _ _).mp hn).2.trans h⟩
  rw [conv_eq,boxSum,boxSum]
  refine Eq.trans ?_ (sum_subset hs ?_)
  · refine sum_congr rfl fun m hm => sum_subset hs fun n hn hn' => ?_
    have hp := ((mem_prefix _ _).mp hn).1
    have hu : ¬m*n ≤ k := fun he => hn' ((mem_prefix _ _).mpr ⟨hp,
      (Nat.le_mul_of_pos_left _ ((mem_prefix _ _).mp hm).1).trans he⟩)
    simp only [cut,hyperbola,ite_eq_right hu]
  · intro m hm hm'
    refine sum_eq_zero fun n hn => ?_
    have hp := ((mem_prefix _ _).mp hm).1
    have hu : ¬m*n ≤ k := fun he => hm' ((mem_prefix _ _).mpr ⟨hp,
      (Nat.le_mul_of_pos_right _ ((mem_prefix _ _).mp hn).1).trans he⟩)
    simp only [cut,hyperbola,ite_eq_right hu]

theorem triple (hs : PolynomialSieve F ω D) (A B C : ArithmeticFunction ℝ)
    (j : ℕ) (i : ι) :
    twistAt (A*(B*C)) j ω i =
      ∑ m ∈ initial j, ∑ n ∈ initial j, ∑ l ∈ initial j,
        (if m*n*l ≤ j then (1:ℂ) else 0) * (lift A m * ω i m) *
          (lift B n * ω i n) * (lift C l * ω i l) := by
  rw [conv_eq,boxSum]
  refine sum_congr rfl fun m hm => ?_
  have hp := ((mem_prefix _ _).mp hm).1
  rw [linear_row hs _ _ _ _ hp,padded_cut (Nat.div_le_self _ _),boxSum,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  simp only [cut,hyperbola,tensor,hs.mul,Nat.le_div_iff_mul_le hp]
  rw [show n*l*m=m*n*l by ring]
  split <;> ring

def modulated (T : ℝ) (j : ℕ) (ω : ι → ℕ → ℂ) (u : ZMod (modulus T))
    (A : ArithmeticFunction ℝ) (i : ι) :=
  ∑ n ∈ initial j, tone T u n * lift A n * ω i n

theorem triple_cut (hs : PolynomialSieve F ω D) (hj₀ : 0 < j) (hj : (j:ℝ) ≤ T)
    (A B C : ArithmeticFunction ℝ) :
    twistAt (A*(B*C)) j ω = fun i => ∑ u : ZMod (modulus T),
      multiplier (bucket T j) u * (modulated T j ω u A i * modulated T j ω u B i *
        modulated T j ω u C i) := by
  ext1 i
  rw [triple hs]
  conv_rhs =>
    arg 2; ext u
    rw [show modulated T j ω u A i * modulated T j ω u B i * modulated T j ω u C i =
      modulated T j ω u C i * modulated T j ω u B i * modulated T j ω u A i by ring]
  simp only [modulated,sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun l hl => ?_
  rw [cut_expansion hj₀ hj hm hn hl]
  simp only [sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem FourthDual.cut (hs : PolynomialSieve F ω D) (ht : 4 ≤ T)
    (hb : Bounds (T^16) K) (hj₀ : 0 < j) (hj : (j:ℝ) ≤ T)
    (hc : 0 ≤ C)
    (h : ∀ u : ZMod (modulus T), FourthDual F (fun i =>
      modulated T j ω u A₀ i * modulated T j ω u B₀ i * modulated T j ω u C₀ i) C) :
    FourthDual F (twistAt (A₀*(B₀*C₀)) j ω) ((2*K)^4*C) := by
  have ht' : 0 ≤ T := by linarith
  have h₂ : bucket T j+1 < modulus T := below_modulus
    (by linarith [bucket_upper ht' hj₀ hj,sq_nonneg T])
  have he := spectral_mass hb (modulus_le ht) h₂
  rw [triple_cut hs hj₀ hj]
  refine (FourthDual.sum (c := fun u => ‖multiplier (bucket T j) u‖)
    hc (fun _ _ => norm_nonneg _) (fun u _ => (h u).scale _)).mono ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) he 4) hc

end Sift


end
end PrimeVariance
