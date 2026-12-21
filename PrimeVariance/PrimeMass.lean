module

public import PrimeVariance.Riemann
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The weighted prime number estimate on a real grid -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

open MeasureTheory
open scoped SchwartzMap

variable {f : ℝ → ℂ} {x Z J X B K P : ℝ} {I : Finset ℕ}

theorem schwartz_bv (Φ : 𝓢(ℝ, ℂ)) (J : ℝ) :
    BoundedVariationOn (⇑Φ) (Set.Icc 0 J) := by
  have hh : LipschitzWith ⟨cutoffSize Φ,size_nonneg Φ⟩ (⇑Φ) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm,Real.dist_eq]
      exact lipschitz_size Φ x y
  simpa only [Set.univ_inter] using hh.locallyBoundedVariationOn Set.univ 0 J
    (Set.mem_univ _) (Set.mem_univ _)

def product (f Φ : ℝ → ℂ) (t : ℝ) := f t * conj (Φ t)

theorem product_bv (hf : BoundedVariationOn f (Set.Icc 0 J)) (Φ : 𝓢(ℝ, ℂ)) :
    BoundedVariationOn (product f Φ) (Set.Icc 0 J) :=
  hf.smul (schwartz_bv (Smooth.conjugate Φ) J)

theorem SharpTwists.trivial (h : SharpTwists X B) (hX : 1 ≤ X) {j : ℕ} (hj : (j : ℝ) ≤ X) :
    ‖∑ n ∈ Icc 1 j, ((Λ n : ℂ) - 1)‖ ≤ B := by
  have hm : (↑(1:ℕ) : ℝ) ≤ X^2 := by rw [Nat.cast_one]; exact one_le_pow₀ hX
  have he (n : ℕ) : (1 : DC 1) n = 1 := by
    rw [Subsingleton.elim (n : ZMod 1) 1,map_one]
  simpa only [centred,pole,ite_true,he,mul_one] using h.bound hm 1 j hj

/-- A form that also accepts an ordinary prime number theorem with a weaker
error term, with no hypothesis about Dirichlet characters. -/
def PrimeMass (X B : ℝ) : Prop :=
  ∀ j : ℕ, (j : ℝ) ≤ X → ‖∑ n ∈ Icc 1 j, ((Λ n : ℂ) - 1)‖ ≤ B

theorem Grid.weighted (g : Grid x Z J X) (hJ : 1 ≤ J) (hb : 0 ≤ B)
    (hp : PrimeMass X B) (hf : BoundedVariationOn f (Set.Icc 0 J)) :
    ‖(∑ n ∈ interval x (J*Z), mangoldtWeight (sample f x Z) n) -
      Z * ∫ t in (0:ℝ)..J, f t‖ ≤ 4 * (B+1) * radius f J := by
  have ht := g.samples hf
  let G (n : ℕ) := (Λ n : ℂ) - 1
  have he (j : ℕ) (hj : j ∈ interval x (J*Z)) : ‖∑ n ∈ Ioc ⌊x⌋₊ j, G n‖ ≤ 2*B := by
    have hh := (mem_Ioc.mp hj).1.le
    have hjX := (g.within _ hj).2
    rw [interval_diff _ hh,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hp _ hjX)
      (hp _ ((Nat.cast_le.mpr hh).trans hjX)))
  have hh := ht.abel G (by positivity : 0 ≤ 2*B) he
  let A := ∑ n ∈ interval x (J*Z), sample f x Z n
  rw [← sub_add_sub_cancel _ A _]
  apply (norm_add_le _ _).trans
  refine le_trans (b := 2*B*(2*radius f J) + 4*radius f J) (add_le_add ?_ (g.riemann hJ hf)) (le_of_eq ?_)
  · simpa only [A,interval,mangoldtWeight,G,sub_mul,one_mul,sum_sub_distrib] using hh
  · ring

theorem diagonal_eq (f Φ : ℝ → ℂ) (x Z J : ℝ) (I : Finset ℕ) :
    diagonal f x Z J I sharp Φ = ∑ n ∈ interval x (J*Z),
      mangoldtWeight (sample (product f Φ) x Z) n * conj (testWeight I sharp n) := by
  refine sum_congr rfl fun n _ => ?_
  simp only [mangoldtWeight,testAt,translate,sample,product,Int.cast_natCast,map_mul]
  ring


def pairingIntegral (f Φ : ℝ → ℂ) (J : ℝ) : ℂ :=
  ∫ t in (0:ℝ)..J, product f Φ t

theorem Grid.signal (g : Grid x Z J X) (hJ : 1 ≤ J) (h : Bounds X K) (hP : 0 ≤ P)
    (hPX : P ≤ X) (hb : 0 ≤ B) (hp : PrimeMass X B)
    (hf : BoundedVariationOn f (Set.Icc 0 J)) {Φ : 𝓢(ℝ, ℂ)} (hk : radius (product f Φ) J ≤ K)
    (hI : Within I P) (hs : ∀ d ∈ I, Squarefree d) :
    ‖diagonal f x Z J I sharp Φ -
      (bandMass I : ℂ) * (Z * pairingIntegral f Φ J)‖ ≤
      2*P*K^2 + bandMass I * (4*(B+1)*radius (product f Φ) J) := by
  let A := ∑ n ∈ interval x (J*Z), mangoldtWeight (sample (product f Φ) x Z) n
  have he := product_bv hf Φ
  have ha (n : ℕ) (hn : n ∈ interval x (J*Z)) : ‖sample (product f Φ) x Z n‖ ≤ K :=
    ((g.samples he).sup n hn).trans hk
  rw [diagonal_eq, ← sub_add_sub_cancel _ ((bandMass I : ℂ)*A) _]
  refine (norm_add_le _ _).trans (add_le_add
    (arithmetic_signal h g.within hP hPX hI hs ha) ?_)
  rw [← mul_sub, norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (bandMass_nonneg _)]
  exact mul_le_mul_of_nonneg_left (g.weighted hJ hb hp he) (bandMass_nonneg _)
end Mixed

end
end PrimeVariance
