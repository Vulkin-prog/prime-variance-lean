module

public import PrimeVariance.PowerLoss
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The form of the mixed moment in the paper -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

open scoped SchwartzMap

variable {q : ℕ} {X x Z J H K P₀ P : ℝ} {a : ℝ → ℂ}
  {Φ : 𝓢(ℝ, ℂ)} {b : ℕ → ℂ} {I : Finset ℕ}

def primeSum (f : ℝ → ℂ) (x Z J : ℝ) (χ : DC q) :=
  ∑ n ∈ interval x (J*Z), mangoldtWeight (sample f x Z) n * χ n

def testAt (I : Finset ℕ) (b : ℕ → ℂ) (Φ : ℝ → ℂ) (x Z : ℝ) (m : ℤ) :=
  translate Φ x Z m * testWeight I b m

def testSum (I : Finset ℕ) (b : ℕ → ℂ) (Φ : ℝ → ℂ) (x Z : ℝ) (χ : DC q) :=
  ∑' m : ℤ, testAt I b Φ x Z m * χ m

def diagonal (f : ℝ → ℂ) (x Z J : ℝ) (I : Finset ℕ) (b : ℕ → ℂ) (Φ : ℝ → ℂ) :=
  ∑ n ∈ interval x (J*Z), mangoldtWeight (sample f x Z) n * conj (testAt I b Φ x Z n)

theorem testSum_zero (I : Finset ℕ) (b : ℕ → ℂ) (Φ : 𝓢(ℝ, ℂ)) (Z : ℝ) (χ : DC q) :
    testSum I b Φ 0 Z χ = test I b Φ Z χ := by
  simp only [testSum,testAt,translate,sub_zero,test]

theorem test_conj (I : Finset ℕ) (b : ℕ → ℂ) (Φ : 𝓢(ℝ, ℂ)) (x Z : ℝ) (m : ℤ) :
    conj (testAt I b Φ x Z m) =
      translate (Smooth.conjugate Φ) x Z m * testWeight I (fun l => conj (b l)) m := by
  simp only [testAt,testWeight,translate,map_mul, Smooth.conjugate_apply,
    map_sum,ramanujan_conj]

theorem error_eq (q : ℕ) (σ : Sign) (a : ℝ → ℂ) (x Z J : ℝ)
    (I : Finset ℕ) (b : ℕ → ℂ) (Φ : 𝓢(ℝ, ℂ)) :
    (∑ χ ∈ family q σ, primeSum a x Z J χ * conj (testSum I b Φ x Z χ)) -
        (family q σ).card * diagonal a x Z J I b Φ =
      discrepancy q σ (interval x (J*Z)) (sample a x Z)
        (translate (Smooth.conjugate Φ) x Z) I (fun l => conj (b l)) := by
  simp only [primeSum,testSum,diagonal,Complex.conj_tsum,map_mul,
    test_conj,discrepancy,paired,signal]

theorem Support.conjugate (h : Support I b P₀ P K) :
    Support I (fun l => conj (b l)) P₀ P K :=
  ⟨h.sqfree,h.lower,h.upper,fun l hl => by rw [Complex.norm_conj]; exact h.coeff l hl⟩

theorem Support.mono (h : Support I b P₀ P K) {U : ℝ} (hk : K ≤ U) : Support I b P₀ P U :=
  ⟨h.sqfree,h.lower,h.upper,fun _ hl => (h.coeff _ hl).trans
    (div_le_div_of_nonneg_right hk (Nat.cast_nonneg _))⟩

theorem Support.bandSharp (h : Bounds X K) (hp : 0 ≤ P) (hPX : P ≤ X) :
    Support (band P₀ P) sharp P₀ P K := by
  refine ⟨fun _ hl => band_sqfree hl, fun l hl => ((mem_band hp l).mp hl).1.1,
    fun l hl => ((mem_band hp l).mp hl).1.2,?_⟩
  intro l hl
  have hh := ((mem_band hp l).mp hl).1.2
  exact (sharp_norm_le _).trans (h.totient (Nat.pos_of_ne_zero (band_sqfree hl).ne_zero)
    (hh.trans hPX))

theorem UniformTwists.pairing (h : UniformTwists) (hf : BoundedVariationOn a (Set.Icc 0 J))
    (hΦ : Cutoff Φ J) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {x Z H P₀ P : ℝ}, Grid x Z J (2*X) → Gap q X Z H P₀ P →
      ∀ {I : Finset ℕ} {b : ℕ → ℂ}, Support I b P₀ P (X^(ε/15)) → ∀ σ : Sign,
      ‖(∑ χ ∈ family q σ, primeSum a x Z J χ * conj (testSum I b Φ x Z χ)) -
        (family q σ).card * diagonal a x Z J I b Φ‖ ≤ q * Z * (X^ε/H) := by
  have hw : Cutoff (Smooth.conjugate Φ) J := fun t ht =>
    hΦ t (fun h => ht (by simp [h]))
  filter_upwards [h.mixed hf hw he] with X hm q x Z H P₀ P g ha I b hI σ
  rw [error_eq]
  exact hm g ha hI.conjugate σ

end Mixed

end
end PrimeVariance
