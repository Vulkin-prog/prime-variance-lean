module

public import PrimeVariance.ShiftInterval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform estimates on centred prime sums and partial intervals -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

/-- The expected prime contribution of one character. -/
def pole {m : ℕ} (χ : DC m) : ℂ := if χ = 1 then 1 else 0

def centred {m : ℕ} (χ : DC m) (n : ℕ) := (Λ n : ℂ) * χ n - pole χ

/-- All characters are allowed, with the pole contribution subtracted. -/
structure SharpTwists (X B : ℝ) : Prop where
  nonneg : 0 ≤ B
  bound : ∀ {m : ℕ} [NeZero m], (m : ℝ) ≤ X^2 → ∀ χ : DC m, ∀ j : ℕ, (j : ℝ) ≤ X →
    ‖∑ n ∈ Icc 1 j, centred χ n‖ ≤ B

def UniformTwists : Prop := ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℝ in atTop,
  SharpTwists (2*X) (Real.sqrt X * X^δ)

variable {m o p j : ℕ} {X B D Z J x : ℝ} {a : ℕ → ℂ}

theorem interval_prefix (hj : j ∈ Ioc o p) :
    (Ioc o p).filter (fun n => n ≤ j) = Ioc o j := by
  simp only [mem_Ioc] at hj
  ext n
  simp only [mem_filter,mem_Ioc]
  omega

theorem interval_diff (a : ℕ → ℂ) (h : o ≤ j) :
    ∑ n ∈ Ioc o j, a n = (∑ n ∈ Icc 1 j, a n) - ∑ n ∈ Icc 1 o, a n := by
  have he : Icc 1 j = Ioc o j ∪ Icc 1 o := by
    ext n
    simp only [mem_union,mem_Ioc,mem_Icc]
    omega
  rw [eq_sub_iff_add_eq,he,sum_union]
  exact disjoint_left.mpr fun n hn hn' => (mem_Ioc.mp hn).1.not_ge (mem_Icc.mp hn').2

theorem SharpTwists.interval [NeZero m] (h : SharpTwists X B)
    (hm : (m : ℝ) ≤ X^2) (χ : DC m) (hj : o ≤ j) (hx : (j : ℝ) ≤ X) :
    ‖∑ n ∈ Ioc o j, centred χ n‖ ≤ 2*B := by
  rw [interval_diff _ hj,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h.bound hm χ j hx)
    (h.bound hm χ o ((Nat.cast_le.mpr hj).trans hx)))

theorem nontrivial [NeZero m] (hm : m ≠ 1) {χ : DC m} (hχ : χ ∈ primitive m) : χ ≠ 1 := by
  intro he
  rw [he,mem_primitive,DirichletCharacter.conductor_one] at hχ
  exact hm hχ.symm

theorem SharpTwists.prefixes (h : SharpTwists X B) (hN : Within (Ioc o p) X) :
    PrimeEstimate (Ioc o p) X (2*B) := by
  refine ⟨mul_nonneg (by norm_num) h.nonneg,?_⟩
  intro m hm₀ hm hx χ hχ j hj
  have hi := h.interval hx χ (mem_Ioc.mp hj).1.le (hN j hj).2
  rw [interval_prefix hj]
  simpa only [twist,centred,pole,ite_eq_right (nontrivial hm hχ),sub_zero] using hi

theorem Samples.abel (h : Samples o p a D) (g : ℕ → ℂ) (hB : 0 ≤ B)
    (hg : ∀ j ∈ Ioc o p, ‖∑ n ∈ Ioc o j, g n‖ ≤ B) :
    ‖∑ n ∈ Ioc o p, g n * a n‖ ≤ B * (2*D) := by
  have hD := h.nonneg
  have hl : Layers (Ioc o p) {0} (fun n _ => a n) (2*D) := by
    refine layers_of_diff (g := fun j => ‖a (j+1) - a j‖) hD (by positivity)
      (fun i hi _ _ => h.sup _ hi) (fun _ _ => norm_nonneg _) (fun _ _ _ _ => le_rfl) ?_
    rw [two_mul]
    exact add_le_add_left h.variation _
  obtain ⟨z,C,hc,hs,hz,he⟩ := hl
  have hi := separate he g (fun _ => 1)
  simp only [sum_singleton,mul_one] at hi
  rw [hi]
  apply le_trans _ (mul_le_mul_of_nonneg_left hs hB)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  rw [norm_mul,interval_prefix hj]
  exact mul_le_mul (hg j hj) (hz _ hj _ (mem_singleton_self _)) (norm_nonneg _) hB

theorem SharpTwists.weighted [NeZero m] (h : SharpTwists X B)
    (hm : (m : ℝ) ≤ X^2) (χ : DC m) (hN : Within (Ioc o p) X)
    (ha : Samples o p a D) :
    ‖∑ n ∈ Ioc o p, centred χ n * a n‖ ≤ 4*B*D := by
  have hb := h.nonneg
  apply (ha.abel _ (by positivity : 0 ≤ 2*B) (fun j hj =>
    h.interval hm χ (mem_Ioc.mp hj).1.le (hN j hj).2)).trans_eq
  ring

end Mixed

end
end PrimeVariance
