module

public import PrimeVariance.DividedShifts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform variation on displaced lattices -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Height

open Mixed
open scoped Real SchwartzMap FourierTransform Topology

variable {ι κ : Type*} {F : Finset ι} {G : Finset κ} {s t u v I : Finset ℕ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G₀ V δ ε η ξ θ β a₀ b₀ x y z : ℝ}
variable {d q r e a n m j k p i l o J b₁ b₂ l₁ l₂ r₁ r₂ : ℕ} {χ : DC q} {σ c : Sign}
variable {f g b : ℕ → ℂ} {ω : ι → ℕ → ℂ} {w : ι → ℝ} {Λ₀ : ℕ → ℝ}
variable {W Φ : 𝓢(ℝ, ℂ)} {φ ψ : ℝ → ℂ}
variable {A₀ B₀ C₀ D₀ : ArithmeticFunction ℝ}
variable {E Δ : ℝ} {v₁ τ ρ ν ℓ₀ α : ℝ} {w₁ w₂ : ι → ℂ}
variable {W₀ : ℝ} {a₁ a₂ a₃ : ι → ℂ} {t₀ i₀ j₀ : ℤ}

open MeasureTheory

open Vaughan Smooth
variable {h l₀ v₀ p₀ u₀ s₀ N₀ t₁ : ℕ} {k₀ : ℤ} {U₀ : Finset ℤ}

/-- Variation tested on arbitrary monotone samples. The constant is independent
of both the mesh and the location of the first sample. -/
def GridVariation (φ : ℝ → ℂ) (A : ℝ) : Prop :=
  ∀ y : ℕ → ℝ, Monotone y ∨ Antitone y → ∀ l : ℕ,
    ∑ j ∈ range l, ‖φ (y j) - φ (y (j+1))‖ ≤ A

theorem GridVariation.mono (h : GridVariation φ A) (hab : A ≤ B) :
    GridVariation φ B := fun y hy l => (h y hy l).trans hab

theorem GridVariation.add (h : GridVariation φ A) (g : GridVariation ψ B) :
    GridVariation (φ + ψ) (A+B) := by
  intro y hy l
  refine le_trans ?_ (add_le_add (h y hy l) (g y hy l))
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  simp only [Pi.add_apply, add_sub_add_comm]
  exact norm_add_le _ _

theorem GridVariation.scale (h : GridVariation φ A) (c : ℂ) :
    GridVariation (fun x => c * φ x) (‖c‖*A) := by
  intro y hy l
  simp only [← mul_sub, norm_mul, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (h y hy l) (norm_nonneg _)

theorem GridVariation.comp {g : ℝ → ℝ} (h : GridVariation φ A) (hg : Monotone g) :
    GridVariation (fun x => φ (g x)) A := by
  intro y hy
  exact h (g ∘ y) (hy.imp (hg.comp ·) (hg.comp_antitone ·))

theorem GridVariation.neg_arg (h : GridVariation φ A) :
    GridVariation (fun x => φ (-x)) A := by
  intro y hy
  apply h (-y)
  exact hy.symm.imp Antitone.neg Monotone.neg

theorem GridVariation.conjugate (h : GridVariation φ A) :
    GridVariation (fun x => conj (φ x)) A := by
  intro y hy l
  simpa only [← map_sub, Complex.norm_conj] using h y hy l

theorem GridVariation.of_regular (h : Exc.Regular φ A)
    (hs : ∀ x : ℝ, φ x ≠ 0 → -1 < x ∧ x < 3) : GridVariation φ (4*A) := by
  let g (x : ℝ) := min 3 (max (-1) x)
  have hg : Monotone g := fun _ _ hle => min_le_min le_rfl (max_le_max le_rfl hle)
  have bound (x : ℝ) : -1 ≤ g x ∧ g x ≤ 3 :=
    ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩
  have he (x : ℝ) : φ x = φ (g x) := by
    by_cases h₁ : x < -1
    · have he' : g x = -1 := by norm_num [g, max_eq_left h₁.le]
      rw [he']
      exact (show φ x = 0 by by_contra hh; linarith [(hs x hh).1]).trans
        (show φ (-1) = 0 by by_contra hh; exact lt_irrefl _ (hs _ hh).1).symm
    by_cases h₂ : 3 < x
    · have he' : g x = 3 := min_eq_left (h₂.le.trans (le_max_right _ _))
      rw [he']
      exact (show φ x = 0 by by_contra hh; linarith [(hs x hh).2]).trans
        (show φ 3 = 0 by by_contra hh; exact lt_irrefl _ (hs _ hh).2).symm
    simp [g, max_eq_right (not_lt.mp h₁), min_eq_right (not_lt.mp h₂)]
  intro y hy l
  have ha := h.nn
  calc
    _ ≤ A * ∑ j ∈ range l, |g (y j) - g (y (j+1))| := by
      rw [mul_sum]
      exact sum_le_sum fun j _ => by rw [he (y j),he (y (j+1))]; exact h.lipschitz _ _
    _ ≤ 4*A := by
      rw [mul_comm 4]
      refine mul_le_mul_of_nonneg_left ?_ ha
      have h₀ := bound (y 0)
      have hl := bound (y l)
      rcases hy with hy | hy
      · simp_rw [fun (j : ℕ) => abs_of_nonpos (sub_nonpos.mpr (hg (hy j.le_succ))),
          neg_sub, sum_range_sub (fun j => g (y j))]
        linarith
      · simp_rw [fun (j : ℕ) => abs_of_nonneg (sub_nonneg.mpr (hg (hy j.le_succ))),
          sum_range_sub' (fun j => g (y j))]
        linarith


open Paired

theorem positive_uniform {ω : ℕ → ℂ} (h : GridVariation W A)
    (hH : 0 < H) (hu : ∀ n : ℕ, ‖ω n‖ ≤ 1) (hp : ∀ j, ‖∑ n ∈ Icc 1 j, ω n‖ ≤ B) :
    ‖positive W H ω‖ ≤ A*B := by
  have hb := (norm_nonneg _).trans (hp 0)
  apply le_of_tendsto (tendsto_abel W hH hu).norm
  refine Eventually.of_forall fun l => ?_
  refine (norm_sum_le _ _).trans ?_
  have hi : Monotone (fun j : ℕ => ((j:ℝ)+1)/H) :=
    fun _ _ hle => div_le_div_of_nonneg_right (by gcongr) hH.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h _ (.inl hi) l) hb)
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [prefix_eq, poly,one_mul] using hp (j+1)

/-- Pólya–Vinogradov with no dependence on the centre of the summation interval. -/
theorem translated_prefix [NeZero q] (hp : χ.IsPrimitive) (hq : q ≠ 1)
    (h : GridVariation W A) (hH : 0 < H) :
    ‖Ksum W H χ‖ ≤ 2*A*(√q * (1+Real.log q)) := by
  rw [short_eq,twisted_split_sign _ hH _ hq,two_mul,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact positive_uniform h.conjugate hH (fun _ => χ.norm_le_one _) (primitive_prefix hp hq)
  · rw [norm_mul,DirichletCharacter.norm_neg_one,one_mul]
    exact positive_uniform h.conjugate.neg_arg hH (fun _ => χ.norm_le_one _)
      (primitive_prefix hp hq)

end Height

end
end PrimeVariance
