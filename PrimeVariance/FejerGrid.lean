module

public import PrimeVariance.WindowChord
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mass and concentration of finite Fejér sampling -/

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


def fejerMass (l n : ℕ) (s : Finset ℕ) (x : ℝ) :=
  (∑ j ∈ s, ‖comb l (x-j/n)‖^2)/((n:ℝ)*l)

theorem comb_energy (hl : 0 < l) (hn : l ≤ n) (x : ℝ) :
    ∑ j ∈ range n, ‖comb l (x-j/n)‖^2 = (n:ℝ)*l := by
  have hn' := hl.trans_le hn
  let f (i : ℕ) := phase (-(i*x))
  have he (j : ℕ) : comb l (x-j/n) =
      conj (∑ i ∈ range l, f i * phase (j*(i/(n:ℝ)))) := by
    rw [comb,map_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold f
    rw [← phase_add,← phase_neg]
    congr 1
    ring
  have hh : ∑ j ∈ range n, ‖∑ i ∈ range l, f i * phase (j*(i/(n:ℝ)))‖^2 =
      n * ∑ i ∈ range l, ‖f i‖^2 := by
    refine phase_orthogonal (range l) (fun i : ℕ => i/(n:ℝ)) n ?_ ?_ f
    · intro i _
      exact ⟨i,by simp [mul_div_cancel₀ _ (show (n:ℝ) ≠ 0 by positivity)]⟩
    intro i hi j hj k hu
    have h₁ : i/(n:ℝ) < 1 :=
      (div_lt_one (by positivity)).mpr (by exact_mod_cast (mem_range.mp hi).trans_le hn)
    have h₂ : j/(n:ℝ) < 1 :=
      (div_lt_one (by positivity)).mpr (by exact_mod_cast (mem_range.mp hj).trans_le hn)
    have hk : |(k:ℝ)| < 1 := by
      rw [← hu,abs_lt]
      constructor <;> linarith [show 0 ≤ i/(n:ℝ) by positivity,show 0 ≤ j/(n:ℝ) by positivity]
    have hk' : |k| < 1 := by exact_mod_cast hk
    rw [abs_lt] at hk'
    rw [show k = 0 by omega,Int.cast_zero,sub_eq_zero,div_left_inj₀ (by positivity)] at hu
    exact_mod_cast hu
  simp_rw [he,Complex.norm_conj]
  simpa [f] using hh

theorem fejer_nonneg (l n : ℕ) (s : Finset ℕ) (x : ℝ) : 0 ≤ fejerMass l n s x := by
  unfold fejerMass
  positivity

theorem fejer_full (hl : 0 < l) (hn : l ≤ n) (x : ℝ) : fejerMass l n (range n) x = 1 := by
  have := hl.trans_le hn
  rw [fejerMass,comb_energy hl hn,div_self (by positivity)]

theorem fejer_complement (hl : 0 < l) (hn : l ≤ n) (hs : s ⊆ range n) (x : ℝ) :
    fejerMass l n (range n \ s) x = 1-fejerMass l n s x := by
  rw [← fejer_full hl hn x,fejerMass,fejerMass,fejerMass,← sub_div,sum_sdiff_eq_sub hs]

theorem fejer_away (hl : 0 < l) (hn : l ≤ n) (hs : s ⊆ range n)
    (hx : x ∈ Set.Icc (1/4:ℝ) (3/4)) (hd : 0 < δ)
    (hg : ∀ j ∈ s, δ ≤ |x-(j:ℝ)/n|) :
    fejerMass l n s x ≤ 4/(l*δ^2) := by
  have hn' := hl.trans_le hn
  have hc : (s.card:ℝ) ≤ n := by exact_mod_cast (card_le_card hs).trans_eq (card_range _)
  have he (j : ℕ) (hj : j ∈ s) : ‖comb l (x-j/n)‖ ≤ 2/δ := by
    have hh : j/(n:ℝ) < 1 :=
      (div_lt_one (by positivity)).mpr (by exact_mod_cast mem_range.mp (hs hj))
    exact comb_bound hd (hg j hj) (by
      rw [abs_le]
      constructor <;> linarith [hx.1,hx.2,show 0 ≤ j/(n:ℝ) by positivity]) _
  calc
    _ ≤ (∑ _j ∈ s, (2/δ)^2)/((n:ℝ)*l) := by
      unfold fejerMass
      gcongr with j hj
      exact he j hj
    _ ≤ (n*(2/δ)^2)/((n:ℝ)*l) := by rw [sum_const,nsmul_eq_mul]; gcongr
    _ = _ := by field_simp; ring

end Height


end
end PrimeVariance
