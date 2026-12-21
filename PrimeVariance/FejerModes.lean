module

public import PrimeVariance.FejerGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier expansion and uniform bounds for a sampled interval -/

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


def gap (r : ℕ × ℕ) := (r.1:ℤ)-r.2

def fiber (l : ℕ) (t : ℤ) := (range l ×ˢ range l).filter fun r => gap r = t

theorem fiber_card (l : ℕ) (t : ℤ) : (fiber l t).card ≤ l := by
  refine le_trans (card_le_card_of_injOn Prod.fst (t:=range l) ?_ ?_) (card_range _).le
  · intro r hr
    exact (mem_product.mp (mem_filter.mp hr).1).1
  · rintro ⟨i,j⟩ hi ⟨k,m⟩ hk he
    have hh := (mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm
    simp only [gap] at hh
    simp only [Prod.mk.injEq] at *
    omega

theorem comb_square (l : ℕ) (x : ℝ) :
    ((‖comb l x‖^2:ℝ):ℂ) =
      ∑ t ∈ heights l, ((fiber l t).card:ℂ) * phase (t*x) := by
  let s := range l ×ˢ range l
  have hh (r : ℕ × ℕ) (hr : r ∈ s) : gap r ∈ heights l := by
    simp only [s,mem_product,mem_range] at hr
    simp only [gap,heights,mem_Icc]
    omega
  calc
    _ = ∑ r ∈ s, phase (gap r * x) := by
      rw [Complex.ofReal_pow,← Complex.mul_conj',comb,map_sum,sum_mul]
      unfold s
      rw [sum_product]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by
        simp only [gap,Int.cast_sub,Int.cast_natCast,sub_mul,phase_sub]
    _ = ∑ t ∈ heights l, ∑ r ∈ fiber l t, phase (gap r * x) :=
      (sum_fiberwise_of_maps_to hh (fun r => phase (gap r*x))).symm
    _ = _ := by
      refine sum_congr rfl fun t _ => ?_
      rw [sum_congr rfl (fun r hr => show phase (gap r*x) = phase (t*x)
        by rw [(mem_filter.mp hr).2]),sum_const,nsmul_eq_mul]

def gridCoeff (n : ℕ) (s : Finset ℕ) (t : ℤ) : ℂ :=
  (∑ j ∈ s, phase (j*(-(t:ℝ)/n)))/(n:ℂ)

def modeCoeff (l n : ℕ) (s : Finset ℕ) (t : ℤ) : ℂ :=
  ((fiber l t).card:ℂ)/l * gridCoeff n s t

theorem fejer_fourier (l n : ℕ) (s : Finset ℕ) (x : ℝ) :
    (fejerMass l n s x:ℂ) = ∑ t ∈ heights l, modeCoeff l n s t * phase (t*x) := by
  simp only [fejerMass,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_sum,comb_square]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun t _ => ?_
  unfold modeCoeff gridCoeff
  rw [sum_div,sum_div,mul_sum,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [show (t:ℝ)*(x-j/n) = j*(-(t:ℝ)/n) + t*x by ring,phase_add]
  ring

theorem gridCoeff_trivial (n : ℕ) (s : Finset ℕ) (t : ℤ) :
    ‖gridCoeff n s t‖ ≤ (s.card:ℝ)/n := by
  rw [gridCoeff,norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (norm_sum_le _ _).trans_eq (by simp)

theorem mode_le_grid (hl : 0 < l) (n : ℕ) (s : Finset ℕ) (t : ℤ) :
    ‖modeCoeff l n s t‖ ≤ ‖gridCoeff n s t‖ := by
  rw [modeCoeff,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (by positivity)).mpr
    (by exact_mod_cast fiber_card l t))

theorem gridCoeff_geometric (hn : 0 < n) (hs : Ico i j ⊆ range n)
    (ht : 2*|t₀| ≤ (n:ℤ)) : ‖gridCoeff n (Ico i j) t₀‖ ≤ 4/(1+|(t₀:ℝ)|) := by
  by_cases hz : t₀ = 0
  · have hc : ((Ico i j).card:ℝ) ≤ n := by exact_mod_cast (card_le_card hs).trans_eq (card_range _)
    refine (gridCoeff_trivial _ _ _).trans ?_
    rw [hz,Int.cast_zero,abs_zero,add_zero,div_one]
    exact ((div_le_one (by positivity)).mpr hc).trans (by norm_num)
  have he : 1 ≤ |(t₀:ℝ)| := by exact_mod_cast (show 1 ≤ |t₀| from Int.add_one_le_of_lt (abs_pos.mpr hz))
  have hu : 2*|(t₀:ℝ)| ≤ n := by exact_mod_cast ht
  have hv : |-(t₀:ℝ)/n| = |(t₀:ℝ)|/n := by
    rw [abs_div,abs_neg,abs_of_nonneg (a:=(n:ℝ)) (by positivity)]
  have hw : 0 < |(t₀:ℝ)| := zero_lt_one.trans_le he
  rw [gridCoeff,norm_div,Complex.norm_natCast]
  have hg := geometric (div_pos hw (Nat.cast_pos.mpr hn)) hv.ge
    (by rw [hv,div_le_iff₀ (by positivity)]; linarith) i j
  refine (div_le_div_of_nonneg_right hg (by positivity)).trans ?_
  field_simp
  linarith

end Height


end
end PrimeVariance
