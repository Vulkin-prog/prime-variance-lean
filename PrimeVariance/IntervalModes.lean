module

public import PrimeVariance.IntervalGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The length saving and the frequency saving in a single finite cutoff -/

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


def prefixCoeff (X : ℝ) (p l : ℕ) (t : ℤ) :=
  modeCoeff l (2*l) (intervalGrid X p (2*l)) t * phase (t*(1/2-Real.log X/128))

def windowed (X : ℝ) (p l : ℕ) (i : ℕ) :=
  ∑ t ∈ heights l, prefixCoeff X p l t * modulation t i

theorem windowed_eq (hi : 0 < i) (X : ℝ) (p l : ℕ) :
    windowed X p l i =
      (fejerMass l (2*l) (intervalGrid X p (2*l)) (coordinate X i):ℂ) := by
  rw [windowed,fejer_fourier]
  refine sum_congr rfl fun t _ => ?_
  rw [prefixCoeff,modulation,ite_eq_right hi.ne',mul_assoc,← phase_add]
  unfold coordinate
  congr 2
  ring

theorem windowed_error (h : Prefix X Z p) (hl : 0 < l) (hi : Central X i) :
    ‖windowed X p l i - (if i ∈ Ioc ⌊X⌋₊ p then 1 else 0)‖ ≤ 4/(l*resolution X^2) := by
  have hp : 0 < i := Nat.cast_pos.mp hi.pos
  have hh := h.fejer hl (show l ≤ 2*l by omega) hi
  rw [windowed_eq hp]
  split <;> rename_i hm
  · rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (by simpa only [ite_eq_left hm] using hh)
  · rw [← Complex.ofReal_zero,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (by simpa only [ite_eq_right hm] using hh)

theorem mem_heights (t : ℤ) (l : ℕ) : t ∈ heights l ↔ |t| ≤ (l:ℤ) := by
  simp only [heights,mem_Icc,abs_le]

theorem prefixCoeff_estimate (h : Prefix X Z p) (hl : X ≤ (l:ℝ)) (ht : t₀ ∈ heights l) :
    ‖prefixCoeff X p l t₀‖ ≤ min (2*(Z/X)) (4/(1+|(t₀:ℝ)|)) := by
  have hl' : 0 < l := Nat.cast_pos.mp (h.pos.trans_le hl)
  have hn : X ≤ ((2*l:ℕ):ℝ) := hl.trans (Nat.cast_le.mpr (by omega))
  rw [prefixCoeff,norm_mul,phase_norm,mul_one]
  refine (mode_le_grid hl' _ _ _).trans (le_min ?_ ?_)
  · refine (gridCoeff_trivial _ _ _).trans ?_
    exact (div_le_iff₀ (by positivity)).mpr (h.grid_width hn)
  · apply gridCoeff_geometric (by positivity) (h.grid_sub _)
    have hh := (mem_heights _ _).mp ht
    omega

def octave (t : ℤ) := Nat.log 2 (t.natAbs+1)
def cap (i : ℕ) := (2:ℕ)^(i+1)

theorem cap_pos (i : ℕ) : 0 < cap i := by unfold cap; positivity

theorem octave_mem (t : ℤ) : t ∈ heights (cap (octave t)) := by
  have h : t.natAbs+1 < cap (octave t) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  rw [mem_heights,← Int.natCast_natAbs]
  omega

theorem octave_lower (t : ℤ) : cap (octave t) ≤ 2*(t.natAbs+1) := by
  unfold cap octave
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))

theorem octave_upper (ht : t₀ ∈ heights l) : cap (octave t₀) ≤ 2*(l+1) := by
  have hh := (mem_heights _ _).mp ht
  rw [← Int.natCast_natAbs] at hh
  exact (octave_lower _).trans (by omega)

theorem octave_estimate (h : Prefix X Z p) (hl : X ≤ (l:ℝ)) (ht : t₀ ∈ heights l)
    (hi : octave t₀ = i) :
    ‖prefixCoeff X p l t₀‖ ≤ 8*min (Z/X) (1/(cap i:ℝ)) := by
  subst i
  have hp := cap_pos (octave t₀)
  have hx := h.pos
  have hz := h.zpos
  have hu : (cap (octave t₀):ℝ) ≤ 2*(1+|(t₀:ℝ)|) := by
    have hh := Nat.cast_le (α:=ℝ) |>.mpr (octave_lower t₀)
    push_cast at hh
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    linarith
  refine (prefixCoeff_estimate h hl ht).trans ?_
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 8)]
  refine min_le_min (by gcongr; norm_num) ?_
  rw [← mul_div_assoc]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)

end Height


end
end PrimeVariance
