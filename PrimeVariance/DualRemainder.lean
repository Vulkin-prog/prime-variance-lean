module

public import PrimeVariance.DualAssembly
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Explicit truncation after Poisson summation -/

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


def lengthCut (q J : ℕ) := 4*J*q^2

theorem lengthCut_cast (q J : ℕ) :
    (lengthCut q J:ℝ) = 4*J*(q:ℝ)^2 := by simp [lengthCut]

theorem telescope_infinite {f : ℕ → ℂ} {g : ℕ → ℝ} (hf : Summable f)
    (hg : ∀ i, 0 ≤ g i) (hd : ∀ i, ‖f i‖ ≤ g i - g (i+1)) :
    ‖∑' i, f i‖ ≤ g 0 := by
  apply le_of_tendsto hf.hasSum.tendsto_sum_nat.norm
  refine Eventually.of_forall fun n => ?_
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => hd i)).trans ?_)
  rw [sum_range_sub']
  exact sub_le_self _ (hg n)

theorem tail_ineq {Q : ℝ} (hk : 0 ≤ K) (hn : 1 ≤ N) (hq : 1 ≤ Q)
    (hj : 1 ≤ H) (ht : |τ| ≤ H) (hz : |z| = N/Q) (hx : 4*H*Q^2 ≤ x) :
    4*|τ| ≤ |z*(x+1)| ∧
    512*K*(1+|τ|)/|z*(x+1)|^2 ≤
      (1024*K*H*Q^2/N^2)/x - (1024*K*H*Q^2/N^2)/(x+1) := by
  have hn' := zero_lt_one.trans_le hn
  have hq' := zero_lt_one.trans_le hq
  have hH := zero_lt_one.trans_le hj
  have hx' : 0 < x := lt_of_lt_of_le (by positivity) hx
  rw [abs_mul,hz,abs_of_pos (by positivity : 0 < x+1)]
  constructor
  · rw [div_mul_eq_mul_div,le_div_iff₀ hq']
    calc
      _ ≤ 4*H*Q^2 := by gcongr; exact le_self_pow₀ hq (by decide)
      _ ≤ N*(x+1) := hx.trans ((le_add_of_nonneg_right zero_le_one).trans
        (le_mul_of_one_le_left (by positivity) hn))
  · have hh : 1 ≤ H := hj
    calc
      _ ≤ 512*K*(2*H)/(N/Q*(x+1))^2 := by gcongr; linarith
      _ = (1024*K*H*Q^2/N^2)/(x+1)/(x+1) := by field_simp; ring
      _ ≤ (1024*K*H*Q^2/N^2)/x/(x+1) := by gcongr; linarith
      _ = _ := by field_simp; ring

theorem Narrow.dual_tail [NeZero q] (hnw : Narrow φ) (hf : Profile φ K) (hj : 0 < J)
    (hn : 1 ≤ N) (hz : |z| = N/q) {r : ℤ × DC q} (ht : r.1 ∈ heights J) :
    ‖∑' i, dualTerm φ z r (i+lengthCut q J+1)‖ ≤ 256*K/N^2 := by
  have hk := hf.basic.nn
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  have hn' := zero_lt_one.trans_le hn
  have hz' := abs_pos.mp (hz.symm ▸ div_pos hn' hq : 0 < |z|)
  let k := lengthCut q J
  have hk' : (0:ℝ) < k := by unfold k; rw [lengthCut_cast]; positivity
  let g (i : ℕ) := (1024*K*J*(q:ℝ)^2/N^2)/((i+k:ℕ):ℝ)
  have hg (i : ℕ) : 0 ≤ g i := by unfold g; positivity
  have hd (i : ℕ) : ‖dualTerm φ z r (i+k+1)‖ ≤ g i - g (i+1) := by
    have hl : 4*J*(q:ℝ)^2 ≤ ((i+k:ℕ):ℝ) := by
      rw [← lengthCut_cast]
      exact Nat.cast_le.mpr (Nat.le_add_left _ _)
    obtain ⟨hl',hu⟩ := tail_ineq hk hn (by exact_mod_cast NeZero.pos q)
      (by exact_mod_cast hj : (1:ℝ) ≤ J) (height_le ht) hz hl
    have h₀ : z*(((i+k:ℕ):ℝ)+1) ≠ 0 := mul_ne_zero hz' (by positivity)
    rw [dualTerm,norm_mul,show ((i+k+1:ℕ):ℝ) = ((i+k:ℕ):ℝ)+1 by simp]
    refine (mul_le_of_le_one_left (norm_nonneg _) ((r.2⁻¹).norm_le_one _)).trans
      ((hf.tail h₀ hl').trans ?_)
    unfold g
    rw [show i+1+k = i+k+1 by omega,Nat.cast_add (i+k) 1,Nat.cast_one]
    exact hu
  refine (telescope_infinite ((summable_nat_add_iff k).mpr (hnw.summable_ray hz' r))
    hg hd).trans_eq ?_
  unfold g k
  rw [zero_add,lengthCut_cast]
  field_simp
  ring

end Height


end
end PrimeVariance
