module

public import PrimeVariance.IntervalCut
public import PrimeVariance.RootAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact Fourier separation of a finite prefix -/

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

open Gaussian
variable [NeZero q]

def multiplier (j : ℕ) (u : ZMod q) :=
  root u * conj (∑ i ∈ Ioc 0 (j+1), root u ^ i) / (q:ℂ)

theorem finite_cutoff (hn : n+1 < q) (hj : j+1 < q) :
    ∑ u : ZMod q, multiplier j u * root u ^ n = if n ≤ j then 1 else 0 := by
  calc
    _ = ∑ i ∈ Ioc 0 (j+1), avg (fun u : ZMod q => root u ^ (n+1)*conj (root u ^ i)) := by
      simp only [multiplier,avg,map_sum,mul_sum,div_mul_eq_mul_div,sum_mul,
        ← sum_div,ZMod.card]
      rw [sum_comm]
      congr 1
      refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
      rw [pow_succ]
      ring
    _ = ∑ i ∈ Ioc 0 (j+1), if n+1 = i then 1 else 0 := by
      exact sum_congr rfl fun i hi => root_orthogonal hn ((mem_Ioc.mp hi).2.trans_lt hj)
    _ = _ := by simp

theorem multiplier_norm (j : ℕ) (u : ZMod q) :
    ‖multiplier j u‖ = ‖∑ i ∈ Ioc 0 (j+1), ZMod.stdAddChar u ^ i‖ / q := by
  rw [multiplier,norm_div,norm_mul,root_norm,one_mul,Complex.norm_conj,Complex.norm_natCast]
  rfl

theorem multiplier_zero (hj : j+1 < q) : ‖multiplier j (0:ZMod q)‖ ≤ 1 := by
  have hq := NeZero.pos q
  rw [multiplier_norm,div_le_iff₀ (by positivity),one_mul]
  have he := blockFT_le 0 (j+1) (0:ZMod q)
  rw [blockFT_norm] at he
  exact he.trans (Nat.cast_le.mpr hj.le)

theorem multiplier_decay (j : ℕ) {u : ZMod q} (hu : u ≠ 0) :
    ‖multiplier j u‖ ≤ (1/u.val + 1/((-u).val:ℝ))/2 := by
  have hq := NeZero.pos q
  have : NeZero u := ⟨hu⟩
  rw [multiplier_norm,div_le_iff₀ (by positivity)]
  exact (norm_sum_stdAddChar_pow_le hu (j+1)).trans_eq (by
    rw [ZMod.val_neg_of_ne_zero]
    simp only [one_div]
    ring)

theorem spectral_mass (hb : Bounds X K) (hq : (q:ℝ) ≤ X) (hj : j+1 < q) :
    ∑ u : ZMod q, ‖multiplier j u‖ ≤ 2*K := by
  let R := (univ : Finset (ZMod q)).erase 0
  have he (f : ZMod q → ZMod q) (hf : Function.Injective f) (hn : f 0 = 0) :
      ∑ u ∈ R, 1/((f u).val:ℝ) ≤ K := by
    let g (u : ZMod q) := (f u).val
    have hu : Within (R.image g) X := by
      intro n h
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      have hh : f u ≠ 0 := fun h => ne_of_mem_erase hu (hf (h.trans hn.symm))
      exact ⟨ZMod.val_pos.mpr hh,(Nat.cast_le.mpr (f u).val_lt.le).trans hq⟩
    have hi : Function.Injective g := (ZMod.val_injective q).comp hf
    have h := hb.harmonic _ hu
    rw [sum_image hi.injOn] at h
    exact h
  have hm : ∑ u ∈ R, ‖multiplier j u‖ ≤ K := by
    refine (sum_le_sum (s := R) (fun u hu => multiplier_decay j (ne_of_mem_erase hu))).trans ?_
    rw [← sum_div,sum_add_distrib]
    have h₁ := he (fun x => x) Function.injective_id rfl
    have h₂ := he Neg.neg neg_injective neg_zero
    linarith
  rw [← add_sum_erase _ _ (mem_univ (0 : ZMod q))]
  exact (add_le_add (multiplier_zero hj) hm).trans (by linarith [hb.one])

end Sift


end
end PrimeVariance
