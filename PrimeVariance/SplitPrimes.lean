module

public import PrimeVariance.PrimeMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A decomposition of prime sums uniform at each prefix -/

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

open Vaughan
variable {C₀ D₀ : ArithmeticFunction ℝ}
variable {N₀ u₀ t₀ s₀ h₀ l₀ : ℕ} {U₀ : Finset ℕ} {Q : ℝ} {F₀ : ℝ → ℂ}
variable {z₀ z₁ z₂ : ∀ i : ℕ, DC (i*a) → ℂ}

open LargeSieve

def PrimeSplit (T S K W : ℝ) (s : Finset ℕ) (a e j : ℕ) :=
  ∃ x y : ∀ i : ℕ, DC (i*a) → ℂ,
    (∀ i χ, twist (Icc 1 j) Λ χ = x i χ + y i χ) ∧
    (∑ i ∈ s, ∑ χ ∈ primitive (i*a), ‖x i χ‖) ≤ T*√S*e/K^40 ∧
    (∑ i ∈ s, ∑ χ ∈ primitive (i*a), ‖y i χ‖^2) ≤ K^332*T^2*W*e/S

structure Quality (T P K W : ℝ) : Prop where
  one : 1 ≤ W
  split : ∀ {s : Finset ℕ} {S : ℝ} {a e j : ℕ} [NeZero a] [NeZero e],
    Band s S a e → S ≤ P → (e:ℝ) ≤ T → (j:ℝ) ≤ T → PrimeSplit T S K W s a e j

theorem on_rows (s : Finset ℕ) (a : ℕ) (f : ∀ i : ℕ, DC (i*a) → ℝ) :
    (∑ i ∈ s, ∑ χ ∈ primitive (i*a), f i χ) =
      ∑ u : rows s a, f u.1.val u.2.val := by
  rw [Fintype.sum_sigma,← sum_coe_sort s]
  exact sum_congr rfl fun i _ => (sum_coe_sort (primitive (i.val*a)) (f i.val)).symm

theorem quality_moment (ht : 4 ≤ T) (hk : 128 ≤ K) (hb : Bounds (T^16) K)
    (hp : P ≤ T) (hv : P ≤ V) (hc : Capacity T V W₀) : Quality T P K W₀ := by
  refine ⟨hc.one,?_⟩
  intro s S a e j _ _ hs hu he hj
  have ht' := zero_lt_one.trans_le hc.height
  have hK := hb.pos
  have hS := zero_lt_one.trans_le hs.lower
  have he' : (0:ℝ) < e := Nat.cast_pos.mpr (NeZero.pos _)
  have fr := frame_band hs hc ht hk hb (hu.trans hv)
    (by rw [sq]; exact mul_le_mul (hu.trans hp) he he'.le ht'.le)
  obtain ⟨L,_,h₁,h₂⟩ := split_values hS he' fr.wpos ht' (by positivity)
    (by positivity : 0 < K^40) (fr.prime hj)
  let A (i : ℕ) (χ : DC (i*a)) := twist (Icc 1 j) Λ χ
  refine ⟨fun i χ => if L < ‖A i χ‖ then A i χ else 0,
    fun i χ => if ‖A i χ‖ ≤ L then A i χ else 0,?_,?_,?_⟩
  · intro i χ
    simp only [A,← not_lt]
    split <;> simp only [add_zero,zero_add]
  · rw [on_rows]
    rw [sum_filter] at h₁
    simp only [A,apply_ite norm,norm_zero]
    rw [← init_eq]
    exact h₁
  · rw [on_rows]
    rw [sum_filter] at h₂
    simp only [A,apply_ite norm,norm_zero,ite_pow,zero_pow (by decide : 2 ≠ 0)]
    rw [← init_eq]
    exact h₂.trans_eq (by ring)


/-- For the first count, the ordinary sieve already gives the required
dense term and one can take the sparse part to be zero. -/
theorem quality_sieve (ht : 1 ≤ T) (hk : 128 ≤ K) (hb : Bounds T K)
    (hp : 1 ≤ P) (hu : P^2 ≤ T) : Quality T P K P := by
  refine ⟨hp,?_⟩
  intro s S a e j _ _ hs hSP _ hj
  have hS := zero_lt_one.trans_le hs.lower
  have hK := hb.pos
  have hT := hb.Xpos
  have he : (1:ℝ) ≤ e := by exact_mod_cast NeZero.pos e
  have hP := zero_lt_one.trans_le hp
  refine ⟨fun _ _ => 0,fun _ χ => twist (Icc 1 j) Λ χ,fun _ _ => (zero_add _).symm,?_,?_⟩
  · simp
    positivity
  have : ∀ i : ↥s, NeZero i.val := hs.pos
  have hv := fixedFactor_sieve (fun i : ↥s => i.val) Subtype.val_injective hS.le
    (fun i => (hs.bounds _ i.property).2) hs.divides univ
  have hn : Within (Icc 1 j) T := fun n hn =>
    ⟨(mem_Icc.mp hn).1,(Nat.cast_le.mpr (mem_Icc.mp hn).2).trans hj⟩
  have hf : Bounded (lift Λ) (Icc 1 j) K := by
    intro n hn'
    rw [lift,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
    exact hb.vonMangoldt_le (hn _ hn').1 (hn _ hn').2
  have hm := hf.mass.trans (mul_le_mul_of_nonneg_right (card_within hn hT.le) (sq_nonneg _))
  have h₁ : 28*T+16*(S^2*e) ≤ 44*T*e := by
    have hh := (pow_le_pow_left₀ hS.le hSP 2).trans hu
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) e),
      le_mul_of_one_le_right hT.le he]
  have h₂ : 44*K^2 ≤ K^332 := by
    refine le_trans (b := K*K^2) (by gcongr; linarith) ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hb.one (by decide)
  rw [on_rows]
  have he' := hv.bound ht hn (lift Λ)
  refine he'.trans ((mul_le_mul h₁ hm (mass_nonneg _ _) (by positivity)).trans ?_)
  rw [le_div_iff₀ hS]
  exact (le_trans (le_of_eq (by ring : 44*T*e*(T*K^2)*S = 44*K^2*T^2*S*e))
    (by gcongr))

end Sift

end
end PrimeVariance
