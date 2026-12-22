module

public import ProofNotes.SliceRange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Common majorants for all sharp prefixes in Section 9 -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.DensityProof
@[expose] public section

open Mixed Exc Vaughan Sift
open scoped Moebius SchwartzMap FourierTransform
variable {X Q K S T A B D M R W₀ P P₀ L H z x y u v τ β η δ ε θ ν : ℝ}
variable {s I U : Finset ℕ} {a d e i j k l m n q r t₀ u₀ h₀ : ℕ}
variable {f b : ℕ → ℂ} {F₀ : ℝ → ℂ} {Φ : 𝓢(ℝ,ℂ)}

/-- Finite form of the two bounds (9.2). For each slice the majorant
is independent of the endpoint. The mass inequality is over all
conductors up to M, with no condition of divisibility by a fixed factor.
There is no requirement on the principal sum at conductor one. -/
structure Slices (X K : ℝ) where
  levels : Finset ℝ
  size : (levels.card:ℝ) ≤ K
  range : ∀ β ∈ levels, β ∈ Set.Icc (1/2:ℝ) 1
  cost : ℝ → ∀ m : ℕ, DC m → ℝ
  nn : ∀ β ∈ levels, ∀ m χ, 0 ≤ cost β m χ
  point : ∀ β ∈ levels, ∀ m, ∀ χ ∈ primitive m, cost β m χ ≤ K*X^β
  mass : ∀ β ∈ levels, ∀ {M : ℝ}, 2 ≤ M → M ≤ 4*X^2 →
    ∑ m ∈ initial M, ∑ χ ∈ primitive m, cost β m χ ≤ K*X^β*M^(2*ingham β)
  sharp : ∀ {m : ℕ}, 1 < m → (m:ℝ) ≤ 4*X^2 → ∀ χ ∈ primitive m,
    ∀ {j : ℕ}, (j:ℝ) ≤ 2*X →
      ‖twist (Icc 1 j) Λ χ‖ ≤ ∑ β ∈ levels, cost β m χ

section
variable (c : Slices X K)

def Slices.low (c : Slices X K) (u : ℝ) := c.levels.filter fun β => β ≤ u

def Slices.small (c : Slices X K) (u : ℝ) (m : ℕ) (χ : DC m) :=
  ∑ β ∈ c.low u, c.cost β m χ

def Slices.high (c : Slices X K) (u : ℝ) (m : ℕ) (χ : DC m) :=
  ∑ β ∈ c.levels with u < β, c.cost β m χ

def Slices.energy (c : Slices X K) (u : ℝ) (m : ℕ) :=
  ∑ χ ∈ primitive m, (c.small u m χ)^2

open Slices

theorem Slices.small_nn (u : ℝ) (m : ℕ) (χ : DC m) : 0 ≤ c.small u m χ :=
  sum_nonneg fun β h => c.nn β (mem_filter.mp h).1 m χ

theorem Slices.high_nn (u : ℝ) (m : ℕ) (χ : DC m) : 0 ≤ c.high u m χ :=
  sum_nonneg fun β h => c.nn β (mem_filter.mp h).1 m χ

theorem Slices.total (u : ℝ) (m : ℕ) (χ : DC m) :
    c.small u m χ + c.high u m χ = ∑ β ∈ c.levels, c.cost β m χ := by
  simp only [small,low,high,← not_le]
  exact sum_filter_add_sum_filter_not _ _ _

theorem Slices.energy_nn (u : ℝ) (m : ℕ) : 0 ≤ c.energy u m :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem Slices.small_sq (hk : 0 ≤ K) (u : ℝ) (m : ℕ) (χ : DC m)
    (hχ : χ ∈ primitive m) :
    (c.small u m χ)^2 ≤ K * ∑ β ∈ c.low u, (K*X^β)*c.cost β m χ := by
  have he := sum_mul_sq_le_sq_mul_sq (c.low u) (fun _ => (1:ℝ)) (fun β => c.cost β m χ)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at he
  refine he.trans (mul_le_mul ((Nat.cast_le.mpr (card_filter_le _ _)).trans c.size)
    (sum_le_sum fun β h => ?_) (sum_nonneg fun _ _ => sq_nonneg _) hk)
  rw [sq]
  exact mul_le_mul_of_nonneg_right (c.point β (mem_filter.mp h).1 m χ hχ)
    (c.nn β (mem_filter.mp h).1 m χ)

theorem Slices.energy_sum (hx : 0 < X) (hk : 0 ≤ K) (u : ℝ) (hm : 2 ≤ M) (hu : M ≤ 4*X^2) :
    ∑ m ∈ initial M, c.energy u m ≤
      K^3 * ∑ β ∈ c.low u, (X^β)^2*M^(2*ingham β) := by
  refine le_trans (sum_le_sum fun m _ =>
    sum_le_sum fun χ hχ => c.small_sq hk u m χ hχ) ?_
  simp_rw [← mul_sum]
  have he (m : ℕ) : (∑ χ ∈ primitive m, ∑ β ∈ c.low u, K*X^β*c.cost β m χ) =
      ∑ β ∈ c.low u, K*X^β * ∑ χ ∈ primitive m, c.cost β m χ := by
    rw [sum_comm]
    simp_rw [mul_sum]
  simp_rw [he]
  rw [sum_comm,mul_sum]
  conv_rhs => rw [mul_sum]
  refine sum_le_sum fun β h => ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (c.mass β (mem_filter.mp h).1 hm hu) (by positivity : 0 ≤ K*X^β)) hk).trans_eq ?_
  ring

theorem Slices.energy_block (h : Parameters X K P v τ z) (ha : 1 ≤ A) (ha' : A ≤ 2*X) :
    ∑ m ∈ initial (4*P*A), c.energy (τ+384*z) m ≤
      K^5*A^2*(X^2*allowance X v τ z/P) := by
  have hp := h.ppos
  have hk := h.kpos
  have hx := h.pos
  have hm := h.allowance_one
  have h₁ : 2 ≤ 4*P*A := by nlinarith [h.start]
  have h₂ : 4*P*A ≤ 4*X^2 := by
    nlinarith only [mul_le_mul h.half ha' (by linarith : 0 ≤ A) hx.le]
  refine (c.energy_sum hx hk.le _ h₁ h₂).trans ?_
  let B := 16*A^2*X^2*allowance X v τ z/P
  have hh : 0 ≤ B := by unfold B; positivity
  have hc : ((c.low (τ+384*z)).card:ℝ) ≤ K :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans c.size
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (g := fun _ => B) fun β hβ =>
    h.dense_scale (c.range β (mem_filter.mp hβ).1) (mem_filter.mp hβ).2 ha)
    (by positivity : 0 ≤ K^3)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hh)
    (by positivity : 0 ≤ K^3)).trans ?_
  unfold B
  calc
    _ = K^4*16*A^2*(X^2*allowance X v τ z/P) := by ring
    _ ≤ _ := by
      rw [pow_succ K 4]
      gcongr
      linarith [h.big]

end
end
end PrimeVariance.DensityProof
