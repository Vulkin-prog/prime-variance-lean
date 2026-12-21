module

public import PrimeVariance.ExceptionalError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single exceptional set up to the full height -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

namespace Exc

open scoped SchwartzMap
variable {X K P₀ P Q R H : ℝ} {a e u t h N j r d q : ℕ} {S U I : Finset ℕ}
  {b : ℕ → ℂ} {f : ℝ → ℂ} {Φ : 𝓢(ℝ, ℂ)} {c p : Sign}

/-- The factor 2 permits a simple bound on the number of blocks using log 2 ≥ 1/2. -/
def blocks (Q X K : ℝ) :=
  (range (⌊2*K⌋₊+1)).filter fun i => 2^i*Q ≤ X

theorem Regime.block (g : Regime X K Q P₀ P) {i : ℕ} (hi : i ∈ blocks Q X K) :
    Regime X K (2^i*Q) P₀ P ∧ signalScale P (2^i*Q) ≤ signalScale P Q := by
  have hq := g.start
  have hk := g.Kpos
  have he := le_mul_of_one_le_left hq.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := i))
  refine ⟨⟨g.large,hq.trans_le he,(mem_filter.mp hi).2,?_,g.ordered,g.high.trans he⟩,
    add_le_add_right (div_le_div_of_nonneg_left (sq_nonneg _) hq he) _⟩
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left g.Xpos.le hq he)
    (by positivity : 0 ≤ K^16)).trans g.low

theorem block_cover (hQ : 1 ≤ Q) (hK : Real.log X ≤ K)
    (hl : Q ≤ (q:ℝ)) (hu : (q:ℝ) ≤ X) :
    ∃ i ∈ blocks Q X K, 2^i*Q ≤ (q:ℝ) ∧ (q:ℝ) ≤ 2*(2^i*Q) := by
  have hq := zero_lt_one.trans_le hQ
  obtain ⟨i,hi,hj⟩ := exists_nat_pow_near ((one_le_div hq).mpr hl) (by norm_num : (1:ℝ) < 2)
  rw [le_div_iff₀ hq] at hi
  rw [div_lt_iff₀ hq,pow_succ',mul_assoc] at hj
  have hi' := hi.trans hu
  have hh : (2:ℝ)^i ≤ X := (le_mul_of_one_le_right (by positivity) hQ).trans hi'
  have he := (Real.log_le_log (by positivity) hh).trans hK
  rw [Real.log_pow] at he
  have hm := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  have hc : (i:ℝ) ≤ 2*K := by
    linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) i),he]
  exact ⟨i,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hc)), hi'⟩,hi,hj.le⟩

theorem blocks_size (Q X : ℝ) (hk : 64 ≤ K) : ((blocks Q X K).card : ℝ) ≤ K^2 := by
  have hk' : 0 ≤ K := by linarith
  apply (Nat.cast_le.mpr (card_filter_le _ _)).trans
  rw [card_range,Nat.cast_add,Nat.cast_one]
  nlinarith [Nat.floor_le (by positivity : 0 ≤ 2*K)]

/-- Tail of moduli with one set of test coefficients and both parities. -/
theorem finite_tail (h : Inputs X K f (Smooth.conjugate Φ))
    (hi : Support I b P₀ P K) (g : Regime X K Q P₀ P) :
    ∃ E : Finset ℕ, (E.card:ℝ) ≤ K^40*signalScale P Q ∧
      ∀ {q : ℕ}, Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E → ∀ σ,
        ‖(∑ χ ∈ family q σ, primeSum f 0 X 2 χ * conj (test I b Φ X χ)) -
          (family q σ).card * diagonal f 0 X 2 I b Φ‖ ≤ q*(X/K) := by
  have hx := g.Xpos
  have hk := g.Kpos
  have hp := signalScale_one g.start P
  have ht (i : ℕ) (hi' : i ∈ blocks Q X K) := finite_exceptional h hi (g.block hi').1
  choose! E hE he using ht
  refine ⟨(blocks Q X K).biUnion E,?_,?_⟩
  · have hh (i : ℕ) (hi' : i ∈ blocks Q X K) : ((E i).card:ℝ) ≤ K^38*signalScale P Q :=
      (hE i hi').trans (mul_le_mul_of_nonneg_left (g.block hi').2 (by positivity))
    apply (biUnion_count _ _ hh).trans
    rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right (blocks_size Q X g.large) (by positivity :
      0 ≤ K^38*signalScale P Q)).trans_eq
    ring
  · intro q hl hu ho σ
    have hh := (Real.log_le_log hx (show X ≤ 2*X by linarith)).trans h.control.log
    obtain ⟨i,hb,h₁,h₂⟩ := block_cover (g.Pone.trans g.Ple) hh hl hu
    exact he i hb h₁ h₂ hu (fun ha => ho (mem_biUnion.mpr ⟨i,hb,ha⟩)) σ


end Exc

end Mixed

end
end PrimeVariance
