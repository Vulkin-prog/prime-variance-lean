module

public import ProofNotes.SliceRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single exceptional set for the whole tail of moduli -/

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
variable {C W α : ℝ} {U₀ : Finset ℕ} {N₀ : ℕ} {c : Sign}
variable {z₀ : ∀ i : ℕ, DC (i*a) → ℂ}
open Translate

section
variable (L₀ : Slices X K) (pr : Parameters X K P v τ z)
variable (hQ₀ : √X ≤ Q) (ob : Setup X P₀ P Q A K W₀ I b F₀ Φ)
include L₀ pr hQ₀ ob

local notation "ω" => L₀.weight P (τ+384*z)

theorem sign_count (c : Sign) :
    ((markedAt X K Q I b F₀ Φ c).card:ℝ) ≤ K^917*allowance X v τ z := by
  have hw (e : ℕ) : 0 ≤ ω e := zero_le_one.trans (L₀.weight_one pr.ppos.le _ _)
  have hk := pr.kpos
  have hh : initial (2*Q) ⊆ initial (2*X) := by
    intro d hd
    have hu := within_initial _ _ hd
    exact (mem_initial (by linarith [pr.pos]) _).mpr ⟨hu.1,by linarith [hu.2,ob.regime.stop]⟩
  let G (d : ℕ) := (∑ e ∈ d.divisors, ω e)/d
  have hg (d : ℕ) : 0 ≤ G d := div_nonneg (sum_nonneg fun e _ => hw e) (by positivity)
  have ht : ∑ d ∈ initial (2*Q), G d ≤ K^11 * allowance X v τ z :=
    (sum_le_sum_of_subset_of_nonneg hh fun d _ _ => hg d).trans (L₀.weight_sum pr)
  unfold markedAt
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ K^906)).trans_eq (by ring))
  rw [mul_sum]
  refine biUnion_count _ _ fun d hd => ?_
  unfold G
  rw [sum_div,mul_sum]
  refine biUnion_count _ _ fun e he => ?_
  exact (Nat.cast_le.mpr card_image_le).trans
    ((large_count L₀ pr hQ₀ ob hd he c).trans_eq (by ring))

theorem both_count :
    ((marked X K Q I b F₀ Φ).card:ℝ) ≤ K^918 * allowance X v τ z := by
  have hk := pr.kpos
  have hw := pr.allowance_one
  unfold marked
  refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
  rw [Nat.cast_add]
  apply (add_le_add (sign_count L₀ pr hQ₀ ob .even) (sign_count L₀ pr hQ₀ ob .odd)).trans
  rw [← two_mul, pow_succ' K 917, mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [pr.big]) (by positivity)

end
theorem slice_tail (L₀ : Slices X K) (pr : Parameters X K P v τ z)
    (hQ₀ : √X ≤ Q) (ob : Setup X P₀ P Q A K W₀ I (fun i => conj (b i)) F₀ (Smooth.conjugate Φ)) :
    ∃ E : Finset ℕ, (E.card:ℝ) ≤ K^920*allowance X v τ z ∧
      ∀ {q : ℕ}, Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E → ∀ σ,
        ‖(∑ χ ∈ family q σ, primeSum F₀ 0 X 2 χ * conj (test I b Φ X χ)) -
          (family q σ).card * diagonal F₀ 0 X 2 I b Φ‖ ≤ q*(X/K) := by
  let E := fun i : ℕ => marked X K (2^i*Q) I (fun j => conj (b j)) F₀ (Smooth.conjugate Φ)
  have hw := pr.allowance_one
  have hk := ob.stage.control.pos
  have g := ob.reduced
  refine ⟨(blocks Q X K).biUnion E,?_,?_⟩
  · have hh (i : ℕ) (hi : i ∈ blocks Q X K) : ((E i).card:ℝ) ≤ K^918*allowance X v τ z :=
      both_count L₀ pr (hQ₀.trans (le_mul_of_one_le_left ob.regime.start.le
        (one_le_pow₀ (by norm_num)))) (ob.at_block hi)
    apply (biUnion_count _ _ hh).trans
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (blocks_size Q X g.large) (by positivity :
      0 ≤ K^918*allowance X v τ z)).trans_eq (by ring)
  intro q hl hu ho σ
  have hx := g.Xpos
  have hh := (Real.log_le_log hx (show X ≤ 2*X by linarith)).trans ob.stage.control.log
  obtain ⟨i,hb,h₁,h₂⟩ := block_cover (g.Pone.trans g.Ple) hh hl hu
  simp only [← testSum_zero,error_eq,interval_start]
  exact (ob.at_block hb).outside h₁ h₂ hu (fun ha => ho (mem_biUnion.mpr ⟨i,hb,ha⟩)) σ
end
end PrimeVariance.DensityProof
