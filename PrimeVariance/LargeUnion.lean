module

public import PrimeVariance.LargeCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Collecting all divisors and both signs in the direct exception bound -/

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

open Translate

def markedAt (X K Q : ℝ) (I : Finset ℕ) (b : ℕ → ℂ) (F : ℝ → ℂ) (Φ : 𝓢(ℝ,ℂ))
    (c : Sign) :=
  (initial (2*Q)).biUnion fun d => d.divisors.biUnion fun e =>
    (largeRows X K Q I b F Φ c d e).image (fun r => d*r)

def marked (X K Q : ℝ) (I : Finset ℕ) (b : ℕ → ℂ) (F : ℝ → ℂ) (Φ : 𝓢(ℝ,ℂ)) :=
  markedAt X K Q I b F Φ .even ∪ markedAt X K Q I b F Φ .odd

theorem not_marked (hl : Q ≤ (q:ℝ)) (hu : (q:ℝ) ≤ 2*Q) (hq : (q:ℝ) ≤ X)
    (ho : q ∉ marked X K Q I b F₀ Φ) (c : Sign) (hr : r ∈ q.divisors)
    (he : e ∈ (q/r).divisors) :
    ‖expandCells r e (shiftsBox (4*(X/r))) c (initial (2*X))
      (mangoldtWeight (sample F₀ 0 X)) (translate Φ 0 X) I b‖ ≤ ↑(q/r)*(X/K^4) := by
  obtain ⟨hd,hr',heq⟩ := divisor_scales hr hu
  by_contra! h
  have hh : (↑(q/r):ℝ)*r = q := by rw [← Nat.cast_mul,heq]
  have h₁ : r ∈ largeRows X K Q I b F₀ Φ c (q/r) e :=
    mem_filter.mpr ⟨hr',hl.trans_eq hh.symm,hh.le.trans hq,h⟩
  have h₂ : q ∈ markedAt X K Q I b F₀ Φ c :=
    mem_biUnion.mpr ⟨_,hd,mem_biUnion.mpr ⟨e,he,mem_image.mpr ⟨r,h₁,heq⟩⟩⟩
  apply ho
  cases c
  · exact mem_union_left _ h₂
  · exact mem_union_right _ h₂



namespace Setup
variable (ob : Setup X P₀ P Q A K W₀ I b F₀ Φ)
include ob

theorem count_sign (c : Sign) : ((markedAt X K Q I b F₀ Φ c).card:ℝ) ≤ K^908*W₀ := by
  have hw : Within (initial (2*Q)) (2*X) := by
    intro d hd
    obtain ⟨hl,hu⟩ := within_initial _ _ hd
    exact ⟨hl,hu.trans (mul_le_mul_of_nonneg_left ob.regime.stop (by norm_num))⟩
  have hh := ob.stage.control.harmonic _ hw
  have hk := ob.stage.control.pos
  have hp := ob.quality.one
  unfold markedAt
  apply le_trans (b := ∑ d ∈ initial (2*Q), K*(K^906*W₀*(1/d)))
  · refine biUnion_count _ _ fun d hd => ?_
    apply (biUnion_count _ _ (z := fun _ => K^906*W₀*(1/d))
      (fun e he => (Nat.cast_le.mpr card_image_le).trans (ob.large_count hd he c))).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (ob.stage.control.small (hw d hd).1 (hw d hd).2)
      (by positivity)
  rw [← mul_sum,← mul_sum]
  apply le_trans (b := K*(K^906*W₀*K)) (by gcongr)
  exact le_of_eq (by ring)

theorem count : ((marked X K Q I b F₀ Φ).card:ℝ) ≤ K^909*W₀ := by
  have hk := ob.stage.control.pos
  have hp := ob.quality.one
  unfold marked
  apply (Nat.cast_le.mpr (card_union_le _ _)).trans
  rw [Nat.cast_add]
  apply (add_le_add (ob.count_sign .even) (ob.count_sign .odd)).trans
  rw [← two_mul, pow_succ' K 908, mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [ob.large]) (by positivity)

theorem reduced : Regime X K Q P₀ P := by
  have hk := ob.stage.control.pos
  have hx := ob.regime.Xpos
  have hq := ob.regime.start
  have hh : K^16 ≤ (K^40)^16 :=
    pow_le_pow_left₀ hk.le (le_self_pow₀ ob.stage.control.one (by decide)) _
  exact ⟨by linarith [ob.large],hq,ob.regime.stop,
    (mul_le_mul_of_nonneg_left hh (by positivity)).trans ob.regime.low,ob.regime.ordered,
    (mul_le_mul_of_nonneg_left hh ob.regime.Ppos.le).trans ob.regime.high⟩


theorem outside (hl : Q ≤ (q:ℝ)) (hu : (q:ℝ) ≤ 2*Q) (hq : (q:ℝ) ≤ X)
    (ho : q ∉ marked X K Q I b F₀ Φ) (σ : Sign) :
    ‖discrepancy q σ (initial (2*X)) (sample F₀ 0 X) (translate Φ 0 X) I b‖ ≤ q*(X/K) := by
  have g := ob.reduced
  have hx := g.Xpos
  have hy := g.start
  have hm := Nat.cast_pos.mp (hy.trans_le hl)
  have : NeZero q := ⟨hm.ne'⟩
  have hg := full_grid ob.stage.one
  have ha (n : ℕ) (hn : n ∈ initial (2*X)) :
      ‖mangoldtWeight (sample F₀ 0 X) n‖ ≤ Λ n*K := by
    rw [mangoldt_norm]
    exact mul_le_mul_of_nonneg_left (ob.stage.samples.sup n (mem_Ioc.mpr (mem_Icc.mp hn)))
      vonMangoldt_nonneg
  let T (_ : Sign) (r : ℕ) := shiftsBox (4*(X/r))
  apply le_trans _ (g.error hl)
  apply reduction σ ob.stage.control (hq.trans (by linarith)) ob.support g.Ppos.le ob.upper
    (within_initial _) ha (fun _ => (weight_le_size _ _ _ _).trans ob.stage.size)
    (hg.finite ob.stage.cutoff) (fun n _ => hg.negative ob.stage.cutoff n) T
    (fun _ r hr => (precise_box ob.stage.one (Nat.pos_of_mem_divisors hr)).nz)
    _ (by positivity) g.row_nn _ _
  · intro c n hn r hr
    have hh := Nat.pos_of_mem_divisors hr
    have hb := box_covers ob.stage.one (show (0:ℝ) < r by positivity) Nat.one_pos hh
      (by simp) ob.stage.cutoff hn c
    simpa only [T,stepLength,Nat.cast_one,mul_one,← mul_div_assoc] using hb
  · intro c r hr
    have hr' := Nat.pos_of_mem_divisors hr
    have he := (divisor_scales hr hu).2.2
    have hd := (within_initial _ _ (divisor_scales hr hu).1).1
    apply (box_card (by positivity : 0 ≤ 4*(X/r))).trans
    have hdQ : Q ≤ (↑(q/r):ℝ)*r := by rwa [← Nat.cast_mul,he]
    calc
      _ = (↑(q/r):ℝ)*(8*X/((↑(q/r):ℝ)*r)) := by field_simp; ring
      _ ≤ _ := by gcongr
  intro c r hr e he
  have hk := g.Kpos
  have hp := g.P₀one
  exact (not_marked hl hu hq ho c hr he).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (by positivity : 0 ≤ 16*X^2*K^11/(Q*P₀))) (by positivity))

theorem at_block (hi : i ∈ blocks Q X K) : Setup X P₀ P (2^i*Q) A K W₀ I b F₀ Φ := by
  have hu := le_self_pow₀ ob.stage.control.one (by decide : 40 ≠ 0)
  have hh : i ∈ blocks Q X (K^40) := by
    refine mem_filter.mpr ⟨?_,(mem_filter.mp hi).2⟩
    exact mem_range.mpr ((mem_range.mp (mem_filter.mp hi).1).trans_le (by gcongr))
  exact {ob with regime := (ob.regime.block hh).1}

end Setup


theorem finite_tail (ob : Setup X P₀ P Q A K W₀ I (fun i => conj (b i)) F₀ (Smooth.conjugate Φ)) :
    ∃ E : Finset ℕ, (E.card:ℝ) ≤ K^911*W₀ ∧
      ∀ {q : ℕ}, Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E → ∀ σ,
        ‖(∑ χ ∈ family q σ, primeSum F₀ 0 X 2 χ * conj (test I b Φ X χ)) -
          (family q σ).card * diagonal F₀ 0 X 2 I b Φ‖ ≤ q*(X/K) := by
  let E := fun i : ℕ => marked X K (2^i*Q) I (fun j => conj (b j)) F₀ (Smooth.conjugate Φ)
  have hw := ob.quality.one
  have hk := ob.stage.control.pos
  have g := ob.reduced
  refine ⟨(blocks Q X K).biUnion E,?_,?_⟩
  · have hh (i : ℕ) (hi : i ∈ blocks Q X K) : ((E i).card:ℝ) ≤ K^909*W₀ :=
      (ob.at_block hi).count
    apply (biUnion_count _ _ hh).trans
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (blocks_size Q X g.large) (by positivity :
      0 ≤ K^909*W₀)).trans_eq (by ring)
  intro q hl hu ho σ
  have hx := g.Xpos
  have hh := (Real.log_le_log hx (show X ≤ 2*X by linarith)).trans ob.stage.control.log
  obtain ⟨i,hb,h₁,h₂⟩ := block_cover (g.Pone.trans g.Ple) hh hl hu
  simp only [← testSum_zero,error_eq,interval_start]
  exact (ob.at_block hb).outside h₁ h₂ hu (fun ha => ho (mem_biUnion.mpr ⟨i,hb,ha⟩)) σ

end Sift

end
end PrimeVariance
