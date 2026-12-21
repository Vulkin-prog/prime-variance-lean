module

public import PrimeVariance.Regime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting the large values of the remainder -/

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

def signalScale (P Q : ℝ) := 1+P^2/Q

theorem signalScale_one (hq : 0 < Q) (P : ℝ) : 1 ≤ signalScale P Q :=
  le_add_of_nonneg_right (by positivity)

def largeValues (X K Q P : ℝ) (I : Finset ℕ) (b : ℕ → ℂ) (f : ℝ → ℂ) (Φ : 𝓢(ℝ, ℂ))
    (c : Sign) (d e : ℕ) : Finset ℕ :=
  (initial (factorLength Q d)).filter fun r => d*(X/K^4) <
    ‖remainder (stepLength X Q d) c ⌊2*X⌋₊ (sample f 0 X) Φ X P I b e r‖

theorem count_scale (g : Regime X K Q P₀ P) (hd : 0 < d) :
    96000000*K^19*(2*(Real.sqrt X*K))^2*stepLength X Q d*(factorLength Q d + P^2) ≤
      K^35*signalScale P Q*(1/d) * (d*(X/K^4))^2 := by
  have hk := g.Kpos
  have hq := g.start
  have hx := g.Xpos
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 ≤ P^2/Q := by positivity
  have hb : 2/(d:ℝ) + P^2/Q ≤ 2*signalScale P Q := by
    unfold signalScale
    linarith only [hs,div_le_self (by norm_num : (0:ℝ) ≤ 2) hd']
  have hc : 3072000000 ≤ K^6 :=
    le_trans (by norm_num : (3072000000:ℝ) ≤ 64^6) (pow_le_pow_left₀ (by norm_num) g.large _)
  have he := signalScale_one hq P
  calc
    _ = 1536000000*K^29*(2/(d:ℝ)+P^2/Q)*(1/d)*(d*(X/K^4))^2 := by
      unfold factorLength stepLength
      rw [mul_pow 2,mul_pow,Real.sq_sqrt hx.le]
      field_simp
      ring
    _ ≤ 1536000000*K^29*(2*signalScale P Q)*(1/d)*(d*(X/K^4))^2 := by gcongr
    _ = 3072000000*K^29*signalScale P Q*(1/d)*(d*(X/K^4))^2 := by ring
    _ ≤ K^6*K^29*signalScale P Q*(1/d)*(d*(X/K^4))^2 := by gcongr
    _ = _ := by ring

theorem Inputs.large_count (h : Inputs X K f Φ) (hi : Support I b P₀ P K)
    (g : Regime X K Q P₀ P) (hd : d ∈ initial (2*Q)) (he : e ∈ d.divisors) (c : Sign) :
    ((largeValues X K Q P I b f Φ c d e).card:ℝ) ≤ K^35*signalScale P Q*(1/d) := by
  obtain ⟨hd',hdQ⟩ := within_initial _ _ hd
  have he' := Nat.pos_of_mem_divisors he
  have heX := (Nat.cast_le.mpr (Nat.le_of_dvd hd' (Nat.dvd_of_mem_divisors he))).trans
    (hdQ.trans (mul_le_mul_of_nonneg_left g.stop (by norm_num)))
  have hk := g.Kpos
  have hx := g.Xpos
  have ha := h.data hi g hd' hdQ
  let A := largeValues X K Q P I b f Φ c d e
  have hw : Within A (factorLength Q d) := fun r hr => within_initial _ r (mem_filter.mp hr).1
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (d*(X/K^4))^2)
  apply le_trans _ ((ha.squared he' heX hw c).trans (count_scale g hd'))
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun r hr => pow_le_pow_left₀ (by positivity) (mem_filter.mp hr).2.le _

def exceptionsAt (X K Q P : ℝ) (I : Finset ℕ) (b : ℕ → ℂ) (f : ℝ → ℂ) (Φ : 𝓢(ℝ, ℂ))
    (c : Sign) :=
  (initial (2*Q)).biUnion fun d => d.divisors.biUnion fun e =>
    (largeValues X K Q P I b f Φ c d e).image (fun r => d*r)

def exceptions (X K Q P : ℝ) (I : Finset ℕ) (b : ℕ → ℂ) (f : ℝ → ℂ) (Φ : 𝓢(ℝ, ℂ)) :=
  exceptionsAt X K Q P I b f Φ .even ∪ exceptionsAt X K Q P I b f Φ .odd


theorem biUnion_count {ι : Type*} (T : Finset ι) (V : ι → Finset ℕ) {z : ι → ℝ}
    (hv : ∀ i ∈ T, ((V i).card:ℝ) ≤ z i) :
    ((T.biUnion V).card:ℝ) ≤ ∑ i ∈ T, z i := by
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  exact sum_le_sum hv

theorem Inputs.count_sign (h : Inputs X K f Φ) (hi : Support I b P₀ P K)
    (g : Regime X K Q P₀ P) (c : Sign) :
    ((exceptionsAt X K Q P I b f Φ c).card:ℝ) ≤ K^37*signalScale P Q := by
  have hw : Within (initial (2*Q)) (2*X) := by
    intro d hd
    obtain ⟨hl,hu⟩ := within_initial _ _ hd
    exact ⟨hl,hu.trans (mul_le_mul_of_nonneg_left g.stop (by norm_num))⟩
  have hh := h.control.harmonic _ hw
  have hk := g.Kpos
  have hp := signalScale_one g.start P
  unfold exceptionsAt
  apply le_trans (b := ∑ d ∈ initial (2*Q), K*(K^35*signalScale P Q*(1/d)))
  · refine biUnion_count _ _ fun d hd => ?_
    apply (biUnion_count _ _ (z := fun _ => K^35*signalScale P Q*(1/d))
      (fun e he => (Nat.cast_le.mpr card_image_le).trans (h.large_count hi g hd he c))).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (h.control.small (hw d hd).1 (hw d hd).2) (by positivity)
  · rw [← mul_sum,← mul_sum]
    apply le_trans (b := K*(K^35*signalScale P Q*K)) (by gcongr)
    exact le_of_eq (by ring)

theorem Inputs.count (h : Inputs X K f Φ) (hi : Support I b P₀ P K)
    (g : Regime X K Q P₀ P) :
    ((exceptions X K Q P I b f Φ).card:ℝ) ≤ K^38*signalScale P Q := by
  have hk := g.Kpos
  have hp := signalScale_one g.start P
  unfold exceptions
  apply (Nat.cast_le.mpr (card_union_le _ _)).trans
  rw [Nat.cast_add]
  apply (add_le_add (h.count_sign hi g .even) (h.count_sign hi g .odd)).trans
  rw [← two_mul, pow_succ' K 37, mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [g.large]) (by positivity)

theorem outside (hq : q ∉ exceptions X K Q P I b f Φ) (hd : d ∈ initial (2*Q))
    (hr : r ∈ initial (factorLength Q d)) (he : e ∈ d.divisors) (heq : d*r = q) (c : Sign) :
    ‖remainder (stepLength X Q d) c ⌊2*X⌋₊ (sample f 0 X) Φ X P I b e r‖ ≤ d*(X/K^4) := by
  by_contra! h
  have h₁ : r ∈ largeValues X K Q P I b f Φ c d e := mem_filter.mpr ⟨hr,h⟩
  have h₂ : q ∈ exceptionsAt X K Q P I b f Φ c :=
    mem_biUnion.mpr ⟨d,hd,mem_biUnion.mpr ⟨e,he,mem_image.mpr ⟨r,h₁,heq⟩⟩⟩
  exact hq (by unfold exceptions; cases c
               · exact mem_union_left _ h₂
               · exact mem_union_right _ h₂)



end Exc

end Mixed

end
end PrimeVariance
