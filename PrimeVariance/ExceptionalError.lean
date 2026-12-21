module

public import PrimeVariance.ExceptionalCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The mixed moment outside the exceptional set -/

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

/-- Geometry shared by all divisor terms attached to q. -/
theorem divisor_scales (hr : r ∈ q.divisors) (hu : (q:ℝ) ≤ 2*Q) :
    (q/r) ∈ initial (2*Q) ∧ r ∈ initial (factorLength Q (q/r)) ∧ (q/r)*r = q := by
  have hq := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hr).2
  have h := Nat.dvd_of_mem_divisors hr
  have hr' := Nat.pos_of_mem_divisors hr
  have hd := Nat.div_pos (Nat.le_of_dvd hq h) hr'
  have he := Nat.div_mul_cancel h
  have hn := (Nat.cast_nonneg _).trans hu
  have hf : 0 ≤ factorLength Q (q/r) := div_nonneg hn (Nat.cast_nonneg _)
  rw [mem_initial hn,mem_initial hf,factorLength,le_div_iff₀ (by positivity)]
  exact ⟨⟨hd,(Nat.cast_le.mpr (Nat.div_le_self q r)).trans hu⟩,
    ⟨hr', by rwa [← Nat.cast_mul,mul_comm,he]⟩,he⟩

def rowError (X K Q P₀ : ℝ) := 16*X^2*K^11/(Q*P₀) + X/K^4

theorem Regime.row_nn (g : Regime X K Q P₀ P) : 0 ≤ rowError X K Q P₀ := by
  have := g.start
  have := g.Xpos
  have := g.Kpos
  have := g.P₀one
  unfold rowError
  positivity

theorem Inputs.outside_row (h : Inputs X K f Φ) (hi : Support I b P₀ P K)
    (g : Regime X K Q P₀ P) (hu : (q:ℝ) ≤ 2*Q)
    (ho : q ∉ exceptions X K Q P I b f Φ)
    (c : Sign) (hr : r ∈ q.divisors) (he : e ∈ (q/r).divisors) :
    ‖expandCells r e (shiftsBox (stepLength X Q (q/r))) c (initial (2*X))
        (mangoldtWeight (sample f 0 X)) (translate Φ 0 X) I b‖ ≤
      (↑(q/r) : ℝ)*rowError X K Q P₀ := by
  obtain ⟨hd,hr',heq⟩ := divisor_scales hr hu
  obtain ⟨hd',hdQ⟩ := within_initial _ _ hd
  obtain ⟨hr₀,hrR⟩ := within_initial _ _ hr'
  have ht := g.shift_range hr₀ hd' hrR
  have hh := h.data hi g hd' hdQ
  have heX := (Nat.cast_le.mpr (Nat.le_of_dvd hd' (Nat.dvd_of_mem_divisors he))).trans
    (hdQ.trans (mul_le_mul_of_nonneg_left g.stop (by norm_num)))
  have ha := hh.remove_principal (Nat.pos_of_mem_divisors he) heX ht c
  have hb := outside ho hd hr' he heq c
  apply (norm_le_norm_sub_add _ _).trans
  apply (add_le_add ha hb).trans_eq
  unfold rowError stepLength
  ring

theorem Regime.error (g : Regime X K Q P₀ P) (hl : Q ≤ (q:ℝ)) :
    q*K^2*(P*K^8*(8*X/Q) + rowError X K Q P₀) + 2*(2*X)*K^6 ≤ q*(X/K) := by
  have hk := g.Kpos
  have hh := g.one
  have hx := g.Xpos
  have hq := g.start
  have hp := zero_lt_one.trans_le g.P₀one
  have hm := hq.trans_le hl
  have hu : P*K^12 ≤ Q :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh (by decide : 12 ≤ 16)) g.Ppos.le).trans g.high
  have ho : X*K^15 ≤ Q*P₀ := by
    have hc := g.low
    rw [div_mul_eq_mul_div,div_le_iff₀ hq,mul_comm P₀] at hc
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh (by decide)) hx.le).trans hc
  have hb : K^8 ≤ (q:ℝ) := (pow_le_pow_right₀ hh (by decide : 8 ≤ 16)).trans (g.Qlarge.trans hl)
  have hc : K^2*(P*K^8*(8*X/Q)) ≤ 8*X/K^2 := by
    calc
      _ = (8*X/K^2) * (P*K^12/Q) := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hq).mpr hu)
  have he : K^2*rowError X K Q P₀ ≤ 17*X/K^2 := by
    unfold rowError
    calc
      _ = 16*X/K^2*(X*K^15/(Q*P₀)) + X/K^2 := by field_simp
      _ ≤ 16*X/K^2 + X/K^2 := add_le_add_left
        (mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr ho)) _
      _ = _ := by ring
  have hd : 2*(2*X)*K^6 ≤ q*(4*X/K^2) := by
    apply le_trans (b := K^8*(4*X/K^2)) _ (by gcongr)
    exact le_of_eq (by field_simp; ring)
  rw [mul_assoc (q:ℝ) (K^2),mul_add (K^2)]
  apply (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hc he) hm.le) hd).trans
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ hm.le
  calc
    _ = 29*X/K^2 := by ring
    _ ≤ K*X/K^2 := by gcongr; linarith [g.large]
    _ = _ := by field_simp


theorem Inputs.outside_error (h : Inputs X K f Φ) (hi : Support I b P₀ P K)
    (g : Regime X K Q P₀ P) (hl : Q ≤ (q:ℝ)) (hu : (q:ℝ) ≤ 2*Q) (hq : (q:ℝ) ≤ X)
    (ho : q ∉ exceptions X K Q P I b f Φ) (σ : Sign) :
    ‖discrepancy q σ (initial (2*X)) (sample f 0 X) (translate Φ 0 X) I b‖ ≤ q*(X/K) := by
  have hx := g.Xpos
  have hy := g.start
  have hm := Nat.cast_pos.mp (hy.trans_le hl)
  have : NeZero q := ⟨hm.ne'⟩
  have hg := full_grid (show 1 ≤ X by linarith [g.height])
  have ha (n : ℕ) (hn : n ∈ initial (2*X)) :
      ‖mangoldtWeight (sample f 0 X) n‖ ≤ Λ n*K := by
    have hh := hg.samples h.bv
    rw [Nat.floor_zero,zero_add] at hh
    rw [mangoldt_norm]
    exact mul_le_mul_of_nonneg_left ((hh.sup n (mem_Ioc.mpr (mem_Icc.mp hn))).trans h.rad)
      vonMangoldt_nonneg
  let T (_ : Sign) (r : ℕ) := shiftsBox (stepLength X Q (q/r))
  have hd (r : ℕ) (hr : r ∈ q.divisors) :=
    (within_initial _ _ (divisor_scales hr hu).1).1
  apply le_trans _ (g.error hl)
  apply reduction σ h.control (hq.trans (by linarith)) hi g.Ppos.le
    (g.Ple.trans (g.stop.trans (by linarith))) (within_initial _) ha
    (fun m => (weight_le_size Φ 0 X m).trans h.size) (hg.finite h.cut)
    (fun n _ => hg.negative h.cut n) T _ _ (by positivity) g.row_nn _
    (fun c r hr e he => h.outside_row hi g hu ho c hr he)
  · intro _ r hr ht
    exact ((box_mem (zero_le_one.trans (g.step_one (hd r hr)))).mp ht).1 rfl
  · intro c n hn r hr
    have heq := (divisor_scales hr hu).2.2
    exact box_covers (by linarith [g.height]) hy (hd _ hr) (Nat.pos_of_mem_divisors hr)
      (by rwa [← Nat.cast_mul,heq]) h.cut hn c
  · intro c r hr
    apply (box_card (zero_le_one.trans (g.step_one (hd _ hr)))).trans_eq
    unfold stepLength
    ring

/-- A common exceptional set for both primitive parity families. -/
theorem finite_exceptional (h : Inputs X K f (Smooth.conjugate Φ))
    (hi : Support I b P₀ P K) (g : Regime X K Q P₀ P) :
    ∃ E : Finset ℕ, (E.card:ℝ) ≤ K^38*signalScale P Q ∧
      ∀ {q : ℕ}, Q ≤ (q:ℝ) → (q:ℝ) ≤ 2*Q → (q:ℝ) ≤ X → q ∉ E → ∀ σ,
        ‖(∑ χ ∈ family q σ, primeSum f 0 X 2 χ * conj (test I b Φ X χ)) -
          (family q σ).card * diagonal f 0 X 2 I b Φ‖ ≤ q*(X/K) := by
  refine ⟨_,h.count hi.conjugate g,?_⟩
  intro q hl hu hq ho σ
  have he := h.outside_error hi.conjugate g hl hu hq ho σ
  simp only [← testSum_zero,error_eq,interval_start]
  exact he



end Exc

end Mixed

end
end PrimeVariance
