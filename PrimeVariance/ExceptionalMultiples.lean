module

public import PrimeVariance.ExceptionalLower
public import PrimeVariance.Individual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Controlling multiples of exceptional conductors -/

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

variable {δ θ ν ε κ γ v τ : ℝ}

variable {D E : Finset ℕ} {T A : ℝ}

/-- Discard multiples of a bad conductor up to a small cofactor. -/
def badMultiples (D : Finset ℕ) (T : ℝ) :=
  ((initial T) ×ˢ D).image fun p => p.1*p.2

theorem badMultiples_card (D : Finset ℕ) (ht : 0 ≤ T) :
    ((badMultiples D T).card : ℝ) ≤ T * D.card := by
  apply (Nat.cast_le.mpr card_image_le).trans
  rw [card_product,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (card_within (within_initial _) ht) (by positivity)

theorem conductor_good (ho : q ∉ badMultiples D T) (ht : 0 < T)
    (hd : d ∈ q.divisors) (hc : q/T ≤ d) : d ∉ D := by
  intro hh
  have hp := Nat.pos_of_mem_divisors hd
  have he := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
  have he' : (↑(q/d) : ℝ) * d = q := by exact_mod_cast he
  have hk : (↑(q/d) : ℝ) ≤ T := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < d by positivity)
    rw [he',mul_comm T]
    exact (div_le_iff₀ ht).mp hc
  have hj : 0 < q/d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd)) hp
  exact ho (mem_image.mpr ⟨(q/d,d),mem_product.mpr ⟨(mem_initial ht.le _).mpr ⟨hj,hk⟩,hh⟩,he⟩)

theorem Scales.descend (s : Scales X Q P δ) (hg : 0 ≤ γ) (hl : 2*γ ≤ δ) :
    Scales X (Q/X^γ) P (δ/2) := by
  have hx := s.Xpos
  have hq := s.Qpos
  have hd := s.margin
  have ht := Real.one_le_rpow s.height hg
  refine ⟨s.height,half_pos hd,?_,(div_le_self hq.le ht).trans s.stop,?_,?_⟩
  · rw [le_div_iff₀ (by positivity),← Real.rpow_add hx]
    exact (Real.rpow_le_rpow_of_exponent_le s.height (by linarith : 1/2+δ/2+γ ≤ 1/2+δ)).trans
      s.base
  · rw [div_div_eq_mul_div, mul_div_right_comm, mul_assoc, ← Real.rpow_add hx]
    exact s.ordered (by linarith)
  · exact s.high.trans (Real.rpow_le_rpow_of_exponent_le s.height (by linarith))

theorem Scales.loss (s : Scales X Q P δ) (hg : 0 ≤ γ) {ρ : ℝ}
    (hn : ρ + 2*γ ≤ ν) (he : Count D X (Q/X^γ) P ρ) :
    Count (badMultiples D (X^γ)) X Q P ν := by
  have hx := s.Xpos
  have hq := s.Qpos
  have ht := Real.one_le_rpow s.height hg
  have hs : signalScale P (Q/X^γ) ≤ X^γ * signalScale P Q := by
    unfold signalScale
    rw [div_div_eq_mul_div,mul_add,mul_one,mul_comm (P^2),mul_div_assoc]
    exact add_le_add_left ht _
  apply s.count
  calc
    _ ≤ X^γ * D.card := badMultiples_card _ (by positivity)
    _ ≤ X^γ * (X^ρ * (X^γ * signalScale P Q)) :=
      mul_le_mul_of_nonneg_left (he.bound.trans (mul_le_mul_of_nonneg_left hs (by positivity)))
        (by positivity)
    _ = X^(ρ+2*γ) * signalScale P Q := by
      rw [two_mul γ,Real.rpow_add hx,Real.rpow_add hx]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le s.height hn)
      (zero_le_one.trans (signalScale_one hq P))


/-- The lower bound for all nonprincipal characters also gives the requested
bound in each available primitive parity under the same exclusion. -/
def Strong (q : ℕ) (F : DC q → ℂ) (M : ℝ) : Prop :=
  M ≤ liftedMass q F ∧ (q%4 ≠ 2 → ∀ σ, M ≤ mean q σ (fun χ => ‖F χ‖^2))

theorem transfer_at (s : Scales X Q P δ) (hx : 1 < X) (he : 0 < ε) (hA : 0 ≤ A)
    (hg : 0 < γ) (hl : 2*γ ≤ δ) (ha : γ*A ≤ ε/4)
    (hκ : 3*κ ≤ γ) (hκ' : 5*κ ≤ 1) (hlog : 2*A + 4 ≤ ε/2*Real.log X)
    (hb : Bounds (2*X) (X^κ)) (hk : Real.log X ≤ X^κ)
    {N : Finset ℕ} {a : ℕ → ℂ} (hN : Within N (2*X)) (hc : ∀ n ∈ N, ‖a n‖ ≤ X^κ)
    (hm : ∀ {d : ℕ}, Q/X^γ ≤ (d:ℝ) → (d:ℝ) ≤ X → d ∉ D → d%4 ≠ 2 →
      ∀ σ, X*(A*Real.log (P*(Q/X^γ)/X) - ε/4*Real.log X) ≤
        mean d σ (fun χ => ‖Mixed.raw N a χ‖^2))
    (hq : Q ≤ (q:ℝ)) (hu : (q:ℝ) ≤ X) (ho : q ∉ badMultiples D (X^γ)) :
    Strong q (Mixed.raw N a) (X*(A*Real.log (P*Q/X) - ε*Real.log X)) := by
  have hx' := s.Xpos
  have hq' := Nat.cast_pos.mp (s.Qpos.trans_le hq)
  have : NeZero q := ⟨hq'.ne'⟩
  have hY := Real.log_nonneg hx.le
  have hT : 0 < X^γ := by positivity
  have hd := s.descend hg.le hl
  have hL : 1 < (q:ℝ)/X^γ :=
    (show (1:ℝ) < Real.sqrt X by simpa using Real.sqrt_lt_sqrt zero_le_one hx).trans_le (hd.sqrt.trans (div_le_div_of_nonneg_right hq hT.le))
  have hK : (X^κ)^3 ≤ X^γ := by
    rw [← Real.rpow_mul_natCast hx'.le]
    apply Real.rpow_le_rpow_of_exponent_le hx.le
    push_cast
    linarith
  have hK' : (X^κ)^5 ≤ X := by
    rw [← Real.rpow_mul_natCast hx'.le]
    apply Real.rpow_le_self_of_one_le hx.le
    push_cast
    linarith
  let M := X*(A*Real.log (P*Q/X) - ε/2*Real.log X)
  have hM : M ≤ X*A*X^κ := by
    unfold M
    rw [mul_assoc X A]
    exact mul_le_mul_of_nonneg_left ((sub_le_self _ (by positivity)).trans
      (mul_le_mul_of_nonneg_left (s.log_le.trans hk) hA)) hx'.le
  have hprim (d : ℕ) (hd' : d ∈ q.divisors) (hdq : q/X^γ ≤ d) (h4 : d%4 ≠ 2) (σ : Sign) :
      M ≤ mean d σ (fun χ => ‖Mixed.raw N a χ‖^2) := by
    have hu' : (d:ℝ) ≤ X :=
      (Nat.cast_le.mpr (Nat.le_of_dvd hq' (Nat.dvd_of_mem_divisors hd'))).trans hu
    have hb' := (div_le_div_of_nonneg_right hq hT.le).trans hdq
    have hh := hm hb' hu' (conductor_good ho hT hd' hdq) h4 σ
    have hQ := s.Qpos
    have hP := zero_lt_one.trans_le s.Pone
    rw [show P*(Q/X^γ)/X = (P*Q/X)/X^γ by field_simp, Real.log_div (by positivity) hT.ne',
      Real.log_rpow hx'] at hh
    apply le_trans _ hh
    apply mul_le_mul_of_nonneg_left _ hx'.le
    linarith only [mul_le_mul_of_nonneg_right ha hY]
  constructor
  · have hh := hu.trans (show X ≤ 2*X by linarith)
    refine le_trans ?_ (transfer hb hh hN hc hL hK (by positivity) hM hprim)
    unfold M
    linarith only [mul_le_mul_of_nonneg_left hlog hx'.le,hK']
  · intro h4 σ
    apply le_trans _ (hprim q (Nat.mem_divisors.mpr ⟨dvd_refl q,hq'.ne'⟩)
      (div_le_self (by positivity) (Real.one_le_rpow hx.le hg.le)) h4 σ)
    apply mul_le_mul_of_nonneg_left _ hx'.le
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right (by linarith : ε/2 ≤ ε) hY) _



/-- A weighted version of the variance statement with the same exceptional set
for both primitive parity families. -/
theorem weighted (h : UniformTwists) (hf : BoundedVariationOn f (Set.Icc 0 2))
    (hd : 0 < δ) (he : 0 < ε) (hn : 0 < ν) :
    ∀ᶠ X : ℝ in atTop, ∀ {Q P : ℝ}, Scales X Q P δ →
      ∃ E : Finset ℕ, Count E X Q P ν ∧
        ∀ {q : ℕ}, Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
          Strong q (primeSum f 0 X 2) (X*(energyOn 2 f * Real.log (P*Q/X) - ε*Real.log X)) := by
  have hA := energyOn_nonneg 2 f
  obtain ⟨γ,κ,_,hhl,hha,hκ,hκ₁,hκ₂⟩ := transfer_powers (lt_min hd hn) he hA
  have hg : 0 < γ := by linarith
  have hl : 2*γ ≤ δ := by linarith [le_min_iff.mp hhl |>.1]
  have hi : ν/3 + 2*γ ≤ ν := by linarith [le_min_iff.mp hhl |>.2]
  have ha : γ * energyOn 2 f ≤ ε/4 := by linarith [mul_nonneg hg.le hA]
  filter_upwards [eventually_gt_atTop (1:ℝ),bounds_twice hκ,bounds_range hκ,
    (tendsto_rpow_atTop hκ).eventually (eventually_ge_atTop (radius f 2)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((2*energyOn 2 f + 4)/(ε/2))),
    primitive_lower h hf (half_pos hd) (show 0 < ε/4 by positivity)
      (show 0 < ν/3 by positivity)]
    with X hx hb hb' hK hlog hp Q P s
  obtain ⟨D,hD,hm⟩ := hp (s.descend hg.le hl)
  refine ⟨badMultiples D (X^γ),s.loss hg.le hi hD,?_⟩
  have g := full_grid hx.le
  have ht := (div_le_iff₀ (by positivity)).mp hlog
  intro q hq hu ho
  exact transfer_at s hx he hA hg hl ha hκ₁ (by linarith) (by linarith) hb hb'.log
    g.within (a := sample f 0 X) (fun n hn' => ((g.samples hf).sup n hn').trans hK) hm hq hu ho



end Exc

end Mixed

end
end PrimeVariance
