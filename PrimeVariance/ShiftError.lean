module

public import PrimeVariance.Peaks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two ranges of divisors in translated sampling -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
namespace Smooth
@[expose] public section

variable {X Y T K D : ℝ} {d b : ℕ} {σ : Sign} {Φ : 𝓢(ℝ, ℂ)}

/-- Contribution from all non-central dual frequencies for small divisors. -/
def peaks (X Y T D : ℝ) (d : ℕ) :=
  ∑ b ∈ Icc 1 ⌊D⌋₊, (b:ℝ)⁻¹ * hits X (b*Y) T d

theorem peaks_nonneg (X Y T D : ℝ) (d : ℕ) : 0 ≤ peaks X Y T D d :=
  sum_nonneg fun _ _ => mul_nonneg (by positivity) (hits_nonneg _ _ _ _)

theorem peaks_single (hb : 0 < b) (hbD : (b:ℝ) ≤ D) (X Y T : ℝ) (d : ℕ) :
    (b:ℝ)⁻¹ * hits X (b*Y) T d ≤ peaks X Y T D d :=
  single_le_sum (f := fun b : ℕ => (b:ℝ)⁻¹ * hits X (b*Y) T d)
    (fun _ _ => mul_nonneg (by positivity) (hits_nonneg _ _ _ _))
    (mem_Icc.mpr ⟨hb,Nat.le_floor hbD⟩)

theorem peaks_sum (h : Cost.Control X K) (hY : 1 ≤ Y) (hD : 0 ≤ D) (T : ℝ) (s : Finset ℕ) :
    ∑ d ∈ s, peaks X Y T D d ≤ D*(18*Y*K) := by
  unfold peaks
  rw [sum_comm]
  apply (sum_le_sum (g := fun _ => 18*Y*K) ?_).trans
  · rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    have := h.one
    exact mul_le_mul_of_nonneg_right (Nat.floor_le hD) (by positivity)
  · intro b hb
    have hb' : (1:ℝ) ≤ b := by exact_mod_cast (mem_Icc.mp hb).1
    have hb₀ := zero_lt_one.trans_le hb'
    rw [← mul_sum]
    apply (mul_le_mul_of_nonneg_left (hits_sum h (one_le_mul_of_one_le_of_one_le hb' hY)
      T s) (inv_pos.mpr hb₀).le).trans_eq
    field_simp

structure ShiftControl (X Y T D K : ℝ) (Φ : 𝓢(ℝ, ℂ)) : Prop where
  cutoff : Mixed.Cutoff Φ 1
  nonneg : 0 ≤ T
  step : 1 ≤ Y
  split : 1 ≤ D
  scale : 4*D*Y ≤ X^2
  offset : 4*D*T*Y ≤ X^2
  energy_le : 2*energy Φ ≤ K
  sparse : ∀ (T : ℝ) (σ : Sign) (u : ℝ), 0 < u →
      ‖(∑' n : ℤ, square (G σ (shift Φ T)) (n*u)) -
        ((u⁻¹ : ℝ) : ℂ) * ∫ v, square (G σ (shift Φ T)) v‖ ≤ K * (1 + u⁻¹)

theorem ShiftControl.pos (h : ShiftControl X Y T D K Φ) : 0 < Y := zero_lt_one.trans_le h.step

theorem ShiftControl.K_nn (h : ShiftControl X Y T D K Φ) : 0 ≤ K :=
  (mul_nonneg (by norm_num) (energy_nonneg _)).trans h.energy_le

def loss (X Y T D K : ℝ) (d : ℕ) : ℝ :=
  K * (1 + (Y / d)⁻¹ * (D⁻¹ + peaks X Y T D d))

theorem ShiftControl.error (h : ShiftControl X Y T D K Φ)
    (hd : 0 < d) (hb : 0 < b) (σ : Sign) :
    let u := b * (Y/d)
    let W := square (G σ (shift Φ T))
    ‖(∑' n : ℤ, W (n*u)) - ((u⁻¹ : ℝ) : ℂ) * ∫ v, W v‖ ≤ loss X Y T D K d := by
  intro u W
  have ht := h.nonneg
  have hy := h.pos
  have hD := zero_lt_one.trans_le h.split
  have hK := h.K_nn
  have hp := peaks_nonneg X Y T D d
  rcases le_total (b:ℝ) D with hbd|hbd
  · have hx : 4*(b*Y) ≤ X^2 := by rw [← mul_assoc]; exact le_trans (by gcongr) h.scale
    have hx' : 4*T*(b*Y) ≤ X^2 := by
      rw [show 4*T*(b*Y) = 4*(b:ℝ)*T*Y by ring]
      exact le_trans (by gcongr) h.offset
    have he := shift_sample h.cutoff ht (by positivity : 0 < b*Y) hx hx' hd σ
    unfold u W
    rw [← mul_div_assoc]
    apply he.trans
    have hn := hits_nonneg X (b*Y) T d
    calc
      _ = 2*energy Φ * ((Y/d)⁻¹*((b:ℝ)⁻¹*hits X (b*Y) T d)) := by
        rw [mul_div_assoc,mul_inv]; ring
      _ ≤ K * ((Y/d)⁻¹*peaks X Y T D d) :=
        mul_le_mul h.energy_le (mul_le_mul_of_nonneg_left (peaks_single hb hbd _ _ _ _)
          (by positivity)) (by positivity) hK
      _ ≤ _ := by
        unfold loss
        gcongr
        exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
          (by positivity : 0 ≤ D⁻¹)) (by positivity : 0 ≤ (Y/d)⁻¹)).trans
            (le_add_of_nonneg_left zero_le_one)
  · refine (h.sparse T σ u (by unfold u; positivity)).trans ?_
    unfold u loss
    rw [mul_inv,mul_comm (b:ℝ)⁻¹]
    have hi : (b:ℝ)⁻¹ ≤ D⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hD hbd
    exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left
      (hi.trans (le_add_of_nonneg_right hp)) (by positivity)) _) hK

/-- Sampling only the positive, coprime frequencies of the shifted test. -/
theorem ShiftControl.sample (h : ShiftControl X Y T D K Φ)
    (hd : 0 < d) {m : ℕ} (hm : 1 < m) (σ : Sign)
    (s : Finset ℕ) (hs : ∀ j ∈ s, 0 < j ∧ j.Coprime m) :
    ∑ j ∈ s, ‖G σ (shift Φ T) (j * (Y/d))‖ ^ 2 ≤
      (m.totient : ℝ) / m / (Y/d) * energy Φ + loss X Y T D K d * m.divisors.card := by
  have hy := h.pos
  have ht : 0 < Y/d := by positivity
  have hr := coprime_sampling_at (square (G σ (shift Φ T))) (zero_lt_one.trans hm) ht
    (C := loss X Y T D K d) (fun _ hb => h.error hd (Nat.pos_of_mem_divisors hb) σ)
  have he := parity_sampling_at _ (shift_vanish h.cutoff h.nonneg) σ hm ht hr s hs
  rw [energy_shift] at he
  refine he.trans (add_le_add_right (half_le_self ?_) _)
  have hK := h.K_nn
  have hD := zero_lt_one.trans_le h.split
  have hp := peaks_nonneg X Y T D d
  unfold loss
  positivity


end
end Smooth
end PrimeVariance
