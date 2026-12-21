module

public import PrimeVariance.PhaseTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform estimates before taking the even power -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Gaussian

open Complex (I exp)
open scoped Topology Real
variable {H Y L X C D A B x y u v r a b : ℝ} {w W Φ : 𝓢(ℝ, ℂ)} {k n p q : ℕ}
variable {σ τ : Equiv.Perm (Fin k)}
variable {ι : Type*} {δ : ℝ} {a₁ a₂ b₁ b₂ z t : ℂ}
variable {m : ℕ} [NeZero m] {V : Box k} {i₀ j₀ : Fin k}
variable {S : Finset Nat.Primes} {α ε : ℝ}
variable {d j e f l r₀ : ℕ} {P J : ℝ} {p₀ : Nat.Primes} {Z : ℕ → ℂ}
variable {s T : Finset ℕ} {a₀ : ℕ} {χ : DC q} {sign : Sign}

def supBound (w : 𝓢(ℝ, ℂ)) := SchwartzMap.seminorm ℝ 0 0 w
def packetCost (w W : 𝓢(ℝ, ℂ)) (r : ℕ) := supBound w * Cost.tailConstant W r
def shortCost (w W : 𝓢(ℝ, ℂ)) := 2 * supBound w * supBound W

theorem supBound_nonneg (w : 𝓢(ℝ, ℂ)) : 0 ≤ supBound w := apply_nonneg _ _

theorem packetCost_nonneg (w W : 𝓢(ℝ, ℂ)) (r : ℕ) : 0 ≤ packetCost w W r :=
  mul_nonneg (supBound_nonneg _) (Cost.tailConstant_nonneg _ _)

theorem shortCost_nonneg (w W : 𝓢(ℝ, ℂ)) : 0 ≤ shortCost w W :=
  mul_nonneg (mul_nonneg (by norm_num) (supBound_nonneg _)) (supBound_nonneg _)

theorem coeff_bound (ha : 0 < l) (hd : 0 < d) (H Y : ℝ) (w : 𝓢(ℝ, ℂ)) :
    ‖coeff H Y w l d‖ ≤ supBound w := by
  have he (d : ℕ) (h : 0 < d) : 1 / (d.totient : ℝ) ≤ 1 :=
    div_le_self (by norm_num) (by exact_mod_cast Nat.totient_pos.mpr h)
  rw [coeff,norm_mul,norm_mul,norm_div,norm_one,Complex.norm_natCast]
  exact (mul_le_of_le_one_left (by positivity) (he _ ha)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) ((sharp_norm_le _).trans (he _ hd))).trans
      (w.norm_le_seminorm ℝ _))

theorem WindowRange.card_le [NeZero q] (h : WindowRange X Y P J D) :
    ((nodes (band Y P) q).card:ℝ) ≤ X := by
  rw [nodes_card (fun _ hl => band_sqfree hl)]
  have he : (band Y P).card ≤ ⌊P⌋₊ := by
    apply (card_filter_le _ _).trans
    rw [Nat.card_Icc]
    have hc : 1 ≤ ⌈Y⌉₊ := by exact_mod_cast h.lower.trans (Nat.le_ceil Y)
    omega
  exact le_trans (by exact_mod_cast he) ((Nat.floor_le h.ppos.le).trans h.length)

theorem WindowRange.packet_bound [NeZero q] (h : WindowRange X Y P J D)
    {R : ℕ → ℂ} (ha : 0 ≤ A)
    (hu : ∀ d : ℕ, 0 < d → (d:ℝ) ≤ P → d.Coprime q → ‖R d‖ ≤ A)
    (H : ℝ) (w : 𝓢(ℝ, ℂ)) :
    ‖packet (band Y P) q H Y w R‖ ≤ supBound w * A * X^2 := by
  have hs := supBound_nonneg w
  have hx := h.xpos
  have hy : √Y ≤ X := by
    rw [Real.sqrt_le_iff]
    exact ⟨hx.le,(h.upper.trans h.length).trans (by nlinarith [h.one])⟩
  have ht (i : Σ _ : ℕ, ℕ) (hi : i ∈ nodes (band Y P) q) :
      ‖coeff H Y w i.1 i.2 * R i.2‖ ≤ supBound w * A := by
    rw [norm_mul]
    exact mul_le_mul (coeff_bound (node_pos hi).1 (node_pos hi).2 _ _ _)
      (hu _ (node_pos hi).2 (node_upper h.ppos.le hi) (node_mem hi).2.1) (norm_nonneg _) hs
  rw [packet,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (mul_le_mul hy (norm_sum_le_of_le _ ht) (norm_nonneg _) hx.le).trans
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (h.card_le (q := q)) (by positivity : 0 ≤ supBound w*A)) hx.le).trans_eq (by ring)

theorem packet_sub (s : Finset ℕ) (q : ℕ) (H Y : ℝ) (w : 𝓢(ℝ, ℂ)) (R T : ℕ → ℂ) :
    packet s q H Y w R - packet s q H Y w T = packet s q H Y w (fun d => R d - T d) := by
  simp only [packet,← mul_sub,← sum_sub_distrib]

theorem WindowRange.short_bound [NeZero q] (h : WindowRange X Y P J D) (hj : J ≤ X)
    (hz : Phase q Z) (H : ℝ) (w W : 𝓢(ℝ, ℂ)) :
    ‖shortPoly (band Y P) q H Y J w W Z‖ ≤ shortCost w W * X^4 := by
  have hx := h.xpos
  have hw := supBound_nonneg W
  have hs := supBound_nonneg w
  apply (h.packet_bound (q := q) (H := H) (w := w)
    (R := fun d => ∑ j ∈ range (⌊J⌋₊+1), waveMode q Y W Z d j)
    (by positivity : 0 ≤ 2*X^2*supBound W) ?_).trans_eq
  · unfold shortCost; ring
  intro d hd hp hu
  have he (j : ℕ) : ‖waveMode q Y W Z d j‖ ≤ supBound W := by
    rw [waveMode]
    split
    next hc =>
      rw [norm_mul,ratio,norm_mul,Complex.norm_conj,hz.unit hu,
        hz.unit (Nat.coprime_mul_iff_right.mp hc.2).2,mul_one,mul_one]
      exact W.norm_le_seminorm ℝ _
    next => rwa [norm_zero]
  apply (norm_sum_le_of_le _ (fun j _ => he j)).trans
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.floor_le h.frequency,h.one]) hw



theorem WindowRange.char_bound [NeZero q] (h : WindowRange X Y P J D)
    (H : ℝ) (w W : 𝓢(ℝ, ℂ)) (r : ℕ) (χ : DC q) :
    ‖whole (band Y P) H Y w W χ - shortPoly (band Y P) q H Y J w W (liftChar χ)‖ ≤
      packetCost w W r * X^4 / D^r := by
  rw [whole,short_lift,packet_sub]
  have := h.dpos
  have := Cost.tailConstant_nonneg W r
  apply (h.packet_bound (by positivity : 0 ≤ Cost.tailConstant W r * X^2 / D^r)
    (R := fun d => (∑' j, Smooth.mode W Y χ d j) -
      ∑ j ∈ range (⌊J⌋₊+1), Smooth.mode W Y χ d j)
    (q := q) (fun d hd hp _ => Cost.row_tail W r χ hd hp h.length h.lower h.dpos h.frequency
      h.cutoff) H w).trans_eq
  unfold packetCost; ring

theorem WindowRange.random_bound [NeZero q] (h : WindowRange X Y P J D)
    (hs : cover S n) (hj : J ≤ n) (H : ℝ) (w W : 𝓢(ℝ, ℂ)) (r : ℕ) (x : Sample S m) :
    ‖partialPoly (band Y P) (indices S q n) q H Y w W (phaseN x) -
      shortPoly (band Y P) q H Y J w W (phaseN x)‖ ≤ packetCost w W r * X^4 / D^r := by
  rw [shortPoly,partialPoly,partialPoly,packet_sub]
  have := h.dpos
  have := Cost.tailConstant_nonneg W r
  apply (h.packet_bound (by positivity : 0 ≤ Cost.tailConstant W r * X^2 / D^r)
    (R := fun d => (∑ j ∈ indices S q n, waveMode q Y W (phaseN x) d j) -
      ∑ j ∈ range (⌊J⌋₊+1), waveMode q Y W (phaseN x) d j)
    (q := q) (fun d hd hp hu => h.phase_tail hs hj W hd hp hu r x) H w).trans_eq
  unfold packetCost; ring

def powerCost (w W : 𝓢(ℝ, ℂ)) (k r : ℕ) :=
  packetCost w W r * (2*k:ℕ) * (packetCost w W r + shortCost w W)^(2*k-1)
def powerOrder (k : ℕ) := 4 + 4*(2*k-1)

theorem powerCost_nonneg (w W : 𝓢(ℝ, ℂ)) (k r : ℕ) : 0 ≤ powerCost w W k r := by
  have := packetCost_nonneg w W r
  have := shortCost_nonneg w W
  unfold powerCost; positivity

theorem WindowRange.power_bound (h : WindowRange X Y P J D) {r : ℕ}
    (hu : ‖z-t‖ ≤ packetCost w W r * X^4 / D^r)
    (hv : ‖t‖ ≤ shortCost w W * X^4) (k : ℕ) :
    |‖z‖^(2*k) - ‖t‖^(2*k)| ≤ powerCost w W k r * X^(powerOrder k) / D^r := by
  have ha := packetCost_nonneg w W r
  have hb := shortCost_nonneg w W
  have hd := h.dpos
  have hx := h.xpos
  have hw : ‖z-t‖ ≤ packetCost w W r * X^4 :=
    hu.trans (div_le_self (by positivity) (one_le_pow₀ h.saving))
  have he : max |‖z‖| |‖t‖| ≤ (packetCost w W r + shortCost w W)*X^4 := by
    rw [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (norm_nonneg _),add_mul]
    exact max_le (by linarith [norm_sub_norm_le z t])
      (hv.trans (le_add_of_nonneg_left (by positivity)))
  apply (abs_pow_sub_pow_le _ _ _).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_right ((abs_norm_sub_norm_le _ _).trans hu)
    (by positivity)) (pow_le_pow_left₀ (by positivity) he _) (by positivity) (by positivity)).trans_eq
  rw [powerCost,powerOrder,mul_pow,← pow_mul,pow_add]
  ring

end Gaussian

end
end PrimeVariance
