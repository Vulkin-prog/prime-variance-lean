module

public import PrimeVariance.ShortRatio
public import PrimeVariance.Tail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removing the frequency truncation in the finite model -/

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

structure WindowRange (X Y P J D : ℝ) : Prop where
  lower : 1 ≤ Y
  upper : Y ≤ P
  length : P ≤ X
  frequency : 0 ≤ J
  cutoff : P*D ≤ J*Y
  saving : 1 ≤ D

theorem WindowRange.one (h : WindowRange X Y P J D) : 1 ≤ X :=
  (h.lower.trans h.upper).trans h.length

theorem WindowRange.xpos (h : WindowRange X Y P J D) : 0 < X := zero_lt_one.trans_le h.one
theorem WindowRange.ypos (h : WindowRange X Y P J D) : 0 < Y := zero_lt_one.trans_le h.lower
theorem WindowRange.ppos (h : WindowRange X Y P J D) : 0 < P := h.ypos.trans_le h.upper
theorem WindowRange.dpos (h : WindowRange X Y P J D) : 0 < D := zero_lt_one.trans_le h.saving

theorem WindowRange.wave_le (h : WindowRange X Y P J D) (hz : Phase q Z)
    (W : 𝓢(ℝ, ℂ)) (hd : 0 < d) (hp : (d:ℝ) ≤ P) (hu : d.Coprime q)
    (r : ℕ) (j : ℕ) (hv : 0 < j → D ≤ j*Y/d) :
    ‖waveMode q Y W Z d j‖ ≤
      SchwartzMap.seminorm ℝ (r+2) 0 W / D^r * X^2 * ((j:ℝ)^2)⁻¹ := by
  let A := SchwartzMap.seminorm ℝ (r+2) 0 W
  have ha : 0 ≤ A := apply_nonneg _ _
  have hx := h.xpos
  have hd' := h.dpos
  rw [waveMode]
  split
  next hj =>
    have he := (Nat.coprime_mul_iff_right.mp hj.2).2
    rw [norm_mul,ratio,norm_mul,Complex.norm_conj,hz.unit hu,hz.unit he,mul_one,mul_one]
    apply (Cost.rapid W r hd' (hv hj.1)).trans
    change A / D^r / _ ≤ A / D^r * _ * _
    rw [show A / D^r * X^2 * ((j:ℝ)^2)⁻¹ = A / D^r / ((j:ℝ)/X)^2 by
      rw [div_pow,div_div_eq_mul_div,div_eq_mul_inv _ ((j:ℝ)^2)]]
    have hj0 := hj.1
    have := h.ypos
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact pow_le_pow_left₀ (by positivity) (div_le_div₀ (by positivity)
      (le_mul_of_one_le_right (by positivity) h.lower) (by positivity) (hp.trans h.length)) _
  next =>
    change ‖(0:ℂ)‖ ≤ A / D^r * _ * _
    rw [norm_zero]; positivity

theorem WindowRange.sum_le (h : WindowRange X Y P J D) (hz : Phase q Z)
    (W : 𝓢(ℝ, ℂ)) (hd : 0 < d) (hp : (d:ℝ) ≤ P) (hu : d.Coprime q)
    (r : ℕ) (T : Finset ℕ) (hv : ∀ j ∈ T, 0 < j → D ≤ j*Y/d) :
    ‖∑ j ∈ T, waveMode q Y W Z d j‖ ≤ Cost.tailConstant W r * X^2 / D^r := by
  let A := SchwartzMap.seminorm ℝ (r+2) 0 W
  have ha : 0 ≤ A := apply_nonneg _ _
  have hh := h.dpos
  have hg := (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left
    (A / D^r * X^2)
  apply (norm_sum_le_of_le T (fun j hj => h.wave_le hz W hd hp hu r j (hv j hj))).trans
  apply (hg.sum_le_tsum T (fun _ _ => by positivity)).trans_eq
  rw [tsum_mul_left,Cost.tailConstant]
  unfold A
  ring

theorem WindowRange.phase_tail (h : WindowRange X Y P J D) (hs : cover S n) (hj : J ≤ n)
    (W : 𝓢(ℝ, ℂ)) (hd : 0 < d) (hp : (d:ℝ) ≤ P) (hu : d.Coprime q)
    (r : ℕ) (x : Sample S m) :
    ‖(∑ j ∈ indices S q n, waveMode q Y W (phaseN x) d j) -
      ∑ j ∈ range (⌊J⌋₊+1), waveMode q Y W (phaseN x) d j‖ ≤ Cost.tailConstant W r * X^2 / D^r := by
  let s := indices S q n
  let t := range (⌊J⌋₊+1)
  have he : ∑ j ∈ t, waveMode q Y W (phaseN x) d j =
      ∑ j ∈ s ∩ t, waveMode q Y W (phaseN x) d j := by
    symm
    apply sum_subset inter_subset_right
    intro j hmem hne
    rw [waveMode]
    split
    next hc =>
      have hle : (j:ℝ) ≤ J := (Nat.le_floor_iff h.frequency).mp (Nat.le_of_lt_succ (mem_range.mp hmem))
      have hle' : j ≤ n := by exact_mod_cast hle.trans hj
      exact (hne (mem_inter.mpr ⟨indices_cover hs hc.1 hle'
        (Nat.coprime_mul_iff_right.mp hc.2).2,hmem⟩)).elim
    next => rfl
  change ‖(∑ j ∈ s, _) - ∑ j ∈ t, _‖ ≤ _
  rw [he,← sum_sdiff (show s ∩ t ⊆ s from inter_subset_left),add_sub_cancel_right]
  apply h.sum_le (phase_random q x) W hd hp hu
  intro j hj' _
  obtain ⟨hl,hr⟩ := mem_sdiff.mp hj'
  have hjt : j ∉ t := fun ht => hr (mem_inter.mpr ⟨hl,ht⟩)
  have hlt : J < j := (Nat.floor_lt h.frequency).mp (Nat.le_of_not_gt (mt mem_range.mpr hjt))
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_right hp h.dpos.le).trans (h.cutoff.trans
    (mul_le_mul_of_nonneg_right hlt.le h.ypos.le))


end Gaussian

end
end PrimeVariance
