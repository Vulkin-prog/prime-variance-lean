module

public import PrimeVariance.PacketBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite transfer inequality for the complete character moment -/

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

theorem average_diff (s : Finset ι) (h : 0 < s.card) (f g : ι → ℝ)
    (he : ∀ i, |f i-g i| ≤ B) :
    |(∑ i ∈ s, f i) / s.card - (∑ i ∈ s, g i) / s.card| ≤ B := by
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_pos (by positivity : 0 < (s.card:ℝ)),
    div_le_iff₀ (by positivity)]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun i _ => he i)).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_comm]))

def fullMoment (k q : ℕ) (σ : Sign) (H Y P : ℝ) (w W : 𝓢(ℝ, ℂ)) :=
  mean q σ (fun χ => ‖whole (band Y P) H Y w W χ‖^(2*k))

def truncatedMoment (k q : ℕ) (σ : Sign) (H Y P J : ℝ) (w W : 𝓢(ℝ, ℂ)) :=
  mean q σ (fun χ => ‖shortPoly (band Y P) q H Y J w W (liftChar χ)‖^(2*k))

def randomMoment (k m q n : ℕ) [NeZero m] (S : Finset Nat.Primes) (H Y : ℝ)
    (w W : 𝓢(ℝ, ℂ)) :=
  averageMoment k (modelSum (S := S) (m := m) q n H (Real.log Y) w W)

def truncatedRandom (k m q : ℕ) [NeZero m] (S : Finset Nat.Primes) (H Y P J : ℝ)
    (w W : 𝓢(ℝ, ℂ)) :=
  averageMoment k (fun x : Sample S m => shortPoly (band Y P) q H Y J w W (phaseN x))

def cost (w W : 𝓢(ℝ, ℂ)) (k r : ℕ) (X D : ℝ) := powerCost w W k r * X^(powerOrder k) / D^r

theorem WindowRange.char_error [NeZero q] (h : WindowRange X Y P J D) (hj : J ≤ X)
    (he : 0 < (family q sign).card) (H : ℝ) (w W : 𝓢(ℝ, ℂ)) (k r : ℕ) :
    |fullMoment k q sign H Y P w W - truncatedMoment k q sign H Y P J w W| ≤ cost w W k r X D := by
  unfold fullMoment truncatedMoment mean
  exact average_diff _ he _ _ fun χ =>
    h.power_bound (h.char_bound H w W r χ) (h.short_bound hj (phase_char χ) H w W) k

theorem WindowRange.random_error [NeZero q] (h : WindowRange X Y P J D) (hj : J ≤ X)
    (hs : cover S n) (hp : P ≤ n) (hq : q ≤ n) (hjn : J ≤ n)
    (hH : 2 ≤ H) (hP : P = Y*Real.exp H) (hw : Mixed.Cutoff w 1)
    (W : 𝓢(ℝ, ℂ)) (m k r : ℕ) [NeZero m] :
    |randomMoment k m q n S H Y w W - truncatedRandom k m q S H Y P J w W| ≤
      cost w W k r X D := by
  unfold randomMoment truncatedRandom averageMoment
  rw [← card_univ]
  apply average_diff _ (card_pos.mpr univ_nonempty)
  intro x
  rw [modelSum_eq hw hH h.ypos hP hp (NeZero.pos q) hq hs]
  exact h.power_bound (h.random_bound hs hjn H w W r x)
    (h.short_bound hj (phase_random q x) H w W) k

theorem difference_chain {x y u v E R : ℝ} (hc : |x-u| ≤ E) (hd : |y-v| ≤ E)
    (hs : |u-v| ≤ R*v) (hr : 0 ≤ R) :
    |x-y| ≤ 2*E + R*(y+E) := by
  have he : v ≤ y+E := by linarith [(abs_le.mp hd).1]
  have ht := hs.trans (mul_le_mul_of_nonneg_left he hr)
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hc).1,(abs_le.mp hd).2,(abs_le.mp ht).1],
    by linarith [(abs_le.mp hc).2,(abs_le.mp hd).1,(abs_le.mp ht).2]⟩

theorem transfer [NeZero q] (h : WindowRange X Y P J D) (hj : J ≤ X) (hJ : 0 < J)
    (hs : cover S n) (hp : P ≤ n) (hq : q ≤ n) (hjn : J ≤ n) (hm : k+n*k < m)
    (hH : 2 ≤ H) (hP : P = Y*Real.exp H) (hw : Mixed.Cutoff w 1)
    (he : FractionEstimate q sign ε) (W : 𝓢(ℝ, ℂ)) (r : ℕ) :
    |fullMoment k q sign H Y P w W - randomMoment k m q n S H Y w W| ≤
      2 * cost w W k r X D + ((P*J)^k * (q:ℝ)^(-1+ε)) *
        (randomMoment k m q n S H Y w W + cost w W k r X D) := by
  have := h.ppos
  exact difference_chain (h.char_error hj he.1 H w W k r)
    (h.random_error hj hs hp hq hjn hH hP hw W m k r)
    (short_moment hs hp hjn hm h.ppos hJ he H Y w W) (by positivity)


end Gaussian

end
end PrimeVariance
