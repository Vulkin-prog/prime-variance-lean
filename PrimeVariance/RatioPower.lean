module

public import PrimeVariance.RatioTable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From the rational diagonal to the even character moment -/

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

def averageMoment [Fintype ι] (k : ℕ) (g : ι → ℂ) :=
  (∑ i, ‖g i‖^(2*k)) / (Fintype.card ι:ℝ)

theorem averageMoment_nonneg [Fintype ι] (k : ℕ) (g : ι → ℂ) :
    0 ≤ averageMoment k g := by unfold averageMoment; positivity

theorem averageMoment_cast [Fintype ι] (k : ℕ) (g : ι → ℂ) :
    (averageMoment k g : ℂ) = avgPower k g := by
  simp only [averageMoment,avgPower,avg,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_natCast]

theorem even_norm (z : ℂ) (k : ℕ) : (‖z‖^(2*k) : ℝ) = ‖z^k‖^2 := by
  rw [norm_pow,← pow_mul,Nat.mul_comm]

theorem even_average [Fintype ι] (k : ℕ) (g : ι → ℂ) :
    avgPower k g = avg (fun i => (g i)^k * conj ((g i)^k)) := by
  apply avg_congr
  intro i
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,even_norm]

theorem avg_square_diagonal {κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (F : κ → ι → ℂ) (c : ι → ℂ)
    (h : ∀ i j, avg (fun x => F x i * conj (F x j)) = if i=j then 1 else 0) :
    avg (fun x => (∑ i, c i * F x i) * conj (∑ i, c i * F x i)) = ↑(∑ i, ‖c i‖^2) := by
  simp only [map_sum,map_mul,sum_mul,mul_sum,avg_sum,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i]
  · simp_rw [mul_mul_mul_comm (c i) _ (conj (c i)) _,avg_left,h i i,ite_true,
      mul_one,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  · intro j _ hj
    simp_rw [mul_mul_mul_comm (c j) _ (conj (c i)) _,avg_left,h j i,ite_eq_right hj,
      mul_zero]
  · simp

namespace RatioTable
variable {R : RatioTable ι q P J}

structure Supported (R : RatioTable ι q P J) (S : Finset Nat.Primes) (n e : ℕ) : Prop where
  num : ∀ i, R.num i ∣ rad S^n
  den : ∀ i, R.den i ∣ rad S^e

theorem Supported.powers (h : R.Supported S n e) (k : ℕ) :
    (R.powers k).Supported S (n*k) (e*k) := by
  constructor
  · intro t
    have he := prod_dvd_prod_of_dvd _ _ (s := (univ : Finset (Fin k)))
      (fun i _ => h.num (t i))
    rw [prod_const,card_univ,Fintype.card_fin,← pow_mul] at he
    exact he
  · intro t
    have he := prod_dvd_prod_of_dvd _ _ (s := (univ : Finset (Fin k)))
      (fun i _ => h.den (t i))
    rw [prod_const,card_univ,Fintype.card_fin,← pow_mul] at he
    exact he

theorem Supported.orthogonal (h : R.Supported S n e) (hm : n+e < m)
    (i j : R.Keys) :
    avg (fun x : Sample S m => ratio (phaseN x) (R.box.num i) (R.box.den i) *
      conj (ratio (phaseN x) (R.box.num j) (R.box.den j))) = if i=j then 1 else 0 := by
  have he := phase_ratio (h.num (R.rep i)) (h.den (R.rep i)) (h.num (R.rep j))
    (h.den (R.rep j)) hm
  by_cases hi : i=j
  · subst j; simpa only [box,ite_true,mul_comm (R.den (R.rep i))] using he
  · rw [ite_eq_right hi]
    exact he.trans (ite_eq_right (R.box.distinct _ _ hi))

variable [Fintype ι]

theorem Supported.diagonal (h : R.Supported S n e) (hm : n+e < m) (c : ι → ℂ) :
    avg (fun x : Sample S m => R.eval c (phaseN x) * conj (R.eval c (phaseN x))) =
      ↑(∑ t, ‖R.collected c t‖^2) := by
  simp_rw [fun x : Sample S m => R.eval_eq c (phase_random q x)]
  exact avg_square_diagonal _ _ (h.orthogonal hm)

theorem Supported.power_diagonal (h : R.Supported S 1 n) (hm : k+n*k < m) (c : ι → ℂ) :
    averageMoment k (fun x : Sample S m => R.eval c (phaseN x)) =
      ∑ t, ‖(R.powers k).collected (fun r => ∏ i, c (r i)) t‖^2 := by
  apply Complex.ofReal_injective
  rw [averageMoment_cast,even_average]
  simp_rw [fun x : Sample S m => R.eval_pow c (phase_random q x) k]
  exact (h.powers k).diagonal (by rwa [one_mul]) _

theorem character_identity (R : RatioTable ι q P J) (c : ι → ℂ) (χ : DC q) (k : ℕ) :
    ‖R.eval c (liftChar χ)‖^(2*k) =
      ‖(R.powers k).box.polynomial ((R.powers k).collected (fun t => ∏ i, c (t i))) χ‖^2 := by
  rw [even_norm,R.eval_pow c (phase_char χ),(R.powers k).eval_eq _ (phase_char χ)]
  rfl
end RatioTable


end Gaussian

end
end PrimeVariance
