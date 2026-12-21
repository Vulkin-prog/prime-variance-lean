module

public import PrimeVariance.Radical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Completely multiplicative phases on the finite sample space -/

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

def phaseN (x : Sample S m) (d : ℕ) := ∏ p : S, root (x p) ^ d.factorization p.val

@[simp] theorem phaseN_one (x : Sample S m) : phaseN x 1 = 1 := by simp [phaseN]

@[simp] theorem phaseN_norm (x : Sample S m) (d : ℕ) : ‖phaseN x d‖ = 1 := by
  simp [phaseN,norm_prod,norm_pow]

theorem phaseN_mul (x : Sample S m) (hd : 0 < d) (hj : 0 < j) :
    phaseN x (d*j) = phaseN x d * phaseN x j := by
  simp only [phaseN,Nat.factorization_mul hd.ne' hj.ne',add_apply,pow_add,prod_mul_distrib]

theorem phaseN_pow (x : Sample S m) (d n : ℕ) : phaseN x (d^n) = phaseN x d ^ n := by
  simp only [phaseN,Nat.factorization_pow,smul_apply,smul_eq_mul,← prod_pow,← pow_mul,
    Nat.mul_comm n]

theorem phaseN_prime (x : Sample S m) (p : S) : phaseN x p.val = root (x p) := by
  unfold phaseN
  rw [prod_eq_single p]
  · rw [p.val.2.factorization_self,pow_one]
  · intro t _ ht
    have hu := (Nat.coprime_primes t.val.2 p.val.2).mpr
      (fun he => ht (Subtype.ext (Subtype.ext he)))
    rw [Nat.factorization_eq_zero_of_not_dvd (t.val.2.coprime_iff_not_dvd.mp hu),pow_zero]
  · simp

theorem phaseN_conj (x : Sample S m) (d : ℕ) : phaseN x d * conj (phaseN x d) = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,phaseN_norm]
  norm_num

theorem phaseN_orthogonal (hd : d ∣ rad S^n) (hj : j ∣ rad S^n) (hm : n < m) :
    avg (fun x : Sample S m => phaseN x d * conj (phaseN x j)) =
      if d=j then 1 else 0 := by
  by_cases h : d = j
  · subst d; simp only [phaseN_conj,avg_const,ite_true]
  rw [ite_eq_right h]
  have he : ∃ p : S, d.factorization p.val ≠ j.factorization p.val := by
    by_contra! h'
    have hh := pow_ne_zero n (rad_pos S).ne'
    apply h
    apply Nat.eq_of_factorization_eq (ne_zero_of_dvd_ne_zero hh hd) (ne_zero_of_dvd_ne_zero hh hj)
    intro p
    by_cases hp : Nat.Prime p
    · let t : Nat.Primes := ⟨p,hp⟩
      by_cases ht : t ∈ S
      · exact h' ⟨t,ht⟩
      · exact (support_factor hd ht).trans (support_factor hj ht).symm
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  obtain ⟨p,hp⟩ := he
  simp only [phaseN,map_prod,← prod_mul_distrib]
  rw [avg_prod (fun p : S => fun x : ZMod m =>
    root x ^ d.factorization p.val * conj (root x ^ j.factorization p.val))]
  exact prod_eq_zero (mem_univ p) (by
    rw [root_orthogonal ((exponents_le hd _).trans_lt hm) ((exponents_le hj _).trans_lt hm),
      ite_eq_right hp])

def ratio (Z : ℕ → ℂ) (d j : ℕ) := Z d * conj (Z j)

theorem phase_ratio (hd : d ∣ rad S^n) (hj : j ∣ rad S^e) (hf : f ∣ rad S^n)
    (hl : l ∣ rad S^e) (hm : n+e < m) :
    avg (fun x : Sample S m => ratio (phaseN x) d j * conj (ratio (phaseN x) f l)) =
      if d*l = j*f then 1 else 0 := by
  have hn := pow_ne_zero n (rad_pos S).ne'
  have he := pow_ne_zero e (rad_pos S).ne'
  rw [← phaseN_orthogonal (n := n+e) (S := S) (d := d*l) (j := j*f)
    (by rw [pow_add]; exact mul_dvd_mul hd hl)
    (by rw [pow_add,mul_comm j]; exact mul_dvd_mul hf hj) hm]
  apply avg_congr
  intro x
  rw [phaseN_mul x (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn hd))
    (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero he hl)),
    phaseN_mul x (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero he hj))
    (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn hf))]
  simp only [ratio,map_mul,starRingEnd_self_apply]
  ring


end Gaussian

end
end PrimeVariance
