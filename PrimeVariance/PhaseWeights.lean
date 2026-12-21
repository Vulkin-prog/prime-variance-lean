module

public import PrimeVariance.DoubleDivisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Prime factorization of the weights after Mellin inversion -/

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

open ArithmeticFunction

theorem sharp_mul (h : d.Coprime j) : sharp (d*j) = sharp d * sharp j := by
  rw [sharp,sharp,sharp,Nat.totient_mul h,isMultiplicative_moebius.map_mul_of_coprime h,
    Nat.cast_mul,Int.cast_mul,div_mul_div_comm]

theorem attenHalf_mul_nat (hd : 0 < d) (hj : 0 < j) (s : ℂ) :
    attenHalf (d*j) s = attenHalf d s * attenHalf j s := by
  simp only [attenHalf,atten_mul hd hj,radius,Nat.cast_mul,Real.sqrt_mul (by positivity : 0 ≤ (d:ℝ)),
    mul_inv,Complex.ofReal_mul]
  ring

@[simp] theorem attenHalf_one (s : ℂ) : attenHalf 1 s = 1 := by
  simp [attenHalf,radius,atten]

@[simp] theorem sharp_one : sharp 1 = 1 := by simp [sharp]

def firstWeight (x : Sample S m) (z : ℂ) (d : ℕ) :=
  sharp d * (d:ℂ) * (phaseN x d * attenHalf d z)
def secondWeight (x : Sample S m) (z : ℂ) (j : ℕ) :=
  conj (phaseN x j) * attenHalf j z
def localWeight (s : ℂ) (a : ℕ) := atten a s / (a.totient : ℂ)
def rationalWeight (x : Sample S m) (z t : ℂ) (d j : ℕ) :=
  if j.Coprime d then firstWeight x z d * secondWeight x t j else 0

@[simp] theorem firstWeight_one (x : Sample S m) (z : ℂ) : firstWeight x z 1 = 1 := by
  simp [firstWeight]

@[simp] theorem secondWeight_one (x : Sample S m) (z : ℂ) : secondWeight x z 1 = 1 := by
  simp [secondWeight]

@[simp] theorem localWeight_one (z : ℂ) : localWeight z 1 = 1 := by simp [localWeight,atten]

theorem firstWeight_mul (x : Sample S m) (z : ℂ) (hd : 0 < d) (hj : 0 < j)
    (hc : d.Coprime j) :
    firstWeight x z (d*j) = firstWeight x z d * firstWeight x z j := by
  rw [firstWeight,firstWeight,firstWeight,sharp_mul hc,Nat.cast_mul,
    phaseN_mul x hd hj,attenHalf_mul_nat hd hj]
  ring

theorem secondWeight_mul (x : Sample S m) (z : ℂ) (hd : 0 < d) (hj : 0 < j) :
    secondWeight x z (d*j) = secondWeight x z d * secondWeight x z j := by
  rw [secondWeight,secondWeight,secondWeight,phaseN_mul x hd hj,map_mul,attenHalf_mul_nat hd hj]
  ring

theorem secondWeight_pow (x : Sample S m) (z : ℂ) (hd : 0 < d) (n : ℕ) :
    secondWeight x z (d^n) = secondWeight x z d ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,secondWeight_mul x z (by positivity) hd,ih,pow_succ]

theorem localWeight_mul (z : ℂ) (hd : 0 < d) (hj : 0 < j) (hc : d.Coprime j) :
    localWeight z (d*j) = localWeight z d * localWeight z j := by
  rw [localWeight,localWeight,localWeight,atten_mul hd hj,Nat.totient_mul hc,Nat.cast_mul,
    div_mul_div_comm]

theorem rationalWeight_mult (x : Sample S m) (z t : ℂ) : BiMult (rationalWeight x z t) := by
  refine ⟨by simp [rationalWeight],?_⟩
  intro a b d j ha hb hd hj hc
  rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right] at hc
  have he : (b*j).Coprime (a*d) ↔ b.Coprime a ∧ j.Coprime d := by
    rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
    exact ⟨fun h => ⟨h.1.1,h.2.2⟩,fun h => ⟨⟨h.1,hc.2.1⟩,⟨hc.1.2.symm,h.2⟩⟩⟩
  unfold rationalWeight
  rw [firstWeight_mul x z ha hd hc.1.1,secondWeight_mul x t hb hj]
  by_cases ha : b.Coprime a
  · rw [ite_eq_left ha]
    by_cases hj : j.Coprime d
    · rw [ite_eq_left hj,ite_eq_left (he.mpr ⟨ha,hj⟩)]; ring
    · rw [ite_eq_right hj,ite_eq_right (fun h => hj (he.mp h).2),mul_zero]
  · rw [ite_eq_right ha,ite_eq_right (fun h => ha (he.mp h).1),zero_mul]

theorem firstWeight_prime (x : Sample S m) (z : ℂ) (p : S) :
    firstWeight x z p.val = -baseFactor p.val * (root (x p) * attenHalf p.val z) := by
  rw [firstWeight,phaseN_prime,sharp,moebius_apply_prime p.val.2,Nat.totient_prime p.val.2,
    Nat.cast_sub p.val.2.one_lt.le,Int.cast_neg,Int.cast_one,Nat.cast_one,baseFactor]
  ring

theorem doubleSum_prime (x : Sample S m) (z t : ℂ) (n : ℕ) (p : S) :
    doubleSum n p.val (rationalWeight x z t) = geometric n
      (conj (root (x p))*attenHalf p.val t) -
        baseFactor p.val * (root (x p)*attenHalf p.val z) := by
  rw [doubleSum,divisor_sum_prime p.val.2,sub_eq_add_neg]
  congr 1
  · rw [Nat.sum_divisors_prime_pow p.val.2]
    apply sum_congr rfl
    intro i _
    rw [rationalWeight,ite_eq_left (Nat.coprime_one_right _),firstWeight_one,one_mul,
      secondWeight_pow x t p.val.2.pos,secondWeight,phaseN_prime]
  · rw [sum_eq_single 1]
    · simp [rationalWeight,firstWeight_prime]
    · intro j hj hj'
      obtain ⟨i,_,rfl⟩ := (Nat.mem_divisors_prime_pow p.val.2 n).mp hj
      have hi : i ≠ 0 := by intro h; exact hj' (by rw [h,pow_zero])
      have hu : ¬ (p.val.val^i).Coprime p.val.val :=
        fun h => p.val.2.coprime_iff_not_dvd.mp h.symm (dvd_pow_self _ hi)
      simp [rationalWeight,hu]
    · exact fun h => (h (Nat.mem_divisors.mpr ⟨one_dvd _,pow_ne_zero _ p.val.2.ne_zero⟩)).elim



theorem multiFactor_eq (q n : ℕ) (H : ℝ) (x : Sample S m) (v : Freq) :
    multiFactor q n H x v =
      (∑ a ∈ (rad (dividesPart q S)).divisors, localWeight (sH H v) a) *
      doubleSum n (rad (coprimePart q S)) (rationalWeight x (aH H v) (bH H v)) := by
  let F (p : Nat.Primes) := factor q p n H (phaseN x p) v
  have he : multiFactor q n H x v = ∏ p ∈ S, F p := by
    rw [← prod_coe_sort S]
    simp only [multiFactor,F,phaseN_prime]
  rw [he,← prod_filter_mul_prod_filter_not (s := S) (p := fun p : Nat.Primes => (p:ℕ) ∣ q),
    single_rad (localWeight_one _) (localWeight_mul _),
    doubleSum_rad (rationalWeight_mult _ _ _)]
  congr 1
  · apply prod_congr rfl
    intro p hp
    unfold F
    rw [factor,ite_eq_left (mem_filter.mp hp).2,badFactor,localWeight,
      Nat.totient_prime p.2,Nat.cast_sub p.2.one_lt.le,Nat.cast_one]
  · apply prod_congr rfl
    intro p hp
    let t : S := ⟨p,(mem_filter.mp hp).1⟩
    change factor q p n H (phaseN x t.val) v = doubleSum n t.val _
    rw [factor,ite_eq_right (mem_filter.mp hp).2,phaseN_prime,doubleSum_prime]
    rfl

end Gaussian

end
end PrimeVariance
