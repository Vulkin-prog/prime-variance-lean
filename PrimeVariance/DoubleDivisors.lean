module

public import PrimeVariance.PhaseModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bivariate divisor sums and the two local choices -/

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

theorem divisor_sum_mul (hd : 0 < d) (hj : 0 < j) (hc : d.Coprime j) (g : ℕ → ℂ) :
    ∑ i ∈ (d*j).divisors, g i = ∑ a ∈ d.divisors, ∑ b ∈ j.divisors, g (a*b) := by
  rw [← sum_product']
  symm
  apply sum_nbij (fun t => t.1 * t.2)
  · intro t ht
    obtain ⟨ha,hb⟩ := mem_product.mp ht
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors ha)
      (Nat.dvd_of_mem_divisors hb),by positivity⟩
  · have he (t : ℕ × ℕ) (ht : t ∈ d.divisors ×ˢ j.divisors) :
        ((t.1*t.2).gcd d,(t.1*t.2).gcd j) = t := by
      obtain ⟨ha,hb⟩ := mem_product.mp ht
      have ha' := Nat.dvd_of_mem_divisors ha
      have hb' := Nat.dvd_of_mem_divisors hb
      rw [(hc.symm.coprime_dvd_left hb').gcd_mul_right_cancel,
        (hc.coprime_dvd_left ha').gcd_mul_left_cancel,Nat.gcd_eq_left ha',Nat.gcd_eq_left hb']
    intro r hr s hs h
    exact (he r hr).symm.trans ((congrArg (fun x : ℕ => (x.gcd d, x.gcd j)) h).trans (he s hs))
  · intro r hr
    refine ⟨(r.gcd d,r.gcd j),mem_product.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.gcd_dvd_right _ _,hd.ne'⟩,Nat.mem_divisors.mpr
      ⟨Nat.gcd_dvd_right _ _,hj.ne'⟩⟩,?_⟩
    exact (hc.gcd_mul r).symm.trans (Nat.gcd_eq_left (Nat.dvd_of_mem_divisors hr))
  · exact fun _ _ => rfl

theorem divisor_sum_prime (hp : p.Prime) (g : ℕ → ℂ) :
    ∑ i ∈ p.divisors, g i = g 1 + g p := by
  have he := Nat.sum_divisors_prime_pow (k := 1) (f := g) hp
  simpa only [pow_one,sum_range_succ,sum_range_zero,pow_zero,zero_add] using he

def doubleSum (n d : ℕ) (F : ℕ → ℕ → ℂ) :=
  ∑ r ∈ d.divisors, ∑ s ∈ (d^n).divisors, F r s

structure BiMult (F : ℕ → ℕ → ℂ) : Prop where
  one : F 1 1 = 1
  mul : ∀ {a b d j : ℕ}, 0 < a → 0 < b → 0 < d → 0 < j →
    (a*b).Coprime (d*j) → F (a*d) (b*j) = F a b * F d j

theorem doubleSum_mul {F : ℕ → ℕ → ℂ} (h : BiMult F) (hd : 0 < d) (hj : 0 < j)
    (hc : d.Coprime j) (n : ℕ) :
    doubleSum n (d*j) F = doubleSum n d F * doubleSum n j F := by
  rw [doubleSum,doubleSum,doubleSum,mul_pow,divisor_sum_mul hd hj hc,sum_mul]
  refine sum_congr rfl fun a ha => ?_
  simp_rw [divisor_sum_mul (pow_pos hd n) (pow_pos hj n) (hc.pow n n)]
  rw [sum_comm,sum_mul]
  apply sum_congr rfl
  intro b hb
  rw [mul_sum]
  apply sum_congr rfl
  intro r hr
  rw [mul_sum]
  apply sum_congr rfl
  intro s hs
  apply h.mul (Nat.pos_of_mem_divisors ha) (Nat.pos_of_mem_divisors hb)
    (Nat.pos_of_mem_divisors hr) (Nat.pos_of_mem_divisors hs)
  apply ((hc.pow (n+1) (n+1)).coprime_dvd_left _).coprime_dvd_right
  · rw [pow_succ']
    exact mul_dvd_mul (Nat.dvd_of_mem_divisors hr) (Nat.dvd_of_mem_divisors hs)
  · rw [pow_succ']
    exact mul_dvd_mul (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb)

theorem doubleSum_rad {F : ℕ → ℕ → ℂ} (h : BiMult F) (S : Finset Nat.Primes) (n : ℕ) :
    doubleSum n (rad S) F = ∏ p ∈ S, doubleSum n (p:ℕ) F := by
  induction S using Finset.induction_on with
  | empty => simp [rad,doubleSum,h.one]
  | @insert p S hp ih =>
    rw [rad_insert hp,prod_insert hp,doubleSum_mul h p.2.pos (rad_pos _) (rad_coprime hp),ih]

theorem single_rad {F : ℕ → ℂ} (h1 : F 1 = 1)
    (h : ∀ {a b : ℕ}, 0 < a → 0 < b → a.Coprime b → F (a*b) = F a * F b)
    (S : Finset Nat.Primes) :
    ∑ d ∈ (rad S).divisors, F d = ∏ p ∈ S, (1 + F p) := by
  induction S using Finset.induction_on with
  | empty => simp [rad,h1]
  | @insert p S hp ih =>
    rw [rad_insert hp,prod_insert hp,divisor_sum_mul p.2.pos (rad_pos _) (rad_coprime hp),
      divisor_sum_prime p.2,← ih,add_mul,one_mul]
    simp only [one_mul,mul_sum]
    congr 1
    exact sum_congr rfl fun d hd => h p.2.pos (Nat.pos_of_mem_divisors hd)
      ((rad_coprime hp).coprime_dvd_right (Nat.dvd_of_mem_divisors hd))


end Gaussian

end
end PrimeVariance
