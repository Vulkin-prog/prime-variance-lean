module

public import PrimeVariance.EulerLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite prime support for numerators and denominators -/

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

def rad (S : Finset Nat.Primes) : ℕ := ∏ p ∈ S, (p:ℕ)
def cover (S : Finset Nat.Primes) (N : ℕ) := ∀ p : Nat.Primes, (p:ℕ) ≤ N → p ∈ S

theorem rad_pos (S : Finset Nat.Primes) : 0 < rad S := prod_pos fun p _ => p.2.pos

theorem rad_insert (hp : p₀ ∉ S) : rad (insert p₀ S) = (p₀:ℕ) * rad S := prod_insert hp

theorem rad_coprime (hp : p₀ ∉ S) : Nat.Coprime (p₀:ℕ) (rad S) :=
  Nat.coprime_prod_right_iff.mpr (fun p h => (Nat.coprime_primes p₀.2 p.2).mpr
    (fun e => hp (Subtype.ext e ▸ h)))

theorem rad_squarefree (S : Finset Nat.Primes) : Squarefree (rad S) := by
  induction S using Finset.induction_on with
  | empty => simp [rad]
  | @insert p S hp ih =>
    rw [rad_insert hp,Nat.squarefree_mul_iff]
    exact ⟨rad_coprime hp,p.2.squarefree,ih⟩

theorem rad_dvd_iff (p : Nat.Primes) : (p:ℕ) ∣ rad S ↔ p ∈ S := by
  refine ⟨fun h => by_contra fun hp => p.2.coprime_iff_not_dvd.mp (rad_coprime hp) h,
    fun h => dvd_prod_of_mem _ h⟩

theorem rad_unit (q : ℕ) (S : Finset Nat.Primes) : (rad (coprimePart q S)).Coprime q :=
  Nat.coprime_prod_left_iff.mpr (fun p hp => p.2.coprime_iff_not_dvd.mpr (mem_filter.mp hp).2)

theorem rad_divides (q : ℕ) (S : Finset Nat.Primes) : rad (dividesPart q S) ∣ q := by
  refine prod_dvd_of_isRelPrime (fun p _ t _ h => ?_) (fun _ hp => (mem_filter.mp hp).2)
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes p.2 t.2).mpr
    (fun e => h (Subtype.ext e)))

theorem cover.exists_large (k n : ℕ) (hH : 0 < H) :
    ∃ S : Finset Nat.Primes, cover S n ∧ Adequate k H S := by
  obtain ⟨S,hS⟩ := adequate_exists k hH
  let T := ((range (n+1)).filter Nat.Prime).attach.image fun p => (⟨p.val,
    (mem_filter.mp p.property).2⟩ : Nat.Primes)
  refine ⟨S ∪ T,?_,hS.mono subset_union_left⟩
  intro p hp
  have he : (p:ℕ) ∈ (range (n+1)).filter Nat.Prime :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr hp),p.2⟩
  exact mem_union_right _ (mem_image.mpr ⟨⟨(p:ℕ),he⟩,mem_attach _ _,rfl⟩)

theorem cover.toCoprime (h : cover S n) (hd : 0 < d) (hn : d ≤ n) (hc : d.Coprime q) :
    ∀ p : Nat.Primes, (p:ℕ) ∣ d → p ∈ coprimePart q S := by
  intro p hp
  exact mem_filter.mpr ⟨h p ((Nat.le_of_dvd hd hp).trans hn),
    p.2.coprime_iff_not_dvd.mp (hc.coprime_dvd_left hp)⟩

theorem dvd_rad_squarefree (hd : Squarefree d)
    (hc : ∀ p : Nat.Primes, (p:ℕ) ∣ d → p ∈ S) : d ∣ rad S := by
  rw [← Nat.prod_primeFactors_of_squarefree hd]
  refine prod_dvd_of_isRelPrime (fun p hp t ht h => ?_) (fun p hp => ?_)
  · exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
      (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors ht)).mpr h)
  · let t : Nat.Primes := ⟨p,Nat.prime_of_mem_primeFactors hp⟩
    exact (rad_dvd_iff t).mpr (hc t (Nat.mem_primeFactors.mp hp).2.1)

theorem rad_locals (h : cover S n) (hq : 0 < q) (hn : q ≤ n) :
    (rad (dividesPart q S)).divisors = locals q := by
  ext d
  rw [Nat.mem_divisors,mem_locals]
  refine ⟨fun he => ⟨he.1.trans (rad_divides q S),hq.ne',
    (rad_squarefree _).squarefree_of_dvd he.1⟩,?_⟩
  rintro ⟨ha,_,hs⟩
  exact ⟨dvd_rad_squarefree hs (fun p hp => mem_filter.mpr
    ⟨h p ((Nat.le_of_dvd hq (hp.trans ha)).trans hn), hp.trans ha⟩), (rad_pos _).ne'⟩



theorem factor_small (hd : 0 < d) {p : ℕ} (hp : Nat.Prime p) : d.factorization p < d :=
  (Nat.lt_pow_self hp.one_lt).trans_le (Nat.le_of_dvd hd
    ((hp.pow_dvd_iff_le_factorization hd.ne').mpr le_rfl))

theorem cover.dvd_pow (h : cover S n) (hd : 0 < d) (hn : d ≤ n) (hc : d.Coprime q) :
    d ∣ rad (coprimePart q S)^n := by
  let T := coprimePart q S
  apply (Nat.factorization_le_iff_dvd hd.ne' (pow_ne_zero n (rad_pos T).ne')).mp
  intro p
  by_cases hp : Nat.Prime p
  · by_cases he : p ∣ d
    · have ht : p ∣ rad T := (rad_dvd_iff (⟨p,hp⟩ : Nat.Primes)).mpr (h.toCoprime hd hn hc _ he)
      have hu := (hp.pow_dvd_iff_le_factorization (rad_pos T).ne' (k := 1)).mp (by simpa)
      rw [Nat.factorization_pow,smul_apply,smul_eq_mul]
      exact (factor_small hd hp).le.trans (hn.trans (Nat.le_mul_of_pos_right _ hu))
    · rw [Nat.factorization_eq_zero_of_not_dvd he]; exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

theorem cover.dvd_sqfree (h : cover S n) (hd : Squarefree d) (hn : d ≤ n) (hc : d.Coprime q) :
    d ∣ rad (coprimePart q S) :=
  dvd_rad_squarefree hd (h.toCoprime (Nat.pos_of_ne_zero hd.ne_zero) hn hc)

theorem rad_mono {T : Finset Nat.Primes} (h : S ⊆ T) : rad S ∣ rad T :=
  ⟨∏ p ∈ T \ S, (p:ℕ),by unfold rad; rw [mul_comm,prod_sdiff h]⟩

theorem exponents_le (hd : d ∣ rad S^n) (p : ℕ) : d.factorization p ≤ n := by
  have hh := pow_ne_zero n (rad_pos S).ne'
  have he := (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hh hd) hh).mpr hd p
  rw [Nat.factorization_pow,smul_apply,smul_eq_mul] at he
  exact he.trans ((Nat.mul_le_mul_left n ((Nat.squarefree_iff_factorization_le_one
    (rad_pos S).ne').mp (rad_squarefree S) p)).trans_eq (mul_one n))

theorem support_factor (hd : d ∣ rad S^n) (hp : p₀ ∉ S) : d.factorization p₀ = 0 :=
  Nat.factorization_eq_zero_of_not_dvd fun h =>
    hp ((rad_dvd_iff _).mp (p₀.2.dvd_of_dvd_pow (h.trans hd)))

end Gaussian

end
end PrimeVariance
