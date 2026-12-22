module

public import ProofNotes.ConductorCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A moment estimate for the number of distinct prime factors -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.Endpoints
@[expose] public section

open Pairs Unweighted Mixed BandOverlap

variable {x X Y Z C A D ε δ : ℝ} {S T : Finset ℕ} {d h n m p q : ℕ}
variable {g : ℕ → ℕ} {w : ℕ → ℝ} {c : ℕ → ℂ}

variable {a b β z : ℝ} {U : Finset ℕ}

theorem prime_log_lower (hp : p.Prime) : 1/(p:ℝ) ≤ Real.log (factor p) := by
  have hh := zero_lt_one.trans_le (factor_one hp)
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hh)
  rw [Real.log_inv] at he
  have hf : (factor p)⁻¹ = 1-1/(p:ℝ) := by
    have hu : (0:ℝ) < p := by exact_mod_cast hp.pos
    rw [factor,Nat.cast_sub hp.one_lt.le,Nat.cast_one,inv_div]
    field_simp
  rw [hf] at he
  linarith

/-- Apply the totient bound to the primorial below X. The coefficient
of log log X in the sum of reciprocal primes is one. -/
theorem prime_reciprocal :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      (∑ p ∈ base X, 1/(p:ℝ)) ≤ C + Real.log (Real.log X) := by
  obtain ⟨C,hC,h⟩ := totient_bound
  let R := C+4*Real.log 4+4
  have hr : 1 < R := by unfold R; linarith [Real.log_pos (by norm_num : (1:ℝ) < 4)]
  refine ⟨Real.log R,Real.log_pos hr,?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_gt_atTop (1:ℝ)] with X hl hx
  have hp := zero_lt_one.trans hx
  let n := modulus (base X)
  have hn : 0 < n := modulus_pos (base_prime X)
  have : NeZero n := ⟨hn.ne'⟩
  have hu : (n:ℝ) ≤ Real.exp (4*X) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_exp]
    change Real.log (primorial ⌊X⌋₊) ≤ _
    rw [← Chebyshev.theta_eq_log_primorial]
    exact (Chebyshev.theta_le_log4_mul_x hp.le).trans
      (mul_le_mul_of_nonneg_right (Real.log_le_self (by norm_num)) hp.le)
  have ht := h (by rw [Real.log_exp]; linarith : 1 ≤ Real.log (Real.exp (4*X))) hu
  rw [Real.log_exp,Real.log_mul (by norm_num) hp.ne'] at ht
  have hi : total n ≤ R*Real.log X := by
    apply ht.trans
    unfold R
    nlinarith [Real.log_pos (by norm_num : (1:ℝ) < 4)]
  calc
    _ ≤ ∑ p ∈ base X, Real.log (factor p) :=
      sum_le_sum fun p hm => prime_log_lower (base_prime X p hm)
    _ = Real.log (total n) := by
      rw [← Real.log_prod (fun p hm => (zero_lt_one.trans_le
        (factor_one (base_prime X p hm))).ne'),← product_total,show n = modulus (base X) from rfl,
        modulus,Nat.primeFactors_prod (base_prime X)]
    _ ≤ _ := by
      rw [← Real.log_mul (zero_lt_one.trans hr).ne' (Real.log_pos hx).ne']
      exact Real.log_le_log (zero_lt_one.trans_le (total_one hn)) hi

def sharing (X : ℝ) (U : Finset ℕ) :=
  (initial X).filter (fun n => U ⊆ n.primeFactors)

theorem sharing_le (hx : 0 ≤ X) (hu : primeSet U) :
    ((sharing X U).card:ℝ) ≤ X/modulus U := by
  let d := modulus U
  have hd : 0 < d := modulus_pos hu
  have he (n : ℕ) (hn : n ∈ sharing X U) : n/d*d = n := by
    refine Nat.div_mul_cancel (dvd_trans ?_ (Nat.prod_primeFactors_dvd n))
    exact prod_dvd_prod_of_subset _ _ (fun p => p) (mem_filter.mp hn).2
  have hS : Within ((sharing X U).image (·/d)) (X/d) := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    obtain ⟨hp,hl⟩ := within_initial _ n (mem_filter.mp hn).1
    refine ⟨Nat.pos_of_ne_zero fun ht => ?_,?_⟩
    · have h₀ := he n hn
      rw [ht,zero_mul] at h₀
      omega
    · rw [le_div_iff₀ (by positivity),← Nat.cast_mul,he n hn]
      exact hl
  have hi : Set.InjOn (·/d) (sharing X U : Set ℕ) := by
    intro n hn m hm hh
    exact (he n hn).symm.trans ((congrArg (·*d) hh).trans (he m hm))
  simpa only [card_image_of_injOn hi] using card_within hS (by positivity)

theorem weighted_divisors (n : ℕ) (hn : n ∈ initial X) (z : ℝ) :
    (1+z)^n.primeFactors.card =
      ∑ U ∈ (base X).powerset, if U ⊆ n.primeFactors then z^U.card else 0 := by
  have hs : n.primeFactors ⊆ base X := by
    intro p hp
    exact Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_mem_primeFactors hp).trans (mem_Icc.mp hn).2,Nat.prime_of_mem_primeFactors hp⟩
  have he : {U ∈ (base X).powerset | U ⊆ n.primeFactors} = n.primeFactors.powerset := by
    ext U
    simp only [mem_filter,mem_powerset]
    exact ⟨fun h => h.2,fun h => ⟨h.trans hs,h⟩⟩
  rw [← sum_filter,he]
  simpa only [prod_const] using (prod_one_add (f := fun _ => z) n.primeFactors)

theorem factor_sum (hx : 0 ≤ X) (hz : 0 ≤ z) :
    ∑ n ∈ initial X, (1+z)^n.primeFactors.card ≤ X * ∏ p ∈ base X, (1+z/p) := by
  rw [sum_congr rfl (fun n hn => weighted_divisors _ hn z),sum_comm,prod_one_add,mul_sum]
  refine sum_le_sum fun U hu => ?_
  have hU := mem_powerset.mp hu
  have hc := sharing_le hx (fun p hp => base_prime X p (hU hp) : primeSet U)
  rw [← sum_filter,sum_const,nsmul_eq_mul,prod_div_distrib,prod_const,← Nat.cast_prod]
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ z^U.card)).trans_eq
    (by unfold Pairs.modulus; ring)

theorem factor_moment (hz : 0 ≤ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      (∑ n ∈ initial X, (1+z)^n.primeFactors.card) ≤ C*X*(Real.log X)^z := by
  obtain ⟨C,_,h⟩ := prime_reciprocal
  refine ⟨Real.exp (C*z),Real.exp_pos _,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with X ht hx
  have hp := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have he : ∏ p ∈ base X, (1+z/p) ≤ Real.exp ((C+Real.log (Real.log X))*z) := by
    calc
      _ ≤ ∏ p ∈ base X, Real.exp (z/p) := by
        apply prod_le_prod₀
        · intro _ _; positivity
        · intro p _
          exact (add_comm _ _).le.trans (Real.add_one_le_exp _)
      _ ≤ _ := by
        rw [← Real.exp_sum,Real.exp_le_exp]
        apply le_trans _ (mul_le_mul_of_nonneg_right ht hz)
        rw [sum_mul]
        exact le_of_eq (sum_congr rfl fun p _ => by ring)
  apply (factor_sum hp.le hz).trans
  apply (mul_le_mul_of_nonneg_left he hp.le).trans_eq
  rw [add_mul,Real.exp_add,Real.rpow_def_of_pos hl]
  ring

theorem powered_moment (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      (∑ q ∈ initial X, multiplicity q ^ a) ≤ C*X*(Real.log X)^((2:ℝ)^a-1) := by
  have hz : 0 ≤ (2:ℝ)^a-1 :=
    sub_nonneg.mpr (Real.one_le_rpow (by norm_num) ha.le)
  obtain ⟨C,hC,h⟩ := factor_moment hz
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with X ht
  apply le_trans _ ht
  exact le_of_eq (sum_congr rfl fun n _ => by
    rw [add_sub_cancel,multiplicity,← Real.rpow_natCast_mul (by norm_num),mul_comm,
      Real.rpow_mul_natCast (by norm_num)])

end
end PrimeVariance.Endpoints
