module

public import ProofNotes.MassLayers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Adding sieving primes decreases the normalized mass below a cutoff -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.ConductorSieve
@[expose] public section

open Pairs BandOverlap
variable {q d e p n m i j : ℕ} {u s t v w : Finset ℕ}
variable {X Y Z R T C D H L B E M N a b c r ρ κ δ ε η : ℝ} {σ : Sign}

theorem power_insert (h : p ∉ u) (f : Finset ℕ → ℝ) :
    ∑ s ∈ (insert p u).powerset, f s =
      (∑ s ∈ u.powerset, f s) + ∑ s ∈ u.powerset, f (insert p s) := by
  have hh {s : Finset ℕ} (hs : s ∈ u.powerset) : p ∉ s :=
    fun hp => h (mem_powerset.mp hs hp)
  have he : Disjoint u.powerset (u.powerset.image (insert p)) := by
    refine disjoint_left.mpr fun s hs hi => ?_
    obtain ⟨t,_,rfl⟩ := mem_image.mp hi
    exact hh hs (mem_insert_self _ _)
  have hi : Set.InjOn (insert p) (↑u.powerset : Set (Finset ℕ)) := by
    intro s hs t ht e
    simpa only [erase_insert (hh hs),erase_insert (hh ht)] using
      congrArg (fun s : Finset ℕ => s.erase p) e
  rw [powerset_insert,sum_union he,sum_image hi]

theorem mass_insert (hu : primeSet u) (hp : p.Prime) (h : p ∉ u) (R : ℝ) :
    Pairs.mass 0 (insert p u) R ≤ (1+gain 0 p)*Pairs.mass 0 u R := by
  rw [Pairs.mass,Pairs.mass,cutoff,cutoff,sum_filter,sum_filter,power_insert h,
    add_mul,one_mul,mul_sum]
  refine add_le_add le_rfl (sum_le_sum fun s hs => ?_)
  have hn : p ∉ s := fun hp => h (mem_powerset.mp hs hp)
  have he : signal 0 (insert p s) = gain 0 p * signal 0 s := prod_insert hn
  have hi : modulus s ≤ modulus (insert p s) := by
    rw [modulus,modulus,prod_insert hn]
    exact Nat.le_mul_of_pos_left _ hp.pos
  have hs' := signal_pos 0 (subprimes hu (mem_powerset.mp hs))
  have hg := gain_pos 0 hp
  by_cases hc : (modulus (insert p s):ℝ) ≤ R
  · rw [ite_eq_left hc,ite_eq_left ((Nat.cast_le.mpr hi).trans hc),he]
  · rw [ite_eq_right hc]
    split_ifs <;> positivity

def proportion (u : Finset ℕ) (R : ℝ) := Pairs.mass 0 u R / full 0 u

theorem proportion_insert (hu : primeSet u) (hp : p.Prime) (h : p ∉ u) (R : ℝ) :
    proportion (insert p u) R ≤ proportion u R := by
  have hh := full_pos 0 hu
  have he : full 0 (insert p u) = (1+gain 0 p)*full 0 u := by
    rw [full_prod,full_prod,prod_insert h]
  have hi := gain_pos 0 hp
  rw [proportion,proportion,he]
  exact (div_le_div_of_nonneg_right (mass_insert hu hp h R) (by positivity)).trans_eq
    (mul_div_mul_left _ _ (by positivity))

theorem prime_union (hu : primeSet u) (hv : primeSet v) : primeSet (u ∪ v) := by
  intro p hp
  rcases mem_union.mp hp with hi|hi
  · exact hu p hi
  · exact hv p hi

theorem proportion_union (hu : primeSet u) (hv : primeSet v) (R : ℝ) :
    proportion (u ∪ v) R ≤ proportion u R := by
  induction v using Finset.induction_on with
  | empty => simp
  | @insert p v _ ih =>
    have hv' := subprimes hv (subset_insert _ _)
    rw [union_insert]
    by_cases h : p ∈ u ∪ v
    · rw [insert_eq_of_mem h]; exact ih hv'
    exact (proportion_insert (prime_union hu hv') (hv p (mem_insert_self _ _)) h R).trans
      (ih hv')

theorem factor_gain (hp : p.Prime) : factor p = (p:ℝ) * gain 0 p := by
  rw [factor,Nat.cast_sub hp.one_le,Nat.cast_one,gain_zero,← div_eq_mul_one_div]

theorem total_full (q : ℕ) [NeZero q] : total q = full 0 q.primeFactors := by
  rw [← product_total,full_prod]
  refine prod_congr rfl fun p hp => ?_
  have h := Nat.prime_of_mem_primeFactors hp
  have hh : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast h.one_lt)
  rw [factor_gain h,gain_zero]
  field_simp
  ring

theorem squarefree_signal (hd : Squarefree d) : signal 0 d.primeFactors = wt d := by
  let : NeZero d := ⟨hd.ne_zero⟩
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  apply mul_left_cancel₀ hp.ne'
  have he : total d = (d:ℝ)*signal 0 d.primeFactors := by
    rw [← product_total]
    have hi (p : ℕ) (h : p ∈ d.primeFactors) := factor_gain (Nat.prime_of_mem_primeFactors h)
    rw [prod_congr rfl hi,prod_mul_distrib,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hd]
    rfl
  rw [← he,total,wt,← div_eq_mul_one_div]

theorem band_in_cutoff (hR : 0 ≤ R) (hu : primeSet u) (hv : base R ⊆ u) :
    bandMass (band 1 R) ≤ Pairs.mass 0 u R := by
  have he {d : ℕ} (hd : d ∈ band 1 R) : modulus d.primeFactors = d :=
    Nat.prod_primeFactors_of_squarefree ((mem_band hR d).mp hd).2
  have hi : Set.InjOn Nat.primeFactors ↑(band 1 R) := by
    intro d hd e hh h
    exact (he hd).symm.trans ((congrArg modulus h).trans (he hh))
  rw [Pairs.mass,bandMass]
  refine sum_le_sum_of_injOn Nat.primeFactors hi ?_ ?_ ?_
  · refine image_subset_iff.mpr fun d hd => ?_
    have hb := ((mem_band hR d).mp hd).1.2
    rw [cutoff,mem_filter,he hd]
    refine ⟨mem_powerset.mpr (Subset.trans ?_ hv),hb⟩
    intro p hp
    refine Nat.mem_primesLE.mpr ⟨Nat.le_floor ?_,Nat.prime_of_mem_primeFactors hp⟩
    exact (Nat.cast_le.mpr (Nat.le_of_mem_primeFactors hp)).trans hb
  · exact fun d hd => (squarefree_signal ((mem_band hR d).mp hd).2).ge
  · exact fun s hs _ => (signal_pos 0 (subprimes hu (included hs))).le

theorem log_size (hR : 0 ≤ R) :
    Real.log (modulus (base R)) ≤ 3*R := by
  rw [log_modulus (base_prime _) (mem_powerset.mpr (Subset.refl _))]
  have hh : (∑ p ∈ base R, if p ∈ base R then Real.log p else 0) = Chebyshev.theta R := by
    rw [sum_congr rfl (fun p hp => ite_eq_left hp)]
    exact (Chebyshev.theta_eq_sum_primesLE R).symm
  rw [hh]
  have hl : Real.log 4 ≤ 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  exact (Chebyshev.theta_le_log4_mul_x hR).trans (mul_le_mul_of_nonneg_right hl hR)

end
end PrimeVariance.ConductorSieve
