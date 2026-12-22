module

public import ProofNotes.ExactSmall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact proportion of primitive characters -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.ConductorSieve
@[expose] public section

open Pairs BandOverlap
variable {q d e p n m i j : ℕ} {u s t v w : Finset ℕ}
variable {X Y Z R T C D H L B E M N a b c r ρ κ δ ε η : ℝ} {σ : Sign}

open DirichletCharacter

open Endpoints
variable {k : ℕ}

theorem survivors (q : ℕ) [NeZero q] :
    remaining (univ : Finset (DC q)) missing q.primeFactors = primitive q := by
  ext χ
  simp only [remaining,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    have hu := Nat.div_dvd_of_dvd χ.conductor_dvd_level
    have hi : missing χ ⊆ q.primeFactors := Nat.primeFactors_mono hu (NeZero.ne _)
    have hh := (disjoint_self_iff_empty _).mp (h.mono_left hi)
    have he := (Nat.primeFactors_eq_empty.mp hh).resolve_left
      (Nat.pos_of_dvd_of_pos hu (NeZero.pos _)).ne'
    have hc := Nat.div_mul_cancel χ.conductor_dvd_level
    rw [he,one_mul] at hc
    exact (mem_primitive χ).mpr hc
  · intro h
    rw [primitive_missing χ h]
    simp

theorem level_count (q : ℕ) [NeZero q] : ((univ : Finset (DC q)).card:ℝ) = q.totient := by
  rw [card_univ,← Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity]

theorem uniform_levels (q : ℕ) [NeZero q] :
    controlled (univ : Finset (DC q)) missing (fun _ => 1)
      q.primeFactors (cost q) q.totient 0 := by
  intro s hs
  have ha := Nat.div_dvd_of_dvd (divides hs)
  have : NeZero (q/modulus s) := ⟨(Nat.pos_of_dvd_of_pos ha (NeZero.pos q)).ne'⟩
  rw [observed_eq hs,sum_const,nsmul_eq_mul,mul_one,level_count,quotient_mass hs,
    sub_self,abs_zero]

theorem primitive_survival (q : ℕ) [NeZero q] :
    ((primitive q).card:ℝ) = q.totient * survival (cost q) q.primeFactors := by
  have h := excluded_levels (uniform_levels q) (Subset.refl _) (empty_subset _)
    (by simp)
  simp only [survivors,observed,empty_subset,ite_true,sum_const,nsmul_eq_mul,
    mul_one,productLaw,prod_empty,mul_zero,abs_nonpos_iff,sub_eq_zero] at h
  exact h

theorem tail_product (hk : 2 ≤ k) (hw : ∀ p ∈ w, k < p) :
    1-1/(k:ℝ) ≤ ∏ p ∈ w, correction p := by
  let n := w.sup id + k
  have hn : k ≤ n := Nat.le_add_left _ _
  have hn' := hk.trans hn
  have hd : Disjoint (range (k+1)) w := disjoint_left.mpr fun p hp h => by
    have := hw p h
    have := mem_range.mp hp
    omega
  have hi : range (k+1) ∪ w ⊆ range (n+1) := by
    intro p hp
    rw [mem_range]
    rcases mem_union.mp hp with hi|hi
    · have h := mem_range.mp hi
      omega
    · exact Nat.lt_succ_iff.mpr ((le_sup (f := id) hi).trans (Nat.le_add_right _ _))
  have hh := Fractional.correction_antitone hi
  rw [prod_union hd,correction_product _ hn',correction_product _ hk] at hh
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have ht : (2:ℝ) ≤ n := by exact_mod_cast hn'
  have hu : (1:ℝ)/2 ≤ (n:ℝ)/(2*(n-1:ℝ)) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hp : (0:ℝ) < k := by linarith
  have he : 0 < (k:ℝ)-1 := by linarith
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < k/(2*(k-1:ℝ)) by positivity)
  exact (le_of_eq (by field_simp)).trans (hu.trans hh)

theorem local_correction (h : 3 ≤ p) (q : ℕ) :
    correction p ≤ (1-(cost q p)⁻¹)*(1+gain 0 p) := by
  have hp : (3:ℝ) ≤ p := by exact_mod_cast h
  have h₀ : (0:ℝ) < p := by linarith
  have h₁ : 0 < (p:ℝ)-1 := by linarith
  rw [correction,ite_eq_left h,gain_zero,cost]
  split_ifs
  · have hh : (1-(p:ℝ)⁻¹)*(1+1/((p:ℝ)-1)) = 1 := by field_simp; ring
    rw [hh]
    exact sub_le_self _ (by positivity)
  · exact (by field_simp; linarith)

theorem large_survival (hk : 2 ≤ k) (hw : ∀ p ∈ w, k < p) (q : ℕ) :
    1-1/(k:ℝ) ≤ survival (cost q) w * full 0 w := by
  rw [survival,full_prod,← prod_mul_distrib]
  exact (tail_product hk hw).trans (prod_le_prod₀ (fun p _ => correction_nonneg p)
    (fun p hp => local_correction (by have := hw p hp; omega) q))

def bottom (q k : ℕ) := q.primeFactors.filter (fun p => p ≤ k)
def top (q k : ℕ) := q.primeFactors \ bottom q k

theorem bottom_sub (q k : ℕ) : bottom q k ⊆ q.primeFactors := filter_subset _ _
theorem top_sub (q k : ℕ) : top q k ⊆ q.primeFactors := sdiff_subset

theorem above_bottom (q k : ℕ) : ∀ p ∈ top q k, k < p :=
  fun _ hp => lt_of_not_ge (fun h => (mem_sdiff.mp hp).2 (mem_filter.mpr
    ⟨(mem_sdiff.mp hp).1,h⟩))

theorem bottom_size (q k : ℕ) : (bottom q k).card ≤ k+1 := by
  have hh : bottom q k ⊆ range (k+1) :=
    fun _ hp => mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp hp).2)
  exact (card_le_card hh).trans_eq (card_range _)

theorem bottom_probability (q : ℕ) [NeZero q] (hk : 2 ≤ k) :
    (q.totient:ℝ)*survival (cost q) (bottom q k)*(1-1/(k:ℝ)) ≤
      (primitive q).card*full 0 (top q k) := by
  have he : survival (cost q) (top q k)*survival (cost q) (bottom q k) =
      survival (cost q) q.primeFactors := prod_sdiff (bottom_sub q k)
  have hh := survival_nonneg (cost_bounds q) (bottom_sub q k)
  rw [primitive_survival,← he]
  exact (mul_le_mul_of_nonneg_left (large_survival hk (above_bottom q k) q)
    (by positivity : 0 ≤ (q.totient:ℝ)*survival (cost q) (bottom q k))).trans_eq (by ring)

end
end PrimeVariance.ConductorSieve
