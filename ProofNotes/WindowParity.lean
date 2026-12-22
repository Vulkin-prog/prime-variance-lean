module

public import ProofNotes.WindowGram
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Primitive character families and the cost of the divisors of q -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.Endpoints
@[expose] public section

open Pairs Unweighted Mixed BandOverlap

variable {x X Y Z C A D ε δ : ℝ} {S T : Finset ℕ} {d h n m p q : ℕ}
variable {g : ℕ → ℕ} {w : ℕ → ℝ} {c : ℕ → ℂ}

def levels (q : ℕ) := q.divisors.filter (fun d => Squarefree (q/d))

theorem levels_card (q : ℕ) [NeZero q] : (levels q).card ≤ 2^q.primeFactors.card := by
  rw [← card_powerset]
  apply card_le_card_of_injOn (fun d => (q/d).primeFactors)
  · intro d hd
    exact mem_powerset.mpr (Nat.primeFactors_mono
      (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)) (NeZero.ne _))
  · intro d hd e he hh
    obtain ⟨hd,h₁⟩ := mem_filter.mp hd
    obtain ⟨he,h₂⟩ := mem_filter.mp he
    have hu : q/d = q/e := by
      exact (Nat.prod_primeFactors_of_squarefree h₁).symm.trans
        ((congrArg (fun s : Finset ℕ => ∏ p ∈ s, p) hh).trans (Nat.prod_primeFactors_of_squarefree h₂))
    exact (Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (NeZero.ne _)).symm.trans
      ((congrArg (q/·) hu).trans (Nat.div_div_self (Nat.dvd_of_mem_divisors he) (NeZero.ne _)))

theorem family_coeff [NeZero q] (hn : n ∈ units q S) (hm : m ∈ units q S)
    (hu : 0 ≤ w n) (hv : 0 ≤ w m) (σ : Sign) :
    w n*w m*coeff q (family q σ) n m ≤
      ∑ d ∈ levels q, (d.totient:ℝ)*(same d w n m + reflected d w n m) := by
  rw [coeff,gram_family,norm_div,Complex.norm_ofNat]
  let R (d : ℕ) := (residue q n).val.cast = ((residue q m).val.cast : ZMod d)
  let T (d : ℕ) := (residue q n).val.cast = -((residue q m).val.cast : ZMod d)
  let F (d : ℕ) := (moebius (q/d):ℂ) *
    ((if R d then (d.totient:ℂ) else 0)+σ.val*(if T d then (d.totient:ℂ) else 0))
  have hr : ∑ d ∈ levels q, F d = ∑ d ∈ q.divisors, F d := by
    refine sum_filter_of_ne fun d _ hd => moebius_ne_zero_iff_squarefree.mp (fun h => ?_)
    exact hd (by simp [F,h])
  change w n*w m * (‖∑ d ∈ q.divisors, F d‖/2) ≤ _
  rw [← hr]
  have hh : ‖∑ d ∈ levels q, F d‖/2 ≤ ∑ d ∈ levels q, ‖F d‖ :=
    (half_le_self (norm_nonneg _)).trans (norm_sum_le _ _)
  apply (mul_le_mul_of_nonneg_left hh (mul_nonneg hu hv)).trans
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hdiv := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
  unfold F
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) (norm_moebius_le _)) (mul_nonneg hu hv)).trans
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (mul_nonneg hu hv)).trans
  rw [norm_mul,Sign.norm,one_mul]
  simp only [R,T,residue_eq hn,residue_eq hm,ZMod.cast_natCast hdiv,same,reflected]
  split_ifs <;> simp only [Complex.norm_natCast,norm_zero] <;> exact le_of_eq (by ring)

/-- The factor φ(d) from primitive orthogonality cancels the scale
in the bound on pairs with the same residue modulo d. -/
theorem one_level :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in atTop, ∀ {x : ℝ} {w : ℕ → ℝ}, Window x Z →
      allowed (x+Z) (interval x Z) w → ∀ {S : Finset ℕ}, S ⊆ interval x Z →
      ∀ d : ℕ, ∀ [NeZero d], (d:ℝ) ≤ Z →
        (∑ n ∈ S, ∑ m ∈ S.erase n, (d.totient:ℝ)*(same d w n m + reflected d w n m)) ≤
          C * Z^2 * (1+Real.log (Real.log Z)) := by
  obtain ⟨C,hC,h⟩ := reflections
  refine ⟨Cdiff+7200000*(C+4),by linarith [Cdiff_nonneg],?_⟩
  filter_upwards [differences,h,Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))]
    with Z hp hb hl x w t hw S hs d hd hu
  have hn := totient_pos d
  have hl' := Real.log_nonneg hl
  have hd' : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  have h₁ := hp t hw hs d
  have h₂ := hb t hw hs d hu
  have ht : (d.totient:ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
  simp only [← mul_sum,sum_add_distrib]
  calc
    _ ≤ (d.totient:ℝ) * (Cdiff*Z^2/d.totient +
        7200000 * Z^2/d * (C + 4*Real.log (Real.log Z))) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hn.le
    _ ≤ (d.totient:ℝ) * (Cdiff*Z^2/d.totient) +
        d * (7200000 * Z^2/d * (C + 4*Real.log (Real.log Z))) := by
      rw [mul_add]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (by positivity))
    _ = Cdiff*Z^2+7200000*Z^2*(C+4*Real.log (Real.log Z)) := by field_simp
    _ ≤ _ := by
      have := Cdiff_nonneg
      linarith [show 0 ≤ (Cdiff+7200000*C)*Z^2*Real.log (Real.log Z) by positivity,
        sq_nonneg Z]

theorem parity_comparison :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in atTop, ∀ {x A : ℝ} {w : ℕ → ℝ} {c : ℕ → ℂ},
      Window x Z → allowed (x+Z) (interval x Z) w → (∀ n ∈ interval x Z, ‖c n‖ ≤ A*w n) →
      ∀ q : ℕ, ∀ [NeZero q], (q:ℝ) ≤ Z → ∀ σ, 0 < (family q σ).card →
        |mean q σ (fun χ => ‖evalSum (interval x Z) c χ‖^2) - diagonal q (interval x Z) c| ≤
          A^2 * (2:ℝ)^q.primeFactors.card * C * Z^2 * (1+Real.log (Real.log Z)) /
            (family q σ).card := by
  obtain ⟨C,hC,h⟩ := one_level
  refine ⟨C,hC,?_⟩
  filter_upwards [h,Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))]
    with Z ht hl x A w c t hw hc q hq hu σ hσ
  have hn := Real.log_nonneg hl
  have hσ' : (0:ℝ) < (family q σ).card := Nat.cast_pos.mpr hσ
  rw [mean,div_sub' hσ'.ne',abs_div,abs_of_pos hσ']
  apply div_le_div_of_nonneg_right _ hσ'.le
  apply (offdiag (family q σ) hc).trans
  let S := units q (interval x Z)
  have hs : S ⊆ interval x Z := units_sub _ _
  let f (n m d : ℕ) := (d.totient:ℝ) * (same d w n m + reflected d w n m)
  have he (n : ℕ) (hn : n ∈ S) :
      ∑ m ∈ S.erase n, w n*w m*coeff q (family q σ) n m ≤
        ∑ d ∈ levels q, ∑ m ∈ S.erase n, f n m d := by
    rw [sum_comm (s := levels q)]
    exact sum_le_sum fun m hm => family_coeff hn (mem_erase.mp hm).2
      (hw.2 n (hs hn)).1 (hw.2 m (hs (mem_erase.mp hm).2)).1 σ
  have hi := sum_le_sum he
  rw [sum_comm (t := levels q)] at hi
  have hj : ∀ d ∈ levels q, ∑ n ∈ S, ∑ m ∈ S.erase n, f n m d ≤
      C*Z^2*(1+Real.log (Real.log Z)) := by
    intro d hd
    have hdiv := (mem_filter.mp hd).1
    have : NeZero d := ⟨(Nat.pos_of_mem_divisors hdiv).ne'⟩
    exact ht t hw hs d ((Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos _)
      (Nat.dvd_of_mem_divisors hdiv))).trans hu)
  have hk := hi.trans (sum_le_sum hj)
  rw [sum_const,nsmul_eq_mul] at hk
  have hcount : ((levels q).card:ℝ) ≤ (2:ℝ)^q.primeFactors.card := by
    exact_mod_cast levels_card q
  exact (mul_le_mul_of_nonneg_left (hk.trans
    (mul_le_mul_of_nonneg_right hcount (by positivity))) (sq_nonneg A)).trans_eq (by ring)

end
end PrimeVariance.Endpoints
