module

public import ProofNotes.WindowReflection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Off-diagonal comparison for general complex prime weights -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.Endpoints
@[expose] public section

open Pairs Unweighted Mixed BandOverlap

variable {x X Y Z C A D ε δ : ℝ} {S T : Finset ℕ} {d h n m p q : ℕ}
variable {g : ℕ → ℕ} {w : ℕ → ℝ} {c : ℕ → ℂ}

def evalSum (S : Finset ℕ) (c : ℕ → ℂ) (χ : DC q) : ℂ :=
  ∑ n ∈ S, c n * χ n

def units (q : ℕ) (S : Finset ℕ) := S.filter (fun n => n.Coprime q)

def residue (q n : ℕ) : (ZMod q)ˣ :=
  if h : n.Coprime q then ZMod.unitOfCoprime n h else 1

def diagonal (q : ℕ) (S : Finset ℕ) (c : ℕ → ℂ) : ℝ :=
  ∑ n ∈ units q S, ‖c n‖^2

theorem units_sub (q : ℕ) (S : Finset ℕ) : units q S ⊆ S := filter_subset _ _

theorem residue_eq (hn : n ∈ units q S) : (residue q n).val = (n:ZMod q) := by
  rw [residue,dite_eq_left (mem_filter.mp hn).2,ZMod.coe_unitOfCoprime]

theorem evalSum_units (S : Finset ℕ) (c : ℕ → ℂ) (χ : DC q) :
    evalSum S c χ = ∑ n ∈ units q S, c n * χ (residue q n).val := by
  rw [sum_congr rfl (fun n hn => congrArg (fun z => c n * χ z) (residue_eq hn))]
  symm
  apply sum_subset (units_sub q S)
  intro n hn h
  have hh : ¬IsUnit (n : ZMod q) := fun hu => h (mem_filter.mpr
    ⟨hn,(ZMod.isUnit_iff_coprime _ _).mp hu⟩)
  rw [χ.map_nonunit hh,mul_zero]

def coeff (q : ℕ) (F : Finset (DC q)) (n m : ℕ) :=
  ‖gram F (residue q n).val (residue q m).val‖

theorem offdiag (F : Finset (DC q))
    (hc : ∀ n ∈ S, ‖c n‖ ≤ A*w n) :
    |(∑ χ ∈ F, ‖evalSum S c χ‖^2) - F.card*diagonal q S c| ≤
      A^2 * ∑ n ∈ units q S, ∑ m ∈ (units q S).erase n, w n*w m*coeff q F n m := by
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  simp only [diagonal,evalSum_units,gram_offdiag]
  apply (norm_sum_le _ _).trans
  rw [mul_sum]
  refine sum_le_sum fun n hn => (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  let natural : DecidableEq ℕ := inferInstance
  have he (dec : DecidableEq ℕ) :
      @Finset.erase ℕ dec (units q S) n = @Finset.erase ℕ natural (units q S) n := by
    rw [Subsingleton.elim dec natural]
  rw [he]
  refine sum_le_sum fun m hm => ?_
  have h₁ := hc n (units_sub q S hn)
  have h₂ := hc m (units_sub q S (mem_erase.mp hm).2)
  rw [norm_mul,norm_mul,Complex.norm_conj]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)) (norm_nonneg _))
  unfold coeff
  exact le_of_eq (by ring)

theorem all_coeff [NeZero q] (hn : n ∈ units q S) (hm : m ∈ units q S)
    (w : ℕ → ℝ) :
    w n*w m*coeff q univ n m = (q.totient:ℝ) * same q w n m := by
  rw [coeff,gram_all,same]
  have he : residue q n = residue q m ↔ (n:ZMod q) = m := by
    rw [← Units.val_inj,residue_eq hn,residue_eq hm]
  simp only [he]
  split_ifs <;> simp [mul_comm]

theorem sum_all [NeZero q] (hc : ∀ n ∈ S, ‖c n‖ ≤ A*w n) :
    |(∑ χ : DC q, ‖evalSum S c χ‖^2) - q.totient*diagonal q S c| ≤
      A^2 * (q.totient * ∑ n ∈ units q S, ∑ m ∈ (units q S).erase n, same q w n m) := by
  have he : (univ : Finset (DC q)).card = q.totient := by
    rw [card_univ,← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have h := offdiag (univ : Finset (DC q)) hc
  rw [he] at h
  apply h.trans_eq
  congr 1
  simp only [mul_sum]
  exact sum_congr rfl fun n hn => sum_congr rfl fun m hm =>
    all_coeff hn (mem_erase.mp hm).2 w

theorem principal_le (q : ℕ) (hc : ∀ n ∈ S, ‖c n‖ ≤ A*w n) :
    ‖evalSum S c (1 : DC q)‖^2 ≤ A^2 * (∑ n ∈ S, w n)^2 := by
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [evalSum,mul_sum]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun n hn => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)).trans (hc n hn)

def Cclass := 2*Cdiff+72

theorem Cclass_pos : 0 < Cclass := by unfold Cclass; linarith [Cdiff_nonneg]

/-- Comparison with the reduced diagonal, valid for every complex phase.
The norm restriction on c is the only condition on the coefficients. -/
theorem class_comparison :
    ∀ᶠ Z : ℝ in atTop, ∀ {x A : ℝ} {w : ℕ → ℝ} {c : ℕ → ℂ}, Window x Z →
      allowed (x+Z) (interval x Z) w → (∀ n ∈ interval x Z, ‖c n‖ ≤ A*w n) →
      ∀ q : ℕ, ∀ [NeZero q],
        |liftedMass q (evalSum (interval x Z) c) - diagonal q (interval x Z) c| ≤
          A^2 * Cclass * Z^2/q.totient := by
  filter_upwards [differences,square_weight] with Z hp hb x A w c t hw hc q hq
  have hd := totient_pos q
  have hi := hp t hw (units_sub q (interval x Z)) q
  have hu := (sum_all (q := q) hc).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hd.le) (sq_nonneg _))
  have hs := (principal_le q hc).trans
    (mul_le_mul_of_nonneg_left (hb t hw (Subset.rfl)) (sq_nonneg _))
  let G (χ : DC q) := ‖evalSum (interval x Z) c χ‖^2
  have he : |(∑ χ ∈ univ.erase 1, G χ) - q.totient * diagonal q (interval x Z) c| ≤
      A^2 * Cclass * Z^2 := by
    rw [sum_erase_eq_sub (mem_univ _),sub_right_comm]
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (by unfold G; positivity : 0 ≤ G 1)]
    apply (add_le_add hu hs).trans_eq
    unfold Cclass
    field_simp
    ring
  change |(∑ χ ∈ univ.erase 1, G χ)/(q.totient:ℝ) - diagonal q (interval x Z) c| ≤ _
  rw [div_sub' hd.ne',abs_div,abs_of_pos hd]
  exact div_le_div_of_nonneg_right he hd.le

end
end PrimeVariance.Endpoints
