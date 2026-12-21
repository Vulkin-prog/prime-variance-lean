module

public import PrimeVariance.Fractional
public import PrimeVariance.DivisorSums
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An elementary lower bound for the mass of primitive families -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Fractional

open Mixed
open scoped Real Topology
variable {ι : Type*} {k q n : ℕ} {σ : Sign} {X Y H J P P₀ L C U Z K α δ ε η ρ a b c x y r : ℝ}
variable {f : ℝ → ℂ} {w W Φ : 𝓢(ℝ, ℂ)} {s t : Finset ℕ}
variable {ζ : ℝ}
variable {Q D M N A B : ℝ} {d p : ℕ}

def reciprocal (q : ℕ) := ∑ d ∈ q.divisors, (d:ℝ)⁻¹

theorem reciprocal_nonneg (q : ℕ) : 0 ≤ reciprocal q :=
  sum_nonneg fun _ _ => by positivity

theorem reciprocal_mul (hd : d ≠ 0) (hn : n ≠ 0) (hc : d.Coprime n) :
    reciprocal (d*n) = reciprocal d * reciprocal n := by
  rw [reciprocal,sum_coprime_divisors hd hn hc,reciprocal,sum_mul]
  simp only [reciprocal,mul_sum,Nat.cast_mul,mul_inv]

theorem reciprocal_lower (hp : p.Prime) (hn : 0 < n) :
    1+1/(p:ℝ) ≤ reciprocal (p^n) := by
  rw [reciprocal,Nat.sum_divisors_prime_pow hp]
  have h : range 2 ⊆ range (n+1) := range_mono (by omega)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity))
  simp [sum_range_succ, one_div]

theorem local_square (hx : 2 ≤ x) : x ≤ (x-1)*(1+1/x)^2 := by
  have he : 0 < x := by linarith
  have h : 1+2/x ≤ (1+1/x)^2 := by
    rw [show (2:ℝ)/x = 2*(1/x) by ring]
    linarith [sq_nonneg (1/x)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ x-1))
  field_simp
  linarith

theorem local_four (hp : 3 ≤ p) : (p:ℝ) ≤ (p-2:ℝ)*(1+1/(p:ℝ))^4 := by
  by_cases h : p = 3
  · norm_num [h]
  have hx : (4:ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p by omega)
  have he : 0 < (p:ℝ) := by linarith
  have hl := one_add_mul_le_pow (show -2 ≤ 1/(p:ℝ) by linarith [show 0 < 1/(p:ℝ) by positivity]) 4
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ (p:ℝ)-2))
  push_cast
  field_simp
  linarith

/-- A fourth power replaces the pointwise divisor-count loss by a quantity
whose first moment is bounded. -/
theorem reciprocal_count (q : ℕ) (h4 : q % 4 ≠ 2) :
    (q:ℝ) ≤ (phiStar q:ℝ) * (reciprocal q)^4 := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p n hp =>
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    cases n with
    | zero => simp [reciprocal]
    | succ n =>
      have hr := reciprocal_lower hp (show 0 < n+1 by omega)
      have h := pow_le_pow_left₀ (by positivity) hr 4
      cases n with
      | zero =>
        rw [pow_one] at h4 h ⊢
        rw [phiStar_prime hp]
        push_cast
        have := hp.two_le
        exact (local_four (by omega : 3 ≤ p)).trans (mul_le_mul_of_nonneg_left h (by linarith))
      | succ k =>
        rw [phiStar_prime_pow hp]
        push_cast
        refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
        rw [pow_add (p:ℝ) k 2,show (1+1/(p:ℝ))^4 = ((1+1/(p:ℝ))^2)^2 by ring,mul_assoc,← mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (local_square hp') _) (by positivity)
  | coprime a b ha hb hc ia ib =>
    have h₁ := ia (left_admissible hc h4)
    have h₂ := ib (left_admissible hc.symm (by rwa [mul_comm]))
    rw [phiStar_multiplicative.map_mul_of_coprime hc,reciprocal_mul (by omega) (by omega) hc,
      Int.cast_mul,Nat.cast_mul]
    exact (mul_le_mul h₁ h₂ (by positivity) ((Nat.cast_nonneg _).trans h₁)).trans_eq (by ring)


def secondSeries : ℝ := ∑' d : ℕ, ((d:ℝ)^2)⁻¹

theorem secondSeries_nonneg : 0 ≤ secondSeries := tsum_nonneg fun _ => by positivity

theorem reciprocal_average (hs : Within s X) (hx : 0 ≤ X) :
    ∑ q ∈ s, reciprocal q ≤ X * secondSeries := by
  have ht := Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)
  change ∑ q ∈ s, ∑ d ∈ q.divisors, (d:ℝ)⁻¹ ≤ _
  rw [sum_pairs hs (fun d _ => (d:ℝ)⁻¹)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (ht.sum_le_tsum (initial X) (fun _ _ => by positivity)) hx)
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hd' := ((mem_initial hx _).mp hd).1
  have h : Within (partners s X d) (X/d) := by
    intro n hn
    obtain ⟨hn₁,hn₂⟩ := mem_filter.mp hn
    refine ⟨(within_initial _ _ hn₁).1,(le_div_iff₀ (by positivity)).mpr ?_⟩
    rw [mul_comm,← Nat.cast_mul]
    exact (hs _ hn₂).2
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (card_within h (by positivity))
    (show 0 ≤ (d:ℝ)⁻¹ by positivity)).trans_eq (by ring)

theorem mem_block (hQ : 0 ≤ Q) (q : ℕ) :
    q ∈ interval Q Q ↔ Q < (q:ℝ) ∧ (q:ℝ) ≤ 2*Q := by
  rw [mem_interval hQ hQ,two_mul]

theorem within_block (hQ : 0 ≤ Q) : Within (interval Q Q) (2*Q) := by
  intro q hq
  have h := (mem_block hQ q).mp hq
  exact ⟨Nat.cast_pos.mp (hQ.trans_lt h.1),h.2⟩

def fours (Q : ℝ) : Finset ℕ := (interval (Q/4) (Q/4)).image (4*·)

theorem fours_subset (hQ : 0 ≤ Q) : fours Q ⊆ interval Q Q := by
  intro q hq
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hq
  obtain ⟨hl,hu⟩ := (mem_block (by positivity : 0 ≤ Q/4) d).mp hd
  rw [mem_block hQ]
  push_cast
  constructor <;> linarith

theorem fours_card (hQ : 8 ≤ Q) : Q/8 ≤ ((fours Q).card:ℝ) := by
  have hx : 0 ≤ Q/4 := by linarith
  have he := Nat.floor_mono (le_add_of_nonneg_right (a := Q/4) hx)
  rw [fours,card_image_of_injective _ (fun d n he => by omega),interval,Nat.card_Ioc,
    Nat.cast_sub he]
  linarith [Nat.floor_le hx,Nat.lt_floor_add_one (Q/4+Q/4)]


def densityThreshold := 1 + 32*secondSeries

theorem densityThreshold_pos : 0 < densityThreshold := by
  unfold densityThreshold
  linarith [secondSeries_nonneg]

def regular (Q : ℝ) := (fours Q).filter fun q => reciprocal q ≤ densityThreshold

theorem regular_card (hQ : 8 ≤ Q) : Q/16 ≤ ((regular Q).card:ℝ) := by
  have hp := densityThreshold_pos
  have hn : 0 ≤ Q := by linarith
  have h₀ : Within (fours Q) (2*Q) := fun q hq => within_block hn q (fours_subset hn hq)
  have he : (fours Q).card * densityThreshold ≤
      (regular Q).card * densityThreshold + ∑ q ∈ fours Q, reciprocal q := by
    have hc (s : Finset ℕ) : (s.card:ℝ)*densityThreshold = ∑ _ ∈ s, densityThreshold := by simp
    rw [hc,hc,regular,sum_filter,← sum_add_distrib]
    refine sum_le_sum fun q _ => ?_
    split
    · exact le_add_of_nonneg_right (reciprocal_nonneg _)
    · next h => simpa using (le_of_not_ge h)
  apply le_of_mul_le_mul_right _ hp
  have hb := mul_le_mul_of_nonneg_right (fours_card hQ) hp.le
  have hj : 2*Q*secondSeries ≤ Q/16*densityThreshold := by
    unfold densityThreshold
    linarith
  linarith [reciprocal_average h₀ (by positivity)]

theorem regular_lower (hQ : 4*densityThreshold^4 ≤ Q) (hq : q ∈ regular Q) (σ : Sign) :
    Q/(4*densityThreshold^4) ≤ (family q σ).card := by
  have ht := densityThreshold_pos
  have hp := (show 0 < 4*densityThreshold^4 by positivity).trans_le hQ
  obtain ⟨hq,hb⟩ := mem_filter.mp hq
  have he := ((mem_block hp.le q).mp (fours_subset hp.le hq)).1
  have : NeZero q := ⟨(Nat.cast_pos.mp (hp.trans he)).ne'⟩
  have h4 : q % 4 ≠ 2 := by
    obtain ⟨d,_,rfl⟩ := mem_image.mp hq
    omega
  have ha := reciprocal_count q h4
  rw [phiStar_eq_card,Int.cast_natCast] at ha
  have hl := ha.trans (mul_le_mul
    (show ((primitive q).card:ℝ) ≤ 2*(family q σ).card + 2 from by
      linarith [(abs_le.mp (card_family_error q σ)).1])
    (pow_le_pow_left₀ (reciprocal_nonneg q) hb 4) (by positivity) (by positivity))
  rw [div_le_iff₀ (by positivity)]
  linarith

def blockSize (Q : ℝ) (σ : Sign) := ∑ q ∈ interval Q Q, ((family q σ).card:ℝ)
def density := 1/(64*densityThreshold^4)
theorem density_pos : 0 < density := by
  have := densityThreshold_pos
  unfold density
  positivity

theorem size_lower (hQ : 8 ≤ Q) (hQ' : 4*densityThreshold^4 ≤ Q) (σ : Sign) :
    density*Q^2 ≤ blockSize Q σ := by
  have hn : 0 ≤ Q := by linarith
  have h : regular Q ⊆ interval Q Q :=
    Subset.trans (filter_subset _ _) (fours_subset hn)
  have ht := densityThreshold_pos
  calc
    _ = Q/16*(Q/(4*densityThreshold^4)) := by unfold density; ring
    _ ≤ (regular Q).card*(Q/(4*densityThreshold^4)) :=
      mul_le_mul_of_nonneg_right (regular_card hQ) (by positivity)
    _ = ∑ _ ∈ regular Q, Q/(4*densityThreshold^4) := by simp
    _ ≤ ∑ q ∈ regular Q, ((family q σ).card:ℝ) :=
      sum_le_sum fun _ hq => regular_lower hQ' hq σ
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

theorem size_upper (hQ : 0 ≤ Q) (σ : Sign) : blockSize Q σ ≤ 4*Q^2 := by
  have h := within_block hQ
  calc
    _ ≤ ∑ _ ∈ interval Q Q, 2*Q := by
      refine sum_le_sum fun q hq => ?_
      have : NeZero q := ⟨(h q hq).1.ne'⟩
      exact (Nat.cast_le.mpr ((card_le_totient _).trans (Nat.totient_le _))).trans (h q hq).2
    _ = (interval Q Q).card*(2*Q) := by simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right (card_within h (by positivity))
      (show 0 ≤ 2*Q by positivity)).trans_eq (by ring)

end Fractional

end
end PrimeVariance
