module

public import PrimeVariance.Sections
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separating the arithmetic conditions on the progression -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

namespace Exc

open Translate
open scoped SchwartzMap
variable {X K P₀ P B R H A Z C D : ℝ} {a e u t h N j r s q : ℕ} {S U I : Finset ℕ}
  {b f : ℕ → ℂ} {Φ : 𝓢(ℝ, ℂ)} {c p : Sign}

def side (p : Sign) (H : ℝ) := (initial H).image (orient p)

theorem side_inj (p : Sign) : Function.Injective (orient p) := by
  intro i j
  cases p <;> simp [orient]

theorem orient_abs (p : Sign) (k : ℕ) : (orient p k).natAbs = k := by
  cases p <;> simp [orient]

def sideScale (p : Sign) (Z : ℝ) : ℝ := (orient p 1 : ℝ)/Z

theorem side_abs (p : Sign) (hz : 0 < Z) : |sideScale p Z| = 1/Z := by
  cases p <;> simp [sideScale,orient,abs_div,abs_of_pos hz]

def entry (a u t : ℕ) (b : ℕ → ℂ) (c p : Sign) (s : ℕ) (χ : DC (s*a)) :=
  b (u*(s*t)) * u.totient * (s / (s.totient : ℂ)) *
    (phase 1 c χ * conj (χ (orient p 1)))

theorem entry_norm (hX : Bounds X K) (hI : Support I b P₀ P K) (hP : P ≤ X)
    (hi : u*(s*t) ∈ I) [NeZero (s*a)] (χ : DC (s*a)) (c p : Sign) :
    ‖entry a u t b c p s χ‖ ≤ K^2 / (s*(t:ℝ)) := by
  rw [entry,norm_mul]
  apply le_trans _ (coefficient hX hI hP hi)
  apply mul_le_of_le_one_right (norm_nonneg _)
  rw [norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (phase_le χ)).trans (χ.norm_le_one _)

def residue (e t h r : ℕ) : ℂ :=
  select e (h*(r:ℤ)) * factor t (h*(r:ℤ))

theorem residue_le (hX : Bounds X K) (he : 0 < e) (heX : (e:ℝ) ≤ X)
    (ht : Squarefree t) (h r : ℕ) : ‖residue e t h r‖ ≤ K/e := by
  rw [residue,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (factor_norm_one ht _)).trans
    ((select_le _ _).trans (hX.totient he heX))

theorem gcd_product {l m : ℕ} (hl : l ∣ m) (k r : ℕ) :
    l.gcd (k.gcd m * r) = l.gcd (k*r) := by
  rw [← Nat.gcd_mul_right, Nat.gcd_comm (k*r), ← Nat.gcd_assoc,
    Nat.gcd_eq_left (hl.trans (dvd_mul_right _ _))]

theorem group_residue (he : 0 < e) (ht : 0 < t) (p : Sign) (k r : ℕ) :
    (∑ h ∈ (e*t).divisors, residue e t h r * gate (e*t) h k) =
      select e (-(orient p k*r)) * factor t (-(orient p k*r)) := by
  have hd : k.gcd (e*t) ∈ (e*t).divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,(Nat.mul_pos he ht).ne'⟩
  simp only [gate,mul_ite,mul_one,mul_zero,sum_ite_eq,ite_eq_left hd,
    residue,select,factor,ramanujan_gcd ht.ne',Nat.coprime_iff_gcd_eq_one,
    Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast,orient_abs,
    gcd_product (dvd_mul_right e t),gcd_product (dvd_mul_left t e)]

theorem extract_sign (c p : Sign) (χ : DC q) (n k r : ℕ) :
    conj (χ (↑(-(orient p k*r) : ℤ))) * χ (orient c n) =
    phase 1 c χ * conj (χ (orient p 1)) * χ n * conj (χ k) * conj (χ r) := by
  have ho : orient p k = orient p 1 * k := by cases p <;> simp [orient]
  rw [separate_char,ho,Int.cast_mul,Int.cast_natCast,map_mul,map_mul]
  simp only [phase,Nat.cast_one,← neg_one_mul (r : ZMod q),map_mul]
  ring

theorem eval_side (Φ : 𝓢(ℝ, ℂ)) (f : ℕ → ℂ) (Z : ℝ) (c p : Sign) (n k r : ℕ) :
    plane (sectionAt c f Φ Z n) (sideScale p Z) r k =
      f n * translate Φ 0 Z (orient c n + orient p k*r) := by
  have ho : orient p k = orient p 1 * k := by cases p <;> simp [orient]
  simp only [plane,sectionAt,sideScale,translate,ho,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  congr 2
  ring


/-- Exact factorisation for one shift sign, with the coefficient in the
adjoint sieve independent of the dual variable r. -/
theorem term_packet (he : 0 < e) (ht : 0 < t) (S : Finset ℕ) (H Z : ℝ)
    (r u a N : ℕ) (f b : ℕ → ℂ) (Φ : 𝓢(ℝ, ℂ)) (c p : Sign) :
    ∑ s ∈ S, term r e u a (side p H) c (Icc 1 N) (mangoldtWeight f) (translate Φ 0 Z) b s t =
      ∑ h ∈ (e*t).divisors, residue e t h r * packet S (entry a u t b c p) H (e*t) h N
        (sideScale p Z) (sectionAt c f Φ Z) r := by
  simp only [term,cells,side,sum_image (side_inj p).injOn,primSum,gram,packet,shortSum,
    sum_mul,mul_sum,eval_side]
  rw [sum_comm (s := (e*t).divisors)]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm (s := (e*t).divisors)]
  conv_lhs =>
    arg 2; ext n
    rw [sum_comm]
  rw [sum_comm (s := Icc 1 N)]
  refine sum_congr rfl fun χ _ => ?_
  rw [sum_comm (s := (e*t).divisors)]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm (s := (e*t).divisors)]
  refine sum_congr rfl fun k _ => ?_
  rw [extract_sign,← group_residue he ht,mangoldtWeight,entry]
  simp only [sum_mul,mul_sum]
  exact sum_congr rfl fun h _ => by ring



end Exc

end Mixed

end
end PrimeVariance
