module

public import PrimeVariance.Periods
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The adjoint large sieve over varying divisors of the modulus -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

namespace Exc

variable {S U : Finset ℕ} {a e : ℕ} {R P : ℝ}

/-- Lemma 4.1 on an arbitrary subset of positive integers, written as nested sums. -/
theorem adjoint (ha : 0 < a) (hae : a ∣ e) (he : 0 < e)
    (hP : 0 ≤ P) (hs : Within S P) (hR : 1 ≤ R) (hu : Within U R)
    (z : ∀ s : ℕ, DC (s*a) → ℂ) :
    (∑ r ∈ U, ‖∑ s ∈ S, ∑ χ ∈ primitive (s*a), z s χ * conj (χ r)‖^2) ≤
      (28*R + 16*P^2*e) * ∑ s ∈ S, ∑ χ ∈ primitive (s*a), ‖z s χ‖^2 := by
  let v : S → ℕ := Subtype.val
  have : ∀ i, NeZero (v i) := fun i => ⟨(hs _ i.property).1.ne'⟩
  have : NeZero a := ⟨ha.ne'⟩
  have : NeZero e := ⟨he.ne'⟩
  let V := U.image (Nat.cast : ℕ → ℤ)
  have hv : ∀ i, (v i : ℝ) ≤ 2*P := fun i => (hs _ i.property).2.trans (by linarith)
  have ht : ∀ m ∈ V, 0 ≤ m ∧ (m:ℝ) ≤ ((0:ℤ):ℝ)+R := by
    intro m hm
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hm
    simp only [Int.cast_zero, Int.cast_natCast, zero_add]
    exact ⟨by positivity, (hu _ hr).2⟩
  have hh := (lemma_4_1 v Subtype.val_injective hP hv hae univ hR V 0 ht).2
    (fun i => z (v i.1) i.2)
  have hi : Set.InjOn (Nat.cast : ℕ → ℤ) U := Nat.cast_injective.injOn
  simp only [V,sum_image hi, Fintype.sum_sigma, LargeSieve.kernel,Int.cast_natCast] at hh
  have h₁ (r : ℕ) (s : S) :
      (∑ χ : ↥(primitive (v s*a)), z (v s) χ * conj (χ.val r)) =
      ∑ χ ∈ primitive (v s*a), z (v s) χ * conj (χ r) :=
    sum_coe_sort _ (fun χ => z (v s) χ * conj (χ r))
  have h₂ (s : S) : (∑ χ : ↥(primitive (v s*a)), ‖z (v s) χ‖^2) =
      ∑ χ ∈ primitive (v s*a), ‖z (v s) χ‖^2 :=
    sum_coe_sort _ (fun χ => ‖z (v s) χ‖^2)
  simp only [h₁,h₂] at hh
  have h₃ (r : ℕ) := sum_coe_sort S (fun s => ∑ χ ∈ primitive (s*a), z s χ * conj (χ r))
  simpa only [v,h₃,sum_coe_sort S (fun s => ∑ χ ∈ primitive (s*a), ‖z s χ‖^2)] using hh


/-- The arithmetic data after fixing t and a gcd class. The set S can
include arbitrary restrictions independent of the dual variable r. -/
structure Dual (X K P B R H : ℝ) (N a e t h : ℕ) (S : Finset ℕ)
    (z : ∀ s : ℕ, DC (s*a) → ℂ) : Prop where
  control : Bounds X K
  prime : PrimeEstimate (Icc 1 N) X B
  range : Within S P
  pos : 0 ≤ P
  upper : P ≤ X
  R_one : 1 ≤ R
  H_one : 1 ≤ H
  apos : 0 < a
  advd : a ∣ e
  epos : 0 < e
  ele : (e:ℝ) ≤ X
  tpos : 0 < t
  tle : (t:ℝ) ≤ X
  hdvd : h ∣ e*t
  nontrivial : ∀ s ∈ S, s*a ≠ 1
  coeff : ∀ s ∈ S, ∀ χ ∈ primitive (s*a), ‖z s χ‖ ≤ K^2 / (s*(t:ℝ))

variable {X K B H A : ℝ} {N t h s j : ℕ} {z : ∀ s : ℕ, DC (s*a) → ℂ}
  {w : ℕ → ℂ}

def amp (z : ∀ s : ℕ, DC (s*a) → ℂ) (H : ℝ) (m h j : ℕ) (w : ℕ → ℂ)
    (s : ℕ) (χ : DC (s*a)) :=
  z s χ * twist (Icc 1 j) Λ χ * shortSum H m h w χ

/-- Squared budget for the dual sum with fixed t. -/
def budget (K B P R H : ℝ) (e t : ℕ) : ℝ :=
  (28*R + 16*P^2*e) * (128*K^7*B^2*e*H / (t:ℝ)^2)

namespace Dual

variable (d : Dual X K P B R H N a e t h S z)
include d

theorem budget_nn : 0 ≤ budget K B P R H e t := by
  have := d.R_one
  have := d.H_one
  have := d.control.pos
  unfold budget
  positivity

theorem prime_prefix (hs : s ∈ S) (hj : j ∈ Icc 1 N)
    (χ : DC (s*a)) (hχ : χ ∈ primitive (s*a)) : ‖twist (Icc 1 j) Λ χ‖ ≤ B := by
  obtain ⟨hp,hl⟩ := d.range s hs
  have : NeZero (s*a) := ⟨(Nat.mul_pos hp d.apos).ne'⟩
  have ht : (↑(s*a) : ℝ) ≤ X^2 := by
    rw [sq,Nat.cast_mul]
    exact mul_le_mul (hl.trans d.upper)
      ((Nat.cast_le.mpr (Nat.le_of_dvd d.epos d.advd)).trans d.ele)
      (by positivity) d.control.Xpos.le
  have he : (Icc 1 N).filter (fun n => n ≤ j) = Icc 1 j := by
    have := (mem_Icc.mp hj).2
    ext; simp; omega
  rw [← he]
  exact d.prime.bound (d.nontrivial s hs) ht χ hχ j hj

theorem row (hs : s ∈ S) (hj : j ∈ Icc 1 N) (hw : Column H A w) :
    (∑ χ ∈ primitive (s*a), ‖amp z H (e*t) h j w s χ‖^2) ≤
      A^2*(128*K^6*B^2*e*H / (t:ℝ)^2) * (1/s) := by
  have hK := d.control.pos
  have hB := d.prime.nonneg
  have ht := d.tpos
  have hp := (d.range s hs).1
  have he := d.epos
  have hH := zero_lt_one.trans_le d.H_one
  have : NeZero (s*a) := ⟨(Nat.mul_pos hp d.apos).ne'⟩
  have hm := Nat.mul_pos he ht
  have hh := Nat.pos_of_dvd_of_pos d.hdvd hm
  have hd := d.control.tau (Nat.div_pos (Nat.le_of_dvd hm d.hdvd) hh)
    ((Nat.cast_le.mpr (Nat.div_le_self (e*t) h)).trans (by
      rw [Nat.cast_mul,sq]
      exact mul_le_mul d.ele d.tle (by positivity) d.control.Xpos.le))
  apply le_trans (b := (K^2/(s*(t:ℝ))*B)^2*((2*A)^2*(K^2*(32*(↑(s*a):ℝ)*H))))
  · refine scale_sq ?_ (hw.bound (d.nontrivial _ hs) d.H_one hm d.hdvd hd)
    intro χ hχ
    rw [amp,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (d.coeff _ hs _ hχ) (d.prime_prefix hs hj χ hχ) (norm_nonneg _) (by positivity))
      (norm_nonneg _)
  · rw [Nat.cast_mul]
    have ha : (a:ℝ) ≤ e := Nat.cast_le.mpr (Nat.le_of_dvd he d.advd)
    apply le_trans (b := (K^2/(s*(t:ℝ))*B)^2*((2*A)^2*(K^2*(32*(s*(e:ℝ))*H)))) (by gcongr)
    apply le_of_eq
    field_simp
    ring

/-- No dyadic subdivision in s. The sum of 1/s absorbs the varying level. -/
theorem sieve (hj : j ∈ Icc 1 N) (hw : Column H A w) (hu : Within U R) :
    (∑ r ∈ U, ‖∑ s ∈ S, ∑ χ ∈ primitive (s*a),
      amp z H (e*t) h j w s χ * conj (χ r)‖^2) ≤ A^2 * budget K B P R H e t := by
  have hr := zero_lt_one.trans_le d.R_one
  have hh := zero_lt_one.trans_le d.H_one
  have hk := d.control.pos
  have ht := d.tpos
  apply (adjoint d.apos d.advd d.epos d.pos d.range d.R_one hu _).trans
  have he := d.control.harmonic S fun s hs => ⟨(d.range _ hs).1,(d.range _ hs).2.trans d.upper⟩
  have hm := sum_le_sum (fun s hs => d.row hs hj hw)
  rw [← mul_sum] at hm
  refine (mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left he
    (by positivity))) (by positivity : 0 ≤ 28*R + 16*P^2*e)).trans_eq ?_
  unfold budget
  ring

end Dual

end Exc

end Mixed

end
end PrimeVariance
