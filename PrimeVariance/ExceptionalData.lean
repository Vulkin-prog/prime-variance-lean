module

public import PrimeVariance.LocalWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A square mean for each arithmetic slice of the exceptional set -/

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

/-- X bounds the indices, Z is the scale of the cutoff. The applications use
X = 2Z. The parameters R and H bound the divisor r and the index k. -/
structure Data (X K P₀ P B Z R H : ℝ) (N : ℕ) (I : Finset ℕ) (b f : ℕ → ℂ)
    (Φ : 𝓢(ℝ, ℂ)) : Prop where
  control : Bounds X K
  prime : PrimeEstimate (Icc 1 N) X B
  support : Support I b P₀ P K
  positive : 0 < P₀
  pos : 0 ≤ P
  upper : P ≤ X
  R_one : 1 ≤ R
  H_one : 1 ≤ H
  scale : 0 < Z
  area : R*H ≤ 8*Z
  length : (N:ℝ) ≤ 2*Z
  smooth : ∃ D C, Samples 0 N f D ∧ SmoothSize Φ C ∧ 4*D*C ≤ K
  cutoff : cutoffSize Φ ≤ K
  total : (∑ n ∈ Icc 1 N, ‖mangoldtWeight f n‖) ≤ X*K^2

/-- All restrictions on the varying conductor factor after choosing t. -/
def admissibleFactors (I : Finset ℕ) (e u a t : ℕ) (P : ℝ) :=
  (initial P).filter fun s => s*a ≠ 1 ∧ s*t ∈ slice I e u

theorem admissible_entry (hu : 0 < u) (hs : s ∈ admissibleFactors I e u a t P) :
    u*(s*t) ∈ I := ((mem_slice hu).mp (mem_filter.mp hs).2.2).2

def levelCost (K B P R H : ℝ) : ℝ :=
  24000000*K^13*B^2*H*(R+P^2)

namespace Data
variable (d : Data X K P₀ P B Z R H N I b f Φ)
include d

theorem factor_data (he : 0 < e) (heX : (e:ℝ) ≤ X) (hu : 0 < u)
    (ha : a ∈ e.divisors) (ht : t ∈ initial P) (hh : h ∈ (e*t).divisors) (c p : Sign) :
    Dual X K P B R H N a e t h (admissibleFactors I e u a t P) (entry a u t b c p) := by
  obtain ⟨ht',htP⟩ := within_initial _ _ ht
  have ha' := Nat.pos_of_mem_divisors ha
  refine ⟨d.control,d.prime,fun _ hs => within_initial _ _ (mem_filter.mp hs).1,
    d.pos,d.upper,d.R_one,d.H_one,ha',Nat.dvd_of_mem_divisors ha,he,heX,ht',
    htP.trans d.upper,Nat.dvd_of_mem_divisors hh,fun _ hs => (mem_filter.mp hs).2.1,?_⟩
  intro s hs χ _
  have hs' := (within_initial _ _ (mem_filter.mp hs).1).1
  have : NeZero (s*a) := ⟨(Nat.mul_pos hs' ha').ne'⟩
  exact entry_norm d.control d.support d.upper (admissible_entry hu hs) χ c p

theorem nn : 0 ≤ levelCost K B P R H := by
  have := d.control.pos
  have := d.H_one
  have := d.R_one
  unfold levelCost
  positivity

theorem arithmetic (he : 0 < e) (ht : 0 < t) :
    K^2*((K/e)^2*((80*K)^2*budget K B P R H e t)) ≤ (1/(t:ℝ))^2*levelCost K B P R H := by
  have hk := d.control.pos
  have hr := zero_lt_one.trans_le d.R_one
  have hh := zero_lt_one.trans_le d.H_one
  have he' : (1:ℝ) ≤ e := by exact_mod_cast he
  have h₁ : 28*R + 16*P^2*e ≤ 28*(R+P^2)*e := by
    nlinarith [le_mul_of_one_le_right hr.le he',mul_nonneg (sq_nonneg P) (Nat.cast_nonneg (α := ℝ) e)]
  unfold budget levelCost
  calc
    _ ≤ K^2*((K/e)^2*((80*K)^2*(28*(R+P^2)*e * (128*K^7*B^2*e*H / (t:ℝ)^2)))) := by gcongr
    _ = (1/(t:ℝ))^2 * (22937600*K^13*B^2*H*(R+P^2)) := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

theorem one_factor (he : 0 < e) (heX : (e:ℝ) ≤ X) (hu : 0 < u)
    (ha : a ∈ e.divisors) (ht : t ∈ initial P) (hU : Within U R) (c p : Sign) :
    (∑ r ∈ U, ‖∑ s ∈ admissibleFactors I e u a t P,
      term r e u a (side p H) c (Icc 1 N) (mangoldtWeight f) (translate Φ 0 Z) b s t‖^2) ≤
      (1/(t:ℝ))^2*levelCost K B P R H := by
  obtain ⟨ht',htP⟩ := within_initial _ _ ht
  have hn := d.nn
  rcases (admissibleFactors I e u a t P).eq_empty_or_nonempty with h₀|⟨s,hs⟩
  · simp only [h₀,sum_empty,norm_zero,zero_pow (by decide : 2 ≠ 0),sum_const_zero]
    positivity
  have hs' := d.support.sqfree _ (admissible_entry hu hs)
  have ht'' : Squarefree t := hs'.squarefree_of_dvd ((dvd_mul_left _ _).trans (dvd_mul_left _ _))
  have hk := d.control.pos
  have hH := zero_lt_one.trans_le d.H_one
  have hr := zero_lt_one.trans_le d.R_one
  have hc := d.control.tau (Nat.mul_pos he ht') (by
    rw [Nat.cast_mul,sq]
    exact mul_le_mul heX (htP.trans d.upper) (by positivity) d.control.Xpos.le)
  have hZ := d.scale
  have hα : |sideScale p Z| * R * H ≤ 8 := by
    rw [side_abs _ hZ,one_div,mul_assoc,inv_mul_le_iff₀ hZ,mul_comm Z 8]
    exact d.area
  have hnn : 0 ≤ budget K B P R H e t := by unfold budget; positivity
  simp_rw [term_packet he ht']
  apply le_trans _ (d.arithmetic he ht')
  refine sum_sq_const (by positivity) hc ?_
  intro h hh
  obtain ⟨D,C,hf,hΦ,hk'⟩ := d.smooth
  have hd := d.factor_data he heX hu ha ht hh c p
  apply scale_sq _ (hd.smooth hΦ c hZ hf d.length hk' hU hα)
  intro r _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (residue_le d.control he heX ht'' h r) (norm_nonneg _)

omit d in
theorem swap_factors (I : Finset ℕ) (e u a : ℕ) (P : ℝ) (g : ℕ → ℕ → ℂ) :
    (∑ s ∈ initial P with s*a ≠ 1, ∑ t ∈ partners (slice I e u) P s, g s t) =
      ∑ t ∈ initial P, ∑ s ∈ admissibleFactors I e u a t P, g s t := by
  simp only [admissibleFactors,partners,sum_filter,ite_sum_zero]
  rw [sum_comm (s := initial P) (t := initial P)]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> simp_all

theorem side_bound (he : 0 < e) (heX : (e:ℝ) ≤ X) (hu : 0 < u)
    (ha : a ∈ e.divisors) (hU : Within U R) (c p : Sign) :
    (∑ r ∈ U, ‖∑ s ∈ initial P with s*a ≠ 1, ∑ t ∈ partners (slice I e u) P s,
      term r e u a (side p H) c (Icc 1 N) (mangoldtWeight f) (translate Φ 0 Z) b s t‖^2) ≤
      K^2*levelCost K B P R H := by
  simp_rw [swap_factors]
  have hw : Within (initial P) X :=
    fun s hs => ⟨(within_initial P _ hs).1,(within_initial P _ hs).2.trans d.upper⟩
  exact sum_sq_le d.nn (fun _ _ => by positivity) (d.control.harmonic _ hw)
    fun t ht => d.one_factor he heX hu ha ht hU c p

end Data

end Exc

end Mixed

end
end PrimeVariance
