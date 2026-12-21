module

public import PrimeVariance.Allowance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Applying both sieves to primitive characters with a fixed factor -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Vaughan

open Mixed
open scoped Real SchwartzMap FourierTransform Topology

variable {ι : Type*} {F : Finset ι} {s t u v I : Finset ℕ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G V δ ε η ξ θ β a₀ b₀ x y z : ℝ}
variable {d q r e a n m j k p i l o : ℕ} {χ : DC q} {σ c : Sign}
variable {f g b : ℕ → ℂ} {ω : ι → ℕ → ℂ} {w : ι → ℝ} {J : ι → ℕ → ℕ → ℂ}
variable {W Φ : 𝓢(ℝ, ℂ)}
variable {A₀ B₀ : ArithmeticFunction ℝ}
variable {E Δ : ℝ}

open LargeSieve

structure Band (s : Finset ℕ) (S : ℝ) (a e : ℕ) : Prop where
  lower : 1 ≤ S
  divides : a ∣ e
  bounds : ∀ i ∈ s, S ≤ (i:ℝ) ∧ (i:ℝ) ≤ 2*S
  conductor : ∀ i ∈ s, i*a ≠ 1

abbrev rows (s : Finset ℕ) (a : ℕ) := Characters (fun i : ↥s => i.val * a)

def strain (s : Finset ℕ) (a : ℕ) (W : 𝓢(ℝ,ℂ)) (H : ℝ) (u : rows s a) :=
  ‖Ksum W H u.2.val‖

namespace Band
variable (hs : Band s S a e) [NeZero a] [NeZero e]
include hs

omit [NeZero a] [NeZero e] in
theorem pos (i : ↥s) : NeZero i.val :=
  ⟨by have := hs.lower.trans (hs.bounds i i.property).1; exact (show 0 < (i:ℕ) by exact_mod_cast this).ne'⟩

omit [NeZero a] in
theorem ae : (a:ℝ) ≤ e := Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos _) hs.divides)

theorem count : (Fintype.card (rows s a):ℝ) ≤ 4*space S e := by
  have : ∀ i : ↥s, NeZero i.val := hs.pos
  have hc : (s.card : ℝ) ≤ 2*S := by
    refine card_within ?_ (by linarith [hs.lower])
    exact fun i hi => ⟨by exact_mod_cast (hs.lower.trans (hs.bounds i hi).1),
      (hs.bounds i hi).2⟩
  have hS : 0 ≤ S := zero_le_one.trans hs.lower
  rw [Fintype.card_sigma,Nat.cast_sum]
  calc
    _ ≤ ∑ _ : ↥s, 2*S*e := by
      refine sum_le_sum fun i _ => ?_
      rw [Fintype.card_coe]
      have h : ((primitive (i.val*a)).card : ℝ) ≤ ↑(i.val*a) :=
        Nat.cast_le.mpr ((card_le_totient _).trans (Nat.totient_le _))
      apply h.trans
      rw [Nat.cast_mul]
      exact mul_le_mul (hs.bounds _ i.property).2 hs.ae (by positivity) (by positivity)
    _ = (s.card : ℝ) * (2*S*e) := by simp
    _ ≤ 2*S * (2*S*e) := by gcongr
    _ = _ := by unfold space; ring

theorem tests (ht : Allowance T A K) (hw : Profile W A)
    (hu : S*(e:ℝ) ≤ T^2) (hH : 0 < H) (hD : H ≤ Y*Δ) :
    Tests univ (strain s a W H) (values (fun i : ↥s => i.val*a)) T Y S e Δ K := by
  have : ∀ i : ↥s, NeZero i.val := hs.pos
  let m := fun u : rows s a => u.1.val*a
  have : ∀ u, NeZero (m u) := fun u => inferInstanceAs (NeZero (u.1.val*a))
  have hS : 0 < S := zero_lt_one.trans_le hs.lower
  have ha := NeZero.pos a
  have he : S*(a:ℝ) ≤ S*e := mul_le_mul_of_nonneg_left hs.ae hS.le
  have hp (u : rows s a) (_ : u ∈ (univ : Finset (rows s a))) :
      (u.2.val).IsPrimitive := (mem_primitive _).mp u.2.property
  have hq (u : rows s a) (_ : u ∈ (univ : Finset (rows s a))) : m u ≠ 1 :=
    hs.conductor _ u.1.property
  have hm (u : rows s a) (_ : u ∈ (univ : Finset (rows s a))) :
      S*a ≤ (m u:ℝ) ∧ (m u:ℝ) ≤ 2*(S*a) := by
    dsimp only [m]
    rw [Nat.cast_mul,← mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_right (hs.bounds _ u.1.property).1 (by positivity),
      mul_le_mul_of_nonneg_right (hs.bounds _ u.1.property).2 (by positivity)⟩
  have hv := fixedFactor_sieve (fun i : ↥s => i.val) Subtype.val_injective hS.le
    (fun i => (hs.bounds _ i.property).2) hs.divides univ
  refine ⟨ht.large,ht.logarithm,fun _ _ => norm_nonneg _,fun u _ n => u.2.val.norm_le_one _,
    fun u _ => ?_,?_,hv,?_,?_,?_⟩
  · simp [values]
  · simpa only [card_univ] using hs.count
  · intro u h j
    exact ht.partial_bound (hp u h) (hq u h) hu ((hm u h).2.trans (by linarith)) j
  · intro u h
    exact ht.point (hp u h) (hq u h) hu ((hm u h).2.trans (by linarith)) hH hw
  · intro N hn hnt
    exact ht.paired (m := m) (fun u => u.2.val) hv hp hq (by positivity) he hu hm hH hD hw hn hnt

end Band


def pairing (s : Finset ℕ) (a j : ℕ) (W : 𝓢(ℝ,ℂ)) (H : ℝ) :=
  ∑ i ∈ s, ∑ χ ∈ primitive (i*a), ‖twist (initial j) Λ χ‖ * ‖Ksum W H χ‖

theorem pairing_eq :
    pairing s a j W H =
      total univ (strain s a W H) (twistAt Λ j (values (fun i : ↥s => i.val*a))) := by
  rw [pairing,total,Fintype.sum_sigma,← sum_coe_sort s]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_coe_sort (primitive (i.val*a))]
  exact sum_congr rfl fun χ _ => mul_comm _ _

theorem Band.pairing_le [NeZero a] [NeZero e] (hs : Band s S a e)
    (ht : Allowance T A K) (hw : Profile W A) (h : Scales T Z Y S e Δ R)
    (hu : S*(e:ℝ) ≤ T^2) (hH : 0 < H) (hD : H ≤ Y*Δ)
    (hz : R^2 ≤ S ∨ R^8 ≤ Δ) (hj : (j:ℝ) ≤ T) :
    pairing s a j W H ≤ K^16*target T S e Δ R := by
  rw [pairing_eq]
  have test := hs.tests ht hw hu hH hD
  rcases le_total (R^2) S with h₁|h₁
  · exact test.estimate h h₁ hj
  · rcases hz with h₂|h₂
    · exact test.estimate h h₂ hj
    · exact test.tiny h h₁ h₂ hj

theorem Band.pairing_scaled [NeZero a] [NeZero e] (hs : Band s S a e)
    (ht : Allowance T A K) (hx : 0 < x) (hw : Profile W (A*x)) (h : Scales T Z Y S e Δ R)
    (hu : S*(e:ℝ) ≤ T^2) (hH : 0 < H) (hD : H ≤ Y*Δ)
    (hz : R^2 ≤ S ∨ R^8 ≤ Δ) (hj : (j:ℝ) ≤ T) :
    pairing s a j W H ≤ x * (K^16*target T S e Δ R) := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (hs.pairing_le ht (hw.rescale hx) h hu hH hD hz hj) hx.le)
  unfold pairing
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun χ _ => ?_
  rw [Ksum_smul,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
  field_simp

end Vaughan

end
end PrimeVariance
