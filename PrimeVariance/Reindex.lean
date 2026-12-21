module

public import PrimeVariance.Restoration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reordering the expanded mixed sum by the conductor -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

open Translate

variable {X K P₀ P : ℝ} {e u v s a t : ℕ} {I N : Finset ℕ}
  {b A : ℕ → ℂ} {W : ℤ → ℂ} {c : Sign} {T : Finset ℤ}

theorem mem_initial {P : ℝ} (hP : 0 ≤ P) (n : ℕ) :
    n ∈ initial P ↔ 0 < n ∧ (n : ℝ) ≤ P := by
  simp only [initial, mem_Icc, Nat.le_floor_iff hP, Nat.one_le_iff_ne_zero,
    Nat.pos_iff_ne_zero]

theorem within_initial (P : ℝ) : Within (initial P) P := by
  intro n hn
  by_cases hp : 0 ≤ P
  · exact (mem_initial hp _).mp hn
  · have hx : ⌊P⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    simp [initial,hx] at hn

def partners (V : Finset ℕ) (P : ℝ) (s : ℕ) :=
  (initial P).filter fun t => s*t ∈ V

/-- Swap the sum over factorizations v=st with the sum over v in the slice. -/
theorem sum_pairs {R : Type*} [AddCommMonoid R] {V : Finset ℕ} (hV : Within V P)
    (f : ℕ → ℕ → R) :
    ∑ v ∈ V, ∑ s ∈ v.divisors, f s (v/s) =
      ∑ s ∈ initial P, ∑ t ∈ partners V P s, f s t := by
  have hm (v s : ℕ) (hv : v ∈ V) (hs : s ∈ v.divisors) : s ∈ initial P := by
    obtain ⟨hv₀,hvP⟩ := hV v hv
    have hP := (Nat.cast_nonneg v).trans hvP
    exact (mem_initial hP s).mpr ⟨Nat.pos_of_mem_divisors hs,
      (Nat.cast_le.mpr (Nat.le_of_dvd hv₀ (Nat.dvd_of_mem_divisors hs))).trans hvP⟩
  rw [sum_sigma' V Nat.divisors (fun v s => f s (v/s)), sum_sigma' _ _ f]
  symm
  have he (s t : ℕ) (hs : s ∈ initial P) : s*t/s = t :=
    Nat.mul_div_cancel_left _ (within_initial P s hs).1
  refine sum_bij (fun i _ => ⟨i.1*i.2,i.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨s,t⟩ hi
    obtain ⟨hs,ht⟩ := mem_sigma.mp hi
    obtain ⟨_,hv⟩ := mem_filter.mp ht
    exact mem_sigma.mpr ⟨hv,Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,(hV _ hv).1.ne'⟩⟩
  · rintro ⟨s,t⟩ hi ⟨s',t'⟩ hi' hij
    have hs : s = s' := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) hij
    have hv : s*t = s'*t' := congrArg Sigma.fst hij
    subst s'
    have ht := Nat.eq_of_mul_eq_mul_left (within_initial P s (mem_sigma.mp hi).1).1 hv
    rw [ht]
  · rintro ⟨v,s⟩ hi
    obtain ⟨hv,hs⟩ := mem_sigma.mp hi
    have hd := Nat.dvd_of_mem_divisors hs
    have hp := Nat.mul_div_cancel' hd
    refine ⟨⟨s,v/s⟩,mem_sigma.mpr ⟨hm _ _ hv hs,mem_filter.mpr ⟨hm _ _ hv ?_,?_⟩⟩,?_⟩
    · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd,(hV _ hv).1.ne'⟩
    · simpa only [hp] using hv
    · simp only [hp]
  · rintro ⟨s,t⟩ hi
    exact congrArg (f s) (he _ _ (mem_sigma.mp hi).1).symm

theorem Support.slice_within (hc : Support I b P₀ P K) (hu : u ∈ locals e) :
    Within (slice I e u) P := by
  intro v hv
  have hu₀ := Nat.pos_of_ne_zero (mem_locals.mp hu).2.2.ne_zero
  have hi := ((mem_slice hu₀).mp hv).2
  obtain ⟨_,_,h⟩ := Nat.squarefree_mul_iff.mp (hc.sqfree _ hi)
  exact ⟨Nat.pos_of_ne_zero h.ne_zero,
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_left v hu₀)).trans (hc.upper _ hi)⟩

/-- One conductor sa and one complementary factor t, where ℓ = ust. -/
def term (r e u a : ℕ) (T : Finset ℤ) (c : Sign) (N : Finset ℕ)
    (A : ℕ → ℂ) (W : ℤ → ℂ) (b : ℕ → ℂ) (s t : ℕ) : ℂ :=
  b (u*(s*t)) * u.totient * (s / (s.totient : ℂ)) *
    cells r T c N A W (fun x w => select e w * factor t w * primSum (s*a) x w)

theorem cells_sum {ι : Type*} (p : Finset ι) (f : ι → ℤ → ℤ → ℂ)
    (r : ℕ) (T : Finset ℤ) (c : Sign) (N : Finset ℕ) (A : ℕ → ℂ) (W : ℤ → ℂ) :
    cells r T c N A W (fun x w => ∑ i ∈ p, f i x w) =
      ∑ i ∈ p, cells r T c N A W (f i) := by
  simp only [cells,mul_sum]
  rw [sum_comm (s := p)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem cells_mul (z : ℂ) (f : ℤ → ℤ → ℂ)
    (r : ℕ) (T : Finset ℤ) (c : Sign) (N : Finset ℕ) (A : ℕ → ℂ) (W : ℤ → ℂ) :
    z * cells r T c N A W f = cells r T c N A W (fun x w => z * f x w) := by
  simp only [cells,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem model_terms (r e u v : ℕ) (T : Finset ℤ) (c : Sign) (N : Finset ℕ)
    (A : ℕ → ℂ) (W : ℤ → ℂ) (b : ℕ → ℂ) :
    b (u*v) * cells r T c N A W (model e u v) =
      ∑ a ∈ e.divisors, ∑ s ∈ v.divisors, term r e u a T c N A W b s (v/s) := by
  rw [sum_comm]
  simp only [term,cells_mul,← cells_sum]
  congr 1
  funext x w
  simp only [model,mul_sum]
  refine sum_congr rfl fun s hs => sum_congr rfl fun a _ => ?_
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hs)]
  ring

theorem extended_model (hu : u ∈ locals e) (hv : v.Coprime e) :
    extended e (u*v) = model e u v := by
  obtain ⟨hd,_,hs⟩ := mem_locals.mp hu
  have he : (u*v).gcd e = u := by rw [mul_comm, Nat.gcd_mul_of_coprime_of_dvd hv hd]
  rw [extended,he,Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hs.ne_zero)]

theorem expanded [NeZero e] (r : ℕ) (T : Finset ℤ) (c : Sign) (N : Finset ℕ)
    (A : ℕ → ℂ) (W : ℤ → ℂ) (hc : Support I b P₀ P K) :
    expandCells r e T c N A W I b =
      ∑ u ∈ locals e, ∑ a ∈ e.divisors, ∑ s ∈ initial P,
        ∑ t ∈ partners (slice I e u) P s, term r e u a T c N A W b s t := by
  rw [expandCells, sum_slices hc.sqfree e]
  refine sum_congr rfl fun u hu => ?_
  have h (v : ℕ) (hv : v ∈ slice I e u) :
      b (u*v) * cells r T c N A W (extended e (u*v)) =
      ∑ a ∈ e.divisors, ∑ s ∈ v.divisors, term r e u a T c N A W b s (v/s) := by
    rw [extended_model hu (mem_filter.mp hv).2.1, model_terms]
  rw [sum_congr rfl h,sum_comm]
  exact sum_congr rfl fun a _ => sum_pairs (hc.slice_within hu) (term r e u a T c N A W b)

/-- A convenient form for applying a bound summed over s, with t fixed. -/
theorem sum_partners_comm {V : Finset ℕ} (P : ℝ) (f : ℕ → ℕ → ℂ) :
    ∑ s ∈ initial P, ∑ t ∈ partners V P s, f s t =
      ∑ t ∈ initial P, ∑ s ∈ partners V P t, f s t := by
  simp only [partners,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun s _ => by rw [mul_comm s t]

theorem partners_swap (V : Finset ℕ) (P : ℝ) (hs : s ∈ initial P) (ht : t ∈ partners V P s) :
    s ∈ partners V P t :=
  mem_filter.mpr ⟨hs, by rw [mul_comm]; exact (mem_filter.mp ht).2⟩

end Mixed

end
end PrimeVariance
