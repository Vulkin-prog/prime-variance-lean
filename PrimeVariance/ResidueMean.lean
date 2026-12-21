module

public import PrimeVariance.GridVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An interval mean for a primitive character kernel -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Height

open Mixed
open scoped Real SchwartzMap FourierTransform Topology

variable {ι κ : Type*} {F : Finset ι} {G : Finset κ} {s t u v I : Finset ℕ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G₀ V δ ε η ξ θ β a₀ b₀ x y z : ℝ}
variable {d q r e a n m j k p i l o J b₁ b₂ l₁ l₂ r₁ r₂ : ℕ} {χ : DC q} {σ c : Sign}
variable {f g b : ℕ → ℂ} {ω : ι → ℕ → ℂ} {w : ι → ℝ} {Λ₀ : ℕ → ℝ}
variable {W Φ : 𝓢(ℝ, ℂ)} {φ ψ : ℝ → ℂ}
variable {A₀ B₀ C₀ D₀ : ArithmeticFunction ℝ}
variable {E Δ : ℝ} {v₁ τ ρ ν ℓ₀ α : ℝ} {w₁ w₂ : ι → ℂ}
variable {W₀ : ℝ} {a₁ a₂ a₃ : ι → ℂ} {t₀ i₀ j₀ : ℤ}

open MeasureTheory

open Vaughan Smooth
variable {l₀ v₀ p₀ u₀ s₀ N₀ t₁ : ℕ} {k₀ : ℤ} {U₀ : Finset ℤ}

/-- Members of one residue class lie in distinct consecutive blocks of
length d. The sign and the possibly distant residue do not affect the count. -/
theorem residue_card (c : Sign) (w : ℤ) :
    (((Ioc o p).filter (fun n => d ∣ (w - orient c n).natAbs)).card:ℝ)*d ≤
      ((Ioc o p).card:ℝ) + d := by
  let F := (Ioc o p).filter (fun n => d ∣ (w - orient c n).natAbs)
  have hc : F.card ≤ (p-o)/d+1 := by
    rw [← card_range ((p-o)/d+1)]
    refine card_le_card_of_injOn (fun n => (n-o)/d) ?_ ?_
    · intro n hn
      have hh := (mem_Ioc.mp (mem_filter.mp hn).1).2
      exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.div_le_div_right (Nat.sub_le_sub_right hh _)))
    intro i hi j hj he
    obtain ⟨hi',h₁⟩ := mem_filter.mp hi
    obtain ⟨hj',h₂⟩ := mem_filter.mp hj
    have hi₀ := (mem_Ioc.mp hi').1.le
    have hj₀ := (mem_Ioc.mp hj').1.le
    have heq : i ≡ j [MOD d] := by
      have hh := dvd_sub (Int.natCast_dvd.mpr h₁) (Int.natCast_dvd.mpr h₂)
      rw [sub_sub_sub_cancel_left] at hh
      cases c with
      | even => exact Nat.modEq_iff_dvd.mpr hh
      | odd => exact (Nat.modEq_iff_dvd.mpr (by simpa [orient,sub_eq_add_neg,add_comm] using hh : (d:ℤ) ∣ i-j)).symm
    have hm : (i-o)%d = (j-o)%d := heq.sub_right hi₀ hj₀
    change (i-o)/d = (j-o)/d at he
    have he' : i-o = j-o := by
      rw [← Nat.div_add_mod (i-o) d,he,hm,Nat.div_add_mod]
    omega
  change (F.card:ℝ)*d ≤ _
  rw [Nat.card_Ioc]
  have hr := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [Nat.cast_add,Nat.cast_one] at hr
  refine (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg d)).trans ?_
  rw [add_mul,one_mul]
  exact add_le_add_left (by exact_mod_cast Nat.div_mul_le_self (p-o) d) _

theorem primitive_majorant [NeZero q] (x w : ℤ) :
    ‖primSum q x w‖ ≤ ∑ d ∈ q.divisors, if d ∣ (w-x).natAbs then (d:ℝ) else 0 := by
  by_cases hx : q.Coprime x.natAbs
  · rw [primSum_eq hx]
    refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
    split_ifs with h h' h'
    · rw [mul_one,norm_mul,Complex.norm_natCast]
      exact (mul_le_of_le_one_left (by positivity) (norm_moebius_le _)).trans
        (Nat.cast_le.mpr (Nat.totient_le _))
    · exact (h' h.1).elim
    · simp
    · simp
  · rw [primSum_not_unit hx,norm_zero]
    exact sum_nonneg fun _ _ => by split <;> positivity

/-- Average over the prime variable before bounding the kernel by its
value on the diagonal. The right side no longer contains a conductor factor. -/
theorem primitive_mean (h : Bounds T K) (hq : 0 < q) (hu : (q:ℝ) ≤ T)
    (hz : 0 ≤ Z) (hl : (q:ℝ) ≤ 2*Z) (hc : ((Ioc o p).card:ℝ) ≤ 3*Z)
    (c : Sign) (w : ℤ) :
    ∑ n ∈ Ioc o p, ‖primSum q (orient c n) w‖ ≤ K * (5*Z) := by
  have : NeZero q := ⟨hq.ne'⟩
  refine (sum_le_sum fun n _ => primitive_majorant (q:=q) (orient c n) w).trans ?_
  rw [sum_comm]
  refine le_trans (b := ∑ _ ∈ q.divisors, 5*Z) (sum_le_sum fun d hd => ?_) ?_
  · rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hd' := (Nat.cast_le.mpr (Nat.le_of_dvd hq (Nat.dvd_of_mem_divisors hd))).trans hl
    exact (residue_card (d := d) c w).trans (by linarith)
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (h.small hq hu) (by positivity)


open Translate

variable {V₀ : ℤ → ℂ}
variable (bl : Block T K P₀ P r e u₀ a U₀ V₀ I b)
include bl

theorem scalar_sharp (hi : u₀ * (i*t₁) ∈ I) (w : ℤ) :
    ‖scalar e u₀ i t₁ b w‖ ≤ K^4/P₀ * ((t₁.gcd w.natAbs:ℝ) / t₁) := by
  have hh := (bl.support.within _ hi).1
  have hu := bl.upos
  have he := bl.epos
  have hst := Nat.pos_of_mul_pos_left hh
  have hs := Nat.pos_of_mul_pos_right hst
  have ht := Nat.pos_of_mul_pos_left hst
  have hK := bl.bounds.pos
  have htX : (t₁:ℝ) ≤ T := (Nat.cast_le.mpr ((Nat.le_mul_of_pos_left t₁ hs).trans
    (Nat.le_mul_of_pos_left _ hu))).trans ((bl.support.upper _ hi).trans bl.Ple)
  have ht' : Squarefree t₁ := (bl.support.sqfree _ hi).squarefree_of_dvd
    ((dvd_mul_left _ _).trans (dvd_mul_left _ _))
  have hl : P₀ ≤ i * (e:ℝ) * t₁ := by
    have hu' := Nat.cast_le (α := ℝ) |>.mpr bl.ule
    have h := bl.support.lower _ hi
    rw [Nat.cast_mul,Nat.cast_mul] at h
    exact h.trans ((mul_le_mul_of_nonneg_right hu' (by positivity)).trans_eq (by ring))
  refine (scalar_le bl.bounds bl.support bl.Ple he bl.ele hi w).trans ?_
  refine (mul_le_mul_of_nonneg_left (factor_gcd bl.bounds ht' htX w)
    (by positivity : 0 ≤ K^3/(i*(e:ℝ)*t₁))).trans ?_
  rw [← mul_assoc,div_mul_eq_mul_div,← pow_succ]
  have := bl.Ppos
  gcongr

theorem partner_sharp (i : ℕ) (k : ℤ) (hk : k ∈ U₀) :
    ‖∑ t ∈ partners (slice I e u₀) P i, scalar e u₀ i t b (-(k*r))‖ ≤ K^6/P₀ := by
  have hK := bl.bounds.pos
  have h₀ := bl.Ppos
  have hk₀ : k ≠ 0 := fun he => bl.shifts.nz (he ▸ hk)
  have hr := bl.shifts.pos
  have hn : -(k * (r : ℤ)) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hk₀ (by positivity))
  have ht : Within (partners (slice I e u₀) P i) T := fun j hj =>
    let h' := within_initial P j (mem_filter.mp hj).1
    ⟨h'.1,h'.2.trans bl.Ple⟩
  have h₁ := bl.bounds.gcd_sum ht (Int.natAbs_pos.mpr hn)
    (by rw [Int.natAbs_neg]; exact bl.shifts.le k hk)
  refine (norm_sum_le _ _).trans ?_
  apply (sum_le_sum (fun t ht => scalar_sharp bl
    (((mem_slice bl.upos).mp (mem_filter.mp ht).2).2) (-(k*r)))).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ K^4/P₀)).trans_eq (by ring)



theorem small_each (hz : 0 ≤ Z) (ht : 2*Z ≤ T) (hc : ((Ioc o p).card:ℝ) ≤ 3*Z)
    (hi : 0 < i) (hu : ((i*a:ℕ):ℝ) ≤ 2*Z) (hA : ∀ n ∈ Ioc o p, ‖f n‖ ≤ K^2)
    (c : Sign) :
    ‖∑ t ∈ partners (slice I e u₀) P i, term r e u₀ a U₀ c (Ioc o p) f V₀ b i t‖ ≤
      (U₀.card:ℝ) * (5*Z*K^10/P₀) := by
  have hK := bl.bounds.pos
  have hP := bl.Ppos
  rw [term_sum]
  simp only [← sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine (norm_sum_le _ _).trans ?_
  conv_rhs => rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun k hk => (norm_sum_le _ _).trans ?_
  have hp := primitive_mean bl.bounds (Nat.mul_pos hi bl.apos) (hu.trans ht) hz hu hc c (-(k*r))
  calc
    _ ≤ ∑ n ∈ Ioc o p, K^2 * (K * ((K^6/P₀) *
        ‖primSum (i*a) (orient c n) (-(k*r))‖)) := by
      refine sum_le_sum fun n hn => ?_
      simp only [norm_mul]
      exact mul_le_mul (hA n hn) (mul_le_mul (bl.weight _)
        (mul_le_mul_of_nonneg_right (partner_sharp bl _ _ hk) (norm_nonneg _))
        (by positivity) hK.le) (by positivity) (sq_nonneg _)
    _ ≤ K^2 * (K * ((K^6/P₀) * (K * (5*Z)))) := by
      rw [← mul_sum,← mul_sum,← mul_sum]
      gcongr
    _ = _ := by ring

theorem small_dyad (hz : 0 ≤ Z) (ht : 2*Z ≤ T) (hc : ((Ioc o p).card:ℝ) ≤ 3*Z)
    (hs : Band s S a e) (hu : S*e ≤ Z) (hA : ∀ n ∈ Ioc o p, ‖f n‖ ≤ K^2)
    (c : Sign) :
    ‖∑ i ∈ s, ∑ t ∈ partners (slice I e u₀) P i,
       term r e u₀ a U₀ c (Ioc o p) f V₀ b i t‖ ≤
      (2*S) * ((U₀.card:ℝ) * (5*Z*K^10/P₀)) := by
  have hK := bl.bounds.pos
  have hP := bl.Ppos
  have hS := zero_le_one.trans hs.lower
  have him : Within s (2*S) :=
    fun i hi => ⟨by exact_mod_cast (hs.lower.trans (hs.bounds i hi).1),(hs.bounds i hi).2⟩
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (card_within him (by positivity))
    (by positivity : 0 ≤ (U₀.card:ℝ) * (5*Z*K^10/P₀)))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => small_each bl hz ht hc (him i hi).1 ?_ hA c
  rw [Nat.cast_mul]
  refine (mul_le_mul (him i hi).2 (Nat.cast_le.mpr bl.ale) (by positivity) (by positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (by norm_num)

end Height

end
end PrimeVariance
