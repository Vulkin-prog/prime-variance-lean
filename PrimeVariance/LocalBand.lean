module

public import PrimeVariance.FibreSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One dyadic range of the varying conductor factor -/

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
variable {l₀ v₀ p₀ u₀ t₀ s₀ N₀ : ℕ} {k₀ : ℤ}

open Exc Smooth

open Translate


structure Setting (T X Z Y K R P₀ P A Δ : ℝ) (r N : ℕ) (I : Finset ℕ)
    (b f : ℕ → ℂ) (Φ : 𝓢(ℝ,ℂ)) : Prop where
  control : Bounds T K
  allowance : Allowance T A K
  height : 2*X = T
  cube : Z^3 = T
  unit : 1 ≤ R
  shift : 1 ≤ Y
  room : Y*R^8 ≤ Z
  endpoint : Y*P^2*R^12 ≤ T
  gap : Y*R^16 ≤ P₀
  ppos : 0 ≤ P
  upper : P ≤ T
  support : Support I b P₀ P K
  divisor : 1 ≤ Δ
  area : X/r = Y*Δ
  range : ShiftRange T r (shiftsBox (4*(X/r)))
  length : (N:ℝ) ≤ 2*X
  smooth : ∀ m, ‖translate Φ 0 X m‖ ≤ K
  cutoff : Cutoff Φ 2
  shifts : Shifts Φ A
  samples : Samples 0 N f K
  mass : (∑ n ∈ Icc 1 N, ‖mangoldtWeight f n‖) ≤ T*K^2

namespace Setting
variable (h : Setting T X Z Y K R P₀ P A Δ r N₀ I b f Φ)
    (bl : Block T K P₀ P r e u₀ a (shiftsBox (4*(X/r))) (translate Φ 0 X) I b)
include h bl

omit bl in
theorem xpos : 0 < X := by linarith [h.height,h.control.scale]
omit bl in
theorem hpos : 0 < X/r := div_pos h.xpos (by exact_mod_cast h.range.pos)
omit bl in
theorem rpos : 0 < R := zero_lt_one.trans_le h.unit
omit bl in
theorem ypos : 0 < Y := zero_lt_one.trans_le h.shift
omit bl in
theorem dpos : 0 < Δ := zero_lt_one.trans_le h.divisor
omit bl in
theorem p₀pos : 0 < P₀ := lt_of_lt_of_le (mul_pos h.ypos (pow_pos h.rpos 16)) h.gap

omit bl in
theorem scales (he : 0 < e) (hed : (e:ℝ) ≤ Δ) (hl : 1 ≤ S) (hu : S ≤ P) :
    Scales T Z Y S e Δ R := by
  refine ⟨h.cube,h.unit,h.shift,by exact_mod_cast he,hed,hl,h.room,?_⟩
  have := h.ypos
  have := h.rpos
  have : 0 ≤ S := zero_le_one.trans hl
  exact le_trans (by gcongr) h.endpoint

theorem single_edge (hd : (e:ℝ) ≤ Δ) (hs : Band s S a e) (hu : S ≤ P)
    (ht : t₀ ∈ initial P) (ht' : Squarefree t₀) (hi : ∀ i ∈ s, u₀*(i*t₀) ∈ I)
    (hz : R^2 ≤ S ∨ R^8 ≤ Δ) (hj : j ∈ Icc 1 N₀)
    (hx : 0 < x) (hw : Profile W (A*x)) (hc : Compact W) :
    ∑ i ∈ s, costRow r e u₀ t₀ a j b W (X/r) i ≤ x * (1/t₀) * (K^21 * T * Δ / R) := by
  have he := bl.epos
  have ha := bl.apos
  have hK := h.control.pos
  have hsc := h.scales he hd hs.lower hu
  have hS := hsc.spos
  have hR := hsc.rpos
  have hΔ := hsc.dpos
  have hT := hsc.tpos
  have : NeZero e := ⟨he.ne'⟩
  have : NeZero a := ⟨ha.ne'⟩
  obtain ⟨ht₀,htP⟩ := within_initial _ _ ht
  have hst := hu.trans h.upper
  have htt := htP.trans h.upper
  have hte := bl.ele
  have hse : S*(e:ℝ) ≤ T^2 := by rw [sq]; gcongr
  have het : ((e*t₀:ℕ):ℝ) ≤ T^2 := by rw [Nat.cast_mul,sq]; gcongr
  have hb (i : ℕ) (hi' : i ∈ s) : ‖prefactor u₀ i t₀ b‖ ≤ K^2/(S*t₀) := by
    refine (coefficient h.control h.support h.upper (hi _ hi')).trans ?_
    have := (hs.bounds _ hi').1
    gcongr
  have hj' := (Nat.cast_le.mpr (mem_Icc.mp hj).2).trans (h.length.trans_eq h.height)
  refine (hs.cost hc h.hpos ht' h.control hte hb).trans ?_
  have hnn := hsc.target_pos
  refine (lift_le h.control (Nat.mul_pos he ht₀) het (by positivity) (by positivity)
    (show 0 ≤ x*(K^16*target T S e Δ R) by positivity) (fun l hl => ?_)).trans_eq ?_
  · have hh : X/r/l ≤ Y*Δ :=
      (div_le_self h.hpos.le (by exact_mod_cast hl)).trans_eq h.area
    exact hs.pairing_scaled h.allowance hx hw hsc hse
      (div_pos h.hpos (by positivity)) hh hz hj'
  · unfold target
    field_simp

end Setting


def amount (r e u a : ℕ) (X : ℝ) (N : ℕ) (f b : ℕ → ℂ) (Φ : 𝓢(ℝ,ℂ)) (c : Sign) :=
  term r e u a (shiftsBox (4*(X/r))) c (Icc 1 N) (mangoldtWeight f) (translate Φ 0 X) b

namespace Setting
variable (h : Setting T X Z Y K R P₀ P A Δ r N₀ I b f Φ)
    (bl : Block T K P₀ P r e u₀ a (shiftsBox (4*(X/r))) (translate Φ 0 X) I b)
include h bl

theorem single_factor (hd : (e:ℝ) ≤ Δ) (hs : Band s S a e) (hu : S ≤ P)
    (ht : t₀ ∈ initial P) (hi : ∀ i ∈ s, u₀*(i*t₀) ∈ I)
    (hz : R^2 ≤ S ∨ R^8 ≤ Δ) (c : Sign) :
    ‖∑ i ∈ s, amount r e u₀ a X N₀ f b Φ c i t₀‖ ≤ (1/t₀) * (4*K^22*T*Δ/R) := by
  have hh := h.control.pos
  have hh' := h.control.scale
  have hd' := h.dpos
  have hr := h.rpos
  have : NeZero a := ⟨bl.apos.ne'⟩
  obtain ⟨w,hw,hm,hp⟩ := h.shifts.edges h.xpos hh h.samples h.length c
  rcases s.eq_empty_or_nonempty with h₀|⟨i₀,hm₀⟩
  · rw [h₀,sum_empty,norm_zero]; positivity
  have ht' : Squarefree t₀ := (h.support.sqfree _ (hi _ hm₀)).squarefree_of_dvd
    (dvd_trans (dvd_mul_left _ _) (dvd_mul_left _ _))
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ Icc 1 N₀,
        costRow r e u₀ t₀ a j b (edge N₀ (line c f Φ X) j) (X/r) i := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i hi' => ?_)
      have : NeZero i := hs.pos ⟨i,hi'⟩
      exact cost_term _ _ _ _ _ _ _ _ _ _
    _ ≤ ∑ j ∈ Icc 1 N₀, w j * (1/t₀) * (K^21*T*Δ/R) := by
      rw [sum_comm]
      exact sum_le_sum fun j hj => h.single_edge bl hd hs hu ht ht' hi hz hj (hw j hj)
        (hp j hj) (compact_edge h.cutoff h.xpos h.length hj)
    _ ≤ 4*K * (1/t₀) * (K^21*T*Δ/R) := by rw [← sum_mul,← sum_mul]; gcongr
    _ = _ := by ring

theorem large_band (hd : (e:ℝ) ≤ Δ) (hs : Band s S a e) (hu : S ≤ P)
    (hz : R^2 ≤ S ∨ R^8 ≤ Δ) (c : Sign) :
    ‖∑ i ∈ s, ∑ t ∈ partners (slice I e u₀) P i,
      amount r e u₀ a X N₀ f b Φ c i t‖ ≤ 4*K^23*T*Δ/R := by
  have hh := h.control.pos
  have hh' := h.control.scale
  have hd' := h.dpos
  have hr := h.rpos
  let G := amount r e u₀ a X N₀ f b Φ c
  let U (t : ℕ) := s.filter fun i => i*t ∈ slice I e u₀
  have he : (∑ i ∈ s, ∑ t ∈ partners (slice I e u₀) P i, G i t) =
      ∑ t ∈ initial P, ∑ i ∈ U t, G i t := by simp only [U,partners,sum_filter]; rw [sum_comm]
  change ‖∑ i ∈ s, ∑ t ∈ partners (slice I e u₀) P i, G i t‖ ≤ _
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ t ∈ initial P, (1/t) * (4*K^22*T*Δ/R) := by
      refine sum_le_sum fun t ht => ?_
      have hv : Band (U t) S a e := ⟨hs.lower,hs.divides,
        fun i hi => hs.bounds i (mem_filter.mp hi).1,
        fun i hi => hs.conductor i (mem_filter.mp hi).1⟩
      exact h.single_factor bl hd hv hu ht
        (fun i hi => ((mem_slice bl.upos).mp (mem_filter.mp hi).2).2) hz c
    _ ≤ K*(4*K^22*T*Δ/R) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (h.control.harmonic _ (fun n hn => ⟨(within_initial P n hn).1,
          (within_initial P n hn).2.trans h.upper⟩)) (by positivity)
    _ = _ := by ring

end Setting

end Vaughan

end
end PrimeVariance
