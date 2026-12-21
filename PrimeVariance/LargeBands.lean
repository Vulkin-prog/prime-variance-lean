module

public import PrimeVariance.MovingSum
public import PrimeVariance.DirectStage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Arithmetic weights in a large conductor band -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Sift

open Mixed Exc
open scoped Real SchwartzMap FourierTransform Topology

variable {ι : Type*} {F : Finset ι} {s t u v I : Finset ℕ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G V δ ε η ξ θ β a₀ b₀ x y z : ℝ}
variable {d q r e a n m j k p i l o : ℕ} {χ : DC q} {σ c : Sign}
variable {f g b : ℕ → ℂ} {ω : ι → ℕ → ℂ} {w : ι → ℝ} {J : ι → ℕ → ℕ → ℂ}
variable {W Φ : 𝓢(ℝ, ℂ)}
variable {A₀ B₀ : ArithmeticFunction ℝ}
variable {E Δ : ℝ}
variable {v₁ τ ρ ν ℓ₀ α : ℝ} {Λ₀ : ℕ → ℝ} {w₁ w₂ : ι → ℂ}
variable {W₀ : ℝ} {a₁ a₂ a₃ : ι → ℂ} {κ : Type*} {G₀ : Finset κ}

open Vaughan
variable {C₀ D₀ : ArithmeticFunction ℝ}
variable {N₀ u₀ t₀ s₀ h₀ l₀ : ℕ} {U₀ : Finset ℕ} {Q : ℝ} {F₀ : ℝ → ℂ}
variable {z₀ z₁ z₂ : ∀ i : ℕ, DC (i*a) → ℂ}

structure Setup (X P₀ P Q A K W : ℝ) (I : Finset ℕ) (b : ℕ → ℂ) (F : ℝ → ℂ)
    (Φ : 𝓢(ℝ,ℂ)) : Prop where
  stage : Stage X A K 2 F Φ
  smooth : ∃ C, SmoothSize Φ C ∧ 4*Mixed.radius F 2*C ≤ K
  large : 128 ≤ K
  regime : Regime X (K^40) Q P₀ P
  support : Support I b P₀ P K
  quality : Quality (2*X) P K W

open Translate

namespace Setup
variable (ob : Setup X P₀ P Q A K W₀ I b F₀ Φ)
include ob

theorem upper : P ≤ 2*X :=
  ob.regime.Ple.trans (ob.regime.stop.trans (by linarith [ob.regime.height]))

theorem moving (hd : 0 < d) (hdQ : (d:ℝ) ≤ 2*Q) (he : e ∈ d.divisors)
    (hs : Band s S a e) (hS : S ≤ P) (hQ : Q ≤ K^480*S^2) (ht : t₀ ∈ initial P)
    (hx : ∀ i ∈ s, u₀*(i*t₀) ∈ I) (hh : h₀ ∈ (e*t₀).divisors) (c p : Sign) :
    Moving (2*X) K P S W₀ A (factorLength Q d) (stepLength X Q d)
      s a e t₀ h₀ (entry a u₀ t₀ b c p) := by
  obtain ⟨ht',htP⟩ := within_initial _ _ ht
  have he' := Nat.pos_of_mem_divisors he
  have ha := Nat.pos_of_dvd_of_pos hs.divides he'
  have heX := (Nat.cast_le (α := ℝ) |>.mpr (Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors he))).trans
    (hdQ.trans (mul_le_mul_of_nonneg_left ob.regime.stop (by norm_num)))
  refine ⟨ob.quality,hs,hS,ob.large,ob.upper,ob.stage.control,ob.stage.allowance,
    factor_one hd hdQ,ob.regime.step_one hd,?_,ha,he',heX,ht',htP.trans ob.upper,
    Nat.dvd_of_mem_divisors hh,?_⟩
  · have := ob.regime.start
    refine (div_le_self (by positivity : 0 ≤ 2*Q)
      (by exact_mod_cast hd : (1:ℝ) ≤ d)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hQ (by norm_num)
  intro i hi χ _
  have hS' := zero_lt_one.trans_le hs.lower
  have hi' : 0 < i := Nat.cast_pos.mp (hS'.trans_le (hs.bounds i hi).1)
  have : NeZero (i*a) := ⟨(Nat.mul_pos hi' ha).ne'⟩
  refine (entry_norm ob.stage.control ob.support ob.upper (hx i hi) χ c p).trans ?_
  gcongr
  exact (hs.bounds i hi).1


theorem ele (hd : 0 < d) (hdQ : (d:ℝ) ≤ 2*Q) (he : e ∈ d.divisors) : (e:ℝ) ≤ 2*X :=
  (Nat.cast_le.mpr (Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors he))).trans
    (hdQ.trans (mul_le_mul_of_nonneg_left ob.regime.stop (by norm_num)))

theorem one_factor (hd : 0 < d) (hdQ : (d:ℝ) ≤ 2*Q) (he : e ∈ d.divisors)
    (hs : Band s S a e) (hS : S ≤ P) (hQ : Q ≤ K^480*S^2) (ht : t₀ ∈ initial P)
    (hx : ∀ i ∈ s, u₀*(i*t₀) ∈ I) (hu : Within U₀ (factorLength Q d)) (c p : Sign) :
    (∑ r ∈ U₀, ‖∑ i ∈ s, Mixed.term r e u₀ a (Exc.side p (stepLength X Q d)) c
        (Icc 1 ⌊2*X⌋₊) (mangoldtWeight (sample F₀ 0 X)) (translate Φ 0 X) b i t₀‖) ≤
      1/(t₀:ℝ) * (K^10*(2*X)*√e * penalty K W₀ U₀) := by
  obtain ⟨ht',htP⟩ := within_initial _ _ ht
  have he' := Nat.pos_of_mem_divisors he
  have heX := ob.ele hd hdQ he
  have hK := ob.stage.control.pos
  have hX := ob.regime.Xpos
  have hp := penalty_nonneg K W₀ U₀
  rcases s.eq_empty_or_nonempty with h₀|⟨i,hi⟩
  · simp only [h₀,sum_empty,norm_zero,sum_const_zero]
    positivity
  have ht'' : Squarefree t₀ := (ob.support.sqfree _ (hx i hi)).squarefree_of_dvd
    ((dvd_mul_left _ _).trans (dvd_mul_left _ _))
  have hc := ob.stage.control.tau (Nat.mul_pos he' ht') (by
    rw [Nat.cast_mul,sq]
    exact mul_le_mul heX (htP.trans ob.upper) (by positivity) (by positivity))
  have hα : |sideScale p X| * factorLength Q d * stepLength X Q d ≤ 8 := by
    rw [side_abs _ hX,one_div,mul_assoc,inv_mul_le_iff₀ hX,mul_comm X 8,ob.regime.rect hd]
  let B := K/e * (K^8*(2*X)*e*√e/t₀ * penalty K W₀ U₀)
  have hB : 0 ≤ B := by unfold B; positivity
  have hh : ∑ _h ∈ (e*t₀).divisors, B ≤
      1/(t₀:ℝ) * (K^10*(2*X)*√e * penalty K W₀ U₀) := by
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hc hB).trans_eq ?_
    unfold B
    field_simp
  obtain ⟨C,hΦ,hc'⟩ := ob.smooth
  have hf := ob.stage.grid.samples ob.stage.bv
  rw [Nat.floor_zero,zero_add] at hf
  refine le_trans ?_ hh
  refine row_triangle (fun _ _ => term_packet he' ht' _ _ _ _ _ _ _ _ _ _ _ _) ?_
  intro h hm
  have hm' := ob.moving hd hdQ he hs hS hQ ht hx hm c p
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hm'.smooth_packet hΦ c hX hf ob.stage.indices rfl hc' hu hα) (by positivity : 0 ≤ K/e))
  rw [mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (residue_le ob.stage.control he' heX ht'' h r) (norm_nonneg _)


theorem band_side (hd : 0 < d) (hdQ : (d:ℝ) ≤ 2*Q) (he : e ∈ d.divisors)
    (hs : Band s S a e) (hS : S ≤ P) (hQ : Q ≤ K^480*S^2) (hu' : 0 < u₀)
    (hu : Within U₀ (factorLength Q d)) (c p : Sign) :
    (∑ r ∈ U₀, ‖∑ i ∈ s, ∑ t ∈ partners (slice I e u₀) P i,
      Mixed.term r e u₀ a (Exc.side p (stepLength X Q d)) c
        (Icc 1 ⌊2*X⌋₊) (mangoldtWeight (sample F₀ 0 X)) (translate Φ 0 X) b i t‖) ≤
      K^11*(2*X)*√e * penalty K W₀ U₀ := by
  let G := fun t => s.filter fun i => i*t ∈ slice I e u₀
  have hc : Within (initial P) (2*X) := fun i hi =>
    ⟨(within_initial _ _ hi).1,(within_initial _ _ hi).2.trans ob.upper⟩
  have hK := ob.stage.control.pos
  have hX := ob.regime.Xpos
  have hp := penalty_nonneg K W₀ U₀
  have hg (t : ℕ) : Band (G t) S a e := ⟨hs.lower,hs.divides,
    fun i hi => hs.bounds i (mem_filter.mp hi).1,fun i hi => hs.conductor i (mem_filter.mp hi).1⟩
  have hx (t : ℕ) (i : ℕ) (hi : i ∈ G t) := ((mem_slice hu').mp (mem_filter.mp hi).2).2
  have h₀ := fun t ht => ob.one_factor hd hdQ he (hg t) hS hQ ht (hx t) hu c p
  refine le_trans (row_triangle (fun r _ => ?_) h₀) ?_
  · simp only [partners,G,sum_filter]
    rw [sum_comm]
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (ob.stage.control.harmonic _ hc) (by positivity)).trans_eq
    (by ring)

end Setup

end Sift


end
end PrimeVariance
