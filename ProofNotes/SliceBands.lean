module

public import ProofNotes.SliceColumns
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniformity in the arithmetic factor and in the two translations -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.DensityProof
@[expose] public section

open Mixed Exc Vaughan Sift
open scoped Moebius SchwartzMap FourierTransform
variable {X Q K S T A B D M R W₀ P P₀ L H z x y u v τ β η δ ε θ ν : ℝ}
variable {s I U : Finset ℕ} {a d e i j k l m n q r t₀ u₀ h₀ : ℕ}
variable {f b : ℕ → ℂ} {F₀ : ℝ → ℂ} {Φ : 𝓢(ℝ,ℂ)}
variable {C W α : ℝ} {U₀ : Finset ℕ} {N₀ : ℕ} {c : Sign}
variable {z₀ : ∀ i : ℕ, DC (i*a) → ℂ}
open Translate

variable (L₀ : Slices X K) (pr : Parameters X K P v τ z)
variable (hQ₀ : √X ≤ Q) (ob : Setup X P₀ P Q A K W₀ I b F₀ Φ)
include L₀ pr hQ₀ ob

local notation "ω" => L₀.weight P (τ+384*z)

theorem one_factor (hd : 0 < d) (hdQ : (d:ℝ) ≤ 2*Q) (he : e ∈ d.divisors)
    (hs : Band s S a e) (hS : S ≤ P) (hQ : Q ≤ K^480*S^2) (ht : t₀ ∈ initial P)
    (hx : ∀ i ∈ s, u₀*(i*t₀) ∈ I) (hu : Within U₀ (factorLength Q d)) (c p : Sign) :
    (∑ r ∈ U₀, ‖∑ i ∈ s, Mixed.term r e u₀ a (Exc.side p (stepLength X Q d)) c
        (Icc 1 ⌊2*X⌋₊) (mangoldtWeight (sample F₀ 0 X)) (translate Φ 0 X) b i t₀‖) ≤
      1/(t₀:ℝ) * (K^10*(2*X)*√e * price K (ω e) e U₀) := by
  obtain ⟨ht',htP⟩ := within_initial _ _ ht
  have he' := Nat.pos_of_mem_divisors he
  have heX := ob.ele hd hdQ he
  have hK := ob.stage.control.pos
  have hX := ob.regime.Xpos
  have hp := price_nn K (ω e) e U₀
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
  let B := K/e * (K^8*(2*X)*e*√e/t₀ * price K (ω e) e U₀)
  have hB : 0 ≤ B := by unfold B; positivity
  have hh : ∑ _h ∈ (e*t₀).divisors, B ≤
      1/(t₀:ℝ) * (K^10*(2*X)*√e * price K (ω e) e U₀) := by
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
  have hs₀ := pr.large_band hQ₀ (zero_le_one.trans hs.lower) hQ
  have hw : 0 ≤ ω e := zero_le_one.trans (L₀.weight_one pr.ppos.le _ _)
  have hc₀ : ∀ {j : ℕ}, (j:ℝ) ≤ 2*X → Split (2*X) S K (ω e) s a e j :=
    fun hj => L₀.split_prefix pr hs hS hs₀ he' heX hj
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (smooth_packet hm' hw hc₀ hΦ c hX hf ob.stage.indices rfl hc' hu hα) (by positivity : 0 ≤ K/e))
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
      K^11*(2*X)*√e * price K (ω e) e U₀ := by
  let G := fun t => s.filter fun i => i*t ∈ slice I e u₀
  have hc : Within (initial P) (2*X) := fun i hi =>
    ⟨(within_initial _ _ hi).1,(within_initial _ _ hi).2.trans ob.upper⟩
  have hK := ob.stage.control.pos
  have hX := ob.regime.Xpos
  have hp := price_nn K (ω e) e U₀
  have hg (t : ℕ) : Band (G t) S a e := ⟨hs.lower,hs.divides,
    fun i hi => hs.bounds i (mem_filter.mp hi).1,fun i hi => hs.conductor i (mem_filter.mp hi).1⟩
  have hx (t : ℕ) (i : ℕ) (hi : i ∈ G t) := ((mem_slice hu').mp (mem_filter.mp hi).2).2
  have h₀ := fun t ht => one_factor L₀ pr hQ₀ ob hd hdQ he (hg t) hS hQ ht (hx t) hu c p
  refine le_trans (row_triangle (fun r _ => ?_) h₀) ?_
  · simp only [partners,G,sum_filter]
    rw [sum_comm]
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (ob.stage.control.harmonic _ hc) (by positivity)).trans_eq
    (by ring)

theorem large_band (hd : 0 < d) (hdQ : (d:ℝ) ≤ 2*Q) (he : e ∈ d.divisors)
    (hs : Band s S a e) (hS : S ≤ P) (hQ : Q ≤ K^480*S^2) (hu' : 0 < u₀)
    (hu : Within U₀ (factorLength Q d)) (hq : ∀ r ∈ U₀, Q ≤ (d:ℝ)*r) (c : Sign) :
    (∑ r ∈ U₀, ‖subtotal r e u₀ a X P ⌊2*X⌋₊ I (sample F₀ 0 X) b Φ c s‖) ≤
      K^12*(2*X)*√e * price K (ω e) e U₀ := by
  let G := fun (p : Sign) (r : ℕ) => ∑ i ∈ s, ∑ t ∈ partners (slice I e u₀) P i,
      Mixed.term r e u₀ a (Exc.side p (stepLength X Q d)) c
        (Icc 1 ⌊2*X⌋₊) (mangoldtWeight (sample F₀ 0 X)) (translate Φ 0 X) b i t
  have hK := ob.stage.control.pos
  have hX := ob.regime.Xpos
  have hp := price_nn K (ω e) e U₀
  refine le_trans (b := ∑ r ∈ U₀, (‖G .even r‖ + ‖G .odd r‖)) ?_ ?_
  · refine sum_le_sum fun r hr => le_trans ?_ (norm_add_le _ _)
    have h := ob.common_window hd (hu _ hr).1 (hq _ hr) c
    simp only [subtotal,h,G,Mixed.term,cells,shiftsBox,sum_union (sides_disjoint _),
      mul_add,sum_add_distrib,le_refl]
  rw [sum_add_distrib]
  refine (add_le_add (band_side L₀ pr hQ₀ ob hd hdQ he hs hS hQ hu' hu c .even)
    (band_side L₀ pr hQ₀ ob hd hdQ he hs hS hQ hu' hu c .odd)).trans ?_
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right (by linarith [ob.large] : 2 ≤ K)
    (by positivity)).trans_eq (by ring)
end
end PrimeVariance.DensityProof
