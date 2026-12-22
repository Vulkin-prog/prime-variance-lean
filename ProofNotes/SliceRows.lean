module

public import ProofNotes.SliceBands
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pay the conductor weight only for the divisor being estimated -/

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

variable (rr : Grouped X Q d U₀)
include rr

omit rr L₀ pr hQ₀ in
theorem row_total {w : ℝ} (h : ∀ r ∈ U₀, ‖f r‖ ≤ 32*K^23*(2*X)*d/K^40) :
    (∑ r ∈ U₀, ‖f r‖) ≤ K^24*(2*X) * charge K w d U₀ := by
  have hx := ob.regime.Xpos
  have hk := ob.stage.control.pos
  have hK : 32*K^23 ≤ K^24 :=
    (mul_le_mul_of_nonneg_right (by linarith [ob.large] : 32 ≤ K)
      (by positivity : 0 ≤ K^23)).trans_eq (by ring)
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul,charge]
  calc
    _ = 32*K^23*(2*X) * (d*((U₀.card:ℝ)/K^40)) := by ring
    _ ≤ K^24*(2*X) * (d*((U₀.card:ℝ)/K^40)) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

omit pr hQ₀ in
theorem principal (he : e ∈ d.divisors) (hu : u₀ ∈ locals e) (ha : a ∈ e.divisors) (c : Sign) :
    (∑ r ∈ U₀, ‖subtotal r e u₀ a X P ⌊2*X⌋₊ I (sample F₀ 0 X) b Φ c
      ((initial P).filter fun i => i*a = 1)‖) ≤ K^24*(2*X) * charge K (ω e) d U₀ :=
  row_total ob fun _ hr =>
    (ob.row_setting rr hr).principal_bound (ob.row_block rr hr he hu ha) c

theorem single_band (he : e ∈ d.divisors) (hu : u₀ ∈ locals e) (ha : a ∈ e.divisors)
    (hs : Band s S a e) (hS : S ≤ P) (c : Sign) :
    (∑ r ∈ U₀, ‖subtotal r e u₀ a X P ⌊2*X⌋₊ I (sample F₀ 0 X) b Φ c s‖) ≤
      K^24*(2*X) * charge K (ω e) d U₀ := by
  rcases le_total (K^480*S^2) Q with hQ|hQ
  · have hd : (e:ℝ) ≤ d := Nat.cast_le.mpr (Nat.le_of_dvd rr.pos (Nat.dvd_of_mem_divisors he))
    exact row_total ob fun _ hr => (ob.row_setting rr hr).dyadic_bound
      (ob.row_block rr hr he hu ha) hd hs hS (ob.endpoint rr hr hQ) c
  have hu' := Nat.pos_of_ne_zero (mem_locals.mp hu).2.2.ne_zero
  have hx := ob.regime.Xpos
  have hk := ob.stage.control.pos
  have hK := pow_le_pow_right₀ ob.stage.control.one (by decide : 12 ≤ 24)
  refine (large_band L₀ pr hQ₀ ob rr.pos rr.le he hs hS hQ hu' rr.within rr.lower c).trans ?_
  rw [mul_assoc (K^12*(2*X))]
  have hp := price_nn K (ω e) e U₀
  exact mul_le_mul (mul_le_mul_of_nonneg_right hK (by positivity)) (price_le rr.pos he)
    (by positivity) (by positivity)

theorem all_bands (he : e ∈ d.divisors) (hu : u₀ ∈ locals e) (ha : a ∈ e.divisors) (c : Sign) :
    (∑ r ∈ U₀, ‖subtotal r e u₀ a X P ⌊2*X⌋₊ I (sample F₀ 0 X) b Φ c (initial P)‖) ≤
      K^26*(2*X) * charge K (ω e) d U₀ := by
  let F := (initial P).filter fun i => ¬ i*a = 1
  let G := fun r i => ∑ t ∈ partners (slice I e u₀) P i,
    amount r e u₀ a X ⌊2*X⌋₊ (sample F₀ 0 X) b Φ c i t
  let C := K^24*(2*X) * charge K (ω e) d U₀
  have ht := charge_nn K (ω e) d U₀
  have hx := ob.regime.Xpos
  have hk := ob.stage.control.pos
  have hc : 0 ≤ C := by unfold C; positivity
  have hp : Within F P := fun i hi => within_initial _ _ (mem_filter.mp hi).1
  have hh : Within F (2*X) := fun i hi => ⟨(hp i hi).1,(hp i hi).2.trans ob.upper⟩
  have hb (j : ℕ) : ∑ r ∈ U₀, ‖∑ i ∈ dyad F j, G r i‖ ≤ C := by
    rcases (dyad F j).eq_empty_or_nonempty with h₀|h₀
    · simpa only [h₀,sum_empty,norm_zero,sum_const_zero] using hc
    have hi := dyad_range hp j
    have hu' := hi.upper (dyad_within hp j) h₀
    have hs : Band (dyad F j) (2^j) a e := ⟨one_le_pow₀ (by norm_num),
      Nat.dvd_of_mem_divisors ha,fun i h => (hi i h).2,
      fun i h => (mem_filter.mp (mem_filter.mp h).1).2⟩
    exact single_band L₀ pr hQ₀ ob rr he hu ha hs hu' c
  have hnon : ∑ r ∈ U₀, ‖∑ i ∈ F, G r i‖ ≤ (depth (2*X):ℝ)*C := by
    refine le_trans (b := ∑ _ ∈ Finset.range (depth (2*X)), C) ?_
      (by rw [sum_const,card_range,nsmul_eq_mul])
    exact row_triangle (fun r _ =>
      (sum_fiberwise_of_maps_to (fun i hi => depth_index hh hi) (G r)).symm) (fun j _ => hb j)
  have hv := depth_le ob.stage.control.scale (by linarith [ob.large] : 4 ≤ K) ob.stage.control.log
  have hc' : C + (depth (2*X):ℝ)*C ≤ K^26*(2*X) * charge K (ω e) d U₀ := by
    rw [add_comm,← add_one_mul]
    exact (mul_le_mul_of_nonneg_right hv hc).trans_eq (by unfold C; ring)
  refine le_trans ?_ ((add_le_add (principal L₀ ob rr he hu ha c) hnon).trans hc')
  rw [← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  change ‖∑ i ∈ initial P, G r i‖ ≤ _
  rw [← sum_filter_add_sum_filter_not (s := initial P) (fun i => i*a = 1)]
  exact norm_add_le _ _

theorem absolute_rows (he : e ∈ d.divisors) (c : Sign) :
    (∑ r ∈ U₀, ‖expandCells r e (shiftsBox (4*(X/r))) c (initial (2*X))
        (mangoldtWeight (sample F₀ 0 X)) (translate Φ 0 X) I b‖) ≤
      K^28*(2*X) * charge K (ω e) d U₀ := by
  have he' := Nat.pos_of_mem_divisors he
  have : NeZero e := ⟨he'.ne'⟩
  have heu := ob.stage.control.small he' (ob.ele rr.pos rr.le he)
  have hl : ((locals e).card : ℝ) ≤ K :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans heu
  have hK := ob.stage.control.pos
  have hx := ob.regime.Xpos
  have ht := charge_nn K (ω e) d U₀
  refine le_trans (b := ∑ _ ∈ locals e, ∑ _ ∈ e.divisors,
      K^26*(2*X) * charge K (ω e) d U₀) ?_ ?_
  · refine row_triangle (fun r _ => expanded r _ c _ _ _ ob.support) fun u hu => ?_
    exact row_triangle (fun _ _ => rfl) (fun _ ha => all_bands L₀ pr hQ₀ ob rr he hu ha c)
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hl heu (by positivity) hK.le)
    (by positivity)).trans_eq (by ring)
omit rr in
theorem large_count (hd : d ∈ initial (2*Q)) (he : e ∈ d.divisors) (c : Sign) :
    ((largeRows X K Q I b F₀ Φ c d e).card:ℝ) ≤ K^906 * ω e * (1/d) := by
  obtain ⟨hd',hdQ⟩ := within_initial _ _ hd
  have rr : Grouped X Q d (largeRows X K Q I b F₀ Φ c d e) := ⟨hd',hdQ,
    fun r hr => within_initial _ r (mem_filter.mp hr).1,fun _ hr => (mem_filter.mp hr).2.1,
    fun _ hr => (mem_filter.mp hr).2.2.1⟩
  apply charge_count ob.large (zero_le_one.trans (L₀.weight_one pr.ppos.le _ e)) ob.regime.Xpos hd'
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (absolute_rows L₀ pr hQ₀ ob rr he c)
  exact sum_le_sum fun _ hr => (mem_filter.mp hr).2.2.2.le
end
end PrimeVariance.DensityProof
