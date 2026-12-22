module

public import ProofNotes.SliceData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Group all pairs by their true conductor before applying density -/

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

/-- Each factorization m = i a is determined by the divisor a. -/
theorem multiplicity (s t : Finset ℕ) {m : ℕ} (hm : 0 < m) :
    ((s ×ˢ t).filter fun r => r.2*r.1 = m).card ≤ m.divisors.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro r hr
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hr).2 ▸ dvd_mul_left _ _,hm.ne'⟩
  intro r hr w hw h
  have hr' := (mem_filter.mp hr).2
  have hw' := (mem_filter.mp hw).2
  change r.1 = w.1 at h
  refine Prod.ext h ?_
  have hp := Nat.pos_of_dvd_of_pos (show r.1 ∣ m from hr' ▸ dvd_mul_left _ _) hm
  exact Nat.eq_of_mul_eq_mul_right hp (by rw [hr', h, hw'])

theorem count_factors (hb : Bounds T K) {D : ℕ → ℝ} (hd : ∀ m, 0 ≤ D m)
    (ht : M ≤ T^2) {s t : Finset ℕ} (hw : ∀ a ∈ s, ∀ i ∈ t, i*a ∈ initial M) :
    ∑ a ∈ s, ∑ i ∈ t, D (i*a) ≤ K * ∑ m ∈ initial M, D m := by
  let g : ℕ × ℕ → ℕ := fun r => r.2*r.1
  have he (r) (hr : r ∈ s ×ˢ t) : g r ∈ initial M :=
    hw _ (mem_product.mp hr).1 _ (mem_product.mp hr).2
  rw [← sum_product' (f := fun a i => D (i*a)), ← sum_fiberwise_of_maps_to he, mul_sum]
  refine sum_le_sum fun m hm => ?_
  obtain ⟨hp,hM⟩ := within_initial _ _ hm
  have hv := (Nat.cast_le (α := ℝ) |>.mpr (multiplicity s t hp)).trans (hb.tau hp (hM.trans ht))
  refine le_trans (b := ∑ _ ∈ (s ×ˢ t).filter (fun r => g r = m), D m) ?_ ?_
  · exact (sum_congr rfl fun r hr => congrArg D (mem_filter.mp hr).2).le
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hv (hd m)

section

def Slices.atFactor (c : Slices X K) (P u : ℝ) (a : ℕ) :=
  ∑ i ∈ initial (2*P), c.energy u (i*a)

variable (c : Slices X K)

open Slices

theorem Slices.atFactor_nn (P u : ℝ) (a : ℕ) : 0 ≤ c.atFactor P u a :=
  sum_nonneg fun _ _ => c.energy_nn _ _

theorem Slices.one_block (h : Parameters X K P v τ z) (hs : InScale s A)
    (hu : Within s (2*X)) (ha : 1 ≤ A) :
    ∑ a ∈ s, c.atFactor P (τ+384*z) a/(a:ℝ)^2 ≤
      K^6 * (X^2 * allowance X v τ z/P) := by
  have ha' := zero_lt_one.trans_le ha
  have hp := h.ppos
  have hm := h.allowance_one
  rcases s.eq_empty_or_nonempty with rfl|hs'
  · rw [sum_empty]
    positivity
  have hb := hs.upper hu hs'
  have hex : 4*P*A ≤ (2*X)^2 := by
    nlinarith only [mul_le_mul h.half hb ha'.le h.pos.le]
  have hw (a : ℕ) (h₁ : a ∈ s) (i : ℕ) (hi : i ∈ initial (2*P)) :
      i*a ∈ initial (4*P*A) := by
    obtain ⟨hl,hr⟩ := within_initial _ i hi
    refine (mem_initial (by positivity) _).mpr ⟨mul_pos hl (hs a h₁).1,?_⟩
    rw [Nat.cast_mul]
    exact (mul_le_mul hr (hs a h₁).2.2 (by positivity) (by positivity)).trans_eq (by ring)
  refine le_trans (b := ∑ a ∈ s, c.atFactor P (τ+384*z) a/A^2) ?_ ?_
  · refine sum_le_sum fun a haa => div_le_div_of_nonneg_left (c.atFactor_nn _ _ _)
      (by positivity) (pow_le_pow_left₀ ha'.le (hs a haa).2.1 2)
  rw [← sum_div,div_le_iff₀ (by positivity : 0 < A^2)]
  exact (count_factors h.control (c.energy_nn _) hex hw).trans
    ((mul_le_mul_of_nonneg_left (c.energy_block h ha hb) h.kpos.le).trans_eq (by ring))

theorem Slices.all_blocks (h : Parameters X K P v τ z) :
    ∑ a ∈ initial (2*X), c.atFactor P (τ+384*z) a/(a:ℝ)^2 ≤
      K^8 * (X^2 * allowance X v τ z/P) := by
  have hw := within_initial (2*X)
  have hc : (depth (2*X):ℝ) ≤ K^2 := by
    linarith only [depth_le h.control.scale (by linarith [h.big] : 4 ≤ K) h.control.log]
  rw [← sum_fiberwise_of_maps_to (fun a ha => depth_index hw ha)]
  refine (sum_le_sum (g := fun _ => K^6 * (X^2 * allowance X v τ z/P))
    fun i _ => c.one_block h (dyad_range hw i) (dyad_within hw i)
      (one_le_pow₀ (by norm_num))).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  have hm := h.allowance_one
  have hp := h.ppos
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

end
end
end PrimeVariance.DensityProof
