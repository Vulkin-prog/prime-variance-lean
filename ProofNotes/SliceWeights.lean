module

public import ProofNotes.SliceFactors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two harmonic sums over the nested divisors a ∣ e ∣ d -/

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

/-- Reindex the divisors a of d by a and the complementary factor.
The omitted region has nonnegative weight. -/
theorem divisor_grid (ht : 0 ≤ T) (F : ℕ → ℕ → ℝ) (hf : ∀ a i, 0 ≤ F a i) :
    ∑ d ∈ initial T, ∑ a ∈ d.divisors, F a (d/a) ≤
      ∑ a ∈ initial T, ∑ i ∈ initial T, F a i := by
  let s := initial T ×ˢ initial T
  have he (r : ℕ × ℕ) (hr : r ∈ s) := mem_product.mp hr
  rw [← sum_product' _ _ F, sum_sigma' (σ := fun _ => ℕ) _ Nat.divisors
    (fun d a => F a (d/a))]
  refine le_trans (b := ∑ r ∈ s with r.1*r.2 ∈ initial T, F r.1 r.2) (le_of_eq ?_)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => hf _ _)
  refine sum_bij' (fun x _ => (x.2,x.1/x.2)) (fun r _ => ⟨r.1*r.2,r.1⟩) ?_ ?_ ?_ ?_
    (fun x _ => rfl)
  · rintro ⟨d,a⟩ h
    obtain ⟨hd,ha⟩ := mem_sigma.mp h
    obtain ⟨hl,hu⟩ := within_initial _ d hd
    have hh := Nat.dvd_of_mem_divisors ha
    have hl' := Nat.pos_of_mem_divisors ha
    have hs := Nat.le_of_dvd hl hh
    refine mem_filter.mpr ⟨mem_product.mpr ⟨(mem_initial ht _).mpr ⟨hl',?_⟩,
      (mem_initial ht _).mpr ⟨Nat.div_pos hs hl',?_⟩⟩,?_⟩
    · exact (Nat.cast_le.mpr hs).trans hu
    · exact (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans hu
    · simpa only [Nat.mul_div_cancel' hh] using hd
  · intro r hr
    have h := (mem_filter.mp hr).2
    exact mem_sigma.mpr ⟨h,Nat.mem_divisors.mpr
      ⟨dvd_mul_right _ _,(within_initial _ _ h).1.ne'⟩⟩
  · rintro ⟨d,a⟩ h
    have hh := Nat.dvd_of_mem_divisors (mem_sigma.mp h).2
    show (⟨a*(d/a),a⟩ : (Σ _ : ℕ, ℕ)) = ⟨d,a⟩
    rw [Nat.mul_div_cancel' hh]
  · rintro ⟨a,i⟩ h
    have ha := (within_initial _ a (he _ (mem_filter.mp h).1).1).1
    exact Prod.ext rfl (Nat.mul_div_cancel_left i ha)

theorem weighted_divisors (hb : Bounds T K) {G : ℕ → ℝ} (hg : ∀ a, 0 ≤ G a) (hk : 1 ≤ k) :
    ∑ d ∈ initial T, (∑ a ∈ d.divisors, G a)/(d:ℝ)^k ≤
      K * ∑ a ∈ initial T, G a/(a:ℝ)^k := by
  let F (a i : ℕ) := G a/(a:ℝ)^k * (1/(i:ℝ)^k)
  have hn (a i : ℕ) : 0 ≤ F a i := mul_nonneg (div_nonneg (hg a) (by positivity)) (by positivity)
  have ht := divisor_grid hb.Xpos.le F hn
  refine le_trans ?_ (ht.trans ?_)
  · refine (sum_congr rfl fun d _ => ?_).le
    rw [sum_div]
    refine sum_congr rfl fun a ha => ?_
    have he : (d:ℝ) = a * (↑(d/a) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)).symm
    unfold F
    rw [he,mul_pow]
    ring
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  unfold F
  rw [← mul_sum,mul_comm K]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (hb.harmonic _ (within_initial _)))
    (div_nonneg (hg _) (by positivity))
  refine sum_le_sum fun i hi => ?_
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast (within_initial _ i hi).1
  exact one_div_le_one_div_of_le (zero_lt_one.trans_le hi') (le_self_pow₀ hi' (by omega))

section

/-- This quantity will control every dense part with a dividing e and
every cutoff, leaving the sum over outer divisors until the last step. -/
def Slices.weight (c : Slices X K) (P u : ℝ) (e : ℕ) :=
  1 + P/(2*X)^2 * ((∑ a ∈ e.divisors, c.atFactor P u a)/e)

variable (c : Slices X K)

open Slices

theorem Slices.weight_one (hp : 0 ≤ P) (u : ℝ) (e : ℕ) : 1 ≤ c.weight P u e :=
  le_add_of_nonneg_right (mul_nonneg (by positivity)
    (div_nonneg (sum_nonneg fun _ _ => c.atFactor_nn _ _ _) (by positivity)))

theorem Slices.weight_single (h : Parameters X K P v τ z) :
    ∑ e ∈ initial (2*X), c.weight P (τ+384*z) e/e ≤
      K + K^9 * allowance X v τ z / 4 := by
  let G := c.atFactor P (τ+384*z)
  have he (e : ℕ) : c.weight P (τ+384*z) e / e =
      1/(e:ℝ) + P/(2*X)^2 * ((∑ a ∈ e.divisors, G a)/(e:ℝ)^2) := by
    unfold G weight
    ring
  simp_rw [he]
  rw [sum_add_distrib,← mul_sum]
  have hp := h.ppos
  have hx := h.pos
  have hK := h.kpos
  refine add_le_add (h.control.harmonic _ (within_initial _)) ?_
  exact (mul_le_mul_of_nonneg_left ((weighted_divisors h.control
    (c.atFactor_nn P (τ+384*z)) (by decide : 1 ≤ 2)).trans
      (mul_le_mul_of_nonneg_left (c.all_blocks h) hK.le)) (by positivity : 0 ≤ P/(2*X)^2)).trans_eq
        (by field_simp; ring)

theorem Slices.weight_sum (h : Parameters X K P v τ z) :
    ∑ d ∈ initial (2*X), (∑ e ∈ d.divisors, c.weight P (τ+384*z) e)/d ≤
      K^11 * allowance X v τ z := by
  have hm := h.allowance_one
  have hp := h.ppos
  have hk := h.kpos
  have h₀ : ∀ e, 0 ≤ c.weight P (τ+384*z) e :=
    fun e => zero_le_one.trans (c.weight_one hp.le _ _)
  have he := weighted_divisors h.control h₀ (le_refl 1)
  simp only [pow_one] at he
  refine he.trans ((mul_le_mul_of_nonneg_left (c.weight_single h) hk.le).trans ?_)
  have ha : K^2 ≤ K^10 * allowance X v τ z :=
    (pow_le_pow_right₀ h.control.one (by decide : 2 ≤ 10)).trans
      (le_mul_of_one_le_right (by positivity) hm)
  rw [pow_succ' K 10, mul_assoc]
  linarith only [ha,mul_le_mul_of_nonneg_right h.big
    (by positivity : 0 ≤ K^10 * allowance X v τ z), sq_nonneg K]

end
end
end PrimeVariance.DensityProof
