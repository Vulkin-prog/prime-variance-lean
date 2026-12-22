module

public import ProofNotes.SliceSparse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From common majorants to a sparse and a dense vector -/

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

/-- A bound on the norm of the sum suffices. No phases of the individual
zero contributions are needed in the subsequent large sieve. -/
def takePart (x : ℂ) (A : ℝ) : ℂ :=
  if ‖x‖ ≤ A then x else ((A/‖x‖ : ℝ) : ℂ) * x

theorem takePart_bounds {x : ℂ} (ha : 0 ≤ A) (hb : 0 ≤ B) (h : ‖x‖ ≤ A+B) :
    ‖takePart x A‖ ≤ A ∧ ‖x - takePart x A‖ ≤ B := by
  unfold takePart
  split
  · simp only [sub_self,norm_zero]
    exact ⟨by assumption,hb⟩
  rename_i h₀
  have hp := ha.trans_lt (lt_of_not_ge h₀)
  have he : x - ((A/‖x‖ : ℝ) : ℂ) * x = ((1-A/‖x‖ : ℝ) : ℂ) * x := by
    push_cast
    ring
  have h₁ : 0 ≤ 1 - A/‖x‖ :=
    sub_nonneg.mpr ((div_le_one hp).mpr (lt_of_not_ge h₀).le)
  rw [he,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h₁,sub_mul,div_mul_cancel₀ _ hp.ne']
  constructor <;> linarith

def Split (T S K W : ℝ) (s : Finset ℕ) (a e j : ℕ) :=
  ∃ x y : ∀ i : ℕ, DC (i*a) → ℂ,
    (∀ i χ, twist (Icc 1 j) Λ χ = x i χ + y i χ) ∧
    (∑ i ∈ s, ∑ χ ∈ primitive (i*a), ‖x i χ‖) ≤ T*√S*e*√(e:ℝ)/K^40 ∧
    (∑ i ∈ s, ∑ χ ∈ primitive (i*a), ‖y i χ‖^2) ≤ K^332*T^2*W*e/S

section

variable (c : Slices X K)

open Slices

theorem Slices.dense (h : Parameters X K P v τ z) (hs : Band s S a e) (hu : S ≤ P)
    (he : 0 < e) (u : ℝ) :
    ∑ i ∈ s, c.energy u (i*a) ≤ K^332*(2*X)^2*c.weight P u e*e/S := by
  have hp := h.ppos
  have hx := h.pos
  have hS := zero_lt_one.trans_le hs.lower
  have h₀ : s ⊆ initial (2*P) := by
    intro i hi
    have hh := hs.bounds _ hi
    exact (mem_initial (by positivity) _).mpr
      ⟨Nat.cast_pos.mp (hS.trans_le hh.1),by linarith [hh.2]⟩
  let G := ∑ a ∈ e.divisors, c.atFactor P u a
  have hg : 0 ≤ G := sum_nonneg fun _ _ => c.atFactor_nn _ _ _
  have h₁ : (∑ i ∈ s, c.energy u (i*a)) ≤ c.atFactor P u a :=
    sum_le_sum_of_subset_of_nonneg h₀ fun _ _ _ => c.energy_nn _ _
  have h₂ : c.atFactor P u a ≤ G :=
    single_le_sum (f := c.atFactor P u) (fun _ _ => c.atFactor_nn _ _ _)
      (Nat.mem_divisors.mpr ⟨hs.divides,he.ne'⟩)
  have h₃ : P/(2*X)^2 * (G/e) ≤ c.weight P u e := le_add_of_nonneg_left zero_le_one
  refine (h₁.trans h₂).trans ((le_div_iff₀ hS).mpr ?_)
  calc
    G*S ≤ G*P := by gcongr
    _ = 1*(2*X)^2*(P/(2*X)^2 * (G/e))*e := by field_simp
    _ ≤ _ := by
      have hw : 0 ≤ c.weight P u e := zero_le_one.trans (c.weight_one hp.le _ _)
      gcongr
      exact one_le_pow₀ h.control.one

theorem Slices.split_prefix (h : Parameters X K P v τ z)
    (hs : Band s S a e) (hu : S ≤ P) (hS : X^((1:ℝ)/5) ≤ S)
    (he : 0 < e) (he' : (e:ℝ) ≤ 2*X) (hj : (j:ℝ) ≤ 2*X) :
    Split (2*X) S K (c.weight P (τ+384*z) e) s a e j := by
  let u := τ+384*z
  let Z := fun (i : ℕ) (χ : DC (i*a)) => twist (Icc 1 j) Λ χ
  let Y := fun (i : ℕ) (χ : DC (i*a)) => takePart (Z i χ) (c.small u (i*a) χ)
  have ha := Nat.pos_of_dvd_of_pos hs.divides he
  have hx := h.pos
  have hb (i : ℕ) (hi : i ∈ s) (χ : DC (i*a)) (hχ : χ ∈ primitive (i*a)) :
      ‖Y i χ‖ ≤ c.small u (i*a) χ ∧ ‖Z i χ-Y i χ‖ ≤ c.high u (i*a) χ := by
    refine takePart_bounds (c.small_nn _ _ _) (c.high_nn _ _ _) ?_
    rw [c.total]
    have hn := (zero_lt_one.trans_le hs.lower).trans_le (hs.bounds _ hi).1
    have h₁ := mul_pos (Nat.cast_pos.mp hn) ha
    have h₂ := hs.conductor i hi
    refine c.sharp (by omega) ?_ χ hχ hj
    rw [Nat.cast_mul]
    have hi' : (i:ℝ) ≤ X :=
      (hs.bounds _ hi).2.trans ((mul_le_mul_of_nonneg_left hu (by norm_num)).trans h.half)
    have ha' := (Nat.cast_le.mpr (Nat.le_of_dvd he hs.divides)).trans he'
    nlinarith only [mul_le_mul hi' ha' (by positivity) hx.le, sq_nonneg X]
  refine ⟨fun i χ => Z i χ - Y i χ,Y,fun _ _ => (sub_add_cancel _ _).symm,?_,?_⟩
  · exact (sum_le_sum fun i hi => sum_le_sum fun χ hχ => (hb i hi χ hχ).2).trans
      (c.sparse h hs hS hu ha he he')
  · exact (sum_le_sum fun i hi => sum_le_sum fun χ hχ =>
      pow_le_pow_left₀ (norm_nonneg _) (hb i hi χ hχ).1 2).trans (c.dense h hs hu he u)

end

end
end PrimeVariance.DensityProof
