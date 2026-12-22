module

public import ProofNotes.IntervalPrimitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pass from each large conductor to all characters -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.IntervalPair
@[expose] public section

open Mixed Vaughan Sift Height
open scoped Moebius SchwartzMap FourierTransform
variable {ι κ : Type*} {F : Finset ι} {G₀ : Finset κ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G V W₀ E Δ z x y u v δ ε θ ν : ℝ}
variable {q a d e i j k l m n p r t₀ u₀ h₀ J : ℕ} {s I : Finset ℕ}
variable {f b : ℕ → ℂ} {F₀ : ℝ → ℂ} {Φ W : 𝓢(ℝ,ℂ)} {c σ : Sign}
variable {ω : ι → ℕ → ℂ} {w : ι → ℝ} {a₁ a₂ a₃ : ι → ℂ}
variable {G₁ G₂ G₃ : List Factor} {p₁ p₂ p₃ : Factor}
variable {A₀ B₀ C₀ : ArithmeticFunction ℝ}
open Smooth Exc Translate
variable {χ : DC q} {t₁ o N₀ s₀ l₀ v₀ p₀ : ℕ} {k₀ : ℤ} {φ ψ : ℝ → ℂ}
variable {η ξ ρ α β γ : ℝ}
open MeasureTheory

/-- For d ≥ q/G, the upper endpoint shrinks by a factor at most G. -/
theorem end_reduction (hx : 0 < X) (hz : 0 < Z) (hg : 1 ≤ G)
    (hd : 0 < d) (hb : q/G ≤ d) :
    endpoint X Z q ≤ endpoint X Z d * G := by
  have hd' := Nat.cast_pos (α:=ℝ) |>.mpr hd
  have hg' := zero_lt_one.trans_le hg
  have hq := (div_le_iff₀ hg').mp hb
  unfold endpoint
  rw [← div_le_iff₀ hg']
  apply le_min <;> rw [div_le_iff₀ hg']
  · apply (min_le_left _ _).trans
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
    calc
      _ ≤ d*G^2*Z/X := by
        have := hq.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hg (by decide : 2 ≠ 0)) hd'.le)
        gcongr
      _ = _ := by ring
  · apply (min_le_right _ _).trans
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq (by positivity))
      (by positivity)).trans_eq (by ring)

/-- Both ends together cost at most twice the logarithm of q/d. -/
theorem conductor_drop (hx : 1 ≤ X) (hz : 0 < Z) (hzx : Z ≤ X) (hq : 0 < q)
    (hl : entry X Z * X^δ ≤ (q:ℝ)) (hd : 0 < d) (hb : q/X^γ ≤ d)
    (hγ₀ : 0 < γ) (hγ : γ ≤ δ/2) :
    entry X Z * X^(δ/2) ≤ (d:ℝ) ∧
      amount q X Z - 2*γ*Real.log X ≤ amount d X Z := by
  have hx' := zero_lt_one.trans_le hx
  have ht := (Real.rpow_pos_of_pos hx' _).trans_le (entry_lower hx' hz hzx)
  constructor
  · apply le_trans _ hb
    rw [le_div_iff₀ (by positivity),mul_assoc,← Real.rpow_add hx']
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
      ht.le).trans hl
  · have hq' := Nat.cast_pos (α:=ℝ) |>.mpr hq
    have hd' := Nat.cast_pos (α:=ℝ) |>.mpr hd
    have h₁ := endpoint_pos hx' hz hq'
    have h₂ := endpoint_pos hx' hz hd'
    have he := Real.log_le_log h₁ (end_reduction hx' hz (Real.one_le_rpow hx hγ₀.le) hd hb)
    have hh := Real.log_le_log (by positivity) hb
    rw [Real.log_div (by positivity) (by positivity),Real.log_rpow hx'] at hh
    rw [Real.log_mul h₂.ne' (by positivity),Real.log_rpow hx'] at he
    unfold amount width
    rw [Real.log_div h₁.ne' (by positivity),Real.log_div h₂.ne' (by positivity),
      Real.log_div hz.ne' hq'.ne',Real.log_div hz.ne' hd'.ne']
    linarith only [he,hh]

theorem extended_lift (hp : ShortPNT) (hf : BoundedVariationOn φ (Set.Icc 0 1))
    (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {Z : ℝ}, 0 < q →
      entry X Z * X^δ ≤ (q:ℝ) → (q:ℝ) ≤ Z → Z ≤ X →
      Z*(energyOn 1 φ*amount q X Z - ε * Real.log X) ≤
        liftedMass q (primeSum φ X Z 1) := by
  let E := energyOn 1 φ
  have hE : 0 ≤ E := energyOn_nonneg _ _
  obtain ⟨γ,κ,hγ,hγ',hγE,hκ,hκ₁,hκ₂⟩ := transfer_powers hd (by positivity : 0 < 3*ε/4) hE
  filter_upwards [extended_primitive hp hf (half_pos hd) (by positivity : 0 < ε/4),
    eventually_gt_atTop (1:ℝ),bounds_twice hκ,bounds_range hκ,
    (tendsto_rpow_atTop hκ).eventually (eventually_ge_atTop (radius φ 1)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((2*E + 4)/(ε/2)))]
    with X hm hx hb hb' hrad hlog q Z hq hl hqz hzx
  have h := extended_admissible hd hx.le hq hl hqz hzx
  have : NeZero q := ⟨hq.ne'⟩
  have hz := h.Zpos
  have hx' := h.Xpos
  have hu := Real.log_nonneg hx.le
  have hK : (X^κ)^3 ≤ X^γ := by
    rw [← Real.rpow_mul_natCast hx'.le]
    apply Real.rpow_le_rpow_of_exponent_le hx.le
    push_cast; linarith
  have hK' : (X^κ)^5 ≤ Z := by
    apply le_trans _ (h.sqrt_bound hd)
    rw [← Real.rpow_mul_natCast hx'.le,Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le hx.le
    push_cast; linarith
  let M := Z*(E*amount q X Z - ε/2*Real.log X)
  have hq' := (hqz.trans hzx).trans (show X ≤ 2*X by linarith)
  have hM : M ≤ Z*E*(X^κ) := by
    unfold M
    rw [mul_assoc Z E]
    apply mul_le_mul_of_nonneg_left _ hz.le
    exact (sub_le_self _ (by positivity)).trans (mul_le_mul_of_nonneg_left (h.width_le.trans hb'.log) hE)
  have g := short_grid ((show (1:ℝ) ≤ q by exact_mod_cast hq).trans hqz) hzx
  refine le_trans ?_ (transfer hb hq' g.within (a := sample φ X Z)
    (fun n hn => ((g.samples hf).sup n hn).trans hrad) (h.below_cutoff hx hγ) hK
    (by positivity) hM ?_)
  · have ht := (div_le_iff₀ (by positivity)).mp hlog
    unfold M E
    unfold E at ht
    linarith only [mul_le_mul_of_nonneg_left ht hz.le,hK']
  · intro d hd' hcut h4 σ
    have hd₀ := Nat.pos_of_mem_divisors hd'
    have hdz := (Nat.cast_le.mpr (Nat.le_of_dvd hq (Nat.dvd_of_mem_divisors hd'))).trans hqz
    obtain ⟨h₁,h₂⟩ := conductor_drop hx.le hz hzx hq hl hd₀ hcut (by linarith) (by linarith)
    apply le_trans _ (hm hd₀ h₁ hdz hzx h4 σ)
    apply mul_le_mul_of_nonneg_left _ hz.le
    have he' : 2*γ*E ≤ ε/4 := by linarith
    change E * _ - _ ≤ E * _ - _
    linarith only [mul_le_mul_of_nonneg_left h₂ hE,mul_le_mul_of_nonneg_right he' hu]

end
end PrimeVariance.IntervalPair
