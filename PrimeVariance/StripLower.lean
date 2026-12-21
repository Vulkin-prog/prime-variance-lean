module

public import PrimeVariance.StripPrimitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Theorem 1.5 via the local prime number theorem -/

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

variable {γ : ℝ}

/-- The upper end of the band stays fixed as the modulus passes from q to d.
The loss in width is exactly log(q/d). -/
theorem shorter_conductor (hx : 1 ≤ X) (hz : 0 < Z) (hq : 0 < q)
    (hl : shortThreshold X Z * X^δ ≤ (q:ℝ)) (hd : 0 < d) (hb : q/X^γ ≤ d)
    (hγ : γ ≤ δ/2) :
    shortThreshold X Z * X^(δ/2) ≤ (d:ℝ) ∧
      Real.log (q / shortThreshold X Z) - γ*Real.log X ≤ Real.log (d / shortThreshold X Z) := by
  have hx' := zero_lt_one.trans_le hx
  have ht : 0 < shortThreshold X Z := (cubeThreshold_pos hx' hz).trans_le (le_max_right _ _)
  constructor
  · apply le_trans _ hb
    rw [le_div_iff₀ (by positivity),mul_assoc,← Real.rpow_add hx']
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
      ht.le).trans hl
  · have hh := Real.log_le_log (by positivity) hb
    rw [Real.log_div (by positivity) (by positivity),Real.log_rpow hx'] at hh
    rw [Real.log_div (by positivity) ht.ne',Real.log_div (by positivity) ht.ne']
    linarith

theorem ShortPNT.lift (hp : ShortPNT) (hf : BoundedVariationOn φ (Set.Icc 0 1))
    (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {Z : ℝ}, 0 < q →
      shortThreshold X Z * X^δ ≤ (q:ℝ) → (q:ℝ) ≤ Z → Z ≤ X →
      Z*(energyOn 1 φ*Real.log (q / shortThreshold X Z) - ε * Real.log X) ≤
        liftedMass q (primeSum φ X Z 1) := by
  let E := energyOn 1 φ
  have hE : 0 ≤ E := energyOn_nonneg _ _
  obtain ⟨γ,κ,hγ,hγ',hγE,hκ,hκ₁,hκ₂⟩ := transfer_powers hd he hE
  filter_upwards [hp.primitive hf (half_pos hd) (by positivity : 0 < ε/4),
    eventually_gt_atTop (1:ℝ),bounds_twice hκ,bounds_range hκ,
    (tendsto_rpow_atTop hκ).eventually (eventually_ge_atTop (radius φ 1)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((2*E + 4)/(ε/2)))]
    with X hm hx hb hb' hrad hlog q Z hq hl hqz hzx
  have h := strip_admissible hd hx.le hq hl hqz hzx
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
  let M := Z*(E*Real.log (q / shortThreshold X Z) - ε/2*Real.log X)
  have hq' := (hqz.trans hzx).trans (show X ≤ 2*X by linarith)
  have hM : M ≤ Z*E*(X^κ) := by
    unfold M
    rw [mul_assoc Z E,← strip_width hz q]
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
    obtain ⟨h₁,h₂⟩ := shorter_conductor hx.le hz hq hl hd₀ hcut (by linarith)
    apply le_trans _ (hm hd₀ h₁ hdz hzx h4 σ)
    apply mul_le_mul_of_nonneg_left _ hz.le
    have he' : γ*E ≤ ε/4 := by linarith
    change E * _ - _ ≤ E * _ - _
    linarith only [mul_le_mul_of_nonneg_left h₂ hE,mul_le_mul_of_nonneg_right he' hu]

/-- Every part of the proof except the ordinary short interval PNT is now
independent of any nonvanishing theorem on the critical strip. -/
theorem theorem_1_5_of_short_pnt (hp : ShortPNT) (hf : BoundedVariationOn φ (Set.Icc 0 1)) :
    ShortLower φ := by
  intro δ ε hd he
  filter_upwards [hp.lift hf hd he,hp.primitive hf hd he]
    with X hc hm Z q hq hl hqz hzx
  have heq : primeSum φ X Z 1 (q := q) = Mixed.D φ X Z :=
    funext fun _ => primeSum_one _ _ _ _
  rw [Dvariance_eq,← heq]
  exact ⟨hc (NeZero.pos q) hl hqz hzx,hm (NeZero.pos q) hl hqz hzx⟩



/-- A stronger global error bound also suffices to discharge the local input. -/
theorem short_pnt_of_mass (hh : ∀ᶠ X : ℝ in atTop, PrimeMass (2*X) (X^(3/5:ℝ))) :
    ShortPNT := by
  intro δ ε hd he
  filter_upwards [hh,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop (2/ε))] with X h hx ht Z hl hu
  have hx' := zero_lt_one.trans_le hx
  have hz : 0 < Z := lt_of_lt_of_le (by positivity) hl
  have hh' := Nat.floor_mono (show X ≤ X+Z by linarith)
  rw [interval,interval_diff _ hh']
  refine (norm_sub_le _ _).trans ((add_le_add
    (h _ ((Nat.floor_le (by positivity)).trans (by linarith)))
    (h _ ((Nat.floor_le hx'.le).trans (by linarith)))).trans ?_)
  rw [← two_mul]
  rw [Real.rpow_add hx'] at hl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl he.le)
  rw [mul_left_comm ε,mul_comm (X^(_ : ℝ))]
  have hh₁ := (div_le_iff₀ he).mp ht
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Height

end
end PrimeVariance
