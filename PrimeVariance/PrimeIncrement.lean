module

public import PrimeVariance.StripLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From unweighted prime counts to logarithmic prime sums -/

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

/-- The actual prime count on the half-open real interval. -/
def primeIncrement (x y : ℝ) :=
  (Nat.primeCounting ⌊x+y⌋₊:ℝ) - Nat.primeCounting ⌊x⌋₊

/-- Weighting by a logarithm costs at most y/x per prime. -/
theorem prime_log_weight (hx : 0 < x) (hy : 0 ≤ y) :
    0 ≤ Chebyshev.theta (x+y) - Chebyshev.theta x - primeIncrement x y * Real.log x ∧
    Chebyshev.theta (x+y) - Chebyshev.theta x - primeIncrement x y * Real.log x ≤
      primeIncrement x y * (y/x) := by
  let F := (Nat.primesLE ⌊x+y⌋₊) \ (Nat.primesLE ⌊x⌋₊)
  have he := Nat.primesLE_mono (Nat.floor_mono (show x ≤ x+y by linarith))
  have hc : primeIncrement x y = F.card := by
    unfold F primeIncrement
    rw [card_sdiff_of_subset he,Nat.cast_sub (card_le_card he),Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting]
  have hs : Chebyshev.theta (x+y) - Chebyshev.theta x = ∑ n ∈ F, Real.log n := by
    rw [Chebyshev.theta_eq_sum_primesLE,Chebyshev.theta_eq_sum_primesLE,sub_eq_iff_eq_add]
    exact (sum_sdiff he).symm
  have hb (n : ℕ) (hn : n ∈ F) : x < (n:ℝ) ∧ (n:ℝ) ≤ x+y := by
    obtain ⟨hl,hu⟩ := mem_sdiff.mp hn
    obtain ⟨hi,hp⟩ := Nat.mem_primesLE.mp hl
    have hh : ⌊x⌋₊ < n := lt_of_not_ge fun hh => hu (Nat.mem_primesLE.mpr ⟨hh,hp⟩)
    exact ⟨Nat.lt_of_floor_lt hh,(Nat.cast_le.mpr hi).trans (Nat.floor_le (by positivity))⟩
  rw [hc,hs,← nsmul_eq_mul,← sum_const,← sum_sub_distrib,← nsmul_eq_mul,← sum_const]
  constructor
  · exact sum_nonneg fun n hn => sub_nonneg.mpr (Real.log_le_log hx (hb _ hn).1.le)
  · refine sum_le_sum fun n hn => ?_
    have hn' := hx.trans (hb _ hn).1
    rw [← Real.log_div hn'.ne' hx.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hn' hx)).trans ?_
    rw [div_sub_one hx.ne',div_le_div_iff_of_pos_right hx]
    linarith [(hb n hn).2]

theorem gm_loss (hc : 0 < C) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, C * (Real.log X * Real.exp (-(Real.log X)^(1/4:ℝ))) ≤ ε := by
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp Real.tendsto_log_atTop)
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually (gt_mem_nhds (by positivity : 0 < ε/C))]
    with X hx hX
  rw [mul_comm,← le_div_iff₀ hc]
  simp only [Function.comp_apply,← Real.rpow_mul_natCast (Real.log_nonneg hx),
    show (1/4:ℝ)*↑(4:ℕ) = 1 by norm_num,Real.rpow_one] at hX
  exact hX.le

/-- The assertion used from Guth and Maynard, arXiv:2405.20552v2,
Corollary 1.3. We write the implied constant before x and y. -/
def PrimeCountGM : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {y : ℝ},
    x^(17/30+δ:ℝ) ≤ y → y ≤ x^(99/100:ℝ) →
      |primeIncrement x y - y / Real.log x| ≤ C * y * Real.exp (-(Real.log x)^(1/4:ℝ))

theorem PrimeCountGM.weight (h : PrimeCountGM) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ {y : ℝ}, x^(7/12:ℝ) ≤ y → y ≤ x^(99/100:ℝ) →
      |Chebyshev.theta (x+y) - Chebyshev.theta x - y| ≤ ε*y := by
  obtain ⟨C,hC,hc⟩ := h (1/60) (by norm_num)
  let η := min (ε/3) 1
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [hc,gm_loss hC hη,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1/η))]
    with x h₁ h₂ hx h₃ y hl hu
  have hx' := zero_lt_one.trans hx
  have hlog := Real.log_pos hx
  have hy := (show 0 < x^(7/12:ℝ) by positivity).trans_le hl
  have h₀ := h₁ (by rwa [show (17/30+1/60:ℝ) = 7/12 by norm_num]) hu
  have hb : |primeIncrement x y * Real.log x - y| ≤ η*y := by
    have hh := mul_le_mul_of_nonneg_right h₀ hlog.le
    rw [← abs_of_pos hlog,← abs_mul,sub_mul,abs_of_pos hlog,div_mul_cancel₀ _ hlog.ne'] at hh
    exact hh.trans (by linarith only [mul_le_mul_of_nonneg_right h₂ hy.le])
  have hyx := hu.trans (Real.rpow_le_self_of_one_le hx.le (by norm_num))
  have h₄ := (div_le_iff₀ hη).mp h₃
  have hη' : η ≤ 1 := min_le_right _ _
  have hη'' : η ≤ ε/3 := min_le_left _ _
  have hπ : primeIncrement x y ≤ 2*η*y := by
    apply le_of_mul_le_mul_right _ hlog
    linarith only [(abs_le.mp hb).2,mul_le_mul_of_nonneg_right h₄ hy.le,
      mul_le_mul_of_nonneg_right hη' hy.le]
  obtain ⟨h₅,h₆⟩ := prime_log_weight hx' hy.le
  have h₇ := mul_le_mul hπ ((div_le_one hx').mpr hyx) (by positivity) (by positivity)
  rw [abs_le] at hb ⊢
  constructor <;> linarith only [hb.1,hb.2,h₅,h₆,h₇,mul_le_mul_of_nonneg_right hη'' hy.le,
    mul_pos hη hy]

end Height


end
end PrimeVariance
