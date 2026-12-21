module

public import PrimeVariance.PrimeIncrement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform subdivision for long intervals in the last step of Section 11 -/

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

/-- If an estimate with an error proportional to length holds for all
intervals of lengths in [L,2L] inside [X,2X], it extends to every longer
interval by bisection. All intermediate origins are allowed to move. -/
theorem subdivision {F : ℝ → ℝ} (hl : 0 < L)
    (h : ∀ {x y : ℝ}, X ≤ x → x+y ≤ 2*X → L ≤ y → y ≤ 2*L →
      |F (x+y)-F x-y| ≤ ε*y) (hx : X ≤ x) (hb : x+y ≤ 2*X) (hy : L ≤ y) :
    |F (x+y)-F x-y| ≤ ε*y := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (y/L) (by norm_num : (1:ℝ) < 2)
  have hu := ((div_lt_iff₀ hl).mp hn).le
  clear hn
  induction n generalizing x y with
  | zero =>
    rw [pow_zero,one_mul] at hu
    exact h hx hb hy (by linarith)
  | succ n ih =>
    rcases le_or_gt y (2*L) with h₁ | h₁
    · exact h hx hb hy h₁
    rw [pow_succ] at hu
    have hu' : y/2 ≤ 2^n*L := by linarith
    have ha := ih hx (by linarith : x+y/2 ≤ 2*X) (by linarith) hu'
    have hb' := ih (by linarith : X ≤ x+y/2) (by linarith : x+y/2+y/2 ≤ 2*X)
      (by linarith) hu'
    rw [show x+y/2+y/2 = x+y by ring] at hb'
    rw [abs_le] at ha hb' ⊢
    constructor <;> linarith

theorem scale_room {a b C : ℝ} (h : a < b) :
    ∀ᶠ X : ℝ in atTop, C * X^a ≤ X^b := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr h)).eventually (eventually_ge_atTop C)] with X hx hX
  rw [Real.rpow_sub hx] at hX
  exact (le_div_iff₀ (by positivity)).mp hX

theorem PrimeCountGM.theta (h : PrimeCountGM) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {Z : ℝ}, X^(3/5:ℝ) ≤ Z → Z ≤ X →
      |Chebyshev.theta (X+Z) - Chebyshev.theta X - Z| ≤ ε*Z := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.weight he)
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (0:ℝ),
    scale_room (C := (2:ℝ)^(7/12:ℝ)) (by norm_num : (7/12:ℝ) < 3/5),
    scale_room (C := 2) (by norm_num : (3/5:ℝ) < 99/100)] with X hX hx hl hu Z h₁ h₂
  refine subdivision (F:=Chebyshev.theta) (by positivity : 0 < X^(3/5:ℝ)) ?_
    (le_rfl : X ≤ X) (by linarith) h₁
  intro x y hv hb hy hy'
  have hy₀ := (show 0 < X^(3/5:ℝ) by positivity).trans_le hy
  have hx' := hx.trans_le hv
  apply hN x (hX.trans hv)
  · rw [← Real.mul_rpow (by norm_num) hx.le] at hl
    exact (Real.rpow_le_rpow hx'.le (by linarith : x ≤ 2*X) (by norm_num)).trans (hl.trans hy)
  · exact hy'.trans (hu.trans (Real.rpow_le_rpow hx.le hv (by norm_num)))

theorem powers_error : ∃ C : ℝ, 0 < C ∧ ∀ {X Z : ℝ}, 0 < X → 0 ≤ Z → Z ≤ X →
    |(Chebyshev.psi (X+Z)-Chebyshev.psi X) -
      (Chebyshev.theta (X+Z)-Chebyshev.theta X)| ≤ C * √X := by
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨2*(|C|+1),by positivity,?_⟩
  intro X Z hx hz hu
  have h₁ : √(X+Z) ≤ 2*√X := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hx.le,Real.sq_sqrt (by positivity)]
    linarith
  have ht := (hC (X+Z)).trans
    (mul_le_mul (le_abs_self C) h₁ (Real.sqrt_nonneg _) (abs_nonneg _))
  have hs := (hC X).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _))
  rw [abs_le]
  constructor <;> linarith only [Chebyshev.theta_le_psi X,Chebyshev.theta_le_psi (X+Z),
    ht,hs,Real.sqrt_nonneg X,show 0 ≤ |C| * √X by positivity]

theorem PrimeCountGM.psi (h : PrimeCountGM) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {Z : ℝ}, X^(3/5:ℝ) ≤ Z → Z ≤ X →
      |Chebyshev.psi (X+Z)-Chebyshev.psi X-Z| ≤ ε*Z := by
  obtain ⟨C,_,hc⟩ := powers_error
  filter_upwards [h.theta (half_pos he),
    scale_room (C := C/(ε/2)) (by norm_num : (1/2:ℝ) < 3/5),eventually_gt_atTop (0:ℝ)]
    with X ht hX hx Z hl hu
  have hz : 0 < Z := lt_of_lt_of_le (by positivity) hl
  have hh : C*√X ≤ ε/2*Z := by
    rw [Real.sqrt_eq_rpow,mul_comm (ε/2),← div_le_iff₀ (half_pos he),mul_div_right_comm]
    exact hX.trans hl
  have h₁ := abs_le.mp ((hc hx hz.le hu).trans hh)
  have h₂ := abs_le.mp (ht hl hu)
  rw [abs_le]
  constructor <;> linarith



theorem centered_psi (hx : 0 ≤ X) (hz : 0 ≤ Z) :
    ‖∑ n ∈ interval X Z, ((Λ n : ℂ)-1)‖ ≤
      |Chebyshev.psi (X+Z)-Chebyshev.psi X-Z| + 1 := by
  have hh := Nat.floor_mono (show X ≤ X+Z by linarith)
  have he : ∑ n ∈ interval X Z, Λ n = Chebyshev.psi (X+Z)-Chebyshev.psi X := by
    have hg : Ioc 0 ⌊X+Z⌋₊ = Ioc ⌊X⌋₊ ⌊X+Z⌋₊ ∪ Ioc 0 ⌊X⌋₊ := by
      ext; simp; omega
    rw [eq_sub_iff_add_eq,Chebyshev.psi,Chebyshev.psi,hg,sum_union]
    · rfl
    · exact disjoint_left.mpr fun n hn hn' => (mem_Ioc.mp hn).1.not_ge (mem_Ioc.mp hn').2
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← Complex.ofReal_sum,he,
    ← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have hc : |Z - ((interval X Z).card:ℝ)| ≤ 1 := by
    rw [interval,Nat.card_Ioc,Nat.cast_sub hh,abs_le]
    constructor <;> linarith [Nat.floor_le hx,Nat.floor_le (add_nonneg hx hz),
      Nat.lt_floor_add_one X,Nat.lt_floor_add_one (X+Z)]
  rw [← sub_add_sub_cancel _ Z _]
  exact (abs_add_le _ _).trans (add_le_add_right hc _)

theorem PrimeCountGM.short (h : PrimeCountGM) : ShortPNT := by
  intro δ ε hd he
  filter_upwards [h.psi (half_pos he),eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/5)).eventually
      (eventually_ge_atTop (1/(ε/2)))] with X hh hx ht Z hl hu
  have hl' := (Real.rpow_le_rpow_of_exponent_le hx (by linarith : (3/5:ℝ) ≤ 3/5+δ)).trans hl
  have he' := (div_le_iff₀ (half_pos he)).mp (ht.trans hl')
  refine (centered_psi (zero_le_one.trans hx) ((by positivity : 0 ≤ X^(3/5:ℝ)).trans hl')).trans ?_
  linarith [hh hl' hu]

theorem theorem_1_5_of_prime_count (hp : PrimeCountGM)
    (hf : BoundedVariationOn φ (Set.Icc 0 1)) : ShortLower φ :=
  theorem_1_5_of_short_pnt hp.short hf

end Height

end
end PrimeVariance
