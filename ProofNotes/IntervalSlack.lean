module

public import ProofNotes.IntervalEntry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From the interval and modulus to all four finite size tests -/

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

theorem power_double (hx : 0 < X) (ha : α ≤ 1) :
    (2*X)^α ≤ 2*X^α := by
  rw [Real.mul_rpow (by norm_num) hx.le]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_self_of_one_le (by norm_num) ha) (by positivity)

theorem low_slack (hr : 1 ≤ R) (hh : 6 ≤ H) (hu : R^3 ≤ H) :
    2*R^10 ≤ (H^2)^2 := by
  have he : 2*R ≤ H := by
    rcases le_or_gt R 3 with hl|hl
    · linarith
    have hh' : 2 ≤ R^2 := by nlinarith
    exact (mul_le_mul_of_nonneg_right hh' (zero_le_one.trans hr)).trans
      ((le_of_eq (by ring)).trans hu)
  calc
    _ = (R^3)^3 * (2*R) := by ring
    _ ≤ H^3 * H := by gcongr
    _ = _ := by ring

theorem sufficient_low (hx : 0 < X) (hz : 0 < Z) (hr : 1 ≤ R) (hh : 6 ≤ H) (hu : R^3 ≤ H)
    (hn : entry X Z * H^2 ≤ N) :
    (2*X)^(1/6:ℝ)*X*Z*R^10 ≤ (Z/shortThreshold X Z)^2*N^2 := by
  have ht : 0 < shortThreshold X Z := (cubeThreshold_pos hx hz).trans_le (le_max_right _ _)
  have he : 0 < entry X Z := by unfold entry; positivity
  calc
    _ ≤ 2*X^(1/6:ℝ)*X*Z*R^10 := by
      have := power_double hx (by norm_num : (1:ℝ)/6 ≤ 1)
      gcongr
    _ = X^(7/6:ℝ)*Z*(2*R^10) := by
      rw [show (7:ℝ)/6 = 1/6+1 by norm_num,Real.rpow_add_one hx.ne']
      ring
    _ ≤ X^(7/6:ℝ)*Z*(H^2)^2 := by have := low_slack hr hh hu; gcongr
    _ = (Z/shortThreshold X Z)^2*(entry X Z*H^2)^2 := by
      rw [entry,mul_pow,div_pow (X^(7/12:ℝ)*_),mul_pow,Real.sq_sqrt hz.le,
        ← Real.rpow_mul_natCast hx.le,show 7/12*(↑(2:ℕ):ℝ) = 7/6 by norm_num]
      field_simp
    _ ≤ _ := by gcongr

theorem sufficient_four (hx : 0 < X) (hz : 0 < Z) (hZX : Z ≤ X) (hr : 1 ≤ R)
    (hu : R^3 ≤ H) (hn : entry X Z * H^2 ≤ N) :
    X^2*R^4 ≤ √(2*X)*N^2 := by
  have hh := (le_self_pow₀ hr (by decide : (3:ℕ) ≠ 0)).trans hu
  have hn' := (mul_le_mul_of_nonneg_right (entry_lower hx hz hZX) (sq_nonneg _)).trans hn
  calc
    _ = √X*(X^(3/4:ℝ)*R^2)^2 := by
      rw [Real.sqrt_eq_rpow,mul_pow,← Real.rpow_mul_natCast hx.le,← mul_assoc,← Real.rpow_add hx,
        show 1/2+3/4*(↑(2:ℕ):ℝ) = 2 by norm_num,Real.rpow_two]
      ring
    _ ≤ √(2*X)*(X^(3/4:ℝ)*H^2)^2 := by gcongr; linarith
    _ ≤ _ := by gcongr

theorem sufficient_five (hx : 0 < X) (hz : 0 < Z) (hn : 0 < N) (hr : 1 ≤ R)
    (hu : R^3 ≤ H) (hP : 0 ≤ P) (h : P*H ≤ endpoint X Z N) :
    X*P^2*(2*X)^(4/5:ℝ)*R^4 ≤ 4*Z*N^2 := by
  have ha := (mul_le_mul_of_nonneg_left
    ((pow_le_pow_right₀ hr (by decide : 2 ≤ 3)).trans hu) hP).trans h
  calc
    _ ≤ X*P^2*(2*X^(4/5:ℝ))*R^4 := by
      have := power_double hx (by norm_num : (4:ℝ)/5 ≤ 1)
      gcongr
    _ = 2*(X*(P*R^2)^2*X^(4/5:ℝ)) := by ring
    _ ≤ 2*(X*endpoint X Z N ^ 2*X^(4/5:ℝ)) := by gcongr
    _ ≤ 2*(Z*N^2) := mul_le_mul_of_nonneg_left (endpoint_weight hx hz hn) (by norm_num)
    _ ≤ _ := by linarith only [show 0 ≤ Z*N^2 by positivity]

theorem band_room (hx : 1 ≤ X) (g : Gap q X Z H P₀ P) (hr : 1 ≤ R) (hu : R^3 ≤ H)
    (hn : entry X Z * H^2 ≤ (q:ℝ)) (h : P*H ≤ endpoint X Z q) :
    Room X Z q R P := by
  have hx' := g.Xpos
  have hz := g.Zpos
  have hP := zero_le_one.trans g.Pge
  have hR := (le_self_pow₀ hr (by decide : (3:ℕ) ≠ 0)).trans hu
  refine ⟨hx,hz,g.qpos,hr,sufficient_low hx' hz hr g.slack hu hn,
    sufficient_four hx' hz g.height hr hu hn,sufficient_five hx' hz g.qpos hr hu hP h,?_⟩
  have hh := g.high.trans_eq (mul_comm _ _)
  rw [mul_pow,← mul_assoc] at hh
  exact le_trans (by gcongr) hh

theorem slack_power (hx : 0 < X) (L : ℝ) : (X^(L/3))^3 = X^L := by
  rw [← Real.rpow_mul_natCast hx.le,show L/3 * (↑(3:ℕ) : ℝ) = L by norm_num]

theorem room_at_power (hx : 1 ≤ X) (g : Gap q X Z (X^L) P₀ P) (hl : 0 < L)
    (hd : 2*L ≤ δ) (hn : entry X Z * X^δ ≤ (q:ℝ)) (h : P*X^L ≤ endpoint X Z q) :
    Room X Z q (X^(L/3)) P := by
  have hx' := g.Xpos
  have he := (lt_of_lt_of_le (by positivity : 0 < X^(3/4:ℝ))
    (entry_lower hx' g.Zpos g.height))
  apply band_room hx g (Real.one_le_rpow hx (by positivity)) (slack_power hx' L).le _ h
  refine le_trans ?_ hn
  rw [← Real.rpow_mul_natCast hx'.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith)) he.le

end
end PrimeVariance.IntervalPair
