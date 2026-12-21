module

public import PrimeVariance.ConductorTotal
public import PrimeVariance.Regime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The full interval with a gap at both ends of the band -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Vaughan

open Mixed
open scoped Real SchwartzMap FourierTransform Topology

variable {ι : Type*} {F : Finset ι} {s t u v I : Finset ℕ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G V δ ε η ξ θ β a₀ b₀ x y z : ℝ}
variable {d q r e a n m j k p i l o : ℕ} {χ : DC q} {σ c : Sign}
variable {f g b : ℕ → ℂ} {ω : ι → ℕ → ℂ} {w : ι → ℝ} {J : ι → ℕ → ℕ → ℂ}
variable {W Φ : 𝓢(ℝ, ℂ)}
variable {A₀ B₀ : ArithmeticFunction ℝ}
variable {E Δ : ℝ}
variable {l₀ v₀ p₀ u₀ t₀ s₀ N₀ : ℕ} {k₀ : ℤ}

open Exc Smooth

open Translate

variable {F₀ : ℝ → ℂ}

structure Stage (X A K D : ℝ) (F : ℝ → ℂ) (Φ : 𝓢(ℝ,ℂ)) : Prop where
  control : Bounds (2*X) K
  allowance : Allowance (2*X) A K
  length : 1 ≤ D
  upper : D ≤ 2
  bv : BoundedVariationOn F (Set.Icc 0 D)
  radius : Mixed.radius F D ≤ K
  cutoff : Cutoff Φ 2
  shifts : Shifts Φ A
  size : cutoffSize Φ ≤ K

def cubeRoot (T : ℝ) := T^((↑(3:ℕ) : ℝ)⁻¹)

theorem top_length (g : Gap q X X H P₀ P) :
    X/q * (P*H)^2 ≤ X := by
  rw [div_mul_eq_mul_div,div_le_iff₀ g.qpos]
  exact g.high.trans_eq (mul_comm _ _)

theorem room_of_gap (g : Gap q X X H P₀ P) (hr : 1 ≤ R) (hu : R^16 ≤ H) :
    X/q * R^8 ≤ cubeRoot (2*X) := by
  have hx := g.Xpos
  have hy := g.Yge
  have hp := g.Pge
  have h₀ := zero_lt_one.trans_le hr
  have hd : X/q ≤ P := (le_mul_of_one_le_right (zero_le_one.trans hy) g.Hge).trans
    (g.low.trans g.ordered)
  have he := (pow_le_pow_right₀ hr (by decide : 12 ≤ 16)).trans hu
  apply (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp
  rw [cubeRoot,Real.rpow_inv_natCast_pow (by positivity) (by decide)]
  calc
    _ = X/q * (X/q * R^12)^2 := by ring
    _ ≤ X/q * (P*H)^2 := by gcongr
    _ ≤ 2*X := (top_length g).trans (by linarith)

theorem endpoint_of_gap (g : Gap q X X H P₀ P) (hr : 1 ≤ R) (hu : R^16 ≤ H) :
    X/q * P^2 * R^12 ≤ 2*X := by
  have hx := g.Xpos
  have hy := g.Yge
  have hp := g.Pge
  have h₀ := zero_lt_one.trans_le hr
  have he := (pow_le_pow_right₀ hr (by decide : 6 ≤ 16)).trans hu
  calc
    _ = X/q * (P*R^6)^2 := by ring
    _ ≤ X/q * (P*H)^2 := by gcongr
    _ ≤ 2*X := (top_length g).trans (by linarith)

theorem quotient_area (g : Gap q X X H P₀ P) (hd : r ∈ q.divisors) :
    X/r = X/q * (↑(q/r):ℝ) := by
  have hq := g.qpos
  have hr := Nat.pos_of_mem_divisors hd
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) (by positivity)]
  field_simp

theorem precise_box (hx : 1 ≤ X) (hr : 0 < r) :
    ShiftRange (2*X) r (shiftsBox (4*(X/r))) := by
  have hx' := zero_lt_one.trans_le hx
  refine ⟨hr,fun h => ((box_mem (by positivity)).mp h).1 rfl,?_⟩
  intro k hk
  have ht := ((box_mem (by positivity)).mp hk).2
  rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)).trans
  rw [mul_assoc,div_mul_cancel₀ _ (by positivity)]
  nlinarith

namespace Stage
variable (h : Stage X A K D F₀ Φ)
include h

theorem one : 1 ≤ X := by linarith [h.allowance.length]

theorem grid : Grid 0 X D (2*X) := by
  have hx := h.one
  exact ⟨le_rfl,hx,zero_le_one.trans h.length,h.upper,by rw [zero_add]; gcongr; exact h.upper,
    by linarith⟩

theorem within : Within (initial (D*X)) (2*X) := by
  rw [← interval_start]; exact h.grid.within

theorem indices : (↑⌊D*X⌋₊:ℝ) ≤ 2*X := by
  have := h.one
  have := h.length
  have := h.upper
  exact (Nat.floor_le (by positivity)).trans (by gcongr)

theorem samples : Samples 0 ⌊D*X⌋₊ (sample F₀ 0 X) K := by
  have ht := h.grid.samples h.bv
  rw [Nat.floor_zero,zero_add] at ht
  exact ⟨h.control.pos.le,fun i hi => (ht.sup i hi).trans h.radius, ht.variation.trans h.radius⟩

theorem mass : (∑ n ∈ Icc 1 ⌊D*X⌋₊, ‖mangoldtWeight (sample F₀ 0 X) n‖) ≤ 2*X*K^2 := by
  have hk := h.control.pos
  have hx := h.one
  apply le_trans (b := ∑ _n ∈ Icc 1 ⌊D*X⌋₊, K^2)
  · apply sum_le_sum
    intro n hn
    obtain ⟨hn₀,hnX⟩ := h.within n hn
    rw [mangoldt_norm,sq]
    exact mul_le_mul (h.control.vonMangoldt_le hn₀ hnX)
      (h.samples.sup n (mem_Ioc.mpr (mem_Icc.mp hn))) (norm_nonneg _) hk.le
  · rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    exact mul_le_mul_of_nonneg_right h.indices (sq_nonneg _)

theorem setting (g : Gap q X X H P₀ P) (hr : 1 ≤ R) (hu : R^16 ≤ H)
    (hi : Support I b P₀ P K) (hd : r ∈ q.divisors) :
    Setting (2*X) X (cubeRoot (2*X)) (X/q) K R P₀ P A (↑(q/r)) r ⌊D*X⌋₊ I b
      (sample F₀ 0 X) Φ := by
  have hx := g.Xpos
  have hy := g.Yge
  exact ⟨h.control,h.allowance,rfl,Real.rpow_inv_natCast_pow (by positivity)
    (by decide : 3 ≠ (0:ℕ)),hr,hy,room_of_gap g hr hu,endpoint_of_gap g hr hu,
    (mul_le_mul_of_nonneg_left hu (zero_le_one.trans hy)).trans g.low,zero_le_one.trans g.Pge,
    g.upper,hi,by exact_mod_cast Nat.div_pos (Nat.le_of_dvd g.pos (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd),quotient_area g hd,
    precise_box h.one (Nat.pos_of_mem_divisors hd),h.indices,
    fun _ => (weight_le_size _ _ _ _).trans h.size,h.cutoff,h.shifts,h.samples,h.mass⟩

end Stage


theorem Stage.finite (h : Stage X A K D F₀ Φ) (g : Gap q X X H P₀ P) (hr : 1 ≤ R)
    (hu : R^16 ≤ H) (hi : Support I b P₀ P K) (σ : Sign) :
    ‖discrepancy q σ (initial (D*X)) (sample F₀ 0 X) (translate Φ 0 X) I b‖ ≤
      q * K^2 * (P*K^8*(8*(X/q)) + 32*K^27*(2*X)/R) + 2*(2*X)*K^6 := by
  have hx := g.Xpos
  have hk := h.control.pos
  have hy := g.Yge
  have hg := full_grid h.one
  have : NeZero q := ⟨g.pos.ne'⟩
  let U := fun (_ : Sign) (r : ℕ) => shiftsBox (4*(X/r))
  have ha (n : ℕ) (hn : n ∈ initial (D*X)) : ‖mangoldtWeight (sample F₀ 0 X) n‖ ≤ Λ n*K := by
    rw [mangoldt_norm]
    exact mul_le_mul_of_nonneg_left (h.samples.sup _ (mem_Ioc.mpr (mem_Icc.mp hn))) vonMangoldt_nonneg
  apply reduction σ h.control (g.below.trans (by linarith)) hi (zero_le_one.trans g.Pge)
    g.upper h.within ha (fun _ => (weight_le_size _ _ _ _).trans h.size)
    (hg.finite h.cutoff) (fun n _ => hg.negative h.cutoff n) U
    (fun c r hr' => (h.setting g hr hu hi hr').range.nz) ?_
    (by positivity) (by positivity) ?_ ?_
  · intro c n hn r hr'
    have hh := Nat.pos_of_mem_divisors hr'
    have hb := box_covers h.one (show (0:ℝ) < r by positivity) Nat.one_pos hh
      (by simp) h.cutoff ((mem_initial (by positivity) n).mpr (h.within _ hn)) c
    simpa only [U,stepLength,Nat.cast_one,mul_one,← mul_div_assoc] using hb
  · intro c r hd
    exact (h.setting g hr hu hi hd).card.trans_eq (by ring)
  · intro c r hd e he
    have hq := (Nat.dvd_of_mem_divisors he).trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    have heX := (Nat.cast_le.mpr (Nat.le_of_dvd g.pos hq)).trans g.below
    have hd' := Nat.pos_of_mem_divisors he
    have hde := Nat.div_pos (Nat.le_of_dvd g.pos (Nat.dvd_of_mem_divisors hd))
      (Nat.pos_of_mem_divisors hd)
    exact (h.setting g hr hu hi hd).expansion hd' (heX.trans (by linarith))
      (Nat.cast_le.mpr (Nat.le_of_dvd hde (Nat.dvd_of_mem_divisors he))) c

theorem finite_cost (g : Gap q X X H P₀ P) (hr : 1 ≤ R) (hu : R^16 ≤ H)
    (hk : 64 ≤ K) :
    q * K^2 * (P*K^8*(8*(X/q)) + 32*K^27*(2*X)/R) + 2*(2*X)*K^6 ≤
      q * X * (K^32/R) := by
  have hx := g.Xpos
  have hq := g.qpos
  have hp := g.Pge
  have hh := zero_lt_one.trans_le hr
  have hK : 1 ≤ K := by linarith
  have hrh := (le_self_pow₀ hr (by decide : 16 ≠ 0)).trans hu
  have hpr : P*R ≤ q := (mul_le_mul_of_nonneg_left hrh (zero_le_one.trans hp)).trans g.Ple
  have hqr : R ≤ q := (le_mul_of_one_le_left hh.le hp).trans hpr
  have hsum : 8*K^10 + 64*K^29 + 4*K^6 ≤ K^32 := by
    calc
      _ ≤ 76*K^29 := by linarith [pow_le_pow_right₀ hK (by decide : 10 ≤ 29),
        pow_le_pow_right₀ hK (by decide : 6 ≤ 29)]
      _ ≤ K^3*K^29 := by
        exact mul_le_mul_of_nonneg_right
          ((by norm_num : (76:ℝ) ≤ 64^3).trans (by gcongr)) (by positivity)
      _ = _ := by ring
  field_simp
  apply le_of_mul_le_mul_left _ (show 0 < K^6 by positivity)
  have h₁ := mul_le_mul_of_nonneg_right hpr (show 0 ≤ 8*K^10 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hqr (show 0 ≤ 4*K^6 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hsum hq.le
  linarith only [h₁,h₂,h₃]

end Vaughan

end
end PrimeVariance
