module

public import PrimeVariance.StripTotal
public import PrimeVariance.DirectMixed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Restoration of the short mixed sum and the two parities -/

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

structure StripStage (X A K : ℝ) (φ : ℝ → ℂ) (Φ : 𝓢(ℝ,ℂ)) : Prop where
  control : Bounds (2*X) K
  allowance : Allowance (2*X) A K
  parts : PartitionBounds (fifth X) (X^32) K
  height : 2 ≤ X
  bv : BoundedVariationOn φ (Set.Icc 0 1)
  radius : Mixed.radius φ 1 ≤ K
  cutoff : Cutoff Φ 1
  variation : VariationData Φ A
  size : cutoffSize Φ ≤ K

namespace StripStage
variable (h : StripStage X A K φ Φ)
include h

theorem samples (hz : 1 ≤ Z) (hzx : Z ≤ X) :
    Samples ⌊X⌋₊ ⌊X+Z⌋₊ (sample φ X Z) K := by
  have ht := (short_grid hz hzx).samples h.bv
  rw [one_mul] at ht
  exact ⟨h.control.pos.le,fun i hi => (ht.sup i hi).trans h.radius, ht.variation.trans h.radius⟩

theorem mass (hz : 1 ≤ Z) (hzx : Z ≤ X) :
    (∑ n ∈ interval X Z, ‖mangoldtWeight (sample φ X Z) n‖) ≤ 3*Z*K^2 := by
  have hk := h.control.pos
  have hg := short_grid hz hzx
  apply le_trans (b := ∑ _n ∈ interval X Z, K^2)
  · apply sum_le_sum
    intro n hn
    obtain ⟨hn₀,hnX⟩ := hg.within n (by rwa [one_mul])
    rw [mangoldt_norm,sq]
    exact mul_le_mul (h.control.vonMangoldt_le hn₀ hnX)
      ((h.samples hz hzx).sup n hn) (norm_nonneg _) hk.le
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by simpa only [one_mul] using hg.card) (sq_nonneg _)

theorem setting (g : Gap q X Z H P₀ P) (hr : 1 ≤ R) (hu : R^16 ≤ H)
    (hp : P*H ≤ Z / shortThreshold X Z)
    (hi : Support I b P₀ P K) (hd : r ∈ q.divisors) :
    Strip X Z (Z/q) K R P₀ P A (↑(q/r)) r I b (sample φ X Z) Φ := by
  have hq := g.qpos
  have hz : 1 ≤ Z := (show (1:ℝ) ≤ q by exact_mod_cast g.pos).trans g.below
  have hy := g.Yge
  have hr' := Nat.pos_of_mem_divisors hd
  have hre := Nat.le_of_dvd g.pos (Nat.dvd_of_mem_divisors hd)
  have he : Z/r = Z/q * (↑(q/r):ℝ) := by
    rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) (by positivity)]
    field_simp
  have hP := zero_le_one.trans g.Pge
  exact ⟨h.control,h.allowance,h.parts,h.height,hz,g.height,hr,hy,
    (mul_le_mul_of_nonneg_left hu (zero_le_one.trans hy)).trans g.low,hP,
    g.upper,(mul_le_mul_of_nonneg_left hu hP).trans hp,hi,by exact_mod_cast Nat.div_pos hre hr',
    he,hr',(Nat.cast_le.mpr hre).trans g.below,fun _ => (weight_le_size _ _ _ _).trans h.size,
    h.cutoff,h.variation,h.samples hz g.height,h.mass hz g.height⟩

theorem finite (g : Gap q X Z H P₀ P) (hr : 1 ≤ R)
    (hu : R^16 ≤ H) (hp : P*H ≤ Z / shortThreshold X Z)
    (hi : Support I b P₀ P K) (σ : Sign) :
    ‖discrepancy q σ (interval X Z) (sample φ X Z) (translate Φ X Z) I b‖ ≤
      q * K^2 * (P*K^8*(6*(Z/q)) + 72*K^193*Z/R) + 2*(2*X)*K^6 := by
  have hx := g.Xpos
  have hz : 1 ≤ Z := (show (1:ℝ) ≤ q by exact_mod_cast g.pos).trans g.below
  have hk := h.control.pos
  have hy := g.Yge
  have hg := short_grid hz g.height
  have : NeZero q := ⟨g.pos.ne'⟩
  let U := fun (c : Sign) (r : ℕ) => stripSet c X Z r
  have ha (n : ℕ) (hn : n ∈ interval X Z) : ‖mangoldtWeight (sample φ X Z) n‖ ≤ Λ n*K := by
    rw [mangoldt_norm]
    exact mul_le_mul_of_nonneg_left ((h.samples hz g.height).sup _ hn) vonMangoldt_nonneg
  apply reduction σ h.control (g.below.trans (by linarith [g.height])) hi (zero_le_one.trans g.Pge)
    g.upper (by simpa only [one_mul] using hg.within) ha (fun _ => (weight_le_size _ _ _ _).trans h.size)
    (hg.finite h.cutoff) (fun n _ => hg.negative h.cutoff n) U
    (fun c r hr' => ((h.setting g hr hu hp hi hr').range c).nz)
    (fun c n hn r hr' => strip_covers hz g.height (Nat.pos_of_mem_divisors hr') h.cutoff hn)
    (by positivity) (by positivity) ?_ ?_
  · intro c r hd
    exact ((h.setting g hr hu hp hi hd).card c).trans_eq (by ring)
  · intro c r hd e he
    have hq := (Nat.dvd_of_mem_divisors he).trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    have heX := (Nat.cast_le.mpr (Nat.le_of_dvd g.pos hq)).trans g.below
    have hd' := Nat.pos_of_mem_divisors he
    have hde := Nat.div_pos (Nat.le_of_dvd g.pos (Nat.dvd_of_mem_divisors hd))
      (Nat.pos_of_mem_divisors hd)
    exact (h.setting g hr hu hp hi hd).expansion hd' (heX.trans (by linarith [g.height]))
      (Nat.cast_le.mpr (Nat.le_of_dvd hde (Nat.dvd_of_mem_divisors he))) c

end StripStage

theorem finite_strip_cost (g : Gap q X Z H P₀ P) (hr : 1 ≤ R) (hu : R^16 ≤ H)
    (hk : 4096 ≤ K) :
    q * K^2 * (P*K^8*(6*(Z/q)) + 72*K^193*Z/R) + 2*(2*X)*K^6 ≤
      q * Z * (K^196/R) := by
  have hx := g.Xpos
  have hz := g.Zpos
  have hq := g.qpos
  have hh := zero_lt_one.trans_le hr
  have hK : 1 ≤ K := by linarith
  have hrh := (le_self_pow₀ hr (by decide : 16 ≠ 0)).trans hu
  have hpr : P*R ≤ q := (mul_le_mul_of_nonneg_left hrh (zero_le_one.trans g.Pge)).trans g.Ple
  have hqr : X*R ≤ q*Z := (mul_le_mul_of_nonneg_left hrh hx.le).trans g.diagonal
  have hsum : 6*K^10 + 72*K^195 + 4*K^6 ≤ K^196 := by
    calc
      _ ≤ 82*K^195 := by linarith [pow_le_pow_right₀ hK (by decide : 10 ≤ 195),
        pow_le_pow_right₀ hK (by decide : 6 ≤ 195)]
      _ ≤ K*K^195 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  field_simp
  apply le_of_mul_le_mul_left _ (show 0 < K^6 by positivity)
  have h₁ := mul_le_mul_of_nonneg_right hpr (show 0 ≤ 6*K^10*Z by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hqr (show 0 ≤ 4*K^6 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hsum (show 0 ≤ q*Z by positivity)
  linarith only [h₁,h₂,h₃]

end Height


end
end PrimeVariance
