module

public import PrimeVariance.DualRemainder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A complete fourth moment for the dual series on a single ray -/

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


namespace Budget
variable (h : Budget B K)
include h

theorem one : 1 ≤ K := h.control.one

theorem inflate (hc : C ≤ 4096) (hi : i < j) : C * K^i ≤ K^j := by
  calc
    _ ≤ K*K^i := mul_le_mul_of_nonneg_right (hc.trans h.large) (by have := h.pos; positivity)
    _ = K^(i+1) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ h.one hi

theorem inflate_mul (hc : C ≤ 4096) (hi : i < j) (ha : 0 ≤ A) :
    C * (K^i * A) ≤ K^j * A := by
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.inflate hc hi) ha

end Budget

theorem rows_card [NeZero q] (hj : 0 < J) :
    ((heights J ×ˢ primitive q).card:ℝ) ≤ 3*((J:ℝ)*q) := by
  have hc : ((primitive q).card : ℝ) ≤ q :=
    Nat.cast_le.mpr ((card_le_totient _).trans (Nat.totient_le _))
  rw [card_product,Nat.cast_mul,← mul_assoc]
  exact mul_le_mul (heights_card hj) hc (by positivity) (by positivity)

theorem tail_product [NeZero q] (hb : Budget B K) (hn : 1 ≤ N) (J : ℕ) :
    3*((J:ℝ)*q)*(256*K/N^2)^4 ≤ K^24 * dualMass N q J := by
  have hn' := zero_lt_one.trans_le hn
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hk := hb.pos
  have hh : 256*K ≤ K^2 := by nlinarith [hb.large]
  have hl : (J:ℝ)*q/(N^2)^4 ≤ dualMass N q J := by
    unfold dualMass
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (le_self_pow₀ hq (by decide))
      (by positivity)) (by positivity) (le_self_pow₀ (one_le_pow₀ hn) (by decide))
  calc
    _ ≤ 3*((J:ℝ)*q)*(K^2/N^2)^4 := by gcongr
    _ = 3 * (K^8 * ((J:ℝ)*q/(N^2)^4)) := by ring
    _ ≤ 3 * (K^8 * dualMass N q J) := by gcongr
    _ ≤ _ := hb.inflate_mul (by norm_num) (by decide) (dual_nonneg _ _ _)

theorem sum_from_one (k : ℕ) (f : ℕ → ℂ) :
    ∑ i ∈ range k, f (i+1) = ∑ i ∈ initial k, f i := by
  have he : initial k = Ico 1 (k+1) := by ext; simp [initial]
  rw [he,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  exact sum_congr rfl fun _ _ => by rw [add_comm]

theorem Narrow.dual_mean [NeZero q] (hnw : Narrow φ) (hb : Budget B K)
    (hj : 0 < J) (hf : Profile φ K) (hn : 1 ≤ N) (hz : |z| = N/q)
    (hl : (J:ℝ)*q ≤ N^2) (hu : (8*(J:ℝ)*q^2)^2 ≤ B) :
    ∑ r ∈ heights J ×ˢ primitive q, ‖dualRay φ z r‖^4 ≤ K^25 * dualMass N q J := by
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  have hn' := zero_lt_one.trans_le hn
  have hz' : z ≠ 0 := abs_pos.mp (by rw [hz]; positivity)
  have hk := hb.pos
  let k := lengthCut q J
  let u (r : ℤ × DC q) := ∑ i ∈ initial k, dualTerm φ z r i
  let v (r : ℤ × DC q) := ∑' i : ℕ, dualTerm φ z r (i+k+1)
  have he (r : ℤ × DC q) : dualRay φ z r = u r + v r := by
    have hh := (hnw.summable_ray hz' r).sum_add_tsum_nat_add k
    rw [sum_from_one] at hh
    exact hh.symm
  have hu' : (2*(k:ℝ))^2 ≤ B := by
    unfold k
    rw [lengthCut_cast,show 2*(4*(J:ℝ)*q^2) = 8*J*(q:ℝ)^2 by ring]
    exact hu
  have h₁ := dual_finite hb hj hf hn' hz hl hu' (within_initial k)
  have h₂ : ∑ r ∈ heights J ×ˢ primitive q, ‖v r‖^4 ≤ K^24 * dualMass N q J := by
    calc
      _ ≤ ∑ _r ∈ heights J ×ˢ primitive q, (256*K/N^2)^4 := sum_le_sum fun r hr =>
        pow_le_pow_left₀ (norm_nonneg _) (hnw.dual_tail hf hj hn hz (mem_product.mp hr).1) _
      _ ≤ 3*((J:ℝ)*q)*(256*K/N^2)^4 := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (rows_card hj) (by positivity)
      _ ≤ _ := tail_product hb hn J
  simp_rw [he]
  exact (Sift.power_add u v h₁ h₂).trans
    (hb.inflate_mul (by norm_num) (by decide) (dual_nonneg _ _ _))

end Height


end
end PrimeVariance
