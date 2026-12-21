module

public import PrimeVariance.ConductorDensity
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The second moment of prime sums over a conductor block -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Fractional

open Mixed
open scoped Real Topology
variable {ι : Type*} {k q n : ℕ} {σ : Sign} {X Y H J P P₀ L C U Z K α δ ε η ρ a b c x y r : ℝ}
variable {f : ℝ → ℂ} {w W Φ : 𝓢(ℝ, ℂ)} {s t : Finset ℕ}
variable {ζ : ℝ}
variable {Q D M N A B : ℝ} {d p : ℕ}

open ArithmeticFunction

abbrev Point := Σ q : ℕ, DC q

def points (Q : ℝ) (σ : Sign) : Finset Point := (interval Q Q).sigma (family · σ)

theorem points_size (Q : ℝ) (σ : Sign) : ((points Q σ).card:ℝ) = blockSize Q σ := by
  simp [points,card_sigma,blockSize]

def value (f : ℝ → ℂ) (X : ℝ) (i : Point) := ‖primeSum f 0 X 2 i.2‖

theorem value_nonneg (f : ℝ → ℂ) (X : ℝ) (i : Point) : 0 ≤ value f X i := norm_nonneg _

theorem block_sieve (hQ : 0 ≤ Q) (σ : Sign) (hM : 1 ≤ M) (hs : Within s M) (z : ℕ → ℂ) :
    ∑ i ∈ points Q σ, ‖∑ n ∈ s, z n * i.2 n‖^2 ≤
      (28*M+16*Q^2)*∑ n ∈ s, ‖z n‖^2 := by
  let v : ↥(interval Q Q) → ℕ := Subtype.val
  have hw := within_block hQ
  have : ∀ i, NeZero (v i) := fun i => ⟨(hw _ i.property).1.ne'⟩
  have hc : Farey.CommonBound v (4*Q^2) := by
    intro i j
    refine ⟨v i * v j, Nat.mul_pos (hw _ i.property).1 (hw _ j.property).1,?_,
      dvd_mul_right _ _,dvd_mul_left _ _⟩
    rw [Nat.cast_mul,show 4*Q^2 = (2*Q)*(2*Q) by ring]
    exact mul_le_mul (hw _ i.property).2 (hw _ j.property).2 (by positivity) (by positivity)
  let t := s.image (Nat.cast : ℕ → ℤ)
  have ht : ∀ m ∈ t, 0 ≤ m ∧ (m:ℝ) ≤ ((0:ℤ):ℝ)+M := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    simp only [Int.cast_zero,Int.cast_natCast,zero_add]
    exact ⟨by positivity,(hs _ hn).2⟩
  have h := LargeSieve.sieve v Subtype.val_injective hc (by positivity) hM t 0 ht
    (fun m => z m.toNat)
  have hi : Set.InjOn (Nat.cast : ℕ → ℤ) s := Nat.cast_injective.injOn
  simp only [t,sum_image hi, Fintype.sum_sigma, LargeSieve.kernel,Int.cast_natCast,
    Int.toNat_natCast] at h
  rw [points,sum_sigma,show (16:ℝ)*Q^2 = 4*(4*Q^2) by ring]
  refine le_trans ?_ h
  rw [← sum_coe_sort (interval Q Q) (fun q => ∑ χ ∈ family q σ, ‖∑ n ∈ s, z n * χ n‖^2)]
  refine sum_le_sum fun q _ => ?_
  rw [sum_coe_sort (primitive (v q)) (fun χ => ‖∑ n ∈ s, z n * χ n‖^2)]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)

theorem prime_energy (hf : BoundedVariationOn f (Set.Icc 0 2)) (hx : 2 ≤ X) :
    ∑ n ∈ interval 0 (2*X), ‖mangoldtWeight (sample f 0 X) n‖^2 ≤
      32 * (radius f 2)^2 * (X*Real.log X) := by
  have h₁ : 1 ≤ X := by linarith
  have h₀ := zero_lt_one.trans_le h₁
  have hl := Real.log_nonneg h₁
  have hψ : ∑ n ∈ interval 0 (2*X), Λ n ≤ 16*X := by
    have hu := Chebyshev.psi_le_const_mul_self (show 0 ≤ 2*X by positivity)
    have hc : Real.log 4 + 4 ≤ 8 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right hc (show 0 ≤ 2*X by positivity)).trans_eq
      (show 8*(2*X) = 16*X by ring))
    simpa [interval,Chebyshev.psi] using hu
  have g : Grid 0 X 2 (2*X) := ⟨le_rfl,h₁,by norm_num,le_rfl,by simp,by linarith⟩
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hψ
    (show 0 ≤ 2*Real.log X*(radius f 2)^2 by positivity)).trans_eq (by ring))
  rw [sum_mul]
  refine sum_le_sum fun n hn => ?_
  have hΛ : Λ n ≤ 2*Real.log X := by
    obtain ⟨hpos,hu⟩ := g.within n hn
    refine vonMangoldt_le_log.trans ((Real.log_le_log (by positivity) hu).trans ?_)
    rw [Real.log_mul (by norm_num) h₀.ne']
    linarith [Real.log_le_log (by norm_num) hx]
  have h₃ : 0 ≤ Λ n := vonMangoldt_nonneg
  rw [mangoldt_norm,mul_pow,sq (Λ n),← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hΛ h₃)
    (pow_le_pow_left₀ (norm_nonneg _) ((g.samples hf).sup n hn) 2) (by positivity) (by positivity)

def cost (f : ℝ → ℂ) := 1 + 72*32*(radius f 2)^2

theorem cost_pos (f : ℝ → ℂ) : 0 < cost f := by unfold cost; positivity

theorem value_second (hf : BoundedVariationOn f (Set.Icc 0 2)) (hx : 2 ≤ X)
    (hQ : 0 ≤ Q) (hX : X ≤ Q^2) (σ : Sign) :
    ∑ i ∈ points Q σ, value f X i ^ 2 ≤ cost f * Q^2 * (X*Real.log X) := by
  have ht := zero_lt_one.trans_le (by linarith : 1 ≤ X)
  have hl := Real.log_nonneg (by linarith : 1 ≤ X)
  have g : Grid 0 X 2 (2*X) := ⟨le_rfl,by linarith,by norm_num,le_rfl,by simp,by linarith⟩
  refine (block_sieve hQ σ (show 1 ≤ 2*X by linarith) g.within
    (mangoldtWeight (sample f 0 X))).trans ?_
  refine (mul_le_mul (show 28*(2*X)+16*Q^2 ≤ 72*Q^2 by linarith) (prime_energy hf hx)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
  unfold cost
  linarith [show 0 ≤ Q^2*(X*Real.log X) by positivity]

end Fractional

end
end PrimeVariance
