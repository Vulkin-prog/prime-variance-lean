module

public import PrimeVariance.WindowWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One uniform choice of scales for the discrete hybrid argument -/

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

open Vaughan
open Sift (Factor degree volume product bundle product_cons volume_cons degree_cons volume_one bundle_valid)

variable {p₁ p₂ p₃ p₄ : Factor} {G₁ G₂ G₃ G₄ L₀ L₁ L₂ : List Factor}

variable {γ : ℝ → ℝ} {β₀ : ℝ}

def fifth (X : ℝ) := (2*X)^((1:ℝ)/5)
def resolutionLength (X : ℝ) := ⌈(2*X)^10⌉₊

theorem fifth_pow (hx : 0 ≤ X) : fifth X^5 = 2*X := by
  rw [fifth,← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem window_range (hx : 2 ≤ X) : WindowRange (fifth X) (X^32) := by
  have hp : 0 < X := by linarith
  constructor
  · exact Real.one_le_rpow (by linarith : 1 ≤ 2*X) (by norm_num)
  · rw [fifth_pow hp.le]
    calc
      _ = 2^31*X := by ring
      _ ≤ X^31*X := by gcongr
      _ = _ := by ring

theorem length_upper (hx : 2 ≤ X) : ((resolutionLength X+1:ℕ):ℝ) ≤ X^22 := by
  have hp : 0 < X := by linarith
  have h₁ : 1 ≤ 2*X := by linarith
  have h₂ : (1:ℝ) ≤ (2*X)^10 := one_le_pow₀ h₁
  rw [resolutionLength,Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ (2*X)^10+2 := by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (2*X)^10)]
    _ ≤ (2*X)^10*(2*X) := by nlinarith
    _ = (2*X)^11 := (pow_succ _ _).symm
    _ ≤ (X^2)^11 := pow_le_pow_left₀ (by positivity) (by nlinarith) _
    _ = _ := (pow_mul _ _ _).symm

theorem length_room (hx : 2 ≤ X) (hd : 0 ≤ D) (hu : D ≤ X^8) :
    (32*((2*(resolutionLength X+1):ℕ):ℝ)*D^2)^2 ≤ (X^32)^16 := by
  have hp : 0 < X := by linarith
  have h₁ : 1 ≤ X := by linarith
  have he : (64:ℝ) ≤ X^6 :=
    le_trans (by norm_num : (64:ℝ) ≤ 2^6) (pow_le_pow_left₀ (by norm_num) hx _)
  rw [Nat.cast_mul,Nat.cast_ofNat,← mul_assoc (32:ℝ),show (32:ℝ)*2 = 64 by norm_num]
  calc
    _ ≤ (X^6*X^22*(X^8)^2)^2 := by
      have := length_upper hx
      gcongr
    _ = X^88 := by ring
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ h₁ (by decide)

theorem data_of_band [NeZero a] [NeZero e] (hx : 2 ≤ X)
    (hp : PartitionBounds (fifth X) (X^32) K) (hs : Band s S a e) (hu : S^2*e ≤ X^8) :
    HybridData univ (LargeSieve.values (fun i : ↥s => i.val*a)) (S^2*e)
      X (fifth X) (X^32) K (resolutionLength X) := by
  have h₁ : 1 ≤ X := by linarith
  exact ⟨hp,band_family hs hp.budget,fifth_pow (by linarith),h₁,Nat.le_ceil _,
    (length_upper hx).trans (by rw [← pow_mul]; exact pow_le_pow_right₀ h₁ (by decide)),
    length_room hx (by positivity) hu⟩

theorem window_eventually (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, PartitionBounds (fifth X) (X^32) (X^δ) := by
  obtain ⟨C,_,hc⟩ := partition_profile
  have ht := tendsto_pow_atTop (α:=ℝ) (show (32:ℕ)*16 ≠ 0 by decide)
  filter_upwards [eventually_ge_atTop (2:ℝ),ht.eventually (bounds_range
    (by positivity : 0 < δ/(32*16))), (tendsto_rpow_atTop hδ).eventually
    (eventually_ge_atTop (max 4096 (max hybridConstant C)))] with X hx hb he
  have hp : 0 < X := by linarith
  rw [← Real.rpow_natCast_mul hp.le] at hb
  norm_num at hb
  have hw : (512:ℝ)*(δ/512) = δ := by ring
  rw [hw] at hb
  obtain ⟨hr,hh,hc'⟩ := by simpa only [max_le_iff] using he
  obtain ⟨ha,hl⟩ := hc hc'
  exact ⟨window_range hx,⟨by rw [← pow_mul]; exact hb,hr,hh⟩,ha,hl⟩

end Height


end
end PrimeVariance
