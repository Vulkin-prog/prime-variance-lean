module

public import PrimeVariance.FiniteCutoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integer logarithms with an exact product cutoff -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Sift

open Mixed Exc
open scoped Real SchwartzMap FourierTransform Topology

variable {ι : Type*} {F : Finset ι} {s t u v I : Finset ℕ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G V δ ε η ξ θ β a₀ b₀ x y z : ℝ}
variable {d q r e a n m j k p i l o : ℕ} {χ : DC q} {σ c : Sign}
variable {f g b : ℕ → ℂ} {ω : ι → ℕ → ℂ} {w : ι → ℝ} {J : ι → ℕ → ℕ → ℂ}
variable {W Φ : 𝓢(ℝ, ℂ)}
variable {A₀ B₀ : ArithmeticFunction ℝ}
variable {E Δ : ℝ}
variable {v₁ τ ρ ν ℓ₀ α : ℝ} {Λ₀ : ℕ → ℝ} {w₁ w₂ : ι → ℂ}
variable {W₀ : ℝ} {a₁ a₂ a₃ : ι → ℂ} {κ : Type*} {G₀ : Finset κ}
variable {h b₁ b₂ l₁ l₂ r₁ r₂ : ℕ}

open Vaughan

open Gaussian

def bucket (T : ℝ) (n : ℕ) := ⌊8*T*Real.log n⌋₊
def modulus (T : ℝ) := ⌊32*T^2⌋₊ + 2

instance (T : ℝ) : NeZero (modulus T) := ⟨by unfold modulus; omega⟩

theorem modulus_le (ht : 4 ≤ T) : (modulus T:ℝ) ≤ T^16 := by
  have hn : (modulus T:ℝ) ≤ 32*T^2+2 := by
    unfold modulus
    push_cast
    gcongr
    exact Nat.floor_le (by positivity)
  have he : 34 ≤ T^14 := (by norm_num : (34:ℝ) ≤ 4^14).trans
    (pow_le_pow_left₀ (by norm_num) ht _)
  have hh := mul_le_mul_of_nonneg_right he (sq_nonneg T)
  nlinarith [one_le_pow₀ (by linarith : 1 ≤ T) (n := 2)]

theorem bucket_le (ht : 0 ≤ T) (hn : 0 < n) :
    (bucket T n:ℝ) ≤ 8*T*Real.log n :=
  Nat.floor_le (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hn)))

theorem bucket_upper (ht : 0 ≤ T) (hn : 0 < n) (hu : (n:ℝ) ≤ T) :
    (bucket T n:ℝ) ≤ 8*T^2 := by
  have he : Real.log n ≤ T := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ))]
  exact (bucket_le ht hn).trans ((mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 8*T)).trans_eq (by ring))

theorem below_modulus (hn : (n:ℝ) ≤ 32*T^2) : n+1 < modulus T := by
  have := (Nat.le_floor_iff (by positivity : 0 ≤ 32*T^2)).mpr hn
  unfold modulus
  omega

theorem log_gap (hp : 0 < j) (ht : (j:ℝ) ≤ T) (hj : j < n) :
    4 + 8*T*Real.log j ≤ 8*T*Real.log n := by
  have hj₀ : (1:ℝ) ≤ j := by exact_mod_cast hp
  have ht₀ := zero_lt_one.trans_le (hj₀.trans ht)
  have hl : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
  have he := Real.log_le_sub_one_of_pos
    (by positivity : 0 < (j:ℝ) / ((j:ℝ)+1))
  rw [Real.log_div (by positivity) (by positivity)] at he
  have hh : (1:ℝ)/(2*T) ≤ 1 - (j:ℝ)/((j:ℝ)+1) := by
    rw [show 1 - (j:ℝ)/((j:ℝ)+1) = 1/((j:ℝ)+1) by field_simp; ring]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hi := Real.log_le_log (by positivity) hl
  have hr : 1 ≤ (Real.log n - Real.log j)*(2*T) :=
    (div_le_iff₀ (by positivity)).mp (by linarith)
  linarith

theorem bucket_iff (hj₀ : 0 < j) (hj : (j:ℝ) ≤ T)
    (hi : 0 < i) (hl : 0 < l) (hn : 0 < n) :
    bucket T i + bucket T l + bucket T n ≤ bucket T j ↔ i*l*n ≤ j := by
  have ht : 0 ≤ T := (Nat.cast_nonneg _).trans hj
  have he : Real.log (↑(i*l*n):ℝ) = Real.log i + Real.log l + Real.log n := by
    rw [Nat.cast_mul,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  constructor
  · intro h
    by_contra! h'
    have hh := log_gap hj₀ hj h'
    rw [he] at hh
    have hg : (bucket T i:ℝ)+bucket T l+bucket T n ≤ bucket T j := by exact_mod_cast h
    have ht' (n : ℕ) : 8*T*Real.log n < (bucket T n:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hh,hg,bucket_le ht hj₀,ht' i,ht' l,ht' n]
  · intro h
    apply (Nat.le_floor_iff (by
      have := Real.log_nonneg (by exact_mod_cast hj₀ : (1:ℝ) ≤ j)
      positivity : 0 ≤ 8*T*Real.log j)).mpr
    have hh := Real.log_le_log (by positivity : 0 < (↑(i*l*n):ℝ)) (Nat.cast_le.mpr h)
    rw [he] at hh
    push_cast
    linarith only [bucket_le ht hi,bucket_le ht hl,bucket_le ht hn,
      mul_le_mul_of_nonneg_left hh (show 0 ≤ 8*T by positivity)]

def tone (T : ℝ) (u : ZMod (modulus T)) (n : ℕ) := root u ^ bucket T n

@[simp] theorem tone_norm (T : ℝ) (u : ZMod (modulus T)) (n : ℕ) : ‖tone T u n‖ = 1 :=
  by simp [tone,norm_pow]

theorem cut_expansion (hj₀ : 0 < j) (hj : (j:ℝ) ≤ T)
    (hi : i ∈ initial j) (hl : l ∈ initial j) (hn : n ∈ initial j) :
    (if i*l*n ≤ j then (1:ℂ) else 0) = ∑ u : ZMod (modulus T),
      multiplier (bucket T j) u * (tone T u i * tone T u l * tone T u n) := by
  have ht : 0 ≤ T := (Nat.cast_nonneg _).trans hj
  obtain ⟨hi₀,hix⟩ := within_initial _ _ hi
  obtain ⟨hl₀,hlx⟩ := within_initial _ _ hl
  obtain ⟨hn₀,hnx⟩ := within_initial _ _ hn
  have h₁ : bucket T i+bucket T l+bucket T n+1 < modulus T := by
    apply below_modulus
    push_cast
    linarith [bucket_upper ht hi₀ (hix.trans hj),bucket_upper ht hl₀ (hlx.trans hj),
      bucket_upper ht hn₀ (hnx.trans hj),sq_nonneg T]
  have h₂ : bucket T j+1 < modulus T := below_modulus
    (by linarith [bucket_upper ht hj₀ hj,sq_nonneg T])
  simpa only [pow_add,tone,bucket_iff hj₀ hj hi₀ hl₀ hn₀] using (finite_cutoff h₁ h₂).symm

end Sift


end
end PrimeVariance
