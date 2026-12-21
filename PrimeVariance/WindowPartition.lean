module

public import PrimeVariance.WindowBox
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A smooth dyadic partition with endpoints strictly inside the reference arc -/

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


def plateau (x : ℝ) := Real.smoothTransition (4-(9/2)*x)

def sliceWeight (x : ℝ) := plateau (x/2) - plateau x

theorem plateau_one (hx : x ≤ 2/3) : plateau x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem plateau_zero (hx : 8/9 ≤ x) : plateau x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem plateau_smooth : ContDiff ℝ (⊤ : ℕ∞) plateau :=
  Real.smoothTransition.contDiff.comp (f:=fun x : ℝ => 4-(9/2)*x) (by fun_prop)

theorem slice_smooth : ContDiff ℝ (⊤ : ℕ∞) sliceWeight :=
  (plateau_smooth.comp (f:=fun x : ℝ => x/2) (by fun_prop)).sub plateau_smooth

def scalarFun (g : ℝ → ℝ) (x : ℝ) : ℂ := g x

theorem slice_narrow : Narrow (scalarFun sliceWeight) := by
  refine ⟨Complex.ofRealCLM.contDiff.comp slice_smooth,?_⟩
  have he : tsupport (scalarFun sliceWeight) ⊆ Set.Icc (2/3:ℝ) (16/9) := by
    refine closure_minimal ?_ isClosed_Icc
    intro x hx
    have hh : sliceWeight x ≠ 0 := by
      intro hi
      exact hx (by simp [scalarFun,hi])
    constructor
    · by_contra! h
      exact hh (by rw [sliceWeight,plateau_one (by linarith),plateau_one h.le,sub_self])
    · by_contra! h
      exact hh (by rw [sliceWeight,plateau_zero (by linarith),plateau_zero (by linarith),sub_self])
  exact he.trans (fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩)

def logSlice (x : ℝ) := sliceWeight x * Real.log x

theorem log_narrow : Narrow (scalarFun logSlice) := by
  have h : scalarFun logSlice = fun x => scalarFun sliceWeight x * ((Real.log x:ℝ):ℂ) := by
    ext1 x
    simp [scalarFun,logSlice]
  rw [h]
  apply slice_narrow.mul
  intro x hx
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp (f:=Real.log) x (by fun_prop (disch:=assumption))

theorem partition_profile :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K : ℝ}, C ≤ K →
      Profile (scalarFun sliceWeight) K ∧ Profile (scalarFun logSlice) K := by
  obtain ⟨A,ha⟩ := slice_narrow.profile
  obtain ⟨B,hb⟩ := log_narrow.profile
  exact ⟨max A B,ha.basic.nn.trans (le_max_left _ _),fun h =>
    ⟨ha.mono ((le_max_left _ _).trans h),hb.mono ((le_max_right _ _).trans h)⟩⟩

theorem two_depth (ht : 1 ≤ T) : (2:ℝ)^depth T ≤ 2*T := by
  have hu : 1 ≤ ⌊T⌋₊ := (Nat.le_floor_iff (zero_le_one.trans ht)).mpr (by simpa using ht)
  have he : (2:ℝ)^Nat.log 2 ⌊T⌋₊ ≤ T :=
    (show (2:ℝ)^Nat.log 2 ⌊T⌋₊ ≤ (⌊T⌋₊:ℝ) by
      exact_mod_cast Nat.pow_log_le_self 2 (show ⌊T⌋₊ ≠ 0 by omega)).trans
        (Nat.floor_le (zero_le_one.trans ht))
  rw [depth,pow_succ']
  gcongr

theorem slice_sum (ht : 0 ≤ T) (hn : 0 < n) (hu : (n:ℝ) ≤ T) :
    ∑ i ∈ range (depth T+1), sliceWeight (n/2^i) = 1 := by
  have he : (n:ℝ) < 2^depth T := by
    exact_mod_cast depth_max (within_initial T) ((mem_initial ht n).mpr ⟨hn,hu⟩)
  let f (i : ℕ) := plateau (n/2^i)
  have hh (i : ℕ) : sliceWeight (n/2^i) = f (i+1)-f i := by
    rw [sliceWeight,div_div]
    simp [f,pow_succ]
  simp_rw [hh]
  rw [sum_range_sub]
  have hl : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold f
  rw [pow_zero,div_one,plateau_zero (x:=n) (by linarith),plateau_one,sub_zero]
  rw [div_le_iff₀ (by positivity),pow_succ]
  linarith

end Height


end
end PrimeVariance
