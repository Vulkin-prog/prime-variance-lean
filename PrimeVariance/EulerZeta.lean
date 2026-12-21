module

public import PrimeVariance.FiniteCorrection
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The zeta quotient as an unconditional product -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Gaussian

open Complex (I exp)
open scoped Topology Real
variable {H Y L X C D A B x y u v r a b : ℝ} {w W Φ : 𝓢(ℝ, ℂ)} {k n p q : ℕ}
variable {σ τ : Equiv.Perm (Fin k)}
variable {ι : Type*} {δ : ℝ} {a₁ a₂ b₁ b₂ z t : ℂ}
variable {m : ℕ} [NeZero m] {V : Box k} {i j : Fin k}
variable {S : Finset Nat.Primes} {α ε : ℝ}

theorem atten_cpow (hp : 0 < p) (s : ℂ) : atten p s = (p:ℂ)^(-s) := by
  rw [Complex.cpow_def_of_ne_zero (by positivity : (p:ℂ) ≠ 0),atten,mul_comm,
    Complex.ofReal_log (by positivity),Complex.ofReal_natCast]

theorem localZ_cpow (hp : 0 < p) (s : ℂ) :
    localZ p s = (1 - (p:ℂ)^(-(1+s)))⁻¹ := by
  rw [localZ,attenOne,atten_cpow hp,neg_add,Complex.cpow_add _ _ (by positivity),
    Complex.cpow_neg_one,div_eq_inv_mul]

theorem euler_zeta (hz : 0 < z.re) :
    HasProd (fun p : Nat.Primes => localZ p z) (zValue z) := by
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  have he := riemannZeta_eulerProduct_hasProd
    (show 1 < ((1:ℂ)+z).re by simpa using hz)
  rw [zValue_eq hn]
  simpa only [fun (p : Nat.Primes) => localZ_cpow p.2.pos z] using he

theorem euler_zeta_inv (hz : 0 < z.re) :
    HasProd (fun p : Nat.Primes => (localZ p z)⁻¹) (zValue z)⁻¹ := by
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  exact (euler_zeta hz).inv₀ (zValue_ne hn hz.le)

theorem euler_prod {X : ι → Nat.Primes → ℂ} {Y : ι → ℂ} (s : Finset ι)
    (h : ∀ i, HasProd (X i) (Y i)) :
    HasProd (fun p : Nat.Primes => ∏ i ∈ s, X i p) (∏ i ∈ s, Y i) := by
  have he := tendsto_finsetProd (f := fun i (S : Finset Nat.Primes) => ∏ p ∈ S, X i p)
    s (fun i _ => show
      Tendsto (fun S : Finset Nat.Primes => ∏ p ∈ S, X i p) atTop (𝓝 (Y i)) from h i)
  simp_rw [prod_comm (s := s)] at he
  exact he

theorem euler_quotient (hH : 0 < H) (V : Box k) :
    HasProd (fun p : Nat.Primes => shape (localZ p) H V) (quotient H V) := by
  have hc (i j : Fin k) : HasProd (fun p : Nat.Primes =>
      cross (localZ p) H (V.1 i) (V.2 j)) (cross zValue H (V.1 i) (V.2 j)) := by
    exact (euler_zeta (z := aH H (V.1 i) + conj (aH H (V.2 j))) (by simp; positivity)).mul
      (euler_zeta (z := bH H (V.1 i) + conj (bH H (V.2 j))) (by simp; positivity))
  have hs (i j : Fin k) : HasProd (fun p : Nat.Primes => side (localZ p) H V i j)
      (side zValue H V i j) := by
    exact (euler_zeta_inv (z := aH H (V.1 i) + bH H (V.1 j)) (by simp; positivity)).mul
      (euler_zeta_inv (z := conj (aH H (V.2 i) + bH H (V.2 j))) (by simp; positivity))
  exact (euler_prod univ (fun i => euler_prod univ (hc i))).mul
    (euler_prod univ (fun i => euler_prod (univ.erase i) (hs i)))

theorem shape_ne (hH : 0 < H) (V : Box k) {F : ℂ → ℂ}
    (hn : ∀ z : ℂ, 0 < z.re → F z ≠ 0) : shape F H V ≠ 0 := by
  refine mul_ne_zero (prod_ne_zero_iff.mpr fun i _ =>
    prod_ne_zero_iff.mpr fun j _ => ?_) (prod_ne_zero_iff.mpr fun i _ =>
    prod_ne_zero_iff.mpr fun j _ => ?_)
  · unfold cross
    exact mul_ne_zero (hn _ (by simp; positivity)) (hn _ (by simp; positivity))
  · unfold side
    exact mul_ne_zero (inv_ne_zero (hn _ (by simp; positivity)))
      (inv_ne_zero (hn _ (by simp; positivity)))

theorem local_shape_ne (hp : 2 ≤ p) (hH : 0 < H) (V : Box k) :
    shape (localZ p) H V ≠ 0 := shape_ne hH V fun _ hz => localZ_ne hp hz.le

theorem quotient_ne (hH : 0 < H) (V : Box k) : quotient H V ≠ 0 :=
  shape_ne hH V fun _ hz => zValue_ne (by rintro rfl; simp at hz) hz.le


end Gaussian

end
end PrimeVariance
