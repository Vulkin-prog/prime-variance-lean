module

public import PrimeVariance.MomentLimit
public import PrimeVariance.Conductor
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Hölder duality for a primitive parity family -/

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

def exponent (k : ℕ) := (2*k:ℝ) / (2*k-1)
def factorialRoot (k : ℕ) := (k.factorial:ℝ)^(((2*k:ℕ):ℝ)⁻¹)

def normAt (k q : ℕ) (σ : Sign) (A : DC q → ℂ) :=
  (mean q σ (fun χ => ‖A χ‖^exponent k))^(1/exponent k)

def primeNorm (k q : ℕ) (σ : Sign) (X : ℝ) (f : ℝ → ℂ) :=
  normAt k q σ (primeSum f 0 X 2)

theorem conjugate (hk : 0 < k) : Real.HolderConjugate (exponent k) ((2*k:ℕ):ℝ) := by
  have he : (1:ℝ) < 2*k := by exact_mod_cast (show 1 < 2*k by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact (Real.HolderConjugate.conjExponent he).symm

theorem factorialRoot_one (k : ℕ) : 1 ≤ factorialRoot k :=
  Real.one_le_rpow (by exact_mod_cast Nat.factorial_pos k) (by positivity)

theorem factorialRoot_pos (k : ℕ) : 0 < factorialRoot k :=
  zero_lt_one.trans_le (factorialRoot_one _)

theorem factorialRoot_pow (hk : 0 < k) : factorialRoot k ^ (2*k) = k.factorial :=
  Real.rpow_inv_natCast_pow (by positivity) (by positivity)

theorem normAt_nonneg (k q : ℕ) (σ : Sign) (A : DC q → ℂ) : 0 ≤ normAt k q σ A :=
  Real.rpow_nonneg (mean_nonneg fun _ _ => by positivity) _

theorem holder_mean (hk : 0 < k) (hm : 0 < (family q σ).card) (A B : DC q → ℂ) :
    (average q σ (fun χ => A χ * conj (B χ))).re ≤
      normAt k q σ A * (mean q σ (fun χ => ‖B χ‖^(2*k)))^(((2*k:ℕ):ℝ)⁻¹) := by
  rw [average_re]
  apply le_trans (b := mean q σ fun χ => ‖A χ‖ * ‖B χ‖)
  · apply mean_mono
    intro χ _
    exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul,Complex.norm_conj])
  let N := ((family q σ).card:ℝ)
  let p := exponent k
  let r := ((2*k:ℕ):ℝ)
  have hn : 0 < N := by unfold N; positivity
  have he := Real.inner_le_Lp_mul_Lq_of_nonneg (family q σ) (conjugate hk)
    (f := fun χ => ‖A χ‖) (g := fun χ => ‖B χ‖)
    (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
  simp only [one_div,Real.rpow_natCast] at he
  rw [mean,normAt,mean,mean]
  apply (div_le_div_of_nonneg_right he hn.le).trans_eq
  rw [Real.div_rpow (by positivity) hn.le,Real.div_rpow (by positivity) hn.le,one_div,
    div_mul_div_comm,← Real.rpow_add hn,(conjugate hk).inv_add_inv_eq_one,Real.rpow_one]

theorem holder_bound (hk : 0 < k) (hm : 0 < (family q σ).card)
    (A B : DC q → ℂ) {T : ℝ} (ht : 0 ≤ T)
    (hb : mean q σ (fun χ => ‖B χ‖^(2*k)) ≤ k.factorial*T^k) :
    2*(average q σ (fun χ => A χ * conj (B χ))).re ≤
      (factorialRoot k * normAt k q σ A)^2 + T := by
  have hc := factorialRoot_pos k
  have ha := normAt_nonneg k q σ A
  have he : (mean q σ (fun χ => ‖B χ‖^(2*k)))^(((2*k:ℕ):ℝ)⁻¹) ≤ factorialRoot k * √T := by
    rw [Real.rpow_inv_le_iff_of_pos (mean_nonneg (fun _ _ => by positivity)) (by positivity)
      (by positivity),Real.rpow_natCast,mul_pow,factorialRoot_pow hk,
      pow_mul,Real.sq_sqrt ht]
    exact hb
  have hs := (holder_mean hk hm A B).trans (mul_le_mul_of_nonneg_left he ha)
  linarith [sq_nonneg (factorialRoot k * normAt k q σ A - √T),Real.sq_sqrt ht]

theorem smooth_upper (hk : 0 < k) (C : ℝ) (hα : 0 < α) (ha : 0 < a)
    (hw : Cutoff w 1) (hw' : Smooth.energy w ≤ 1) (hΦ : Cutoff Φ 2) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {H : ℝ}, 0 < X → 0 < H →
      Gaussian.Admissible k q X H C α → ∀ σ : Sign,
        mean q σ (fun χ => ‖Gaussian.smoothTest X H (Gaussian.edgeLength X q H) w Φ χ‖^(2*k)) ≤
          k.factorial * (X*H*(Smooth.energy Φ+a))^k := by
  have hp := Smooth.energy_nonneg Φ
  have h₀ := Smooth.energy_nonneg w
  have hu : Gaussian.gaussianMass k w Φ < k.factorial * (Smooth.energy Φ + a)^k := by
    have hl := (mul_le_of_le_one_left hp hw').trans_lt (lt_add_of_pos_right _ ha)
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hl (mul_nonneg h₀ hp) hk.ne')
      (by exact_mod_cast Nat.factorial_pos k : (0:ℝ) < k.factorial)
  filter_upwards [Gaussian.proposition_12_3 hk C hα hw hΦ (sub_pos.mpr hu)]
    with X h q H hx hh hr σ
  have he := (abs_lt.mp (h q H hr σ)).2
  rw [sub_lt_sub_iff_right,Gaussian.normalizedMoment, div_lt_iff₀ (by positivity)] at he
  exact he.le.trans_eq (by rw [mul_pow (X*H)]; ring)

end Fractional


end
end PrimeVariance
