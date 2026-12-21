module

public import PrimeVariance.PhaseWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Inversion for each reduced fraction in the finite model -/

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
variable {m : ℕ} [NeZero m] {V : Box k} {i₀ j₀ : Fin k}
variable {S : Finset Nat.Primes} {α ε : ℝ}
variable {d j e f l r₀ : ℕ} {P J : ℝ} {p₀ : Nat.Primes} {Z : ℕ → ℂ}

def bandWeight (H Y : ℝ) (w : 𝓢(ℝ, ℂ)) (l : ℕ) :=
  w ((Real.log l - Real.log Y)/H)

def weight (H Y : ℝ) (w : 𝓢(ℝ, ℂ)) (l : ℕ) := sharp l * bandWeight H Y w l

def coeff (H Y : ℝ) (w : 𝓢(ℝ, ℂ)) (a d : ℕ) :=
  (1 / (a.totient:ℂ)) * (sharp d * bandWeight H Y w (a*d))

def waveMode (q : ℕ) (Y : ℝ) (W : 𝓢(ℝ, ℂ)) (Z : ℕ → ℂ) (d j : ℕ) :=
  if 0 < j ∧ j.Coprime (d*q) then W (j * Y / d) * ratio Z d j else 0

def raw (H Y : ℝ) (w W : 𝓢(ℝ, ℂ)) (x : Sample S m) (a d j : ℕ) (v : Freq) :=
  spectral H (Real.log Y) w W v *
    (localWeight (sH H v) a * rationalWeight x (aH H v) (bH H v) d j)

def front (x : Sample S m) (a d j : ℕ) :=
  ((d:ℂ) * radius d * radius j) * (1 / (a.totient:ℂ)) * (sharp d * ratio (phaseN x) d j)

theorem atten_damp (ha : 0 < l) (hd : 0 < d) (hj : 0 < j) (H : ℝ) (v : Freq) :
    atten l (sH H v) * atten d (aH H v) * atten j (bH H v) =
      damp H (Real.log (l*d:ℕ)) (Real.log (l*j:ℕ)) v := by
  simp only [atten,← Complex.exp_add,damp,Nat.cast_mul,
    Real.log_mul (by positivity : (l:ℝ) ≠ 0) (by positivity : (d:ℝ) ≠ 0),
    Real.log_mul (by positivity : (l:ℝ) ≠ 0) (by positivity : (j:ℝ) ≠ 0),Complex.ofReal_add]
  congr 1
  unfold aH
  ring

theorem raw_eq (ha : 0 < l) (hd : 0 < d) (hj : 0 < j) (hc : j.Coprime d)
    (H Y : ℝ) (w W : 𝓢(ℝ, ℂ)) (x : Sample S m) (v : Freq) :
    raw H Y w W x l d j v =
      (spectral H (Real.log Y) w W v *
        damp H (Real.log (l*d:ℕ)) (Real.log (l*j:ℕ)) v) * front x l d j := by
  rw [raw,rationalWeight,ite_eq_left hc,← atten_damp ha hd hj]
  unfold localWeight firstWeight secondWeight front ratio attenHalf
  ring

theorem raw_int (ha : 0 < l) (hd : 0 < d) (hj : 0 < j) (hH : 2 ≤ H)
    (hw : HasCompactSupport (⇑w)) (Y : ℝ) (W : 𝓢(ℝ, ℂ)) (x : Sample S m) :
    Integrable (raw H Y w W x l d j) := by
  by_cases hc : j.Coprime d
  · have he (a b : ℝ) : Integrable fun v => spectral H (Real.log Y) w W v * damp H a b v := by
      have hh : Continuous (damp H a b) := by unfold damp aH bH sH; fun_prop
      exact (spectral_int hH hw W _).mul_bdd hh.aestronglyMeasurable
        (Eventually.of_forall (fun v => (norm_damp H a b v).le))
    have ht := funext (raw_eq ha hd hj hc H Y w W x)
    rw [ht]
    exact (he _ _).mul_const _
  · unfold raw
    simp only [rationalWeight,ite_eq_right hc,mul_zero]
    exact integrable_zero _ _ _

theorem log_eval (ha : 0 < l) (hd : 0 < d) (hj : 0 < j) (hY : 0 < Y) :
    Real.exp (Real.log (l*j:ℕ) + Real.log Y - Real.log (l*d:ℕ)) = j*Y/d := by
  rw [Real.exp_sub,Real.exp_add,Real.exp_log (by positivity),Real.exp_log hY,
    Real.exp_log (by positivity),Nat.cast_mul,Nat.cast_mul]
  field_simp

theorem real_scale (hd : 0 < d) (hj : 0 < j) (hY : 0 < Y) :
    (d:ℝ) * radius d * radius j * √(j*Y/d) = √Y := by
  rw [radius,radius,Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity)]
  field_simp
  rw [Real.sq_sqrt (by positivity)]

theorem log_eval_scaled (ha : 0 < l) (hd : 0 < d) (hj : 0 < j) (hY : 0 < Y)
    (W : 𝓢(ℝ, ℂ)) :
    logSpace (1/2) W (Real.log (l*j:ℕ)+Real.log Y-Real.log (l*d:ℕ)) *
      ((d:ℂ) * radius d * radius j) = √Y * W (j*Y/d) := by
  rw [logSpace,one_div,inv_mul_eq_div,Real.exp_half,log_eval ha hd hj hY,
    mul_right_comm,← Complex.ofReal_natCast,← Complex.ofReal_mul,← Complex.ofReal_mul,
    ← Complex.ofReal_mul,mul_comm (√_),real_scale hd hj hY]



theorem raw_integral (ha : 0 < l) (hd : 0 < d) (hj : 0 < j) (hjq : j.Coprime q)
    (hH : 2 ≤ H) (hw : HasCompactSupport (⇑w)) (hY : 0 < Y)
    (W : 𝓢(ℝ, ℂ)) (x : Sample S m) :
    (∫ v, raw H Y w W x l d j v) =
      √Y * (coeff H Y w l d * waveMode q Y W (phaseN x) d j) := by
  by_cases hc : j.Coprime d
  · have hm := Nat.coprime_mul_iff_right.mpr ⟨hc,hjq⟩
    rw [waveMode,ite_eq_left ⟨hj,hm⟩]
    simp_rw [raw_eq ha hd hj hc,integral_mul_const,mellin_inv hH hw]
    rw [coeff,bandWeight,front]
    have he := log_eval_scaled ha hd hj hY W
    linear_combination w ((Real.log (l*d:ℕ)-Real.log Y)/H) * (1/(l.totient:ℂ)) *
      sharp d * ratio (phaseN x) d j * he
  · have hn : ¬ (0 < j ∧ j.Coprime (d*q)) :=
      fun h => hc (Nat.coprime_mul_iff_right.mp h.2).1
    simp only [raw,rationalWeight,ite_eq_right hc,waveMode,ite_eq_right hn,mul_zero,
      integral_zero]

end Gaussian

end
end PrimeVariance
