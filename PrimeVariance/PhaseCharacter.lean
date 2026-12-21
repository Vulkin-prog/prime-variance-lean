module

public import PrimeVariance.PhaseBand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The smooth band and the primitive character polynomial -/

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
variable {s T : Finset ℕ} {a₀ : ℕ} {χ : DC q} {sign : Sign}

def liftChar (χ : DC q) (d : ℕ) := χ d

def whole (s : Finset ℕ) (H Y : ℝ) (w W : 𝓢(ℝ, ℂ)) (χ : DC q) :=
  packet s q H Y w (fun d => ∑' j, Smooth.mode W Y χ d j)

def shortPoly (s : Finset ℕ) (q : ℕ) (H Y J : ℝ) (w W : 𝓢(ℝ, ℂ)) (Z : ℕ → ℂ) :=
  partialPoly s (range (⌊J⌋₊+1)) q H Y w W Z

def smoothTest (X H P : ℝ) (w Φ : 𝓢(ℝ, ℂ)) (χ : DC q) :=
  test (band (X/q) P) (weight H (X/q) w) Φ X χ

theorem lift_mode (Y : ℝ) (W : 𝓢(ℝ, ℂ)) (χ : DC q) (d j : ℕ) :
    waveMode q Y W (liftChar χ) d j = Smooth.mode W Y χ d j := rfl

theorem short_lift (s : Finset ℕ) (H Y J : ℝ) (w W : 𝓢(ℝ, ℂ)) (χ : DC q) :
    shortPoly s q H Y J w W (liftChar χ) =
      packet s q H Y w (fun d => ∑ j ∈ range (⌊J⌋₊+1), Smooth.mode W Y χ d j) := rfl

theorem weight_split (ha : Squarefree l) (hc : l.Coprime d) (H Y : ℝ) (w : 𝓢(ℝ, ℂ)) :
    weight H Y w (l*d) * ArithmeticFunction.moebius l = coeff H Y w l d := by
  rw [weight,mul_right_comm,sharp_split ha hc,coeff,mul_assoc]

theorem test_poly [NeZero q] (hs : ∀ l ∈ s, Squarefree l)
    (hX : 0 < X) (hχ : χ ∈ family q sign) (hq : q ≠ 1)
    (H : ℝ) (w Φ : 𝓢(ℝ, ℂ)) :
    test s (weight H (X/q) w) Φ X χ =
      ((X/q:ℝ):ℂ) * gaussSum χ ZMod.stdAddChar *
      ∑ i ∈ nodes s q, coeff H (X/q) w i.1 i.2 *
        ∑' j, Smooth.mode (Smooth.G sign Φ) (X/q) χ i.2 j := by
  rw [test_eq _ _ _ hX,sum_slices hs q,nodes,sum_sigma,mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨haq,_,hsa⟩ := mem_locals.mp ha
  obtain ⟨hc,he⟩ := (mem_slice (Nat.pos_of_ne_zero hsa.ne_zero)).mp hd
  obtain ⟨had,_,hsd⟩ := Nat.squarefree_mul_iff.mp (hs _ he)
  rw [Smooth.ramTwist_split Φ X χ hsa.ne_zero hsd.ne_zero had haq,
    ← mul_assoc,weight_split hsa had,Smooth.ramTwist_parity Φ hX hχ hq
      (Nat.pos_of_ne_zero hsd.ne_zero) hc]
  exact mul_left_comm _ _ _

theorem test_whole [NeZero q] (hs : ∀ l ∈ s, Squarefree l)
    (hX : 0 < X) (hχ : χ ∈ family q sign) (hq : q ≠ 1)
    (H : ℝ) (w Φ : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ‖test s (weight H (X/q) w) Φ X χ‖^(2*k) =
      X^k * ‖whole s H (X/q) w (Smooth.G sign Φ) χ‖^(2*k) := by
  have hp := ((mem_family χ sign).mp hχ).1
  have := NeZero.pos q
  rw [test_poly hs hX hχ hq,whole,packet,pow_mul,pow_mul,← mul_pow]
  congr 1
  rw [norm_mul,mul_pow,norm_mul,mul_pow,Smooth.norm_gauss hp,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity)]
  field_simp

theorem mean_test [NeZero q] (hX : 0 < X) (hq : q ≠ 1) (H P : ℝ)
    (w Φ : 𝓢(ℝ, ℂ)) (k : ℕ) (σ : Sign) :
    mean q σ (fun χ => ‖smoothTest X H P w Φ χ‖^(2*k)) =
    X^k * mean q σ (fun χ => ‖whole (band (X/q) P) H (X/q) w (Smooth.G σ Φ) χ‖^(2*k)) := by
  rw [mean,mean,← mul_div_assoc,mul_sum]
  exact congrArg (fun z : ℝ => z / (family q σ).card) (sum_congr rfl fun χ hχ =>
    test_whole (fun _ hl => band_sqfree hl) hX hχ hq H w Φ k)


end Gaussian

end
end PrimeVariance
