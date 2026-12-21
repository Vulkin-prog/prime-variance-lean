module

public import PrimeVariance.EulerChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The primes dividing the modulus on a matching surface -/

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

def variation (k : ℕ) := 2 * (2*(2*200*200:ℝ))^k * invVar k

theorem variation_pos (k : ℕ) : 0 < variation k := by unfold variation invVar; positivity

theorem correction_bound (hp : 2 ≤ p) (hH : 0 < H)
    (hD : rate p H V / p ≤ D)
    (hf : ∀ (x : ZMod m) (i : Fin k),
      PairBound D (2*200*200)
        (factor q p n H (root x) (V.1 i) * conj (factor q p n H (root x) ((localBox H V).2 i)))
        (baseFactor p * conj (baseFactor p))) (σ : Equiv.Perm (Fin k)) :
    ‖correction m q p n H (chart H σ V) - 1‖ ≤ variation k * D := by
  have hd := (div_nonneg (rate_nonneg hp hH V) (by positivity : 0 ≤ (p:ℝ))).trans hD
  have he (x : ZMod m) : PairBound D ((2*(2*200*200))^k)
      (bundle (factor q p n H (root x)) (localBox H V)) (unshifted k p) := by
    have hu := PairBound.prod univ hd (fun i _ => hf x i)
    simp only [prod_mul_distrib,← map_prod,card_univ,Fintype.card_fin,prod_const] at hu
    rw [bundle,unshifted,mul_pow (baseFactor p),← map_pow]
    exact hu
  have hh := ((PairBound.mean he).mul ((inverse_variation hp hH (chart_control hp hH V)).scale hD)).diff
  rw [avg_const,unshifted_cancel hp] at hh
  rw [correction_chart]
  exact hh

theorem bad_pair (hp : 2 ≤ p) (hH : 0 < H) {v : Freq} {x : ℝ}
    (h : matched (speed H V) H v x) :
    PairBound (rate p H V / p) 200 (badFactor p H v) (baseFactor p) := by
  have hb := atten_bound (p := p) (by omega) (s := sH H v) (by simp; positivity)
  have he := h.s.atten_dist hp
  rw [atten_zero] at he
  have hw := (prev_bound hp).trans (by linarith [radius_small hp] : (2:ℝ)*radius p^2 ≤ 1)
  refine ⟨?_,(baseFactor_bound hp).trans (by norm_num),?_⟩
  · rw [badFactor,div_eq_mul_inv]
    apply (norm_add_le _ _).trans
    rw [norm_one,norm_mul]
    nlinarith [norm_nonneg (atten p (sH H v)),norm_nonneg ((p:ℂ)-1)⁻¹]
  · rw [badFactor,baseFactor_eq hp,div_eq_mul_inv,add_sub_add_left_eq_sub,← sub_one_mul,norm_mul]
    have hh := mul_le_mul he (prev_bound hp) (norm_nonneg _) (rate_nonneg hp hH V)
    apply hh.trans
    have hd := rate_nonneg hp hH V
    rw [radius_sq,div_eq_mul_inv]
    exact (show rate p H V * (2*(p:ℝ)⁻¹) = 2 * (rate p H V * (p:ℝ)⁻¹) by ring).le.trans
      (by gcongr; norm_num)

theorem bad_bound (hp : 2 ≤ p) (hq : p ∣ q) (hH : 0 < H)
    (m n : ℕ) [NeZero m] (σ : Equiv.Perm (Fin k)) (V : Box k) :
    ‖correction m q p n H (chart H σ V) - 1‖ ≤ variation k * (rate p H V / p) := by
  apply correction_bound hp hH le_rfl
  intro x i
  simp only [factor,ite_eq_left hq]
  obtain ⟨ha,hb⟩ := matched_indices hH V i
  exact (bad_pair hp hH ha).mul (bad_pair hp hH hb).conjugate


end Gaussian

end
end PrimeVariance
