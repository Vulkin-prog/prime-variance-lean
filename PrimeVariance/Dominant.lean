module

public import PrimeVariance.SpectralBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An integrable majorant in each set of matching coordinates -/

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
variable {v₁ v₂ : Freq} {T g : ℝ} {z : ℂ}
variable {V : Box k} {i j : Fin k}

def benchmark (V : Box k) := Real.sqrt (volumeSize V) / (volumeSize V)^2

theorem volume_pos (V : Box k) : 0 < volumeSize V := zero_lt_one.trans_le (volume_one V)

theorem benchmark_pos (V : Box k) : 0 < benchmark V := by
  have := volume_pos V
  unfold benchmark
  positivity

theorem section_power_int (k : ℕ) :
    Integrable fun U : Points k => sectionSize U ^ (-(3/2):ℝ) := by
  have hi := integrable_one_add_norm (μ := (volume : Measure ℝ))
    (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 3/2)
  have he : Integrable fun v : Freq => size v ^ (-(3/2):ℝ) := by
    have hh := hi.mul_prod hi
    simp only [Real.norm_eq_abs] at hh
    simp only [size,Real.mul_rpow (by positivity : 0 ≤ 1+|(_ : ℝ)|)
      (by positivity : 0 ≤ 1+|(_ : ℝ)|)]
    exact hh
  have hh (U : Points k) : sectionSize U ^ (-(3/2):ℝ) =
      ∏ i, size (U i) ^ (-(3/2):ℝ) :=
    (Real.finsetProd_rpow univ (fun i => size (U i)) (fun _ _ => zero_le_one.trans (size_one _)) _).symm
  simp_rw [hh]
  exact Integrable.fintype_prod (f := fun (_ : Fin k) (v : Freq) => size v ^ (-(3/2):ℝ))
    (μ := fun _ => volume) (fun _ => he)

theorem benchmark_int (k : ℕ) : Integrable (benchmark (k := k)) := by
  have he (V : Box k) : benchmark V = sectionSize V.1 ^ (-(3/2):ℝ) *
      sectionSize V.2 ^ (-(3/2):ℝ) := by
    rw [← Real.mul_rpow (zero_le_one.trans (section_one _)) (zero_le_one.trans (section_one _)),
      ← volumeSize,benchmark,show -(3/2:ℝ) = 1/2-2 by ring,Real.rpow_sub (volume_pos _),
      Real.rpow_two,Real.sqrt_eq_rpow]
  rw [funext he]
  exact (section_power_int k).mul_prod (section_power_int k)

theorem rearrange_size (σ : Equiv.Perm (Fin k)) (V : Box k) :
    volumeSize (rearrange σ V) = volumeSize V := by
  rw [volumeSize,volumeSize,sectionSize,sectionSize,
    ← Equiv.prod_comp σ (fun i => size ((rearrange σ V).2 i))]
  simp only [rearrange_left,rearrange_right,sectionSize]

theorem chart_size (H : ℝ) (σ : Equiv.Perm (Fin k)) (V : Box k) :
    volumeSize V ^ 2 * zMass V ≤ volumeSize (chart H σ V) ^ 2 := by
  rw [chart,rearrange_size,volumeSize,volumeSize,mul_pow,mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [sectionSize,sectionSize,zMass,← prod_pow,← prod_pow,← prod_mul_distrib]
  apply prod_le_prod₀ (fun i _ => mul_nonneg (sq_nonneg _) (major_pos _).le)
  intro i _
  simp only [localBox,size,moved,major,mul_pow]
  rw [mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
  exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right
    (abs_nonneg _)))

theorem majorize (hH : 0 < H) (σ : Equiv.Perm (Fin k)) (V : Box k)
    {b D E : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ D) (he : 0 ≤ E)
    (h₁ : volumeSize (chart H σ V) ^ (n+2) * b ≤ B)
    (h₂ : D ≤ A * spanBox (chart H σ V)^n * total H (chart H σ V))
    (h₃ : E ≤ C * Real.sqrt (volumeSize V)) :
    b * D * E * partition H σ (chart H σ V) / H^(2*k) ≤ B*A*C*benchmark V := by
  let U := chart H σ V
  have ht := total_pos hH U
  have hp := volume_pos U
  have hv := volume_pos V
  have hg := zMass_pos V
  have hs := zero_lt_one.trans_le (span_one U)
  have hB := le_trans (mul_nonneg (pow_nonneg hp.le _) hb) h₁
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left
    (nonneg_of_mul_nonneg_left (hd.trans h₂) ht) (pow_pos hs _)
  have hC := nonneg_of_mul_nonneg_left (he.trans h₃) (Real.sqrt_pos.mpr hv)
  have hh : b * spanBox U ^ n * zMass V ≤ B / volumeSize V ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = b * spanBox U ^ n * (volumeSize V ^ 2 * zMass V) := by ring
      _ ≤ b * volumeSize U ^ n * volumeSize U ^ 2 := by
        have := chart_size H σ V
        have := volume_span U
        gcongr
      _ ≤ B := by rw [mul_assoc b,← pow_add,mul_comm]; exact h₁
  calc
    _ ≤ b * (A * spanBox U^n * total H U) * (C * Real.sqrt (volumeSize V)) *
        partition H σ U / H^(2*k) := by
      have := partition_pos hH σ U
      gcongr
    _ = b * spanBox U ^ n * zMass V * A * C * Real.sqrt (volumeSize V) := by
      rw [partition,show along H σ U = _ from along_chart hH σ V]
      field_simp
    _ ≤ B / volumeSize V ^ 2 * A * C * Real.sqrt (volumeSize V) := by gcongr
    _ = _ := by unfold benchmark; ring


end Gaussian

end
end PrimeVariance
