module

public import PrimeVariance.PoleComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Jacobian and null sets for the matching coordinates -/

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

abbrev Vector (k : ℕ) := Fin k → ℝ
def splitPoints (k : ℕ) : Points k ≃ᵐ (Vector k × Vector k) :=
  MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin k)

theorem splitPoints_preserving (k : ℕ) : MeasurePreserving (splitPoints k) :=
  volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin k)

theorem ae_injective (k : ℕ) : ∀ᵐ V : Vector k, Function.Injective V := by
  have he (i j : Fin k) : ∀ᵐ V : Vector k, V i = V j → i = j := by
    by_cases h : i = j
    · exact Eventually.of_forall fun _ _ => h
    let K : Submodule ℝ (Vector k) :=
      { carrier := {V | V i = V j}
        add_mem' := fun {x y} hx hy => congrArg₂ (·+·) (show x i = _ from hx)
          (show y i = _ from hy)
        zero_mem' := rfl
        smul_mem' := fun s x hx => congrArg (s * ·) (show x i = _ from hx) }
    have hk : K ≠ ⊤ := by
      intro ht
      let V : Vector k := fun l => if l = i then 1 else 0
      have hm : V ∈ K := by rw [ht]; exact Submodule.mem_top
      change V i = V j at hm
      simp [V,Ne.symm h] at hm
    have ha : ∀ᵐ V : Vector k, V ∉ K := compl_mem_ae_iff.mpr (Measure.addHaar_submodule volume K hk)
    exact ha.mono fun _ hv hc => False.elim (hv hc)
  have hc : ∀ᵐ V : Vector k, ∀ i j, V i = V j → i = j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (he i)
  exact hc.mono fun _ hv _ _ => hv _ _

theorem ae_distinct (k : ℕ) : ∀ᵐ V : Box k, distinct V := by
  have ha : ∀ᵐ V : Vector k × Vector k, Function.Injective V.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_injective k)
  have hb : ∀ᵐ V : Points k, Function.Injective (fun i => (V i).2) :=
    (splitPoints_preserving k).quasiMeasurePreserving.ae ha
  exact Measure.quasiMeasurePreserving_fst.ae hb

theorem integral_splitPoints {f : Points k → ℂ} (hf : Integrable f) :
    (∫ V, f V) = ∫ y : Vector k, ∫ z : Vector k, f (fun i => (y i,z i)) := by
  have hh := (splitPoints_preserving k).symm
  have hi := (hh.integrable_comp_emb (splitPoints k).symm.measurableEmbedding).mpr hf
  simp only [Function.comp_def] at hi
  rw [← hh.integral_comp',Measure.volume_eq_prod,integral_prod _ hi]
  rfl

theorem integral_moved (hH : 0 < H) (U : Points k) {f : Points k → ℂ} (hf : Integrable f)
    (hi : Integrable (fun W : Points k => f (fun i => moved H (U i) (W i)))) :
    (∫ W : Points k, f (fun i => moved H (U i) (W i))) = (H:ℂ)^k * ∫ W, f W := by
  rw [integral_splitPoints hi,integral_splitPoints hf,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  let g (z : Vector k) := f (fun i => (y i,z i))
  let x : Vector k := fun i => (U i).2
  have he (z : Vector k) : f (fun i => moved H (U i) (y i,z i)) = g (x+H⁻¹ • z) := by
    simp only [moved,g,x,Pi.add_apply,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
  simp_rw [he]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun u => g (x+u)) hH.le,
    integral_add_left_eq_self g, Complex.real_smul,Complex.ofReal_pow]
  simp only [Vector,Module.finrank_pi,Fintype.card_fin,g]

theorem integral_chart (hH : 0 < H) (σ : Equiv.Perm (Fin k)) {f : Box k → ℂ}
    (hf : Integrable f) (hi : Integrable (fun V => f (chart H σ V))) :
    (∫ V, f (chart H σ V)) = (H:ℂ)^k * ∫ V, f V := by
  have hr := ((rearrange_preserving σ).integrable_comp_emb
    (rearrange σ).measurableEmbedding).mpr hf
  simp only [Function.comp_def] at hr
  rw [← (rearrange_preserving σ).integral_comp' f,
    Measure.volume_eq_prod,integral_prod _ hi,integral_prod _ hr,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae,hr.prod_right_ae] with U hu hv
  exact integral_moved hH U hv hu


def zMass (V : Box k) := ∏ i, major (V.2 i).2

theorem zMass_pos (V : Box k) : 0 < zMass V := prod_pos fun _ _ => major_pos _

theorem along_chart (hH : 0 < H) (σ : Equiv.Perm (Fin k)) (V : Box k) :
    along H σ (chart H σ V) = H^(2*k) * zMass V := by
  have he (v w : Freq) : (sep H v (moved H v w))⁻¹^2 = H^2*major w.2 := by
    simp only [sep,moved,bracket,sub_add_cancel_left,abs_neg,abs_div,abs_of_pos hH,major]
    rw [← one_div H,← add_div,inv_div,div_pow,div_eq_mul_inv]
  simp only [along,chart,rearrange_left,rearrange_right,localBox,he,zMass,
    prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,pow_mul]

def partition (H : ℝ) (σ : Equiv.Perm (Fin k)) (V : Box k) := along H σ V / total H V

theorem partition_pos (hH : 0 < H) (σ : Equiv.Perm (Fin k)) (V : Box k) :
    0 < partition H σ V := div_pos (along_pos hH σ V) (total_pos hH V)

theorem partition_le (hH : 0 < H) (σ : Equiv.Perm (Fin k)) (V : Box k) :
    partition H σ V ≤ 1 :=
  (div_le_one (total_pos hH _)).mpr (single_le_sum
    (fun τ _ => (along_pos hH τ V).le) (mem_univ σ))

theorem partition_sum (hH : 0 < H) (V : Box k) : ∑ σ, partition H σ V = 1 := by
  simp only [partition,← sum_div]
  exact div_self (total_pos hH V).ne'

theorem partition_continuous (hH : 0 < H) (σ : Equiv.Perm (Fin k)) :
    Continuous (partition H σ) := by
      have ha (σ : Equiv.Perm (Fin k)) : Continuous (along H σ) := by
        unfold along
        apply continuous_finsetProd
        intro i _
        exact (Continuous.inv₀ (by unfold sep bracket; fun_prop) (fun _ =>
          (sep_pos hH _ _).ne')).pow _
      exact (ha σ).div (continuous_finsetSum _ fun τ _ => ha τ)
        (fun V => (total_pos hH V).ne')

theorem partition_int (hH : 0 < H) {f : Box k → ℂ} (hf : Integrable f) (σ : Equiv.Perm (Fin k)) :
    Integrable fun V : Box k => f V * partition H σ V := by
    have hc := partition_continuous hH σ
    apply hf.norm.mono' (hf.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp hc).aestronglyMeasurable)
    filter_upwards with V
    rw [Pi.mul_apply,Function.comp_apply,norm_mul,Complex.norm_real,Real.norm_of_nonneg (partition_pos hH σ V).le]
    exact mul_le_of_le_one_right (norm_nonneg _) (partition_le hH _ _)

theorem integral_partition (hH : 0 < H) {f : Box k → ℂ} (hf : Integrable f) :
    (∫ V, f V) = ∑ σ : Equiv.Perm (Fin k), ∫ V, f V * partition H σ V := by
  rw [← integral_finsetSum _ (fun σ _ => partition_int hH hf σ)]
  simp only [← mul_sum,← Complex.ofReal_sum,partition_sum hH,Complex.ofReal_one,mul_one]

end Gaussian

end
end PrimeVariance
