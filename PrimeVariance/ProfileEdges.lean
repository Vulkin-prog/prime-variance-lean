module

public import PrimeVariance.ConductorFamily
public import PrimeVariance.Remainder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Partial summation with translated cutoffs -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Vaughan

open Mixed
open scoped Real SchwartzMap FourierTransform Topology

variable {ι : Type*} {F : Finset ι} {s t u v I : Finset ℕ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G V δ ε η ξ θ β a₀ b₀ x y z : ℝ}
variable {d q r e a n m j k p i l o : ℕ} {χ : DC q} {σ c : Sign}
variable {f g b : ℕ → ℂ} {ω : ι → ℕ → ℂ} {w : ι → ℝ} {J : ι → ℕ → ℕ → ℂ}
variable {W Φ : 𝓢(ℝ, ℂ)}
variable {A₀ B₀ : ArithmeticFunction ℝ}
variable {E Δ : ℝ}
variable {h l₀ v₀ p₀ u₀ t₀ s₀ N₀ : ℕ} {k₀ : ℤ}

open Exc Smooth


theorem Profile.mono (hw : Profile W A) (hab : A ≤ B) :
    Profile W B := ⟨hw.nn.trans hab,hw.direct.mono hab,hw.dual.mono hab⟩

theorem add_step (hw : Paired.StepBound W A) (hΦ : Paired.StepBound Φ B) :
    Paired.StepBound (W + Φ) (A+B) := by
  intro R H hr hl hu n
  have he : Paired.step (W+Φ) H n = Paired.step W H n + Paired.step Φ H n := by
    simp only [Paired.step,Paired.sample,add_apply]
    ring
  rw [he,add_mul,add_div]
  exact (norm_add_le _ _).trans (add_le_add (hw hr hl hu _) (hΦ hr hl hu _))

theorem add_steps (hw : Paired.TwoSteps W A) (hΦ : Paired.TwoSteps Φ B) :
    Paired.TwoSteps (W + Φ) (A+B) := by
  refine ⟨add_step hw.pos hΦ.pos,?_⟩
  rw [show reflect (W+Φ) = reflect W + reflect Φ by ext; simp [reflect_apply]]
  exact add_step hw.neg hΦ.neg

theorem Profile.add (hw : Profile W A) (hΦ : Profile Φ B) : Profile (W+Φ) (A+B) := by
  refine ⟨add_nonneg hw.nn hΦ.nn,?_,?_⟩
  · rw [show conjugate (W+Φ) = conjugate W + conjugate Φ by ext; simp [conjugate_apply]]
    exact add_steps hw.direct hΦ.direct
  · rw [FourierTransform.fourier_add]
    exact add_steps hw.dual hΦ.dual

def displacement (c : Sign) (X : ℝ) (i : ℕ) := -((orient c i : ℝ)/X)

def line (c : Sign) (f : ℕ → ℂ) (Φ : 𝓢(ℝ,ℂ)) (X : ℝ) (i : ℕ) :=
  f i • shift Φ (displacement c X i)

theorem displacement_le (hx : 0 < X) (hi : (i:ℝ) ≤ 2*X) (c : Sign) :
    |displacement c X i| ≤ 2 := by
  rw [displacement,abs_neg,abs_div,abs_of_pos hx,div_le_iff₀ hx]
  cases c <;> simpa [orient] using hi

theorem displacement_diff (hx : 0 < X) (i : ℕ) (c : Sign) :
    |displacement c X i - displacement c X (i+1)| = 1/X := by
  unfold displacement
  rw [neg_sub_neg,← sub_div,abs_div,abs_of_pos hx]
  have he : |(orient c (i+1) : ℝ) - (orient c i : ℝ)| = 1 := by
    cases c <;> simp [orient]
  rw [he]

theorem Shifts.next (hΦ : Shifts Φ A) (hx : 0 < X) (hi : ((j+1:ℕ):ℝ) ≤ 2*X)
    (hj : ‖f j‖ ≤ D) (c : Sign) :
    Profile (line c f Φ X j - line c f Φ X (j+1))
      (A * (‖f (j+1) - f j‖ + D*(1/X))) := by
  let u := displacement c X j
  let v := displacement c X (j+1)
  have hu : |u| ≤ 2 := displacement_le hx (by push_cast at hi; linarith) _
  have hv : |v| ≤ 2 := displacement_le hx hi _
  have h₁ := (hΦ.one v hv).scale (f j-f (j+1))
  have h₂ := (hΦ.two u v hu hv).scale (f j)
  have he : line c f Φ X j - line c f Φ X (j+1) =
      (f j-f (j+1)) • shift Φ v + f j • (shift Φ u - shift Φ v) := by
    ext x; simp only [line,u,v,smul_apply,sub_apply,add_apply,smul_eq_mul]; ring
  rw [he]
  refine (h₁.add h₂).mono ?_
  have hA := hΦ.pos
  rw [norm_sub_rev (f j),show |u-v| = 1/X from displacement_diff hx j c]
  linarith only [mul_le_mul_of_nonneg_right hj (show 0 ≤ A*(1/X) by positivity)]

theorem Shifts.edges (hΦ : Shifts Φ A) (hx : 0 < X) (hd : 0 < D)
    (hf : Samples 0 N₀ f D) (hN : (N₀:ℝ) ≤ 2*X) (c : Sign) :
    ∃ b : ℕ → ℝ, (∀ i ∈ Icc 1 N₀, 0 < b i) ∧ (∑ i ∈ Icc 1 N₀, b i) ≤ 4*D ∧
      ∀ i ∈ Icc 1 N₀, Profile (edge N₀ (line c f Φ X) i) (A*b i) := by
  let a (i : ℕ) := ‖f (i+1)-f i‖ + D*(1/X)
  refine ⟨fun i => if i = N₀ then D else a i,fun _ _ => ?_,?_,?_⟩
  · dsimp only [a]; split <;> positivity
  · apply edge_total (by positivity)
    unfold a
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Ico]
    have hn := (Nat.cast_le.mpr (Nat.sub_le N₀ 1)).trans hN
    have hv : ∑ i ∈ Ico 1 N₀, ‖f (i+1) - f i‖ ≤ D := hf.variation
    apply (add_le_add_left (add_le_add hv
      (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ D*(1/X)))) _).trans_eq
    field_simp
    ring
  · intro j hj
    have hs := hf.sup j (mem_Ioc.mpr (mem_Icc.mp hj))
    dsimp only [edge]
    split
    · have h₁ := hΦ.one _ (displacement_le hx ((Nat.cast_le.mpr (mem_Icc.mp hj).2).trans hN) c)
      exact (h₁.scale (f j)).mono (by rw [mul_comm A]; exact mul_le_mul_of_nonneg_right hs hΦ.pos.le)
    · have hh : j+1 ≤ N₀ := by have := (mem_Icc.mp hj).2; omega
      exact hΦ.next hx ((Nat.cast_le.mpr hh).trans hN) hs c


def Compact (W : 𝓢(ℝ,ℂ)) : Prop := ∀ x : ℝ, 4 < |x| → W x = 0

theorem compact_line (hΦ : Cutoff Φ 2) (hx : 0 < X) (hi : (i:ℝ) ≤ 2*X) :
    Compact (line c f Φ X i) := by
  intro x h
  rw [line,smul_apply,shift_off hΦ (displacement_le hx hi _) x h,smul_zero]

theorem compact_edge (hΦ : Cutoff Φ 2) (hx : 0 < X) (hN : (N₀:ℝ) ≤ 2*X)
    (hj : j ∈ Icc 1 N₀) : Compact (edge N₀ (line c f Φ X) j) := by
  intro x h
  have hh := (mem_Icc.mp hj).2
  have he := (Nat.cast_le.mpr hh).trans hN
  unfold edge
  split
  · exact compact_line hΦ hx he x h
  · have he' := (Nat.cast_le.mpr (show j+1 ≤ N₀ by omega)).trans hN
    rw [sub_apply,compact_line hΦ hx he x h,compact_line hΦ hx he' x h,sub_zero]

theorem edge_identity (c : Sign) (f : ℕ → ℂ) (Φ : 𝓢(ℝ,ℂ)) (X : ℝ)
    {n : ℕ} (hn : n ∈ Icc 1 N₀) (k : ℤ) :
    joint c r f (translate Φ 0 X) n k =
      ∑ j ∈ Icc 1 N₀ with n ≤ j, edge N₀ (line c f Φ X) j (k / (X/r)) := by
  rw [← _root_.sum_apply,edge_sum _ hn]
  rw [line,smul_apply,smul_eq_mul,shift_apply,joint,translate,displacement]
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,sub_zero,div_div_eq_mul_div,sub_neg_eq_add,
    add_div,add_comm]

end Vaughan

end
end PrimeVariance
