module

public import PrimeVariance.LogCells
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A discrete hybrid large sieve on a logarithmic interval -/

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
variable {d q r e a n m j k p i l o J h b₁ b₂ l₁ l₂ r₁ r₂ : ℕ} {χ : DC q} {σ c : Sign}
variable {f g b : ℕ → ℂ} {ω : ι → ℕ → ℂ} {w : ι → ℝ} {Λ₀ : ℕ → ℝ}
variable {W Φ : 𝓢(ℝ, ℂ)} {φ ψ : ℝ → ℂ}
variable {A₀ B₀ C₀ D₀ : ArithmeticFunction ℝ}
variable {E Δ : ℝ} {v₁ τ ρ ν ℓ₀ α : ℝ} {w₁ w₂ : ι → ℂ}
variable {W₀ : ℝ} {a₁ a₂ a₃ : ι → ℂ} {t₀ i₀ j₀ : ℤ}

def modulation (t : ℤ) (i : ℕ) : ℂ :=
  if i = 0 then 0 else phase (t * (Real.log i/128))

theorem modulation_mul (t : ℤ) (i j : ℕ) :
    modulation t (i*j) = modulation t i * modulation t j := by
  by_cases hi : i = 0
  · simp [modulation,hi]
  by_cases hj : j = 0
  · simp [modulation,hj]
  have hi' : (i:ℝ) ≠ 0 := by positivity
  have hj' : (j:ℝ) ≠ 0 := by positivity
  simp only [modulation,mul_ne_zero hi hj,hi,hj,ite_false,Nat.cast_mul,Real.log_mul hi' hj',
    add_div,mul_add,phase_add]

theorem modulation_norm (t : ℤ) (hi : 0 < i) : ‖modulation t i‖ = 1 := by
  simp [modulation,hi.ne']

def heights (J : ℕ) : Finset ℤ := Icc (-(J:ℤ)) J

theorem heights_range {A : Type*} [AddCommMonoid A] (J : ℕ) (g : ℤ → A) :
    ∑ t ∈ heights J, g t = ∑ m ∈ range (2*J+1), g ((m:ℤ)-J) := by
  refine sum_nbij' (fun t => (t+J).toNat) (fun m => (m:ℤ)-J) ?_ ?_ ?_ ?_ (fun a ha => congrArg g (by simp only [heights,mem_Icc] at ha; omega))
  all_goals simp only [heights,mem_Icc,mem_range]; intros; omega

theorem heights_card (hJ : 0 < J) : ((heights J).card:ℝ) ≤ 3*J := by
  have ht := heights_range J (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one,card_range,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_one] at ht
  linarith [show (1:ℝ) ≤ J by exact_mod_cast hJ]

def film (ω : ι → ℕ → ℂ) (r : ℤ × ι) (i : ℕ) : ℂ := ω r.2 i * modulation r.1 i

theorem LocalSieve.film_mul (hs : LocalSieve F ω D) (r : ℤ × ι) (i j : ℕ) :
    film ω r (i*j) = film ω r i * film ω r j := by
  simp only [film,hs.mul,modulation_mul]
  ring

theorem modulation_shift (x : ℝ) (J m : ℕ) (hi : 0 < i) :
    modulation ((m:ℤ)-J) i =
      phase (m*(x/128)) * (modulation (-(J:ℤ)) i * phase (m*point x i)) := by
  simp only [modulation,hi.ne',ite_false,← phase_add,Int.cast_sub,Int.cast_neg,Int.cast_natCast,point]
  congr 1
  ring

def hybridConstant : ℝ := Real.exp (2*π)^2 * 4096

theorem hybridConstant_pos : 0 < hybridConstant := by unfold hybridConstant; positivity

theorem LocalSieve.grid (hs : LocalSieve F ω D) (hn : 0 < n) (hm : 0 ≤ M)
    (ht : Within s M) (hx : ∀ i ∈ s, 0 ≤ point x i ∧ point x i < 1) :
    SieveBound (range n ×ˢ F) s (fun r i => ω r.2 i * phase (r.1 * point x i))
      (Real.exp (2*π)^2*(n*(28*(1+128*M/n)+16*D))) := by
  have := hs.one
  refine cell_sieve hn (by positivity) hx fun j _ => ?_
  obtain ⟨a,ha⟩ := cell_support hn ht (fun i hi => (hx i hi).1) j
  exact hs.bound (le_add_of_nonneg_right (by positivity)) ha

theorem LocalSieve.hybrid (hs : LocalSieve F ω D) (hj : 0 < J) (hm : 0 ≤ M)
    (ht : Within s M) (hx : ∀ i ∈ s, 0 ≤ point x i ∧ point x i < 1) :
    SieveBound (heights J ×ˢ F) s (film ω) (hybridConstant*(J*D+M)) := by
  let n := 2*J+1
  have hn : 0 < n := by omega
  have hd := hs.one
  have hh : Real.exp (2*π)^2*(n*(28*(1+128*M/n)+16*D)) ≤ hybridConstant*(J*D+M) := by
    have hu : (n:ℝ) ≤ 3*J := by unfold n; push_cast; linarith [show (1:ℝ) ≤ J by exact_mod_cast hj]
    unfold hybridConstant
    rw [mul_assoc (Real.exp _ ^ 2) 4096]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h₀ : (n:ℝ)*(128*M/n) = 128*M := mul_div_cancel₀ _ (by positivity)
    linarith only [h₀,mul_le_mul_of_nonneg_right hu (zero_le_one.trans hd),
      le_mul_of_one_le_right (Nat.cast_nonneg J) hd,hu,hm,Nat.cast_nonneg (α := ℝ) J]
  intro z
  let w := fun i => z i * modulation (-(J:ℤ)) i
  have hw : (∑ i ∈ s, ‖w i‖^2) = ∑ i ∈ s, ‖z i‖^2 :=
    sum_congr rfl fun i hi => by rw [show w i = _ from rfl,norm_mul,modulation_norm _ (ht i hi).1,mul_one]
  rw [← hw]
  refine le_trans (le_of_eq ?_) (((hs.grid hn hm ht hx).mono hh) w)
  rw [sum_product,heights_range,sum_product]
  refine sum_congr rfl fun m _ => sum_congr rfl fun u _ => ?_
  conv_rhs =>
    rw [← one_mul (‖_‖ : ℝ),← phase_norm (m*(x/128)),← norm_mul,mul_sum]
  congr 2
  exact sum_congr rfl fun i hi => by
    simp only [film,w,modulation_shift x J m (ht i hi).1]
    ring

end Height


end
end PrimeVariance
