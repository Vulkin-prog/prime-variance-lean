module

public import PrimeVariance.WindowExpansion
public import PrimeVariance.HeathBrown
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Heath-Brown at depth five and its dyadic expansion -/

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

variable {γ : ℝ → ℝ} {β₀ : ℝ}

def hbList (H : ℝ) (i : ℕ) :=
  List.replicate (i+1) (low H muReal) ++ List.replicate i ones ++ [ArithmeticFunction.log]

def hbPiece (H : ℝ) (i : ℕ) := (hbList H i).prod

def hbRest (H : ℝ) := (high H muReal * ones)^5 * Λ

theorem piece_eq (H : ℝ) (i : ℕ) :
    hbPiece H i = (low H muReal)^(i+1) * ones^i * ArithmeticFunction.log := by
  simp [hbPiece,hbList,mul_assoc]

theorem heath_brown_five (H : ℝ) :
    Λ = (5:ℕ) • hbPiece H 0 - (10:ℕ) • hbPiece H 1 + (10:ℕ) • hbPiece H 2 -
      (5:ℕ) • hbPiece H 3 + hbPiece H 4 + hbRest H := by
  have he : high H muReal * ones = 1 - low H muReal * ones := by
    rw [high,sub_mul,show muReal * ones = 1 from coe_moebius_mul_coe_zeta]
  have hl : ArithmeticFunction.log = Λ * ones := vonMangoldt_mul_zeta.symm
  simp only [piece_eq,nsmul_eq_mul,Nat.cast_ofNat,hbRest,he,hl]
  ring

theorem remainder_zero (hh : 0 ≤ H) : Long (hbRest H) (H^5) := by
  have h := Sift.long_any (high_long muReal H) ones
  have he (k : ℕ) : Long ((high H muReal*ones)^(k+1)) (H^(k+1)) := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [pow_succ _ (k+1),pow_succ H (k+1)]
      exact Sift.long_mul ih h (by positivity) hh
  exact Sift.long_any (he 4) Λ

theorem piece_bound (hb : PartitionBounds H T K) (hs : Within s (H^5)) (hc : 0 ≤ C)
    (h : ∀ G, ProductBox G H T K → firstSum s F ω (product G) ≤ C)
    (hi : i ≤ 4) : firstSum s F ω (hbPiece H i) ≤ K^30*C := by
  have he (A : ArithmeticFunction ℝ) (ha : A ∈ hbList H i) : Expansion A H T K := by
    simp only [hbList,List.mem_append,List.mem_replicate,List.mem_singleton] at ha
    rcases ha with ((⟨_,rfl⟩|⟨_,rfl⟩)|rfl)
    · exact hb.mobius_expansion
    · exact hb.ones_expansion
    · exact hb.log_expansion
  have hl : (hbList H i).length ≤ 10 := by simp [hbList]; omega
  have hg : degree [] + 3*(hbList H i).length ≤ 30 := by simp [degree]; omega
  have hu := expand_list hb hs hc h _ he (fun p hp => by simp at hp) hg
  rw [show Sift.product [] = 1 by simp [Sift.product],mul_one,← pow_mul] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb.budget.one (by omega)) hc)

theorem first_add (A B : ArithmeticFunction ℝ) :
    firstSum s F ω (A+B) ≤ firstSum s F ω A + firstSum s F ω B := by
  unfold firstSum
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [map_add]; exact norm_add_le _ _

theorem first_sub (A B : ArithmeticFunction ℝ) :
    firstSum s F ω (A-B) ≤ firstSum s F ω A + firstSum s F ω B := by
  unfold firstSum
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [map_sub]; exact norm_sub_le _ _

theorem first_scale (k : ℕ) (A : ArithmeticFunction ℝ) :
    firstSum s F ω (k • A) = k * firstSum s F ω A := by
  unfold firstSum
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by rw [map_nsmul,nsmul_eq_mul,norm_mul,Complex.norm_natCast]

theorem expand_vonMangoldt (hb : PartitionBounds H T K) (hs : Within s (H^5)) (hc : 0 ≤ C)
    (h : ∀ G, ProductBox G H T K → firstSum s F ω (product G) ≤ C) :
    firstSum s F ω Λ ≤ K^31*C := by
  have he (i : ℕ) (hi : i ≤ 4) := piece_bound hb hs hc h hi
  have hz : firstSum s F ω (hbRest H) = 0 :=
    first_zero fun i hi => remainder_zero hb.range.pos.le i (hs i hi).2
  rw [heath_brown_five H]
  refine (first_add _ _).trans ?_
  rw [hz,add_zero]
  refine (first_add _ _).trans ((add_le_add (first_sub _ _) (he 4 (by decide))).trans ?_)
  refine (add_le_add_left (add_le_add_left (first_add _ _) _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (add_le_add_left (first_sub _ _) _) _) _).trans ?_
  simp only [first_scale,Nat.cast_ofNat]
  refine le_trans ?_ (hb.budget.inflate_mul (i:=30) (C:=31) (by norm_num) (by decide) hc)
  linarith only [he 0 (by decide),he 1 (by decide),he 2 (by decide),he 3 (by decide)]

end Height


end
end PrimeVariance
