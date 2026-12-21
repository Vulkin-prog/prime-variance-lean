module

public import PrimeVariance.SmoothHybrid
public import PrimeVariance.ConductorFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Hybrid moments for primitive characters with a fixed factor in the conductor -/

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

open MeasureTheory


open Vaughan LargeSieve

structure FamilyBounds (F : Finset ι) (ω : ι → ℕ → ℂ) (D B K : ℝ) : Prop where
  budget : Budget B K
  sieve : LocalSieve F ω D
  size : (F.card:ℝ) ≤ 4*D
  unit : ∀ i, ω i 1 = 1
  norm : ∀ i n, ‖ω i n‖ ≤ 1
  smooth : ∀ {J : ℕ}, 0 < J → (32*(J:ℝ)*D^2)^2 ≤ B →
    ∀ {φ : ℝ → ℂ}, Narrow φ → Profile φ K → ∀ {N : ℝ}, 1 ≤ N → (2*N)^2 ≤ B →
    ∑ r ∈ heights J ×ˢ F, ‖poly (pieces N) (evaluation φ N) (film ω r)‖^4 ≤
      K^28*((J:ℝ)*D*N^2)

theorem LocalSieve.enlarge (h : LocalSieve F ω D) (he : D ≤ E) : LocalSieve F ω E where
  one := h.one.trans he
  mul := h.mul
  bound := fun hn ht => (h.bound hn ht).mono (by gcongr)

theorem per_conductor [NeZero q] (hb : Budget B K) (hj : 0 < J)
    (hu : (32*(J:ℝ)*D^2)^2 ≤ B) (hq : (q:ℝ) ≤ 2*D) (hc : q ≠ 1)
    (hnw : Narrow φ) (hf : Profile φ K) (hn : 1 ≤ N) (hN : (2*N)^2 ≤ B) :
    ∑ χ : ↥(primitive q), ∑ m ∈ heights J, ‖polynomial φ N m χ.val‖^4 ≤
      K^27*((J:ℝ)*q*N^2) := by
  have hd : 0 ≤ D := by linarith
  have hl : (8*(J:ℝ)*q^2)^2 ≤ B := by
    refine le_trans ?_ hu
    exact pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq 2)
        (by positivity : 0 ≤ 8*(J:ℝ))).trans_eq (by ring)) _
  have hh := hnw.hybrid_fourth hb hj hc hf hn hN hl
  rw [sum_product] at hh
  rw [sum_comm]
  simpa only [sum_attach,← sum_coe_sort (primitive q)] using hh

theorem band_family [NeZero a] [NeZero e] (hs : Band s S a e) (hb : Budget B K) :
    FamilyBounds univ (values (fun i : ↥s => i.val*a)) (S^2*e) B K := by
  have : ∀ i : ↥s, NeZero i.val := hs.pos
  have hk := hb.pos
  have hS := zero_lt_one.trans_le hs.lower
  refine ⟨hb,(local_fixed (fun i : ↥s => i.val) Subtype.val_injective hs.lower
    (fun i => (hs.bounds _ i.property).2) a univ).enlarge
    (mul_le_mul_of_nonneg_left hs.ae (sq_nonneg S)),?_,?_,?_,?_⟩
  · rw [card_univ]
    exact hs.count
  · intro i
    simp [values]
  · exact fun i n => i.2.val.norm_le_one _
  intro J hj hu φ hnw hf N hn hN
  have hc : (s.card:ℝ) ≤ 2*S :=
    card_within (fun i hi => ⟨by exact_mod_cast (hs.lower.trans (hs.bounds _ hi).1),
      (hs.bounds _ hi).2⟩) (by positivity)
  rw [sum_product,sum_comm,Fintype.sum_sigma]
  calc
    _ ≤ ∑ _ : ↥s, K^27*((J:ℝ)*(2*S*e)*N^2) := by
      refine sum_le_sum fun i _ => ?_
      have hd : ((i.val*a:ℕ):ℝ) ≤ 2*S*e := by
        rw [Nat.cast_mul]
        exact mul_le_mul (hs.bounds _ i.property).2 hs.ae (by positivity) (by positivity)
      have hd' : ((i.val*a:ℕ):ℝ) ≤ 2*(S^2*e) :=
        hd.trans ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_self_pow₀ hs.lower (n:=2) (by decide))
            zero_le_two) (by positivity : 0 ≤ (e:ℝ))).trans_eq (by ring))
      refine (per_conductor hb hj hu hd' (hs.conductor i.val i.property) hnw hf hn hN).trans ?_
      gcongr
    _ = (s.card:ℝ) * (K^27*((J:ℝ)*(2*S*e)*N^2)) := by simp
    _ ≤ 2*S * (K^27*((J:ℝ)*(2*S*e)*N^2)) := by gcongr
    _ = 4*(K^27*((J:ℝ)*(S^2*e)*N^2)) := by ring
    _ ≤ _ := hb.inflate_mul (by norm_num) (by decide) (by positivity)

end Height


end
end PrimeVariance
