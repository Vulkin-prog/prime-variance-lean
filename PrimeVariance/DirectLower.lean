module

public import PrimeVariance.OrdinaryPNT
public import PrimeVariance.Individual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Theorems 1.1 and 1.2 using the ordinary prime number theorem -/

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
variable {l₀ v₀ p₀ u₀ t₀ s₀ N₀ : ℕ} {k₀ : ℤ}

open Exc Smooth

open Translate

variable {F₀ : ℝ → ℂ}

theorem projected (hl : 1 ≤ D) (hf : BoundedVariationOn F₀ (Set.Icc 0 D))
    (hΦ : Cutoff Φ D) (hlim : ‖raw F₀ Φ X D - X * pairingIntegral F₀ Φ D‖ ≤ η*X)
    (hm : ‖average q σ (fun χ => primeSum F₀ 0 X D χ *
      conj (testSum (band P₀ P) sharp Φ 0 X χ)) -
        (bandMass (band P₀ P) : ℂ) * raw F₀ Φ X D‖ ≤ 2*X)
    (hc : CostAt q σ 0 X P₀ P Φ) :
    X * (bandMass (band P₀ P) * (energyOn D F₀ - (energyOn D (F₀ - ⇑Φ) + 2*η)) - 5) ≤
      mean q σ (fun χ => ‖primeSum F₀ 0 X D χ‖^2) := by
  let A := primeSum F₀ 0 X D (q := q)
  let B := testSum (band P₀ P) sharp Φ 0 X (q := q)
  let M := bandMass (band P₀ P)
  have he : ‖average q σ (fun χ => A χ * conj (B χ)) - (M:ℂ) * (X * pairingIntegral F₀ Φ D)‖ ≤
      2*X + M*(η*X) := by
    rw [← sub_add_sub_cancel _ ((M:ℂ) * raw F₀ Φ X D) _]
    refine (norm_add_le _ _).trans (add_le_add hm ?_)
    have hn : 0 ≤ M := bandMass_nonneg _
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left hlim hn
  have hp := project (A := A) (B := B) (zero_le_one.trans hl) hf hΦ he hc
  exact le_trans (le_of_eq (by unfold M; ring)) hp

theorem initial_lower (hl : 1 ≤ D) (hu : D ≤ 2)
    (hf : BoundedVariationOn F₀ (Set.Icc 0 D)) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {U : ℝ}, Admissible q X X U δ → q%4 ≠ 2 → ∀ σ,
      X*(energyOn D F₀*width q X U - ε * Real.log X) ≤
        mean q σ (fun χ => ‖primeSum F₀ 0 X D χ‖^2) := by
  obtain ⟨L,hL,hgap,hw⟩ := choose_width hd he (energyOn_nonneg D F₀)
  obtain ⟨Φ,hΦ,_,he'⟩ := approximate_cutoff (zero_lt_one.trans_le hl) hf
    (show 0 < ε/16 by positivity)
  have hh : energyOn D (F₀ - ⇑Φ) + 2*(ε/32) ≤ ε/8 := by linarith
  filter_upwards [hw,cost_initial (δ := δ) hL hΦ,raw_on hl hu hf hΦ hL,
    raw_limit hl hu hf Φ (show 0 < ε/32 by positivity)]
    with X hw hc hm hp q U g h4 σ
  have hg := g.gap hgap hw.1
  have ha := hm hg le_rfl h4 σ _ (Subset.refl _)
  exact (mul_le_mul_of_nonneg_left (hw.2 g _ hh) g.Xpos.le).trans
    (projected hl hf hΦ hp ha (hc g h4 σ))

theorem theorem_1_2 (hf : BoundedVariationOn F₀ (Set.Icc 0 2)) : ConductorLower F₀ := by
  intro δ ε hd he
  filter_upwards [initial_lower (by norm_num) le_rfl hf hd he,eventually_ge_atTop (1:ℝ)]
    with X h hx q hq hqX h4 σ
  have hg := full_admissible hd hx hq hqX
  rw [← full_width hg.pos hg.Xpos]
  exact h hg h4 σ

/-- The nonprincipal second moment also allows arbitrary weights on the
initial interval of length D X. Both parities are combined in this statement. -/
theorem lifted (hl : 1 ≤ D) (hu : D ≤ 2)
    (hf : BoundedVariationOn F₀ (Set.Icc 0 D)) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {U : ℝ}, Admissible q X X U δ →
      X*(energyOn D F₀*width q X U - ε * Real.log X) ≤ liftedMass q (primeSum F₀ 0 X D) := by
  filter_upwards [initial_lower hl hu hf (half_pos hd) (show 0 < ε/4 by positivity),
    transfer_range hf hd he] with X hi ht q U g
  have hx := g.height_one
  have hg : Grid 0 X D (2*X) :=
    ⟨le_rfl,hx,zero_le_one.trans hl,hu,by rw [zero_add]; gcongr,by linarith⟩
  exact ht hg g hi

theorem theorem_1_1 : IndividualLower := by
  intro δ ε hd he
  filter_upwards [lifted le_rfl (by norm_num) one_bv hd he,eventually_ge_atTop (1:ℝ)]
    with X h hx q hq₀ hq hqX
  have hg := full_admissible hd hx hq hqX
  have ht := h hg
  rw [one_energy,one_mul,one_lifted,full_width hg.pos hg.Xpos] at ht
  have heq : X * Real.log ((q:ℝ)^(3/2:ℝ) / X) - ε * X * Real.log X ≤ V q X := by
    linarith only [ht]
  exact ⟨heq,heq.trans (V_le_shift _ _)⟩

end Vaughan


end
end PrimeVariance
