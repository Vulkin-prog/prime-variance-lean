module

public import ProofNotes.LocalLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lower bounds for the actual numbers of primes in moving intervals

The factor converting unweighted counts to logarithmic sums is the
logarithm of the right endpoint, uniformly in the choice of origin. -/

open Finset Filter ArithmeticFunction
open scoped Real SchwartzMap Classical ComplexConjugate Topology
noncomputable section
namespace PrimeVariance.Unweighted
@[expose] public section

open Mixed Vaughan

variable {X x Z U D δ ε : ℝ} {q : ℕ}

/-- Number of primes in (x,x+Z] in the given reduced class. -/
def localCount (q : ℕ) (x Z : ℝ) (a : (ZMod q)ˣ) : ℕ :=
  ((localPrimes x Z).filter (fun p : ℕ => (p : ZMod q) = a.val)).card

/-- Only the primes prime to q enter the centre. -/
def localCentre (q : ℕ) (x Z : ℝ) : ℝ :=
  (((localPrimes x Z).filter (fun p => p.Coprime q)).card:ℝ) / q.totient

/-- The variance is a sum, with no division by the number of classes. -/
def localCountVariance (q : ℕ) [NeZero q] (x Z : ℝ) : ℝ :=
  ∑ a : (ZMod q)ˣ, ((localCount q x Z a:ℝ) - localCentre q x Z)^2

theorem localCount_eq (q : ℕ) (x Z : ℝ) (a : (ZMod q)ˣ) :
    classMass q (localPrimes x Z) ones a = (localCount q x Z a:ℝ) := by
  simp only [classMass,ones,localCount,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem localCentre_eq (q : ℕ) [NeZero q] (x Z : ℝ) :
    localCentre q x Z = (∑ a : (ZMod q)ˣ, (localCount q x Z a:ℝ)) / q.totient := by
  simp only [← localCount_eq,sum_classMass,unitMass,ones,localCentre,← sum_filter,sum_const,
    nsmul_eq_mul,mul_one]

theorem variance_eq_localCount (q : ℕ) [NeZero q] (x Z : ℝ) :
    variance q (localPrimes x Z) ones = localCountVariance q x Z := by
  simp only [variance,varianceAt,unitMass,localCount_eq,localCountVariance,localCentre,ones,← sum_filter,
    sum_const,nsmul_eq_mul,mul_one]

theorem local_minimum (q : ℕ) [NeZero q] (x Z c : ℝ) :
    localCountVariance q x Z ≤ ∑ a : (ZMod q)ˣ, ((localCount q x Z a:ℝ) - c)^2 := by
  simpa only [variance_eq_localCount,varianceAt,localCount_eq] using
    variance_le_varianceAt q (localPrimes x Z) ones c

theorem local_stability (C : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {Z U D : ℝ}, 0 < Z → U ≤ Real.log X →
    ∀ {ι : Type*} {F : Finset ι} {a b : ι → ℂ}, (F.card:ℝ) ≤ D →
      (∀ i ∈ F, ‖a i - b i‖ ≤ C * √Z) →
      Z*(U - ε/2*Real.log X) ≤ mass F D a → Z*(U - ε*Real.log X) ≤ mass F D b := by
  let η := min (ε/4) 1
  have hη : 0 < η := by unfold η; positivity
  have h₁ : η ≤ 1 := min_le_right _ _
  have h₂ : η ≤ ε/4 := min_le_left _ _
  filter_upwards [eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((C^2/η)/(ε/4)))]
    with X hx hl Z U D hz hu ι F a b hd h ht
  have hl' := Real.log_pos hx
  have hh : C^2/η ≤ Real.log X * (ε/4) := (div_le_iff₀ (by positivity)).mp hl
  have h₃ := (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr h₁)).trans (lower_mass hz.le hη hd h)
  have h₄ : η * (U-ε/2 * Real.log X) ≤ ε/4 * Real.log X :=
    mul_le_mul_of_nonneg_left (show U-ε/2*Real.log X ≤ Real.log X by
      exact (sub_le_self _ (by positivity)).trans hu) hη.le |>.trans
      (mul_le_mul_of_nonneg_right h₂ hl'.le)
  linarith only [h₃,mul_le_mul_of_nonneg_right hh hz.le,mul_le_mul_of_nonneg_right h₄ hz.le]

theorem scale_interval (F : Finset (DC q)) (hy : 1 < x+Z)
    (h : U ≤ mass F D (fun χ => (Real.log (x+Z):ℂ)*twist (localPrimes x Z) ones χ)) :
    U / (Real.log (x+Z))^2 ≤ mass F D (twist (localPrimes x Z) ones) := by
  rw [div_le_iff₀' (sq_pos_of_pos (Real.log_pos hy))]
  simpa only [mass,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    ← mul_sum,mul_div_assoc] using h

/-- Each of the three class variances and primitive means has the specified lower bound. -/
def interval_bounds (q : ℕ) [NeZero q] (x Z M : ℝ) : Prop :=
  M ≤ variance q (interval x Z) Λ ∧
  M ≤ variance q (localPrimes x Z) logWeight ∧
  M/(Real.log (x+Z))^2 ≤ localCountVariance q x Z ∧
  (q%4 ≠ 2 → ∀ σ,
    M ≤ mean q σ (fun χ => ‖twist (interval x Z) Λ χ‖^2) ∧
    M ≤ mean q σ (fun χ => ‖twist (localPrimes x Z) logWeight χ‖^2) ∧
    M/(Real.log (x+Z))^2 ≤ mean q σ (fun χ => ‖∑ p ∈ localPrimes x Z, χ p‖^2))

theorem local_unit (x Z : ℝ) (χ : DC q) :
    primeSum (fun _ => 1) x Z 1 χ = twist (interval x Z) Λ χ := by
  simp only [twist,primeSum,mangoldtWeight,sample,one_mul,mul_one]

theorem interval_three (h : UniformTwists) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q] {Z U x : ℝ},
      Grid x Z 1 (2*X) → Admissible q X Z U δ →
      interval_bounds q x Z (Z * (width q Z U - ε * Real.log X)) := by
  obtain ⟨C,_,hb⟩ := local_errors
  filter_upwards [local_stability C he,h.moving one_bv δ (ε/2) hd (half_pos he),
    moving_parity h hd (half_pos he),moving_lifted h hd (half_pos he),
    Real.tendsto_sqrt_atTop.eventually (eventually_gt_atTop 1),
    eventually_gt_atTop (1:ℝ)] with X hs h₁ h₂ h₃ h₄ hx q hq Z U x g ha
  have hh := length_min hd ha
  have hz := h₄.trans_le hh
  have hy : 1 < x+Z := by linarith [g.start]
  have hu : x+Z ≤ 2*Z^2 := by
    have := Real.sqrt_le_iff.mp hh
    linarith [g.endpt]
  have h₀ := h₁ g ha
  have eq : primeSum (fun _ => 1) x Z 1 (q := q) = twist (interval x Z) Λ :=
    funext (local_unit x Z)
  rw [one_energy,one_mul,eq] at h₀
  have hm : Z*(width q Z U-ε*Real.log X) ≤ Z*(width q Z U-ε/2*Real.log X) := by
    apply mul_le_mul_of_nonneg_left _ ha.Zpos.le
    linarith only [mul_pos he (Real.log_pos hx)]
  have ht := hs ha.Zpos ha.width_le (card_nonprincipal q)
    (fun χ _ => (hb g.start hz hu χ).1) h₀.1
  have hc := hs ha.Zpos ha.width_le (card_nonprincipal q)
    (fun χ _ => (hb g.start hz hu χ).2) (h₃ g ha)
  rw [interval_bounds,← variance_eq_localCount,parseval,parseval,parseval]
  refine ⟨hm.trans h₀.1,ht,scale_interval _ hy hc,?_⟩
  intro h4 σ
  have ht' := hs ha.Zpos ha.width_le (F := family q σ) le_rfl
    (fun χ _ => (hb g.start hz hu χ).1) (h₀.2 h4 σ)
  have hc' := hs ha.Zpos ha.width_le (F := family q σ) le_rfl
    (fun χ _ => (hb g.start hz hu χ).2) (h₂ g ha h4 σ)
  refine ⟨hm.trans (h₀.2 h4 σ),ht',?_⟩
  simpa only [mean,mass,twist,ones,Complex.ofReal_one,one_mul] using scale_interval _ hy hc'

theorem translated_prime_bounds (h : UniformTwists) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (x Z : ℝ) (q : ℕ) [NeZero q], 0 ≤ x → x+Z ≤ 2*X →
      cubeThreshold X Z * X^δ ≤ (q:ℝ) → (q:ℝ) ≤ Z → Z ≤ X →
      interval_bounds q x Z (Z * (3/2 * Real.log (q / cubeThreshold X Z) - ε * Real.log X)) := by
  filter_upwards [interval_three h hd he, eventually_ge_atTop (1:ℝ)] with X hh hx x Z q hq h0 h1 hl hz hu
  have ha := short_admissible hd hx (NeZero.pos q) hl hz hu
  have hz' : 1 ≤ Z := (show (1:ℝ) ≤ q by exact_mod_cast NeZero.pos q).trans hz
  have g : Grid x Z 1 (2*X) := ⟨h0,hz',by norm_num,by norm_num,by linarith,by linarith⟩
  rw [← short_width ha.Xpos ha.Zpos ha.pos]
  exact hh g ha

/-- Use the right endpoint itself as the height parameter. This gives
the counts at their natural scale Z/log Y, even when the interval moves. -/
theorem ending_at (h : UniformTwists) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ (Z : ℝ) (q : ℕ) [NeZero q],
      cubeThreshold Y Z * Y^δ ≤ (q:ℝ) → (q:ℝ) ≤ Z → Z ≤ Y →
      let N := Z/Real.log Y * (3/2 * Real.log (q / cubeThreshold Y Z) / Real.log Y - ε)
      (∀ c : ℝ, N ≤ ∑ a : (ZMod q)ˣ, ((localCount q (Y-Z) Z a : ℝ) - c)^2) ∧
      (q%4 ≠ 2 → ∀ σ, N ≤ mean q σ (fun χ => ‖∑ p ∈ localPrimes (Y-Z) Z, χ p‖^2)) := by
  filter_upwards [translated_prime_bounds h hd he, eventually_gt_atTop (1:ℝ)] with Y hh hy Z q hq hl hz hu
  have ht := hh (Y-Z) Z q (sub_nonneg.mpr hu) (by linarith) hl hz hu
  have hp := Real.log_pos hy
  have eq : Z/Real.log Y * (3/2 * Real.log (q / cubeThreshold Y Z) / Real.log Y - ε) =
      Z * (3/2 * Real.log (q / cubeThreshold Y Z) - ε * Real.log Y) /
      (Real.log (Y-Z+Z))^2 := by
    rw [sub_add_cancel]
    field_simp
  dsimp only
  rw [eq]
  exact ⟨fun c => ht.2.2.1.trans (local_minimum _ _ _ c),fun h4 σ => (ht.2.2.2 h4 σ).2.2⟩

end
end PrimeVariance.Unweighted
