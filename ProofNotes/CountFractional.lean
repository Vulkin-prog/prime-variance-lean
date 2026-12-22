module

public import ProofNotes.CountWindows
public import PrimeVariance.Fractional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The lower fractional moments for prime counts

The cutoffs used for the higher moments can stay fixed. Only the signal
in the lower bound changes, and it has the same limit as for weight one. -/

open Finset Filter ArithmeticFunction
open scoped Real SchwartzMap Classical ComplexConjugate Topology
noncomputable section
namespace PrimeVariance.Unweighted
@[expose] public section

open Mixed Vaughan

variable {X δ ε η : ℝ} {q : ℕ} {σ : Sign}
variable {Φ : 𝓢(ℝ, ℂ)}

open Fractional
variable {k : ℕ} {a ρ C : ℝ} {w : 𝓢(ℝ,ℂ)}

theorem count_pairing (ha : 0 < a)
    (hΦ : Cutoff Φ 1) (hw : Plateau w η)
    (hρ : 0 < ρ) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {H : ℝ}, 0 < H → q % 4 ≠ 2 →
      X^ρ ≤ Real.exp (η/2 * H) →
      Gap q X X (X^ρ) (X/q * X^ρ) (Gaussian.edgeLength X q H) →
      ∀ σ : Sign,
      Fractional.mass (band (X/q) (Gaussian.edgeLength X q H)) H (X/q) w * (X * ((pairingIntegral (fun _ => 1) Φ 1).re - a))
        - 2*X ≤ (average q σ (fun χ => primeSum (clipped X) 0 X 1 χ *
          conj (Gaussian.smoothTest X H (Gaussian.edgeLength X q H) w Φ χ))).re := by
  filter_upwards [clipped_band hΦ hρ,
    clipped_limit Φ ha] with X he hl q H hh h4 ht g σ
  have hy := zero_lt_one.trans_le g.Yge
  have hp := mul_le_mul_of_nonneg_left ht hy.le
  let s := band (X/q) (Gaussian.edgeLength X q H)
  have he' := weighted_lower g.Xpos (primeSum (clipped X) 0 X 1) (s := s) (σ := σ) (Φ := Φ)
    (z := Vaughan.raw (clipped X) Φ X 1) (C := 2*X)
    (Gaussian.weight H (X/q) w) (fun d => (Gaussian.bandWeight H (X/q) w d).re)
    (fun t hts hu => he g le_rfl h4 σ t (by
      intro d hd
      have ha := ((mem_band (zero_le_one.trans g.Pge) d).mp (hts hd))
      exact (mem_band (zero_le_one.trans g.Pge) d).mpr
        ⟨⟨hw.lower hh hy hp (hu d hd) (Nat.pos_of_ne_zero ha.2.ne_zero),ha.1.2⟩,ha.2⟩))
    (fun d _ => congrArg (sharp d * ·) (hw.real _))
    (fun d _ => ⟨hw.nonneg _,hw.le_one _⟩)
  have hb := (abs_le.mp ((Complex.abs_re_le_norm _).trans hl)).1
  rw [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hb
  have hn : 0 ≤ Fractional.mass s H (X/q) w := sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) (hw.nonneg _)
  exact (sub_le_sub (mul_le_mul_of_nonneg_left
    (by linarith only [hb] : X*((pairingIntegral (fun _ => 1) Φ 1).re - a) ≤ (Vaughan.raw (clipped X) Φ X 1).re) hn) le_rfl).trans he'

theorem count_test (hk : 0 < k)
    (ha : 0 < a) :
    ∃ (η U : ℝ), 0 < η ∧ η ≤ 1/3 ∧ ∀ {ρ C α : ℝ}, 0 < ρ → 0 < α →
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {H : ℝ}, 0 < H → U ≤ H →
      Gaussian.Admissible k q X H C α → X^ρ ≤ Real.exp (η/2 * H) →
      Gap q X X (X^ρ) (X/q * X^ρ) (Gaussian.edgeLength X q H) →
      ∀ σ : Sign, X*H*(energyOn 1 (fun _ => (1:ℂ)) - 6*a) ≤ (factorialRoot k * normAt k q σ (primeSum (clipped X) 0 X 1))^2 := by
  obtain ⟨Φ,hΦ,_,he⟩ := approximate_cutoff zero_lt_one one_bv ha
  have hΦ' : Cutoff Φ 2 := fun t h => ⟨(hΦ _ h).1,(hΦ _ h).2.trans (by norm_num)⟩
  obtain ⟨η,w,U,hw,hm⟩ := plateau_for ((pairingIntegral (fun _ => 1) Φ 1).re - a/2)
    (show 0 < 3*a/4 by positivity)
  refine ⟨η,U,hw.pos,hw.small,?_⟩
  intro ρ C α hρ hα
  filter_upwards [count_pairing (half_pos ha) hΦ hw hρ, large_range hρ,
    smooth_upper hk C hα ha hw.cutoff hw.energy hΦ'] with X hb hl hc q H hh hu hq ht hg σ
  have hx := hg.Xpos
  have hz := hg.q_large
  have hp := (hl hz hg.below hq.parity σ).pos
  have ho := overlap zero_le_one one_bv hΦ
  have hm' := mul_le_mul_of_nonneg_left (hm hg.Yge hh hu) hx.le
  have hp' := hb hh hq.parity ht hg σ
  have h₀ := Smooth.energy_nonneg Φ
  have hs := holder_bound hk hp (primeSum (clipped X) 0 X 1) _
    (show 0 ≤ X*H*(Smooth.energy Φ+a) by positivity) (hc hx hh hq σ)
  unfold Gaussian.edgeLength at hp' hs
  linarith only [hs,hp',hm',mul_le_mul_of_nonneg_left he (mul_nonneg hx.le hh.le),
    congrArg (fun z : ℝ => X*H*z) ho]

theorem count_squared (hk : 2 ≤ k)
    (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ}, (q:ℝ) ≤ X → q % 4 ≠ 2 → δ ≤ height k q X →
      ∀ σ : Sign, X*Real.log X*(height k q X*energyOn 1 (fun _ => (1:ℂ))-ε) ≤
      (factorialRoot k * normAt k q σ (primeSum (clipped X) 0 X 1))^2 := by
  let F := energyOn 1 (fun _ => (1:ℂ))
  have hF : 0 ≤ F := energyOn_nonneg _ _
  let ζ := min (δ/2) (ε/(2*(1+F)))
  have hz : 0 < ζ := by unfold ζ; positivity
  have hz' : ζ ≤ δ/2 := min_le_left _ _
  have hz'' : ζ ≤ ε/(2*(1+F)) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at hz''
  obtain ⟨η,U,hη,hη',hs⟩ := count_test (show 0 < k by omega)
    (show 0 < ε/12 by positivity)
  let ρ := min ζ (η*δ/4)
  let α := min ζ (1/2)
  have hr : 0 < ρ := by unfold ρ; positivity
  have ha : 0 < α := by unfold α; positivity
  filter_upwards [common_range hk U hd hz hz' hη hη' hr (min_le_left _ _)
    (min_le_right _ _) (α := α) (min_le_right _ _) (min_le_left _ _),hs (C := 2/δ) hr ha,
    eventually_gt_atTop 1] with X hc ht hx q hu h4 hh σ
  obtain ⟨hh',hU,had,hb,hg⟩ := hc hu h4 hh
  refine le_trans ?_ (ht hh' hU had hb hg σ)
  have hl := Real.log_pos hx
  have hx' := zero_lt_one.trans hx
  have h₁ := (height_range hk hx hg.pos hu (hd.le.trans hh)).1
  have h₂ : height k q X * F - ε ≤ (height k q X-ζ) * (F - 6*(ε/12)) := by
    linarith [mul_le_mul_of_nonneg_right h₁ he.le, mul_pos hz he]
  exact (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hx'.le hl.le)).trans_eq (by unfold F span; ring)

theorem positive_exponent (hk : 0 < k) : 1 ≤ exponent k := by
  have hh : (1:ℝ) < 2*k := by exact_mod_cast (show 1 < 2*k by omega)
  rw [exponent,le_div_iff₀ (by linarith)]
  linarith

theorem norm_perturbation (hk : 0 < k) (hC : 0 ≤ C) (A B : DC q → ℂ)
    (h : ∀ χ, ‖A χ - B χ‖ ≤ C) :
    normAt k q σ A ≤ normAt k q σ B + C := by
  let F := family q σ
  let p := exponent k
  have hp := positive_exponent hk
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have ha (χ : DC q) : ‖A χ‖ ≤ |‖B χ‖+C| := by
    have hh := norm_le_norm_add_norm_sub (B χ) (A χ)
    rw [norm_sub_rev] at hh
    exact (hh.trans (add_le_add le_rfl (h χ))).trans (le_abs_self _)
  have hu : (∑ χ ∈ F, ‖A χ‖^p)^(1/p) ≤
      (∑ χ ∈ F, ‖B χ‖^p)^(1/p) + (F.card:ℝ)^(1/p)*C := by
    have hh := Real.Lp_add_le F (fun χ => ‖B χ‖) (fun _ => C) hp
    simp only [abs_of_nonneg (norm_nonneg _),abs_of_nonneg hC,
      sum_const,nsmul_eq_mul] at hh
    rw [Real.mul_rpow (by positivity) (by positivity),one_div,
      Real.rpow_rpow_inv hC hp'.ne'] at hh
    rw [one_div]
    refine le_trans ?_ hh
    exact Real.rpow_le_rpow (by positivity)
      (sum_le_sum fun χ _ => Real.rpow_le_rpow (norm_nonneg _) (ha _) hp'.le) (by positivity)
  have he (f : DC q → ℂ) : normAt k q σ f =
      (∑ χ ∈ F, ‖f χ‖^p)^(1/p)/(F.card:ℝ)^(1/p) :=
    Real.div_rpow (by positivity) (by positivity) _
  rw [he A,he B]
  rcases Nat.eq_zero_or_pos F.card with h0|h1
  · rw [h0,Nat.cast_zero,Real.zero_rpow (by positivity : 1/p ≠ 0),div_zero,div_zero,zero_add]
    exact hC
  · rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity),mul_comm C]
    exact hu

theorem norm_factor (hk : 0 < k) (hC : 0 ≤ C) (A : DC q → ℂ) :
    normAt k q σ (fun χ => (C:ℂ)*A χ) = C * normAt k q σ A := by
  have hp := zero_lt_one.trans_le (positive_exponent hk)
  simp only [normAt,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC,
    Real.mul_rpow hC (norm_nonneg _),mean_mul]
  rw [Real.mul_rpow (by positivity) (mean_nonneg fun _ _ => by positivity),one_div,
    Real.rpow_rpow_inv hC hp.ne']

theorem clipped_fractional (hk : 2 ≤ k) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ},
      (q:ℝ) ≤ X → q % 4 ≠ 2 → δ ≤ height k q X → ∀ σ : Sign,
      √(X * Real.log X) * (√(height k q X) / factorialRoot k - ε) ≤
        normAt k q σ (primeSum (clipped X) 0 X 1) := by
  filter_upwards [count_squared hk hd (show 0 < ε^2 by positivity),
    eventually_gt_atTop 1] with X ht hx q hu h4 hh σ
  have h := root_lower (mul_nonneg (zero_lt_one.trans hx).le (Real.log_pos hx).le)
    (hd.le.trans hh) (energyOn_nonneg _ _) (factorialRoot_one k)
    (normAt_nonneg k q σ _) he (ht hu h4 hh σ)
  simpa only [one_energy,Real.sqrt_one,mul_one] using h

theorem absorb_error (C : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, C * √X ≤ √(X * Real.log X) * (ε/2) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((C/(ε/2))^2))] with X hx h
  have hh : C/(ε/2) ≤ √(Real.log X) :=
    (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt h))
  rw [Real.sqrt_mul (zero_lt_one.trans hx).le,mul_assoc,mul_comm C]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mp hh) (by positivity)

theorem sqrt_cancel (hx : 1 < X) : √(X/Real.log X) * Real.log X = √(X*Real.log X) := by
  have hp := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  rw [Real.sqrt_div hp.le,Real.sqrt_mul hp.le]
  have hw : 0 < √(Real.log X) := by positivity
  apply mul_right_cancel₀ hw.ne'
  rw [mul_right_comm,div_mul_cancel₀ _ hw.ne',mul_assoc,← sq,Real.sq_sqrt hl.le]

/-- Theorem 12.1 for sums over primes with no logarithmic weight. -/
theorem fractional_primes (hk : 2 ≤ k) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ},
      (q:ℝ) ≤ X → q % 4 ≠ 2 → δ ≤ height k q X → ∀ σ : Sign,
      √(X / Real.log X) * (√(height k q X) / factorialRoot k - ε) ≤
        normAt k q σ (fun χ => ∑ p ∈ primes X, χ p) := by
  obtain ⟨C,hC,hb⟩ := uniform_errors
  have hk' : 0 < k := by omega
  filter_upwards [clipped_fractional hk hd (half_pos he),
    absorb_error C he,eventually_gt_atTop 1] with X ht ha hx q hu h4 hh σ
  have hl := Real.log_pos hx
  have hp := zero_lt_one.trans hx
  have h := (ht hu h4 hh σ).trans
    (norm_perturbation hk' (by positivity : 0 ≤ C*√X) _ _ (fun χ => (hb hx χ).2))
  have et : (twist (primes X) ones (q := q)) = (fun χ => ∑ p ∈ primes X, χ p) := by
    funext χ
    simp only [twist,ones,Complex.ofReal_one,one_mul]
  rw [norm_factor hk' hl.le,et] at h
  rw [← mul_le_mul_iff_right₀ hl,← mul_assoc,mul_comm (Real.log X),sqrt_cancel hx]
  linarith only [h,ha]

/-- The companion result with weight log p. -/
theorem fractional_theta (hk : 2 ≤ k) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ},
      (q:ℝ) ≤ X → q % 4 ≠ 2 → δ ≤ height k q X → ∀ σ : Sign,
      √(X * Real.log X) * (√(height k q X) / factorialRoot k - ε) ≤
        normAt k q σ (twist (primes X) logWeight) := by
  obtain ⟨C,hC,hb⟩ := uniform_errors
  have hk' : 0 < k := by omega
  filter_upwards [Fractional.lower hk Exc.unitCut_bv δ (ε/2) hd (half_pos he),
    absorb_error C he,eventually_gt_atTop 1] with X ht ha hx q hu h4 hh σ
  have hp := zero_lt_one.trans hx
  have h := ht hu h4 hh σ
  have eq : (primeSum Exc.unitCut 0 X 2 (q := q)) = A X := funext (Exc.unitCut_prime hp)
  rw [primeNorm,eq,Exc.unitCut_energy,Real.sqrt_one,mul_one] at h
  have hm := h.trans (norm_perturbation hk' (by positivity : 0 ≤ C*√X) _ _
    (fun χ => (hb hx χ).1))
  linarith only [hm,ha]

end
end PrimeVariance.Unweighted
