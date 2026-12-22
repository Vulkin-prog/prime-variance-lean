module

public import ProofNotes.WindowMainTerm
public import PrimeVariance.StripDiagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The local prime estimate required for the asymptotic formula -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.Endpoints
@[expose] public section

open Pairs Unweighted Mixed BandOverlap

variable {x X Y Z C A D ε δ : ℝ} {S T : Finset ℕ} {d h n m p q : ℕ}
variable {g : ℕ → ℕ} {w : ℕ → ℝ} {c : ℕ → ℂ}

open MeasureTheory
variable {f : ℝ → ℂ} {B : ℝ}

def squareWeight (f : ℝ → ℂ) (t : ℝ) : ℂ := ↑(‖f t‖^2)

theorem square_bv (hf : BoundedVariationOn f (Set.Icc 0 1)) :
    BoundedVariationOn (squareWeight f) (Set.Icc 0 1) := by
  have hh : squareWeight f = f • ((starRingEnd ℂ) ∘ f) := by
    funext t
    simp only [squareWeight,smul_eq_mul,Pi.mul_apply,Function.comp_apply,Complex.mul_conj',
      Complex.ofReal_pow]
  rw [hh]
  exact hf.smul (Complex.isometry_conj.lipschitzWith.comp_boundedVariationOn hf)

theorem Window.grid (t : Window x Z) : Grid x Z 1 (x+Z) :=
  ⟨t.start,t.lt.le,zero_le_one,by norm_num,by simp,by linarith [t.length,t.start]⟩

theorem Window.sample_le (t : Window x Z) (hf : BoundedVariationOn f (Set.Icc 0 1))
    (n : ℕ) (hn : n ∈ interval x Z) :
    ‖sample f x Z n‖ ≤ radius f 1 :=
  (t.grid.samples hf).sup n (by rw [one_mul]; exact hn)

def localPrefix (x Z B : ℝ) :=
  ∀ j ∈ interval x Z, ‖∑ n ∈ Ioc ⌊x⌋₊ j, ((Λ n : ℂ)-1)‖ ≤ B

theorem prefix_of_mass (t : Window x Z) (hx : x+Z ≤ X) (h : PrimeMass X B) :
    localPrefix x Z (2*B) := by
  intro j hj
  have hh := (mem_Ioc.mp hj).1.le
  have hj' := ((Pairs.mem_interval t.start (zero_le_one.trans t.lt.le)).mp hj).2.trans hx
  rw [interval_diff _ hh,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h _ hj') (h _ ((Nat.cast_le.mpr hh).trans hj')))

theorem reference_error (t : Window x Z) (hf : BoundedVariationOn f (Set.Icc 0 1))
    (hb : 0 ≤ B) (h : localPrefix x Z B) :
    |reference x Z (sample f x Z) - Z*Real.log (x+Z)*energyOn 1 f| ≤
      Real.log (x+Z) * (2*(B+2)*radius (squareWeight f) 1) := by
  have hf' := square_bv hf
  have ht := t.grid.samples hf'
  have hr := t.grid.riemann le_rfl hf'
  rw [one_mul] at ht hr
  let G (n : ℕ) := (Λ n : ℂ) - 1
  have hh := ht.abel G hb h
  let U := ∑ n ∈ interval x Z, sample (squareWeight f) x Z n
  have hm : ‖(∑ n ∈ interval x Z, mangoldtWeight (sample (squareWeight f) x Z) n) -
      Z * ∫ t in (0:ℝ)..1, squareWeight f t‖ ≤ 2*(B+2)*radius (squareWeight f) 1 := by
    rw [← sub_add_sub_cancel _ U _]
    apply (norm_add_le _ _).trans
    apply le_trans (b := B*(2*radius (squareWeight f) 1) + 4*radius (squareWeight f) 1)
    · apply add_le_add _ hr
      simpa only [U,interval,mangoldtWeight,G,sub_mul,one_mul,sum_sub_distrib] using hh
    · exact le_of_eq (by ring)
  have he : |(∑ n ∈ interval x Z, Λ n * ‖sample f x Z n‖^2) - Z*energyOn 1 f| ≤
      2*(B+2)*radius (squareWeight f) 1 := by
    rw [← Real.norm_eq_abs,← Complex.norm_real]
    rw [intervalIntegral.integral_of_le zero_le_one] at hm
    simpa only [mangoldtWeight,sample,squareWeight,Complex.ofReal_sub,Complex.ofReal_sum,
      Complex.ofReal_mul,energyOn,integral_complex_ofReal] using hm
  rw [reference,mul_comm Z,mul_assoc,← mul_sub,abs_mul,abs_of_pos (Real.log_pos t.end_lt)]
  exact mul_le_mul_of_nonneg_left he (Real.log_pos t.end_lt).le

/-- Width Z, right endpoint x+Z. The same constant works for both
types of average and is independent of the requested tolerance. -/
def estimate (f : ℝ → ℂ) (x Z C ε : ℝ) :=
  ∀ {w : ℕ → ℝ}, PrimeWeights x Z w →
    ∀ q : ℕ, ∀ [NeZero q], (q:ℝ) ≤ Z →
      let F := evalSum (interval x Z) (modulate w (sample f x Z)) (q := q)
      let H := Z*Real.log (x+Z)
      |liftedMass q F - H*energyOn 1 f| ≤ ε*H + C*Z^2/q.totient ∧
      ∀ σ, 0 < (family q σ).card →
        |mean q σ (fun χ => ‖F χ‖^2) - H*energyOn 1 f| ≤
          ε*H + C*Z^2*((2:ℝ)^q.primeFactors.card*(1+Real.log (Real.log Z))) /
            (family q σ).card

theorem estimate_of_prefix (hf : BoundedVariationOn f (Set.Icc 0 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ}, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ᶠ Z : ℝ in atTop, ∀ {x : ℝ}, Window x Z → localPrefix x Z (η*Z) → estimate f x Z C ε := by
  obtain ⟨C,hC,h⟩ := primitive_estimate
  let A := radius f 1
  let D := A^2 * (Cclass + 129 + C) + 1
  have hc := Cclass_pos
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,hD,?_⟩
  intro ε he
  let R := radius (squareWeight f) 1
  have hR : 0 ≤ R := radius_nonneg _ _
  let η := ε/(6*(R+1))
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η,hη,?_⟩
  filter_upwards [h,reduced_estimate,Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_ge_atTop (1/η)] with Z hp hv hl hz x t hx w hw q hq hu
  have hn := zero_lt_one.trans t.lt
  have hL := Real.log_pos t.end_lt
  have h₀ : 1 ≤ η*Z := by rw [mul_comm]; exact (div_le_iff₀ hη).mp hz
  have h₁ : 2*(η*Z+2)*R ≤ ε*Z := by
    have heq : ε = η * (6*(R+1)) := by unfold η; field_simp
    rw [heq]
    linarith only [mul_le_mul_of_nonneg_right h₀ hR,h₀,hR]
  have h₂ : |reference x Z (sample f x Z)-Z*Real.log (x+Z)*energyOn 1 f| ≤
      ε*(Z*Real.log (x+Z)) := (reference_error t hf (by positivity) hx).trans
    ((mul_le_mul_of_nonneg_left h₁ hL.le).trans_eq (by ring))
  have h₃ : A^2 * (Cclass+129) ≤ D := by unfold D; nlinarith [mul_nonneg (sq_nonneg A) hC.le]
  have h₄ : A^2 * C ≤ D := by
    unfold D
    linarith [mul_nonneg (sq_nonneg A) hc.le,sq_nonneg A]
  dsimp only
  constructor
  · apply (abs_sub_le _ (reference x Z (sample f x Z)) _).trans
    rw [add_comm]
    refine add_le_add h₂ ((hv t hw (t.sample_le hf) q hu).trans ?_)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)) (by positivity)
  · intro σ hσ
    apply (abs_sub_le _ (reference x Z (sample f x Z)) _).trans
    rw [add_comm]
    refine add_le_add h₂ ((hp t hw (t.sample_le hf) q hu σ hσ).trans ?_)
    have hl' := Real.log_nonneg hl
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₄ (sq_nonneg _))
        (by positivity)) (by positivity)

/-- Direct initial interval version, independent of zeta nonvanishing. -/
theorem first_window (hf : BoundedVariationOn f (Set.Icc 0 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ}, 0 < ε → ∀ᶠ X : ℝ in atTop, estimate f 0 X C ε := by
  obtain ⟨C,hC,h⟩ := estimate_of_prefix hf
  refine ⟨C,hC,?_⟩
  intro ε he
  obtain ⟨η,hη,hg⟩ := h he
  filter_upwards [hg,Vaughan.prime_mass (half_pos hη),eventually_ge_atTop (2:ℝ)]
    with X ht hp hx
  have t : Window 0 X := ⟨le_rfl,hx,by nlinarith⟩
  apply ht t
  convert prefix_of_mass t (by linarith : 0+X ≤ 2*X) hp using 1
  ring

theorem make_window (hz : 2 ≤ Z) (hl : X^(1/2:ℝ) ≤ Z)
    (hy : 0 ≤ x) (hu : x+Z ≤ 2*X) : Window x Z := by
  rw [← Real.sqrt_eq_rpow] at hl
  exact ⟨hy,hz,by linarith [(Real.sqrt_le_iff.mp hl).2]⟩

/-- At the original origin X, the ordinary short prime count suffices. -/
theorem original_window (h : Height.ShortPNT) (hf : BoundedVariationOn f (Set.Icc 0 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ ε : ℝ}, 0 < δ → 0 < ε → ∀ᶠ X : ℝ in atTop,
      ∀ {Z : ℝ}, X^(3/5+δ) ≤ Z → Z ≤ X → estimate f X Z C ε := by
  obtain ⟨C,hC,hp⟩ := estimate_of_prefix hf
  refine ⟨C,hC,?_⟩
  intro δ ε hd he
  obtain ⟨η,hη,hg⟩ := hp he
  obtain ⟨L,hL⟩ := eventually_atTop.mp hg
  filter_upwards [h.prefixes hd hη,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by positivity : (0:ℝ)<3/5+δ)).eventually
      (eventually_ge_atTop (max 2 L))] with X ht hx hk Z hl hu
  obtain ⟨hz,hz'⟩ := max_le_iff.mp (hk.trans hl)
  have hl' := (Real.rpow_le_rpow_of_exponent_le hx (by linarith : (1:ℝ)/2 ≤ 3/5+δ)).trans hl
  intro w hw
  exact hL Z hz' (make_window hz hl' (zero_le_one.trans hx) (by linarith)) (ht hl hu) hw

/-- A prime count with a square root error up to a power loss supplies
every translated window in this range. -/
def squareRootMass := ∀ δ : ℝ, 0 < δ →
  ∀ᶠ X : ℝ in atTop, PrimeMass (2*X) (X^(1/2+δ))

theorem all_windows (h : squareRootMass) (hf : BoundedVariationOn f (Set.Icc 0 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ ε : ℝ}, 0 < δ → 0 < ε → ∀ᶠ X : ℝ in atTop,
      ∀ {x Z : ℝ}, 0 ≤ x → x+Z ≤ 2*X → X^(1/2+δ) ≤ Z → estimate f x Z C ε := by
  obtain ⟨C,hC,hp⟩ := estimate_of_prefix hf
  refine ⟨C,hC,?_⟩
  intro δ ε hd he
  obtain ⟨η,hη,hg⟩ := hp he
  obtain ⟨L,hL⟩ := eventually_atTop.mp hg
  filter_upwards [h (δ/2) (half_pos hd),eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by positivity : (0:ℝ)<1/2+δ)).eventually
      (eventually_ge_atTop (max 2 L)),
    (tendsto_rpow_atTop (half_pos hd)).eventually (eventually_ge_atTop (2/η))]
    with X ht hx hk hd' x Z hy hu hl
  obtain ⟨hz,hz'⟩ := max_le_iff.mp (hk.trans hl)
  have hx' := zero_lt_one.trans_le hx
  have hl' := (Real.rpow_le_rpow_of_exponent_le hx (by linarith : (1:ℝ)/2 ≤ 1/2+δ)).trans hl
  have t := make_window hz hl' hy hu
  have hh : 2 * X^(1/2+δ/2) ≤ η*Z := by
    calc
      _ ≤ (X^(δ/2)*η)*X^(1/2+δ/2) := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ hη).mp hd') (by positivity)
      _ = η*X^(1/2+δ) := by
        rw [mul_comm _ η,mul_assoc,← Real.rpow_add hx']
        ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left hl hη.le
  intro w hw
  exact hL _ hz' t (fun j hj => (prefix_of_mass t hu ht j hj).trans hh) hw

end
end PrimeVariance.Endpoints
