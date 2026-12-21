module

public import PrimeVariance.ShiftCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The translated second moment with one power margin

Split the Möbius divisor into a divisor of the numerator and one
of the modulus before counting the noncentral dual frequencies.
The bound is uniform over the origin and uses no truncation on
the divisors. This refines the cost estimate used in §11.
-/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section
namespace Cost

open Smooth
variable {X Y K D T J P Z L x ε : ℝ} {a d q b c i : ℕ} {σ : Sign} {s : Finset ℕ}
  {Φ : 𝓢(ℝ, ℂ)}

/-- After cancelling the common factor, the numerator in a noncentral
frequency is a multiple of d/c. Only the divisor b of q moves the window. -/
def dividedHit (X Y T : ℝ) (b c d : ℕ) : ℝ :=
  if c ∣ d then ((c:ℝ)*b)⁻¹ * hits X (b*Y) T (d/c) else 0

def dividedPeaks (X Y T : ℝ) (q d : ℕ) : ℝ :=
  ∑ b ∈ q.divisors, ∑ c ∈ Icc 1 ⌊X⌋₊, dividedHit X Y T b c d

theorem dividedHit_nonneg (X Y T : ℝ) (b c d : ℕ) : 0 ≤ dividedHit X Y T b c d := by
  unfold dividedHit
  split
  · exact mul_nonneg (by positivity) (hits_nonneg _ _ _ _)
  · exact le_rfl

theorem dividedPeaks_nonneg (X Y T : ℝ) (q d : ℕ) : 0 ≤ dividedPeaks X Y T q d :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => dividedHit_nonneg ..

theorem dividedPeaks_single (hd : 0 < d) (hdX : (d:ℝ) ≤ X)
    (hb : b ∈ q.divisors) (hc : c ∣ d) (Y T : ℝ) :
    ((c:ℝ)*b)⁻¹ * hits X (b*Y) T (d/c) ≤ dividedPeaks X Y T q d := by
  have hc' : c ∈ Icc 1 ⌊X⌋₊ := mem_Icc.mpr
    ⟨Nat.pos_of_dvd_of_pos hc hd,(Nat.le_of_dvd hd hc).trans (Nat.le_floor hdX)⟩
  have a := single_le_sum (f := fun c => dividedHit X Y T b c d)
    (fun _ _ => dividedHit_nonneg ..) hc'
  rw [dividedHit,ite_eq_left hc] at a
  exact a.trans (single_le_sum (f := fun b =>
    ∑ c ∈ Icc 1 ⌊X⌋₊, dividedHit X Y T b c d)
    (fun _ _ => sum_nonneg fun _ _ => dividedHit_nonneg ..) hb)

theorem dividedHit_sum (h : Control X K) (hY : 1 ≤ Y)
    (hb : 0 < b) (hc : 0 < c) (T : ℝ) (s : Finset ℕ) :
    ∑ d ∈ s, dividedHit X Y T b c d ≤ (18*Y*K) * (1/(c.totient:ℝ)) := by
  have hi : Set.InjOn (fun d : ℕ => d / c) ↑(s.filter fun d => c ∣ d) := by
    intro x hx y hy hxy
    exact (Nat.div_mul_cancel (mem_filter.mp hx).2).symm.trans
      ((congrArg (· * c) hxy).trans (Nat.div_mul_cancel (mem_filter.mp hy).2))
  have hby := one_le_mul_of_one_le_of_one_le (show (1:ℝ) ≤ b by exact_mod_cast hb) hY
  have hu := hits_sum h hby T ((s.filter fun d => c ∣ d).image (fun d => d/c))
  rw [sum_image hi] at hu
  unfold dividedHit
  rw [← sum_filter, ← mul_sum]
  have hc' := Nat.totient_pos.mpr hc
  have hK := h.one
  apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ ((c:ℝ)*b)⁻¹)).trans
  calc
    _ = (18*Y*K)*(1/(c:ℝ)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.totient_le c)) (by positivity)

theorem dividedPeaks_sum (h : Control X K) (hY : 1 ≤ Y) (hq : 0 < q)
    (hqx : (q:ℝ) ≤ X) (T : ℝ) (s : Finset ℕ) :
    ∑ d ∈ s, dividedPeaks X Y T q d ≤ 18*Y*K^3 := by
  have hh := h.mass (Icc 1 ⌊X⌋₊) fun d hd =>
    ⟨(mem_Icc.mp hd).1, (Nat.cast_le.mpr (mem_Icc.mp hd).2).trans
      (Nat.floor_le (zero_le_one.trans h.scale))⟩
  have hK := h.one
  unfold dividedPeaks
  rw [sum_comm]
  apply (sum_le_sum (g := fun _ => 18*Y*K*K) ?_).trans
  · rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (h.small hq hqx)
      (by positivity : 0 ≤ 18*Y*K*K)).trans_eq (by ring)
  · intro b hb
    rw [sum_comm]
    apply (sum_le_sum fun c hc => dividedHit_sum h hY
      (Nat.pos_of_mem_divisors hb) (mem_Icc.mp hc).1 T s).trans
    rw [← mul_sum, ← bandMass]
    exact mul_le_mul_of_nonneg_left hh (by positivity)

structure DividedControl (X Y T K : ℝ) (q : ℕ) (Φ : 𝓢(ℝ, ℂ)) : Prop where
  cutoff : Mixed.Cutoff Φ 1
  nonneg : 0 ≤ T
  step : 1 ≤ Y
  scale : 4*(q*Y) ≤ X^2
  offset : 4*T*(q*Y) ≤ X^2
  energy_le : 2*energy Φ ≤ K

theorem DividedControl.pos (h : DividedControl X Y T K q Φ) : 0 < Y :=
  zero_lt_one.trans_le h.step

theorem DividedControl.K_nn (h : DividedControl X Y T K q Φ) : 0 ≤ K :=
  (mul_nonneg (by norm_num) (energy_nonneg _)).trans h.energy_le

def dividedLoss (X Y T K : ℝ) (q d : ℕ) : ℝ :=
  K * ((Y / d)⁻¹ * dividedPeaks X Y T q d)

theorem DividedControl.error (h : DividedControl X Y T K q Φ)
    (hd : 0 < d) (hdX : (d:ℝ) ≤ X) (hi : i ∈ (d*q).divisors) (σ : Sign) :
    let u := i * (Y/d)
    let W := square (G σ (shift Φ T))
    ‖(∑' n : ℤ, W (n*u)) - ((u⁻¹ : ℝ) : ℂ) * ∫ v, W v‖ ≤ dividedLoss X Y T K q d := by
  intro u W
  have ht := h.nonneg
  have hy := h.pos
  have hK := h.K_nn
  obtain ⟨hi',hne⟩ := Nat.mem_divisors.mp hi
  have hq : 0 < q := Nat.pos_of_ne_zero (right_ne_zero_of_mul hne)
  obtain ⟨c,b,hc,hb,hcb⟩ := Nat.dvd_mul.mp hi'
  have hc' := Nat.pos_of_dvd_of_pos hc hd
  have hb' := Nat.pos_of_dvd_of_pos hb hq
  have he : (c:ℝ)*(↑(d/c) : ℝ) = d := by exact_mod_cast Nat.mul_div_cancel' hc
  have hdc : 0 < d/c := Nat.div_pos (Nat.le_of_dvd hd hc) hc'
  have hbq : (b:ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hq hb
  have hx : 4*(b*Y) ≤ X^2 := le_trans (by gcongr) h.scale
  have hx' : 4*T*(b*Y) ≤ X^2 := le_trans (by gcongr) h.offset
  have hp := shift_sample h.cutoff ht (by positivity : 0 < b*Y) hx hx' hdc σ
  have hu : u = b*Y / (↑(d/c) : ℝ) := by
    unfold u
    rw [← hcb,Nat.cast_mul]
    field_simp
    rw [← he]
  dsimp only at hp
  rw [← hu] at hp
  apply hp.trans
  calc
    _ = 2*energy Φ * ((Y/d)⁻¹ * (((c:ℝ)*b)⁻¹ * hits X (b*Y) T (d/c))) := by
      unfold u
      rw [← hcb,Nat.cast_mul,mul_inv]
      ring
    _ ≤ _ := mul_le_mul h.energy_le
      (mul_le_mul_of_nonneg_left (dividedPeaks_single hd hdX
        (Nat.mem_divisors.mpr ⟨hb,hq.ne'⟩) hc Y T) (by positivity))
      (mul_nonneg (by positivity) (mul_nonneg (by positivity) (hits_nonneg ..))) hK

/-- Apply the sampling bound only to divisors of d q. -/
theorem DividedControl.sample (h : DividedControl X Y T K q Φ)
    (hd : 0 < d) (hdX : (d:ℝ) ≤ X) (hm : 1 < d*q) (σ : Sign)
    (s : Finset ℕ) (hs : ∀ j ∈ s, 0 < j ∧ j.Coprime (d*q)) :
    ∑ j ∈ s, ‖G σ (shift Φ T) (j * (Y/d))‖ ^ 2 ≤
      ((d*q).totient : ℝ) / ↑(d*q) / (Y/d) * energy Φ +
        dividedLoss X Y T K q d * (d*q).divisors.card := by
  have hy := h.pos
  have ht : 0 < Y/d := by positivity
  have hr := coprime_sampling_at (square (G σ (shift Φ T))) (zero_lt_one.trans hm) ht
    (C := dividedLoss X Y T K q d) (fun _ hb => h.error hd hdX hb σ)
  have he := parity_sampling_at _ (shift_vanish h.cutoff h.nonneg) σ hm ht hr s hs
  rw [energy_shift] at he
  refine he.trans (add_le_add_right (half_le_self ?_) _)
  have hK := h.K_nn
  have hp := dividedPeaks_nonneg X Y T q d
  unfold dividedLoss
  positivity

theorem divided_row (h : Control X K) (hq : 0 < q) (hqX : (q : ℝ) ≤ X)
    (hd : 0 < d) (hdX : (d : ℝ) ≤ X) (hY : 0 < Y) (hD : 0 < D)
    (hband : Y * D ≤ a * (d : ℝ)) (T : ℝ) :
    Y * ((1 / (d.totient : ℝ)) ^ 2 * (dividedLoss X Y T K q d * (d*q).divisors.card)) ≤
      a*K^4/(Y*D)*dividedPeaks X Y T q d := by
  have hK := zero_lt_one.trans_le h.one
  have ht := Nat.totient_pos.mpr hd
  have hr := h.ratio hd hdX
  have hp := dividedPeaks_nonneg X Y T q d
  have hdq : (↑(d*q).divisors.card : ℝ) ≤ K := h.tau (Nat.mul_pos hd hq) (by
    rw [Nat.cast_mul, sq]; exact mul_le_mul hdX hqX (by positivity) (zero_le_one.trans h.scale))
  have hi : 1/(d:ℝ) ≤ a/(Y*D) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact hband
  calc
    _ = ((d:ℝ) / d.totient)^2 * K * (d*q).divisors.card * (1/(d:ℝ)) *
        dividedPeaks X Y T q d := by unfold dividedLoss; field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hp
      apply le_trans (b := K^2*K*K*(a/(Y*D))) (by gcongr)
      exact le_of_eq (by ring)

theorem divided_errors (h : Control X K) (hk : 18 ≤ K)
    (hY : 1 ≤ Y) (hD : 0 < D) (hs : Slice s q P) (hP : P ≤ X)
    (hband : ∀ d ∈ s, Y * D ≤ a * (d : ℝ))
    (hq : 0 < q) (hqX : (q : ℝ) ≤ X) (T : ℝ) :
    ∑ d ∈ s, Y * ((1 / (d.totient : ℝ)) ^ 2 *
       (dividedLoss X Y T K q d * (d*q).divisors.card)) ≤ a * (K^2)^4 / D := by
  have hK := zero_lt_one.trans_le h.one
  have hy := zero_lt_one.trans_le hY
  apply (sum_le_sum fun d hd => divided_row h hq hqX (hs.pos d hd)
    ((hs.le d hd).trans hP) hy hD (hband d hd) T).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (dividedPeaks_sum h hY hq hqX T s)
    (by positivity : 0 ≤ a*K^4/(Y*D))).trans
  calc
    _ = a * (18*K^7) / D := by field_simp
    _ ≤ a * (K*K^7) / D := by gcongr
    _ = _ := by ring

theorem divided_diagonal (h : Control X K) (hk : 18 ≤ K) (hq : 1 < q)
    (hqX : (q:ℝ) ≤ X) (hs : Slice s q P) (hP : P ≤ X) (hD : 0 < D)
    (hband : ∀ d ∈ s, Y * D ≤ a * (d : ℝ))
    (hb : DividedControl X Y T K q Φ) (J : ℝ) (σ : Sign) :
    Y * diagonal s q (G σ (shift Φ T)) Y J ≤
      (q.totient : ℝ) / q * energy (shift Φ T) * bandMass s + a * (K^2)^4 / D := by
  rw [energy_shift,diagonal, pairs, sum_sigma, mul_sum]
  have hq' := zero_lt_one.trans hq
  have he (d : ℕ) (hd : d ∈ s) := hb.sample (hs.pos d hd) ((hs.le d hd).trans hP)
    (hq.trans_le (Nat.le_mul_of_pos_left q (hs.pos d hd))) σ (freqs q J d)
    fun _ hj => (mem_filter.mp hj).2
  apply (sum_le_sum fun d hd => row_of_samples hq' (hs.pos d hd)
    (hs.unit d hd) hb.pos (he d hd)).trans
  rw [sum_add_distrib,← mul_sum,← bandMass]
  exact add_le_add_right (divided_errors h hk hb.step hD hs hP hband hq' hqX T) _

theorem finite_divided [NeZero q] (h : Control X K) (hk : 18 ≤ K)
    (hz : Z ≤ X) (z : Scales Z q P (Z/q) D J)
    (hm : 0 < (family q σ).card)
    (hf : (q : ℝ) ≤ 4 * (family q σ).card * (q.divisors.card : ℝ) ^ 2)
    (hs : ∀ l ∈ s, Squarefree l)
    (hl : ∀ l ∈ s, Z / q * D ≤ (l : ℝ) ∧ (l : ℝ) ≤ P) (Φ : 𝓢(ℝ, ℂ))
    (hb : DividedControl X (Z/q) T K q Φ)
    {k : ℕ} (ht : K^2 * tailConstant (G σ (shift Φ T)) (k+1) * Z ^ 3 ≤ D ^ k) :
    mean q σ (fun χ => ‖test s sharp (shift Φ T) Z χ‖ ^ 2) ≤
      Z * (bandMass s * energy Φ + 37 * (K^2) ^ 10 / D) := by
  have hz' : 1 ≤ Z := (show (1:ℝ) ≤ q by exact_mod_cast z.q_one.le).trans z.q_le
  have hk' : K ≤ K^2 := le_self_pow₀ h.one (by decide)
  have he : energy (shift Φ T) ≤ K^2 := by
    rw [energy_shift]
    linarith [hb.energy_le,energy_nonneg Φ]
  rw [← energy_shift Φ T]
  apply finite_of_diagonal (h.restrict hz' hz hk') z hm hf hs hl _ he _ ht
  intro a ha hs' _
  exact divided_diagonal h hk z.q_one (z.q_le.trans hz) hs' (z.P_le.trans hz)
    (zero_lt_one.trans_le z.D_one)
    (slice_properties ha hs hl).2 hb J σ

theorem tail_divided (Φ : 𝓢(ℝ, ℂ)) (hL : 0 < L) (ε : ℝ) :
    ∃ k : ℕ, ∀ᶠ X : ℝ in atTop, ∀ (T : ℝ) (σ : Sign) {Z : ℝ}, 0 < Z → Z ≤ X →
      (X ^ (ε/22))^2 * tailConstant (G σ (shift Φ T)) (k+1) * Z ^ 3 ≤ (X ^ L) ^ k := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((2*(ε/22)+4) / L)
  refine ⟨k, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop (2 * tailConstant (𝓕 Φ) (k+1))] with X hX he T σ Z hz hzx
  have hX₀ := zero_lt_one.trans_le hX
  have hc : tailConstant (G σ (shift Φ T)) (k+1) ≤ X := by
    apply le_trans _ he
    unfold tailConstant
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (G_shift_seminorm _ _ _ _)
      (tsum_nonneg fun _ => by positivity)
  have nn := tailConstant_nonneg (G σ (shift Φ T)) (k+1)
  calc
    _ ≤ (X ^ (ε/22))^2 * X * X ^ 3 := by gcongr
    _ = X ^ (2*(ε/22) + 4) := by
      rw [Real.rpow_add hX₀, mul_comm 2, ← Real.rpow_mul_natCast hX₀.le]
      norm_num
      ring
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast hX₀.le, mul_comm L]
      exact Real.rpow_le_rpow_of_exponent_le hX ((div_lt_iff₀ hL).mp hk).le


/-- The error in the translated second moment has the same power as for origin zero.
The lower endpoint and the upper endpoint each require only one factor X^L. -/
theorem one_margin (hΦ : Mixed.Cutoff Φ 1) (hL : 0 < L) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {Z x P : ℝ}, 0 < q → (q:ℝ) ≤ Z → Z ≤ X →
      q%4 ≠ 2 → 0 ≤ x → x ≤ 2*X → Z/q*X^L ≤ P → P*X^L ≤ Real.sqrt Z →
      ∀ {s : Finset ℕ}, (∀ l ∈ s, Squarefree l) →
        (∀ l ∈ s, Z/q*X^L ≤ (l:ℝ) ∧ (l:ℝ) ≤ P) → ∀ σ,
        mean q σ (fun χ => ‖Mixed.testSum s sharp Φ x Z χ‖^2) ≤
          Z*(bandMass s * energy Φ + X^(-L+ε)) := by
  obtain ⟨k,ht⟩ := tail_divided Φ hL ε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_family_lower.and (eventually_gt_atTop 1))
  have hk : 0 < ε/22 := by positivity
  filter_upwards [ht,control_range hk,error_range L hε, eventually_ge_atTop 8,
    (tendsto_rpow_atTop hk).eventually (eventually_ge_atTop 18),
    (tendsto_rpow_atTop hk).eventually (eventually_ge_atTop (2*energy Φ)),
    (tendsto_rpow_atTop hL).eventually (eventually_ge_atTop (N:ℝ))]
    with X ht' h he hX hk' hE hN' q Z x P hq hqz hz h4 hx hxt hl hu s hsq hband σ
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hz' := hq'.trans hqz
  have hz₀ := zero_lt_one.trans_le hz'
  have hy : 1 ≤ Z/q := (one_le_div (by positivity)).mpr hqz
  have hD := Real.one_le_rpow h.scale hL.le
  have hp := (le_mul_of_one_le_left (zero_le_one.trans hD) hy).trans hl
  have hp' := (le_mul_of_one_le_right ((zero_le_one.trans hD).trans hp) hD).trans hu
  have hn := Nat.cast_le.mp (hN'.trans (hp.trans (hp'.trans (sqrt_le_q hz' hq hD hl hu))))
  obtain ⟨hf,hq₁⟩ := hN q hn
  obtain ⟨hm,hf'⟩ := hf h4 σ
  have : NeZero q := ⟨hq.ne'⟩
  have z := scales hz' hq₁ hqz hD hl hu
  have hX' := zero_lt_one.trans_le h.scale
  have hx2 := mul_le_mul_of_nonneg_right hX hX'.le
  have hb : DividedControl X (Z/q) (x/Z) (X^(ε/22)) q Φ := by
    refine ⟨hΦ, by positivity, hy, ?_, ?_, hE⟩
    · rw [mul_div_cancel₀ _ (by positivity : (q:ℝ) ≠ 0)]
      nlinarith only [hz,hx2,hX']
    · rw [mul_div_cancel₀ _ (by positivity : (q:ℝ) ≠ 0),mul_assoc,div_mul_cancel₀ _ hz₀.ne']
      nlinarith only [hxt,hx2]
  have hw : (X^(ε/22))^2 = X^(ε/11) := by
    rw [← Real.rpow_mul_natCast hX'.le]
    congr 1
    norm_num
    ring
  rw [← hw] at he
  simp only [test_shift]
  exact (finite_divided h hk' hz z hm hf' hsq hband Φ hb (ht' _ σ hz₀ hz)).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right he _) hz₀.le)

end Cost
end
end PrimeVariance

#print axioms PrimeVariance.Cost.one_margin
