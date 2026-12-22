module

public import ProofNotes.IntervalRoom
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One conductor band with the extended upper limit -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.IntervalPair
@[expose] public section

open Mixed Vaughan Sift Height
open scoped Moebius SchwartzMap FourierTransform
variable {ι κ : Type*} {F : Finset ι} {G₀ : Finset κ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G V W₀ E Δ z x y u v δ ε θ ν : ℝ}
variable {q a d e i j k l m n p r t₀ u₀ h₀ J : ℕ} {s I : Finset ℕ}
variable {f b : ℕ → ℂ} {F₀ : ℝ → ℂ} {Φ W : 𝓢(ℝ,ℂ)} {c σ : Sign}
variable {ω : ι → ℕ → ℂ} {w : ι → ℝ} {a₁ a₂ a₃ : ι → ℂ}
variable {G₁ G₂ G₃ : List Factor} {p₁ p₂ p₃ : Factor}
variable {A₀ B₀ C₀ : ArithmeticFunction ℝ}
open Smooth Paired Exc Translate
variable {χ : DC q} {t₁ o N₀ s₀ l₀ v₀ p₀ : ℕ} {k₀ : ℤ} {φ ψ : ℝ → ℂ}
variable {η ξ ρ α β γ : ℝ}
open MeasureTheory

structure WideStrip (X Z N Y K R P₀ P A Δ : ℝ) (r : ℕ) (I : Finset ℕ)
    (b f : ℕ → ℂ) (Φ : 𝓢(ℝ,ℂ)) : Prop where
  control : Bounds (2*X) K
  allowance : Allowance (2*X) A K
  parts : PartitionBounds (fifth X) (X^32) K
  height : 2 ≤ X
  length : 1 ≤ Z
  top : Z ≤ X
  unit : 1 ≤ R
  shift : 1 ≤ Y
  gap : Y*R^3 ≤ P₀
  ppos : 0 ≤ P
  upper : P ≤ 2*X
  room : Room X Z N R P
  ratio : Y*N = Z
  support : Support I b P₀ P K
  divisor : 1 ≤ Δ
  area : Z/r = Y*Δ
  rpos : 0 < r
  rle : (r:ℝ) ≤ Z
  smooth : ∀ m, ‖translate Φ X Z m‖ ≤ K
  cutoff : Cutoff Φ 1
  variation : VariationData Φ A
  samples : Samples ⌊X⌋₊ ⌊X+Z⌋₊ f K
  mass : (∑ n ∈ interval X Z, ‖mangoldtWeight f n‖) ≤ 3*Z*K^2

section
variable (h : WideStrip X Z N Y K R P₀ P A Δ r I b f Φ)
    (bl : Block (2*X) K P₀ P r e u₀ a (stripSet c X Z r) (translate Φ X Z) I b)
include h bl

omit bl in
theorem WideStrip.xpos : 0 < X := by linarith [h.height]
omit bl in
theorem WideStrip.zpos : 0 < Z := zero_lt_one.trans_le h.length
omit bl in
theorem WideStrip.hpos : 0 < X/r := div_pos h.xpos (by exact_mod_cast h.rpos)
omit bl in
theorem WideStrip.Rpos : 0 < R := zero_lt_one.trans_le h.unit
omit bl in
theorem WideStrip.ypos : 0 < Y := zero_lt_one.trans_le h.shift
omit bl in
theorem WideStrip.dpos : 0 < Δ := zero_lt_one.trans_le h.divisor
omit bl in
theorem WideStrip.p₀pos : 0 < P₀ := lt_of_lt_of_le (mul_pos h.ypos (pow_pos h.Rpos 3)) h.gap

omit bl in
theorem WideStrip.range (c : Sign) : ShiftRange (2*X) r (stripSet c X Z r) :=
  ⟨h.rpos,fun hh => (mem_filter.mp hh).2.1 rfl,fun _ hin => (mem_filter.mp hin).2.2⟩

omit bl in
theorem WideStrip.capacity (hs : 1 ≤ S) (hu : S ≤ P) (he : (e:ℝ) ≤ 2*X) : S^2*e ≤ X^8 := by
  have hx := h.height
  have hs' := hu.trans h.upper
  calc
    _ ≤ (2*X)^2*(2*X) := by gcongr
    _ ≤ (X*X)^2*(X*X) := by gcongr
    _ = X^6 := by ring
    _ ≤ X^8 := pow_le_pow_right₀ (by linarith) (by decide)
omit bl in
theorem WideStrip.window (hl : 0 < l) :
    X/r/l*(Z/X) ≤ Y*Δ ∧ X/r/l*N ≤ X*Δ ∧ (4*(X/r/l))^2 ≤ (X^32)^16 := by
  have hx := h.xpos
  have hz := h.zpos
  have hn := h.room.modulus
  have hr := h.rpos
  have hw : X/r/l ≤ X/r := div_le_self h.hpos.le (by exact_mod_cast hl)
  have he : X/r*N = X*Δ := by
    apply mul_right_cancel₀ h.ypos.ne'
    calc
      _ = X/r*(Y*N) := by ring
      _ = X*(Z/r) := by rw [h.ratio]; ring
      _ = _ := by rw [h.area]; ring
  refine ⟨le_trans (mul_le_mul_of_nonneg_right hw (by positivity)) ?_,
    (mul_le_mul_of_nonneg_right hw hn.le).trans_eq he,?_⟩
  · rw [← h.area]
    exact le_of_eq (by field_simp)
  · have hi : X/r/l ≤ X := hw.trans (div_le_self hx.le (by exact_mod_cast hr))
    have ht := h.height
    calc
      _ ≤ (X^2 * X)^2 := by gcongr; nlinarith
      _ = X^6 := by ring
      _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by decide)

omit bl in
theorem WideStrip.per_pair [NeZero a] [NeZero e] (hd : (e:ℝ) ≤ Δ) (hs : Band s S a e)
    (hu : S ≤ P) (heT : (e:ℝ) ≤ 2*X) (hj : j ∈ interval X Z)
    (hx : 0 ≤ x) (hw : GridVariation W (A*x)) (hc : Compact W) (hm : Concentrated W (Z/X))
    (hS : Z/shortThreshold X Z ≤ S*R^3) (hl : 0 < l) :
    shortPair s a j W (X/r/l) X ≤ 2*K^111*x*S*e*Δ*Z/R := by
  obtain ⟨hu₁,hu₂,hu₃⟩ := h.window hl
  have ha := h.variation.nn
  exact pair_short h.height h.parts hs (h.capacity hs.lower hu heT) h.length h.top hj
    hd h.divisor h.shift ha (by linarith [h.allowance.fixed]) hx hc hw hm
    (div_pos h.hpos (by positivity)) hu₁ hu₂ hu₃ h.unit h.ratio h.room.modulus
    (h.room.capacity hs.lower hu hS) (scale_long h.xpos h.zpos S) (h.room.cost S)
theorem WideStrip.per_edge (hd : (e:ℝ) ≤ Δ) (hs : Band s S a e) (hu : S ≤ P)
    (ht : t₁ ∈ initial P) (ht' : Squarefree t₁) (hi : ∀ i ∈ s, u₀*(i*t₁) ∈ I)
    (hl : R^2 ≤ S*e) (hj : j ∈ interval X Z)
    (hx : 0 ≤ x) (hw : GridVariation W (A*x)) (hc : Compact W) (hm : Concentrated W (Z/X)) :
    ∑ i ∈ s, shortRow r e u₀ t₁ a j b W (X/r) X i ≤ x * (1/t₁) * (3*K^187*Z*Δ/R) := by
  have he := bl.epos
  have ha := bl.apos
  have hK := h.control.pos
  have hS := zero_lt_one.trans_le hs.lower
  have hx' := h.xpos
  have : NeZero e := ⟨he.ne'⟩
  have : NeZero a := ⟨ha.ne'⟩
  obtain ⟨ht₀,htP⟩ := within_initial _ _ ht
  have hst := hu.trans h.upper
  have htt := htP.trans h.upper
  have hte := bl.ele
  have hse : S*(e:ℝ) ≤ (2*X)^2 := by rw [sq]; gcongr
  have het : ((e*t₁:ℕ):ℝ) ≤ (2*X)^2 := by rw [Nat.cast_mul,sq]; gcongr
  have hb (i : ℕ) (hi' : i ∈ s) : ‖prefactor u₀ i t₁ b‖ ≤ K^2/(S*t₁) := by
    refine (coefficient h.control h.support h.upper (hi _ hi')).trans ?_
    have := (hs.bounds _ hi').1
    gcongr
  refine (short_lift hs hc h.hpos ht' h.control hte hb).trans ?_
  rcases le_total (S*R^3) (Z/shortThreshold X Z) with hsmall|hlarge
  · have hnn := hybrid_nonneg h.xpos.le h.zpos.le (by positivity : 0 ≤ S^2*e)
    refine (lift_le h.control (Nat.mul_pos he ht₀) het (by positivity) (by positivity)
      (show 0 ≤ K^180*hybridTarget X Z (S^2*e)*(x*pointBound K S e) by
        unfold pointBound; positivity) (fun l hl' => ?_)).trans ?_
    · exact short_pair h.height h.parts hs (h.capacity hs.lower hu hte) h.length h.top hj
        h.allowance hse (div_pos h.hpos (by positivity)) h.variation.nn hx hw
    · exact short_price h.xpos h.zpos h.unit hs.lower (by exact_mod_cast he) hd
        hsmall hl hK (by positivity) hx
  · have hz := h.zpos
    have hr := h.Rpos
    have hΔ := h.dpos
    refine (lift_le h.control (Nat.mul_pos he ht₀) het (by positivity) (by positivity)
      (show 0 ≤ 2*K^111*x*S*e*Δ*Z/R by positivity)
      (fun l hl' => h.per_pair hd hs hu hte hj hx hw hc hm hlarge hl')).trans ?_
    calc
      _ = x * (1/t₁) * (2*K^116*Z*Δ/R) := by field_simp
      _ ≤ _ := by
        have := h.control.one
        gcongr <;> norm_num

end

end
end PrimeVariance.IntervalPair
