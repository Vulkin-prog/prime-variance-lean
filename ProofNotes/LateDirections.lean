module

public import ProofNotes.LateResults
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Distinct admissible directions for a vanishing perturbation -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.ConductorSieve
@[expose] public section

open Pairs BandOverlap
variable {q d e p n m i j : ℕ} {u s t v w : Finset ℕ}
variable {X Y Z R T C D H L B E M N a b c r ρ κ δ ε η : ℝ} {σ : Sign}

open Endpoints Mixed Unweighted
variable {x : ℝ} {a₁ a₂ z : ℕ → ℂ} {g h : ℕ → ℝ} {S : Finset ℕ}

open AtOne MeasureTheory
variable {F : Finset (DC q)} {t₀ α β : ℝ} {f : ℝ → ℂ} {G : Finset (ℕ → ℝ)}

variable {V : Finset ℝ} {a₀ b₀ : ℝ} {k : ℕ}

def width (X : ℝ) := 1/(2*Real.log X)

def slope (X : ℝ) (i : ℝ × Bool) :=
  i.1 + (if i.2 then width X else 0)

/-- At each prime up to X the two weights differ by width times Λ.
At prime powers the lower member of the pair decreases instead. -/
def direction (X : ℝ) (i : ℝ × Bool) (n : ℕ) :=
  if (n:ℝ) ≤ X then
    Λ n * (1 + (if n.Prime then i.1 else -width X) + if i.2 then width X else 0)
  else Λ n

def directionSet (X : ℝ) (V : Finset ℝ) :=
  (V ×ˢ (univ : Finset Bool)).image (direction X)

theorem direction_difference (hn : (n:ℝ) ≤ X) (s : ℝ) :
    direction X (s,true) n - direction X (s,false) n = width X * Λ n := by
  simp only [direction,ite_eq_left hn,ite_true,Bool.false_eq_true,ite_false]
  ring

theorem slope_range (hx : 1 < X) (hs : a₀ ∈ Set.Icc 0 (width X/4)) (b : Bool) :
    0 ≤ slope X (a₀,b) ∧ slope X (a₀,b) ≤ 5*width X/4 := by
  have hh := Real.log_pos hx
  have hp : 0 < width X := by unfold width; positivity
  cases b <;> simp only [slope,Bool.false_eq_true,ite_true,ite_false] <;> constructor <;>
    linarith [hs.1,hs.2]

theorem direction_prime (hn : (n:ℝ) ≤ X) (hp : n.Prime) (i : ℝ × Bool) :
    direction X i n = Real.log n * (1 + slope X i) := by
  rw [direction,ite_eq_left hn,ite_eq_left hp,vonMangoldt_apply_prime hp,slope,add_assoc]

theorem direction_valid (hx : 2 ≤ X) (hL : 1 ≤ Real.log X)
    (hs : a₀ ∈ Set.Icc 0 (width X/4)) (b : Bool) :
    PrimeWeights 0 (2*X) (direction X (a₀,b)) := by
  have h₀ : 0 < X := by linarith
  have h₁ : 1 < X := by linarith
  have ht := Real.log_pos h₁
  have t : Endpoints.Window 0 (2*X) := ⟨le_rfl,by linarith,by nlinarith⟩
  have hp : 0 < width X := by unfold width; positivity
  have hh : width X ≤ 1 := by rw [width,div_le_iff₀ (by positivity)]; linarith
  obtain ⟨hs₀,hs₁⟩ := slope_range h₁ hs b
  refine ⟨⟨t.subset,fun n hn => ?_⟩,fun n _ hn => ?_⟩
  · obtain ⟨hl,hu,hv⟩ := t.mangoldt.bound.2 n hn
    by_cases hw : (n:ℝ) ≤ X
    · by_cases hn' : n.Prime
      · have hb := Real.log_nonneg (by exact_mod_cast hn'.one_le : (1:ℝ) ≤ n)
        rw [direction_prime hw hn',zero_add,Real.log_mul (by norm_num) h₀.ne']
        refine ⟨by positivity,?_,fun h => (h hn').elim⟩
        have h₂ : Real.log n ≤ Real.log X := Real.log_le_log (by exact_mod_cast hn'.pos) hw
        apply (mul_le_mul h₂ (add_le_add le_rfl hs₁) (by positivity) ht.le).trans
        have he : Real.log X * width X = 1/2 := by rw [width]; field_simp
        linarith [Real.log_two_gt_d9]
      · rw [direction,ite_eq_left hw,ite_eq_right hn']
        have h₂ : 0 ≤ 1 + -width X + (if b then width X else 0) := by split_ifs <;> linarith
        have h₃ : 1 + -width X + (if b then width X else 0) ≤ 1 := by split_ifs <;> linarith
        have hi := mul_le_of_le_one_right hl h₃
        exact ⟨mul_nonneg hl h₂,hi.trans hu,fun _ => hi⟩
    · rw [direction,ite_eq_right hw]
      exact ⟨hl,hu,hv⟩
  · by_cases hw : (n:ℝ) ≤ X
    · rw [direction_prime hw hn]
      exact le_mul_of_one_le_right (Real.log_nonneg (by exact_mod_cast hn.one_le)) (by linarith)
    · rw [direction,ite_eq_right hw,vonMangoldt_apply_prime hn]

theorem direction_two (hx : 2 ≤ X) (i : ℝ × Bool) :
    direction X i 2 = Real.log 2 * (1 + slope X i) := by
  simpa only [Nat.cast_ofNat] using direction_prime (by exact_mod_cast hx : ((2:ℕ):ℝ) ≤ X)
    Nat.prime_two i

theorem direction_inj (hx : 2 ≤ X) (hv : (V:Set ℝ) ⊆ Set.Icc 0 (width X/4)) :
    Set.InjOn (fun i => direction X i 2) ↑(V ×ˢ (univ : Finset Bool)) := by
  rintro ⟨y,a⟩ hy ⟨z,b⟩ hz he
  have ht := Real.log_pos (show 1 < X by linarith)
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hp : 0 < width X := by unfold width; positivity
  obtain ⟨hy₀,hy₁⟩ := hv (mem_product.mp hy).1
  obtain ⟨hz₀,hz₁⟩ := hv (mem_product.mp hz).1
  simp only [direction_two hx] at he
  dsimp only at hy₀ hy₁ hz₀ hz₁
  have hh := add_left_cancel (mul_left_cancel₀ hl.ne' he)
  cases a <;> cases b <;> simp only [slope,Bool.false_eq_true,ite_true,ite_false] at hh <;>
    simp <;> linarith

theorem directions_inj (hx : 2 ≤ X) (hv : (V:Set ℝ) ⊆ Set.Icc 0 (width X/4)) :
    Set.InjOn (direction X) ↑(V ×ˢ (univ : Finset Bool)) :=
  fun _ hi _ hj h => direction_inj hx hv hi hj (congrFun h 2)

theorem direction_properties (hx : 2 ≤ X) (hL : 1 ≤ Real.log X)
    (hv : (V:Set ℝ) ⊆ Set.Icc 0 (width X/4)) :
    (directionSet X V).card = 2*V.card ∧
    Set.InjOn (fun g : ℕ → ℝ => g 2) ↑(directionSet X V) ∧
    ∀ g ∈ directionSet X V, PrimeWeights 0 (2*X) g := by
  refine ⟨?_,?_,?_⟩
  · rw [directionSet,card_image_of_injOn (directions_inj hx hv),card_product,card_univ,
      Fintype.card_bool,mul_comm]
  · intro g hg h hh he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hh
    exact congrArg (direction X) (direction_inj hx hv hi hj he)
  · intro g hg
    obtain ⟨⟨a,b⟩,hi,rfl⟩ := mem_image.mp hg
    exact direction_valid hx hL (hv (mem_product.mp hi).1) b

end
end PrimeVariance.ConductorSieve
