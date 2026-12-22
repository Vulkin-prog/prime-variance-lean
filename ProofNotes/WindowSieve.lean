module

public import ProofNotes.PairAsymptotic
public import ProofNotes.LocalCounts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common sieve for differences and reflected pairs on a translated interval -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.Endpoints
@[expose] public section

open Pairs Unweighted Mixed BandOverlap

variable {x X Y Z C A D ε δ : ℝ} {S T : Finset ℕ} {d h n m p q : ℕ}
variable {g : ℕ → ℕ} {w : ℕ → ℝ} {c : ℕ → ℂ}

/-- Sieve the larger entry in a difference, or either entry in a sum. -/
def relation (h n m : ℕ) : Prop := n = h+m ∨ n+m = h

theorem clear_atom (hr : relation h n m) (hn : ¬p ∣ n) (hm : ¬p ∣ m) :
    atom h p (n%p) = gain h p := by
  rcases hr with h₁ | h₂
  · subst n
    exact unblocked _ _ hm hn
  · subst h
    have h₀ : n%p ≠ 0 := fun he => hn (Nat.dvd_of_mod_eq_zero he)
    have hh : n%p ≠ (n+m)%p := by
      intro he
      have hh' : Nat.ModEq p (n+m) (n+0) := by
        simpa only [add_zero] using (show Nat.ModEq p (n+m) n from he.symm)
      exact hm (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel (Nat.ModEq.refl n) hh'))
    apply ite_eq_right
    unfold forbidden
    split_ifs <;> simp [h₀,hh]

theorem prime_probe (Y Z : ℝ) (hy : 0 ≤ Y) (hr : relation h n m)
    (hn : Y < (n:ℝ) ∧ n.Prime) (hm : Y < (m:ℝ) ∧ m.Prime) :
    probe h (base Y) Z n = Pairs.mass h (base Y) Z := by
  refine sum_congr rfl fun s hs => prod_congr rfl fun p hh => ?_
  have hi := included hs hh
  have hp := base_prime Y p hi
  have hd := base_bound hy p hi
  exact clear_atom hr (prime_no_factor hp hn.2 (by exact_mod_cast hd.trans_lt hn.1))
    (prime_no_factor hp hm.2 (by exact_mod_cast hd.trans_lt hm.1))

theorem window_length (hx : 0 ≤ x) (hz : 1 ≤ Z) :
    ((interval x Z).card:ℝ) ≤ 2*Z := by
  have h := Nat.floor_mono (show x ≤ x+Z by linarith)
  rw [interval,Nat.card_Ioc,Nat.cast_sub h]
  linarith [Nat.floor_le (show 0 ≤ x+Z by linarith),Nat.lt_floor_add_one x]

theorem sum_window (x Z : ℝ) (f : ℕ → ℝ) :
    ∑ n ∈ interval x Z, f n =
      ∑ k ∈ range (interval x Z).card, f (⌊x⌋₊+1+k) := by
  symm
  refine sum_nbij' (⌊x⌋₊+1+·) (fun n => n-(⌊x⌋₊+1)) ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;>
    simp only [interval,mem_Ioc,Nat.card_Ioc,mem_range] <;> intros <;> omega

theorem sift_window (h : ℕ) (hx : 0 ≤ x) (hz : 1 ≤ Z) (hy : 1 ≤ Y)
    (ht : 1 ≤ X) (hu : X^6 ≤ Z) (hs : S ⊆ interval x Z)
    (hp : ∀ n ∈ S, ∃ m : ℕ, relation h n m ∧
      (Y < (n:ℝ) ∧ n.Prime) ∧ Y < (m:ℝ) ∧ m.Prime) :
    (S.card:ℝ) * Pairs.mass h (base Y) X ≤ 3*Z := by
  have hm := mass_one h (base_prime Y) ht
  have h0 := zero_lt_one.trans_le hm
  have hh : (∑ n ∈ S, probe h (base Y) X n ^ 2) =
      S.card * Pairs.mass h (base Y) X ^ 2 := by
    have he (n) (hn : n ∈ S) : probe h (base Y) X n ^ 2 = Pairs.mass h (base Y) X ^ 2 := by
      obtain ⟨m,hr,hn',hm'⟩ := hp n hn
      rw [prime_probe Y X (zero_le_one.trans hy) hr hn' hm']
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
  apply le_of_mul_le_mul_right _ h0
  rw [mul_assoc,← sq,← hh]
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)) ?_
  rw [sum_window]
  refine le_trans (probe_square h _ _ (base_prime Y) (zero_le_one.trans ht)) ?_
  have hl := mul_le_mul_of_nonneg_right (window_length hx hz) h0.le
  have hr := mul_le_mul_of_nonneg_left hm (zero_le_one.trans hz)
  linarith

/-- No bound on the origin or on h is needed at this step. -/
theorem sifted_pairs :
    ∀ᶠ X : ℝ in atTop, ∀ {x : ℝ} {S : Finset ℕ} {h : ℕ}, 0 < h → 0 ≤ x →
      S ⊆ interval x X →
      (∀ n ∈ S, ∃ m : ℕ, relation h n m ∧
        (X^(1/64:ℝ) < (n:ℝ) ∧ n.Prime) ∧ X^(1/64:ℝ) < (m:ℝ) ∧ m.Prime) →
      (S.card:ℝ) * Real.log X ^ 2 ≤ 196608 * X * total h := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/64)).eventually mass_lower]
    with X hx hm x S h hh ha hi hp
  let Y := X^(1/64:ℝ)
  have hy : 1 ≤ Y := Real.one_le_rpow hx (by norm_num)
  have hx' := zero_lt_one.trans_le hx
  have hs : (Y^8)^6 ≤ X := by
    rw [← pow_mul,show Y = X^(1/64:ℝ) from rfl,← Real.rpow_mul_natCast hx'.le]
    exact (Real.rpow_le_rpow_of_exponent_le hx (by norm_num :
      (1/64:ℝ)*↑(8*6:ℕ) ≤ 1)).trans_eq (Real.rpow_one X)
  have hb := sift_window h ha hx hy (one_le_pow₀ hy) hs hi hp
  have he : Real.log X ^ 2 ≤ 65536 * Pairs.mass h (base Y) (Y^8) * total h := by
    have hl := hm hh
    change Real.log Y ^ 2 ≤ _ at hl
    have hlog : Real.log Y = 1/64*Real.log X := Real.log_rpow hx' _
    rw [hlog] at hl
    change _ ≤ 16 * Pairs.mass h (base Y) (Y^8) * total h at hl
    linarith
  calc
    _ ≤ (S.card:ℝ) * (65536 * Pairs.mass h (base Y) (Y^8) * total h) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = 65536 * ((S.card:ℝ) * Pairs.mass h (base Y) (Y^8)) * total h := by ring
    _ ≤ 65536 * (3*X) * total h :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num))
        (zero_le_one.trans (total_one hh))
    _ = _ := by ring

end
end PrimeVariance.Endpoints
