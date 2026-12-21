module

public import PrimeVariance.Conductor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Accounting for characters of smaller conductor -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

open DirichletCharacter

variable {q d : ℕ} {K X M : ℝ} {a : ℕ → ℂ} {N : Finset ℕ}

theorem split_parities (q : ℕ) (g : DC q → ℝ) :
    ∑ χ ∈ primitive q, g χ =
      (∑ χ ∈ family q .even, g χ) + ∑ χ ∈ family q .odd, g χ := by
  simp only [family,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun χ _ => ?_
  rcases χ.even_or_odd with h|h
  · change χ (-1) = 1 at h
    norm_num [Sign.val,h]
  · change χ (-1) = -1 at h
    norm_num [Sign.val,h]

theorem primitive_average [NeZero d] {g : DC d → ℝ}
    (h : d % 4 ≠ 2 → ∀ σ, M ≤ mean d σ g) :
    (primitive d).card * M ≤ ∑ χ ∈ primitive d, g χ := by
  by_cases hd : d % 4 = 2
  · simp [primitive_empty hd]
  have hm (σ : Sign) : ∑ _χ ∈ family d σ, M ≤ ∑ χ ∈ family d σ, g χ := by
    by_cases hz : (family d σ).card = 0
    · simp [card_eq_zero.mp hz]
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (h hd σ)
  rw [← nsmul_eq_mul,← sum_const,split_parities d (fun _ => M),split_parities]
  exact add_le_add (hm .even) (hm .odd)

theorem conductor_mass (q : ℕ) [NeZero q] :
    ∑ d ∈ q.divisors, ((primitive d).card : ℝ) = q.totient := by
  have he := sum_conductors (q := q) (fun _ => (1:ℝ)) (fun _ _ => (1:ℝ)) (by intros; rfl)
  rw [← DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q, Nat.card_eq_fintype_card]
  simpa only [sum_const,nsmul_eq_mul,mul_one,card_univ] using he.symm

def liftedMass (q : ℕ) (F : DC q → ℂ) : ℝ :=
  (∑ χ ∈ (univ : Finset (DC q)).erase 1, ‖F χ‖^2) / q.totient

def piece (q d : ℕ) (F : DC q → ℂ) : ℝ :=
  ∑ χ : DC q with χ.conductor = d, if χ = 1 then 0 else ‖F χ‖^2

theorem piece_nonneg (q d : ℕ) (F : DC q → ℂ) : 0 ≤ piece q d F :=
  sum_nonneg fun χ _ => by split <;> positivity

theorem piece_primitive [NeZero q] (F : DC q → ℂ) (hd : d ∣ q) (h : 1 < d) :
    piece q d F = ∑ χ ∈ primitive d, ‖F (changeLevel hd χ)‖^2 := by
  rw [piece,sum_conductor hd]
  refine sum_congr rfl fun χ hχ => ite_eq_right ?_
  intro he
  have ht := (χ.conductor_changeLevel hd).trans ((mem_primitive χ).mp hχ)
  rw [he, conductor_one] at ht
  exact h.ne ht

theorem lifted_eq [NeZero q] (F : DC q → ℂ) :
    liftedMass q F = (∑ d ∈ q.divisors, piece q d F) / q.totient := by
  have h (χ : DC q) (_ : χ ∈ (univ : Finset (DC q))) :
      χ.conductor ∈ q.divisors := Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,NeZero.ne _⟩
  unfold piece liftedMass
  rw [sum_fiberwise_of_maps_to h]
  congr 1
  rw [← add_sum_erase _ (fun χ : DC q => if χ = 1 then 0 else ‖F χ‖^2) (mem_univ 1),
    ite_eq_left rfl,zero_add]
  exact sum_congr rfl fun χ hχ => (ite_eq_right (mem_erase.mp hχ).1).symm

theorem lift_error [NeZero q] (h : Bounds X K) (hq : (q : ℝ) ≤ X) (hN : Within N X)
    (ha : ∀ n ∈ N, ‖a n‖ ≤ K) (hd : d ∣ q) (χ : DC d) :
    ‖(∑ n ∈ N, mangoldtWeight a n * changeLevel hd χ n) -
      ∑ n ∈ N, mangoldtWeight a n * χ n‖ ≤ 2*K^2 := by
  have hk := h.pos
  have hq' := NeZero.pos q
  refine (excluded_error h.scale (fun n hn => (hN n hn).2) hq'
    (by positivity : 0 ≤ 2*K) ?_ ?_).trans ?_
  · intro n _ hn
    have hh := χ.changeLevel_eq_cast_of_dvd' hd (coprime_int (w := (n : ℤ)) (by simpa using hn.symm))
    simp only [Int.cast_natCast] at hh
    rw [hh]
  · intro n hn _
    have hl := vonMangoldt_nonneg (n := n)
    rw [← mul_sub,norm_mul,mangoldt_norm]
    have ht := (norm_sub_le _ _).trans (add_le_add
      ((changeLevel hd χ).norm_le_one (n : ZMod q)) (χ.norm_le_one (n : ZMod d)))
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (ha n hn) hl)
      ht (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · have hs := hq.trans (le_self_pow₀ h.scale (by decide : 2 ≠ 0))
    exact (mul_le_mul_of_nonneg_right (h.excluded hq' hs)
      (by positivity : 0 ≤ 2*K)).trans_eq (by ring)

end Mixed

end
end PrimeVariance
