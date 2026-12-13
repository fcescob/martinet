module

public import MartinetProgression
public import MartinetSteps
public import MartinetWords
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Fin.VecNotation
import PaperLib.NumberTheory.Iwasawa.TwoHilbertField

/-!
Negative answer to the rank-four question for imaginary quadratic fields.
`counterexample` requires no input. `infinitely_many` counts distinct
absolute discriminants, not different choices of a model for the same field.
`Stops K 3` uses actual Hilbert 2-class fields with their universal property,
not an assumed group presentation or only the first few finite quotients.
-/

@[expose] public section

namespace Martinet

open MartinetCirculant NumberField TauCeti.Multiquadratic
open scoped NumberField

/-- The arithmetic and finite-group arguments meet here. -/
theorem Base.stops {D : ℤ} {B : Pattern} {K : Type} [Field K] [NumberField K]
    (h : Base D B K) : Stops K 3 := by
  obtain ⟨_, deg, _, _, _, ram, genus⟩ := h
  apply stops_of_length B K deg genus
  intro L _ _ _ _
  exact extension_length B K L deg ram

/-- In particular, the universal quantifier in the terminal clause is not
vacuous: applying it to the actual Hilbert 2-class field forces the terminal
field's ideal class group to have odd order. -/
theorem odd_at_stop (K : Type) [Field K] [NumberField K] (h : Stops K 0) :
    Odd (Nat.card (ClassGroup (𝓞 K))) := by
  obtain ⟨H, _, _, _, _, _, _, ab, u, v, p, ⟨e⟩, _⟩ := Iwasawa.twoHilbertClassField_exists K K
  rw [Stops] at h
  have one := h H ⟨ab, u, v, p⟩
  have ht := (Nat.card_congr e.toEquiv).symm.trans ((IsGalois.card_aut_eq_finrank K H).trans one)
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro he
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 he
  let N := Iwasawa.oddOrderSubgroup (ClassGroup (𝓞 K)) mul_comm
  have small : Subsingleton (ClassGroup (𝓞 K) ⧸ N) := Nat.card_eq_one_iff_unique.mp ht |>.1
  have o := (Iwasawa.mem_oddOrderSubgroup_iff mul_comm (a := x)).mp
    ((QuotientGroup.eq_one_iff (N := N) x).mp (Subsingleton.elim _ _))
  rw [hx] at o
  exact (by decide : ¬ Odd 2) o

/-- A discriminant, not a chosen representation of the quadratic field. -/
def Counterexample (D : ℤ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K), Module.finrank ℚ K = 2 ∧
    IsTotallyComplex K ∧ NumberField.discr K = D ∧ ClassGroup.twoRank (𝓞 K) = 4 ∧ Stops K 3

private theorem extract {D : ℤ}
    (h : ∃ (B : Pattern) (K : Type) (_ : Field K) (_ : NumberField K), Base D B K) :
    Counterexample D := by
  obtain ⟨B,K,_,_,b⟩ := h
  exact ⟨K, inferInstance, inferInstance, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, b.stops⟩

/-- The full circulant criterion, allowing an even prime discriminant. -/
theorem circulant (B : Pattern) (P : I → ℤ) (hP : ∀ i, IsPrimeDiscriminant (P i))
    (hp : ∀ i, primeDiscriminantPrime (P i) = B.p i)
    (ha : ∀ i, primeDiscriminantRadicand (P i) = B.a i) (hinj : Function.Injective B.p) :
    Counterexample (∏ i, P i) :=
  extract ⟨B, base_of_primeDiscriminants B P hP hp ha hinj⟩

/-- A negative answer to Martinet's question, fully expanded. -/
theorem counterexample :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), Module.finrank ℚ K = 2 ∧
      IsTotallyComplex K ∧ NumberField.discr K = -311619 ∧
      ClassGroup.twoRank (𝓞 K) = 4 ∧ Stops K 3 :=
  extract base311619

theorem wang73416 : Counterexample (-73416) := extract base73416

theorem wang57288 : Counterexample (-57288) :=
  extract (base_of_primes _ ![3,31,7,2,11] (by decide) (by decide) (by decide) (by decide) (by decide))

theorem example10904047 : Counterexample (-10904047) :=
  extract (base_of_primes _ ![7,11,23,47,131] (by decide) (by decide) (by decide) (by decide) (by decide))

theorem progression (q : ℕ) (hq : q.Prime) (e : q ≡ 107 [MOD 28644]) :
    Counterexample (-(7161 : ℤ)*q) := extract (base_progression q hq e)

theorem wang766227 : Counterexample (-766227) := progression 107 (by decide) (by decide)

/-- Infinitely many distinct absolute discriminants, by Dirichlet's theorem. -/
theorem infinitely_many : Set.Infinite {m : ℕ | Counterexample (-(m : ℤ))} := by
  apply Set.infinite_iff_exists_gt.mpr
  intro n
  obtain ⟨q, hqn, hp, e⟩ := Nat.forall_exists_prime_gt_and_modEq n (q := 28644) (a := 107)
    (by decide) (by decide)
  refine ⟨7161*q, ?_, by omega⟩
  change Counterexample (-((7161*q : ℕ) : ℤ))
  simpa only [Nat.cast_mul, Nat.cast_ofNat, neg_mul] using progression q hp e

end Martinet
