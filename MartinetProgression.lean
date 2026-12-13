module

public import MartinetBase
import TauCeti.NumberTheory.Multiquadratic.Legendre.PrimeDiscriminant.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-! Wang's family from Example 4.5, in reverse cyclic order. Transfer the
Euler tests for the seed prime 107 to every prime in the same progression.
Changing a denominator uses quadratic reciprocity, not just periodicity. -/

@[expose] public section

namespace Martinet

open MartinetCirculant TauCeti.Multiquadratic

private def seed : I → ℕ := ![3, 31, 7, 107, 11]

private theorem at_variable {p q : ℕ} (hp : p.Prime) (hm : p % 4 = 3) (hl : p ≤ 31)
    (hq : q.Prime) (hb : 107 ≤ q) (e : q ≡ 107 [MOD p]) :
    ((-(p : ℤ)) ^ (q/2) % q = 1 ↔ (-(p : ℤ)) ^ (107/2 : ℕ) % 107 = 1) := by
  have t : Nat.Prime 107 := by decide
  have cop {r : ℕ} (hr : r.Prime) (l : 107 ≤ r) : ¬ (r : ℤ) ∣ -(p : ℤ) := by
    intro h
    have h' := (Nat.prime_dvd_prime_iff_eq hr hp).mp (by exact_mod_cast dvd_neg.mp h)
    omega
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (Nat.Prime 107) := ⟨t⟩
  have hp2 : p ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have mod : (q : ℤ) % p = ((107 : ℕ) : ℤ) % p := Int.natCast_modEq_iff.mpr e
  refine (legendre_iff_pow hq (cop hq hb)).symm.trans
    (Iff.trans ?_ (legendre_iff_pow t (cop t le_rfl)))
  rw [← oddPrimeDiscriminant_of_mod_four_eq_three hm,
    legendreSym_oddPrimeDiscriminant_eq_legendreSym hp2 hq2,
    legendreSym_oddPrimeDiscriminant_eq_legendreSym hp2 (by decide : 107 ≠ 2),
    legendreSym.mod p q, legendreSym.mod p (107 : ℕ), mod]

theorem base_progression (q : ℕ) (hq : q.Prime) (e : q ≡ 107 [MOD 28644]) :
    ∃ (B : Pattern) (K : Type) (_ : Field K) (_ : NumberField K), Base (-(7161 : ℤ)*q) B K := by
  have hq4 : q % 4 = 3 := e.of_dvd (by decide : 4 ∣ 28644)
  have hb : 107 ≤ q := (show q % 28644 = 107 from e).symm.le.trans (Nat.mod_le q _)
  have hs : ∀ i, (seed i).Prime ∧ seed i % 4 = 3 := by decide
  have small : ∀ i, i ≠ 3 → seed i ≤ 31 ∧ seed i ∣ 28644 := by decide
  have inj : ∀ i j, seed i = seed j → i = j := by decide
  have original : ∀ i j, i ≠ j →
      ((-(seed j : ℤ)) ^ (seed i / 2) % seed i = 1 ↔ ¬ (j = i+1 ∨ j = i+2)) := by decide
  let p : I → ℕ := fun i => if i = 3 then q else seed i
  have ht (i : I) : (p i).Prime ∧ p i % 4 = 3 := by
    dsimp [p]; split
    · exact ⟨hq, hq4⟩
    · exact hs i
  have h2 (i) : p i ≠ 2 := by have := (ht i).2; omega
  refine base_of_primes _ p (fun i => (ht i).1) (fun i => .inr (ht i).2) ?_ ?_ ?_
  · intro i j
    by_cases hi : i = 3 <;> by_cases hj : j = 3
    · exact fun _ => hi.trans hj.symm
    · have := (small j hj).1
      simp only [p, ite_eq_left hi, ite_eq_right hj]; omega
    · have := (small i hi).1
      simp only [p, ite_eq_right hi, ite_eq_left hj]; omega
    · simpa only [p, ite_eq_right hi, ite_eq_right hj] using inj i j
  · intro i j hij
    rw [ite_eq_right (h2 i), ← original i j hij]
    by_cases hi : i = 3
    · subst i
      have hj := Ne.symm hij
      simp only [p, ite_true, ite_eq_right hj]
      exact at_variable (hs j).1 (hs j).2 (small j hj).1 hq hb (e.of_dvd (small j hj).2)
    by_cases hj : j = 3
    · subst j
      have h := (Int.natCast_modEq_iff.mpr (e.of_dvd (small i hi).2)).neg.pow (seed i / 2)
      simp only [p, ite_eq_right hi, ite_true]
      exact iff_of_eq (congrArg (· = (1 : ℤ)) h)
    · simp only [p, ite_eq_right hi, ite_eq_right hj]
  · have term (i : I) : (if p i = 2 then (-8 : ℤ) else -(p i : ℤ)) = -(p i : ℤ) :=
      ite_eq_right (h2 i)
    simp only [term, Fin.prod_univ_five]
    change -((3 : ℕ) : ℤ) * -((31 : ℕ) : ℤ) * -((7 : ℕ) : ℤ) * -(q : ℤ) * -((11 : ℕ) : ℤ) = _
    push_cast
    ring

end Martinet
