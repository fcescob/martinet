module

public import MartinetCirculant
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.GroupTheory.PGroup
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Unramified.Locus

@[expose] public section

namespace Martinet

open MartinetCirculant NumberField IsDedekindDomain
open scoped NumberField

/-- `a` consists of negative square-root radicands (use -2 for discriminant -8).
The row indexed by i records Frobenius at p i on the other four roots. -/
structure Pattern where
  p : I → ℕ
  a : I → ℤ
  prime : ∀ i, (p i).Prime
  neg : ∀ i, a i < 0
  cop : ∀ i j, i ≠ j → ¬ (p i : ℤ) ∣ a j
  dyadic : ∀ i j, i ≠ j → p i = 2 → a j % 4 = 1
  cycle : ∀ i j, i ≠ j →
    ((if p i = 2 then a j % 8 = 1 else @legendreSym (p i) ⟨prime i⟩ (a j) = 1) ↔
      ¬ (j = i+1 ∨ j = i+2))

/-- The extension contains each of the five indicated square roots. -/
def Roots (B : Pattern) (L : Type) [Field L] : Prop :=
  ∃ r : I → L, ∀ i, r i ^ 2 = algebraMap ℤ L (B.a i)

/-- No ramification at any finite place. -/
abbrev Unr (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L] :=
  ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal

/-- An everywhere unramified abelian 2-extension. -/
def AbelianStep (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L] : Prop :=
  IsAbelianGalois K L ∧ Unr K L ∧ IsUnramifiedAtInfinitePlaces K L ∧ IsPGroup 2 Gal(L/K)

/-- Universal property of the Hilbert 2-class field. -/
def HilbertStep (K H : Type) [Field K] [Field H] [NumberField K] [NumberField H] [Algebra K H] : Prop :=
  AbelianStep K H ∧ ∀ (L : Type) [Field L] [NumberField L] [Algebra K L],
    AbelianStep K L → Nonempty (L →ₐ[K] H)

/-- A tower of n successive Hilbert 2-class fields ending with no further
nontrivial everywhere unramified abelian 2-extension. Trivial steps allowed. -/
def Stops (K : Type) [Field K] [NumberField K] : ℕ → Prop
  | 0 => ∀ (L : Type) [Field L] [NumberField L] [Algebra K L],
      AbelianStep K L → Module.finrank K L = 1
  | n+1 => ∃ (H : Type) (_ : Field H) (_ : NumberField H) (_ : Algebra K H),
      HilbertStep K H ∧ Stops H n

end Martinet
