import Martinet
import Lean

-- The conclusions below do not use Martinet.Stops, Martinet.Pattern, or
-- Martinet.Counterexample. The two definitions of a step use only library
-- notions. The proof must exhibit three successive maximal extensions.
set_option autoImplicit false

namespace Audit

open NumberField IsDedekindDomain
open scoped NumberField

def unramifiedAbelianTwo (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] : Prop :=
  IsAbelianGalois F E ∧
  (∀ P : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 F) P.asIdeal) ∧
  IsUnramifiedAtInfinitePlaces F E ∧ IsPGroup 2 Gal(E/F)

def maximal (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] : Prop :=
  unramifiedAbelianTwo F H ∧ ∀ (E : Type) [Field E] [NumberField E] [Algebra F E],
    unramifiedAbelianTwo F E → Nonempty (E →ₐ[F] H)

/-- The rank is dim over F₂ of the ideal class group modulo doubles.
Trivial steps are allowed. The last field has odd class number and its
only everywhere unramified abelian 2-extension has degree one. -/
def witness (D : ℤ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K),
    Module.finrank ℚ K = 2 ∧ NumberField.IsTotallyComplex K ∧ NumberField.discr K = D ∧
    Module.finrank (ZMod 2) (ModN (Additive (ClassGroup (𝓞 K))) 2) = 4 ∧
    ∃ (H₁ : Type) (_ : Field H₁) (_ : NumberField H₁) (_ : Algebra K H₁), maximal K H₁ ∧
    ∃ (H₂ : Type) (_ : Field H₂) (_ : NumberField H₂) (_ : Algebra H₁ H₂), maximal H₁ H₂ ∧
    ∃ (H₃ : Type) (_ : Field H₃) (_ : NumberField H₃) (_ : Algebra H₂ H₃), maximal H₂ H₃ ∧
      Odd (Nat.card (ClassGroup (𝓞 H₃))) ∧
      ∀ (E : Type) [Field E] [NumberField E] [Algebra H₃ E],
        unramifiedAbelianTwo H₃ E → Module.finrank H₃ E = 1

private theorem unpack {D : ℤ} (h : Martinet.Counterexample D) : witness D := by
  obtain ⟨K, fld, nf, deg, im, disc, rk, h⟩ := h
  rw [Martinet.Stops] at h
  obtain ⟨A, fa, na, aa, ma, h⟩ := h
  rw [Martinet.Stops] at h
  obtain ⟨B, fb, nb, ab, mb, h⟩ := h
  rw [Martinet.Stops] at h
  obtain ⟨C, fc, nc, ac, mc, h⟩ := h
  have odd := Martinet.odd_at_stop C h
  rw [Martinet.Stops] at h
  exact ⟨K, fld, nf, deg, im, disc, rk, A, fa, na, aa, ma, B, fb, nb, ab, mb,
    C, fc, nc, ac, mc, odd, h⟩

theorem counterexample : witness (-311619) := unpack Martinet.counterexample

theorem family (q : ℕ) (hq : q.Prime) (e : q ≡ 107 [MOD 28644]) :
    witness (-7161 * (q : ℤ)) := unpack (Martinet.progression q hq e)

theorem infinitely_many : Set.Infinite {m : ℕ | witness (-(m : ℤ))} :=
  Martinet.infinitely_many.mono fun _ h => unpack h

theorem other_examples : witness (-73416) ∧ witness (-57288) ∧ witness (-766227) ∧
    witness (-10904047) :=
  ⟨unpack Martinet.wang73416, unpack Martinet.wang57288, unpack Martinet.wang766227,
   unpack Martinet.example10904047⟩

end Audit

#print Audit.unramifiedAbelianTwo
#print Audit.maximal
#print Audit.witness
#check Audit.counterexample
#check Audit.family
#check Audit.infinitely_many
#check Audit.other_examples
#check Martinet.circulant
#check Martinet.LocalWords.length

open Lean in
run_elab do
  for name in #[``Audit.counterexample, ``Audit.family, ``Audit.infinitely_many,
      ``Audit.other_examples, ``Martinet.circulant, ``Martinet.LocalWords.length,
      ``Martinet.extension_length, ``Martinet.stops_of_length, ``Martinet.odd_at_stop,
      ``MartinetCirculant.Diagram.onto, ``TowerTermination.GradedSurjective.single] do
    let deps ← Lean.collectAxioms name
    for dep in deps do
      unless #[`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "{name} depends on {dep}"
    logInfo m!"{name}: {deps}"
