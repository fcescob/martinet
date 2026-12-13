module

public import MartinetData
public import TauCeti.NumberTheory.Multiquadratic.GenusField
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.TwoRank
import TauCeti.NumberTheory.Multiquadratic.Prime.Discriminant.QuadraticSubfield
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Ramification
import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace Martinet

open MartinetCirculant NumberField IsDedekindDomain TauCeti.Multiquadratic
open scoped NumberField

/-- An imaginary quadratic field of discriminant `D` and 2-rank four, together with
an unramified abelian 2-extension realizing the five roots of the pattern. -/
def Base (D : ℤ) (B : Pattern) (K : Type) [Field K] [NumberField K] : Prop :=
  IsGalois ℚ K ∧ Module.finrank ℚ K = 2 ∧ NumberField.IsTotallyComplex K ∧
  NumberField.discr K = D ∧ ClassGroup.twoRank (𝓞 K) = 4 ∧
  NumberField.ramifiedPrimes K = Set.range B.p ∧
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra K E),
    AbelianStep K E ∧ Roots B E

private theorem genusStep {d : ℤ} (hd : Squarefree d) (hneg : d < 0) :
    AbelianStep (candidateGenusFieldBase hd) (candidateGenusField hd) := by
  refine ⟨inferInstance, ?_, isUnramifiedAtInfinitePlaces_candidateGenusField hd hneg, ?_⟩
  · intro w
    exact isUnramifiedIn_candidateGenusField hd (w.asIdeal.under _) w.asIdeal
      inferInstance inferInstance
  · exact IsPGroup.of_card ((IsGalois.card_aut_eq_finrank _ _).trans
      (finrank_candidateGenusField_over_candidateGenusFieldBase hd))

/-- A factorization of the fundamental discriminant simultaneously determines the
ramified primes, the 2-rank and the generators of the genus field. -/
theorem base_of_factorization {d : ℤ} (hd : Squarefree d) (hneg : d < 0)
    (B : Pattern) (P : I → ℤ) (hP : ∀ i, IsPrimeDiscriminant (P i))
    (hinj : Function.Injective P) (hprod : ∏ i, P i = fundamentalDiscriminant d)
    (hp : ∀ i, primeDiscriminantPrime (P i) = B.p i)
    (ha : ∀ i, primeDiscriminantRadicand (P i) = B.a i) :
    Base (fundamentalDiscriminant d) B (candidateGenusFieldBase hd) := by
  have hnsq : ¬ IsSquare (d : ℚ) := not_isSquare_of_neg (by exact_mod_cast hneg)
  have hmin := minpoly_candidateGenusFieldBaseGen hd hnsq
  have hgen := adjoin_candidateGenusFieldBaseGen_eq_top hd
  have hs : ∀ x ∈ Finset.univ.image P, IsPrimeDiscriminant x := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hP i
  have hfac : ∏ x ∈ Finset.univ.image P, x = fundamentalDiscriminant d := by
    rw [Finset.prod_image hinj.injOn]
    exact hprod
  refine ⟨inferInstance, finrank_candidateGenusFieldBase hd hnsq,
    isTotallyComplex_candidateGenusFieldBase hd hneg,
    discr_eq_fundamentalDiscriminant hmin hgen hd, ?_, ?_,
    candidateGenusField hd, inferInstance, inferInstance, inferInstance, genusStep hd hneg, ?_⟩
  · rw [twoRank_eq_ncard_ramifiedPrimes_sub_one hmin hgen hd hneg,
      ncard_ramifiedPrimes_eq_card hmin hgen hd hs hfac, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_fin]
  · rw [ramifiedPrimes_eq_image hmin hgen hd hs hfac, Finset.coe_image, Finset.coe_image,
      Finset.coe_univ, Set.image_univ, ← Set.range_comp', funext hp]
  · have heq := genusPrimeDiscriminants_eq hd hs hfac
    let g (i : I) : {x // x ∈ genusPrimeDiscriminants hd} :=
      ⟨P i, by rw [heq]; exact Finset.mem_image_of_mem P (Finset.mem_univ i)⟩
    refine ⟨fun i => candidateGenusFieldGen hd (g i), fun i => ?_⟩
    rw [candidateGenusFieldGen_sq]
    change algebraMap ℚ _ ((primeDiscriminantRadicand (P i) : ℤ) : ℚ) = _
    rw [ha i]
    simp

/-- Five prime discriminants with distinct underlying primes and the prescribed
pattern give a base field. This includes the even prime discriminants. -/
theorem base_of_primeDiscriminants (B : Pattern) (P : I → ℤ)
    (hP : ∀ i, IsPrimeDiscriminant (P i))
    (hp : ∀ i, primeDiscriminantPrime (P i) = B.p i)
    (ha : ∀ i, primeDiscriminantRadicand (P i) = B.a i)
    (hinj : Function.Injective B.p) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), Base (∏ i, P i) B K := by
  have hPi : Function.Injective P := fun i j h => hinj (by rw [← hp, ← hp, h])
  have heven : ∀ i ∈ Finset.univ, ∀ j ∈ Finset.univ, IsEvenPrimeDiscriminant (P i) →
      IsEvenPrimeDiscriminant (P j) → P i = P j := by
    intro i _ j _ hi hj
    apply congrArg P
    apply hinj
    rw [← hp, ← hp, primeDiscriminantPrime_of_isEvenPrimeDiscriminant hi,
      primeDiscriminantPrime_of_isEvenPrimeDiscriminant hj]
  have hd := squarefree_prod_primeDiscriminantRadicands_of_forall_isEvenPrimeDiscriminant_eq
    (fun i _ => hP i) hPi.injOn heven
  have hdisc := fundamentalDiscriminant_prod_primeDiscriminantRadicands
    (fun i _ => hP i) hPi.injOn heven
  have hneg : ∏ i, primeDiscriminantRadicand (P i) < 0 := by
    have hpos : 0 < ∏ i, -primeDiscriminantRadicand (P i) :=
      Finset.prod_pos fun i _ => neg_pos.mpr (by rw [ha]; exact B.neg i)
    rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin] at hpos
    norm_num at hpos
    exact hpos
  exact ⟨candidateGenusFieldBase hd, inferInstance, inferInstance,
    hdisc ▸ base_of_factorization hd hneg B P hP hPi hdisc.symm hp ha⟩

private theorem negPrime (p : ℕ) (hp : p.Prime) (hm : p = 2 ∨ p % 4 = 3) :
    let P : ℤ := if p = 2 then -8 else -(p : ℤ)
    IsPrimeDiscriminant P ∧ primeDiscriminantPrime P = p ∧
      primeDiscriminantRadicand P = -(p : ℤ) := by
  by_cases h : p = 2
  · subst p
    exact ⟨isPrimeDiscriminant_neg_eight,
      primeDiscriminantPrime_of_isEvenPrimeDiscriminant isEvenPrimeDiscriminant_neg_eight,
      primeDiscriminantRadicand_neg_eight⟩
  have ho := hp.odd_of_ne_two h
  simp only [ite_eq_right h, ← oddPrimeDiscriminant_of_mod_four_eq_three (hm.resolve_left h)]
  exact ⟨isPrimeDiscriminant_oddPrimeDiscriminant hp ho,
    primeDiscriminantPrime_oddPrimeDiscriminant ho, primeDiscriminantRadicand_oddPrimeDiscriminant ho⟩

theorem legendre_iff_pow {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    @legendreSym p ⟨hp⟩ a = 1 ↔ a ^ (p / 2) % p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : (a : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha
  rw [legendreSym.eq_one_iff p hn, ZMod.euler_criterion p hn]
  have hone : (1 : ℤ) % p = 1 := Int.emod_eq_of_lt (by decide) (by exact_mod_cast hp.one_lt)
  simpa only [Int.cast_pow, Int.cast_one, hone] using
    ZMod.intCast_eq_intCast_iff' (a ^ (p / 2)) 1 p

/-- A numerical form of `base_of_primeDiscriminants`: use `-p` for the radicand,
so the prime `2` contributes discriminant `-8`. The cycle test uses Euler's criterion. -/
theorem base_of_primes (D : ℤ) (p : I → ℕ) (hp : ∀ i, (p i).Prime)
    (hm : ∀ i, p i = 2 ∨ p i % 4 = 3) (hinj : ∀ i j, p i = p j → i = j)
    (hcycle : ∀ i j, i ≠ j →
      ((if p i = 2 then -(p j : ℤ) % 8 = 1 else (-(p j : ℤ)) ^ (p i / 2) % p i = 1) ↔
        ¬ (j = i+1 ∨ j = i+2)))
    (hprod : ∏ i, (if p i = 2 then -8 else -(p i : ℤ)) = D) :
    ∃ (B : Pattern) (K : Type) (_ : Field K) (_ : NumberField K), Base D B K := by
  have cop : ∀ i j, i ≠ j → ¬ (p i : ℤ) ∣ -(p j : ℤ) := by
    intro i j hij hd
    exact hij (hinj i j ((Nat.prime_dvd_prime_iff_eq (hp i) (hp j)).mp
      (by exact_mod_cast dvd_neg.mp hd)))
  let B : Pattern := {
    p := p
    a := fun i => -(p i : ℤ)
    prime := hp
    neg := fun i => neg_lt_zero.mpr (by exact_mod_cast (hp i).pos)
    cop := cop
    dyadic := by
      intro i j hij hi
      have := (hm j).resolve_left (fun hj => hij (hinj i j (hi.trans hj.symm)))
      omega
    cycle := by
      intro i j hij
      rw [legendre_iff_pow (hp i) (cop i j hij)]
      exact hcycle i j hij }
  have hP (i : I) := negPrime (p i) (hp i) (hm i)
  rw [← hprod]
  exact ⟨B, base_of_primeDiscriminants B (fun i => if p i = 2 then -8 else -(p i : ℤ))
    (fun i => (hP i).1) (fun i => (hP i).2.1) (fun i => (hP i).2.2) (fun {i j} => hinj i j)⟩

theorem base311619 :
    ∃ (B : Pattern) (K : Type) (_ : Field K) (_ : NumberField K), Base (-311619) B K :=
  base_of_primes _ ![3, 19, 7, 11, 71] (by decide) (by decide) (by decide) (by decide) (by decide)

theorem base73416 :
    ∃ (B : Pattern) (K : Type) (_ : Field K) (_ : NumberField K), Base (-73416) B K :=
  base_of_primes _ ![3, 19, 7, 23, 2] (by decide) (by decide) (by decide) (by decide) (by decide)

end Martinet
