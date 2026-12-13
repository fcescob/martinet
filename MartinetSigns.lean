module

public import MartinetData
public import TauCeti.NumberTheory.NumberField.Frobenius

@[expose] public section

namespace Martinet

open MartinetCirculant NumberField IsDedekindDomain
open scoped NumberField

variable (B : Pattern) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
  (r : I → L) (hs : ∀ j, r j ^ 2 = algebraMap ℤ L (B.a j))

include hs

theorem conjugation : ∃ c : Gal(L/ℚ), c ^ 2 = 1 ∧ ∀ j, c (r j) = -r j := by
  obtain ⟨φ⟩ := (inferInstance : Nonempty (L →+* ℂ))
  obtain ⟨σ, hσ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) φ
    (ComplexEmbedding.conjugate φ) (Subsingleton.elim _ _)
  have hc : ComplexEmbedding.IsConj φ σ.symm := hσ.symm
  refine ⟨σ.symm, ?_, fun j => ?_⟩
  · rw [pow_two]
    exact AlgEquiv.ext (ComplexEmbedding.isConj_apply_apply hc)
  · have hsq : σ.symm (r j) ^ 2 = r j ^ 2 := by rw [← map_pow, hs]; simp
    refine (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left fun h => ?_
    -- A fixed root would have its negative radicand as its squared norm.
    have he : (Complex.normSq (φ (r j)) : ℂ) = (B.a j : ℂ) := by
      rw [← Complex.mul_conj, ← Complex.star_def, ← hc.eq, h, ← pow_two, ← map_pow, hs]
      simp
    have hre := congrArg Complex.re he
    rw [Complex.ofReal_re, Complex.intCast_re] at hre
    exact (not_lt_of_ge ((Complex.normSq_nonneg _).trans_eq hre)) (by exact_mod_cast B.neg j)

variable (i : I) (Q : Ideal (𝓞 L)) [Q.IsPrime] [hQ : Q.LiesOver (Ideal.span {(B.p i : ℤ)})]

theorem inertia_fixes (x : Gal(L/ℚ)) (hx : x ∈ Q.inertia Gal(L/ℚ)) (j : I) (hij : i ≠ j) :
    x (r j) = r j := by
  have : Fact (B.p i).Prime := ⟨B.prime i⟩
  obtain ⟨y, hy⟩ := exists_isArithFrobAt_int_of_liesOver (p := B.p i) Q
  -- Both lifts have the same action, using the integral half-generator at 2.
  apply y.injective
  rw [← AlgEquiv.mul_apply]
  by_cases hp : B.p i = 2
  · have : Q.LiesOver (Ideal.span {(2 : ℤ)}) := by simpa [hp] using hQ
    have act {z : Gal(L/ℚ)} (hz : IsArithFrobAt ℤ z Q) :=
      TauCeti.isArithFrobAt_apply_sqrt_two (hs j) (B.dyadic i j hij hp) Q hz
    exact (act (hy.mul_of_mem_inertia hx)).trans (act hy).symm
  · have act {z : Gal(L/ℚ)} (hz : IsArithFrobAt ℤ z Q) :=
      isArithFrobAt_apply_sqrt hp (B.cop i j hij) (hs j) Q hz
    exact (act (hy.mul_of_mem_inertia hx)).trans (act hy).symm

theorem frobenius : ∃ y : Gal(L/ℚ), IsArithFrobAt ℤ y Q ∧
    ∀ j, i ≠ j → (y (r j) = r j ↔ ¬ (j = i+1 ∨ j = i+2)) := by
  have : Fact (B.p i).Prime := ⟨B.prime i⟩
  obtain ⟨y, hy⟩ := exists_isArithFrobAt_int_of_liesOver (p := B.p i) Q
  refine ⟨y, hy, fun j hij => ?_⟩
  refine Iff.trans ?_ (B.cycle i j hij)
  split_ifs with hp
  · have : Q.LiesOver (Ideal.span {(2 : ℤ)}) := by simpa [hp] using hQ
    exact TauCeti.isArithFrobAt_apply_sqrt_eq_self_iff_mod_eight (hs j) (B.dyadic i j hij hp) Q hy
  · exact isArithFrobAt_apply_sqrt_eq_self_iff hp (B.cop i j hij) (hs j) Q hy

end Martinet
