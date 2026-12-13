module

public import MartinetData
public import TauCeti.NumberTheory.NumberField.Inertia
public import TauCeti.NumberTheory.NumberField.Frobenius
import Mathlib.GroupTheory.Nilpotent

@[expose] public section

namespace Martinet

open MartinetCirculant NumberField IsDedekindDomain
open scoped NumberField Pointwise

private theorem small_generator {G : Type} [Group G] [Finite G] (H : Subgroup G)
    (hc : Nat.card H ≤ 2) :
    ∃ x ∈ H, x ^ 2 = 1 ∧ ∀ z ∈ H, z ≠ 1 → z = x := by
  rcases hc.eq_or_lt with h | h
  · obtain ⟨x, _, hx⟩ := (Nat.card_eq_two_iff' (1 : H)).mp h
    refine ⟨x, x.property, ?_, fun z hz hn => ?_⟩
    · have hsq : x ^ 2 = 1 := by rw [← h]; exact pow_card_eq_one'
      exact congrArg H.subtype hsq
    · exact congrArg H.subtype (hx ⟨z, hz⟩ (fun e => hn (congrArg H.subtype e)))
  · rw [H.eq_bot_of_card_le (Nat.le_of_lt_succ h)]
    exact ⟨1, Subgroup.one_mem _, one_pow _, fun _ hz _ => Subgroup.mem_bot.mp hz⟩

/-- The extension from `K` adds no ramification, including above `2`. -/
private theorem inertia_card {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois ℚ L] (hu : Unr K L) (Q : Ideal (𝓞 L)) [Q.IsPrime] (hQ : Q ≠ ⊥) :
    Nat.card (Q.inertia Gal(L/ℚ)) = (Q.under (𝓞 K)).ramificationIdx ℤ := by
  have : Algebra.IsUnramifiedAt (𝓞 K) Q := hu ⟨Q, inferInstance, hQ⟩
  rw [Ideal.card_inertia_eq_ramificationIdx ℤ Gal(L/ℚ) Q,
    Ideal.ramificationIdx_tower (R := ℤ) (Q.under (𝓞 K)) Q,
    Q.ramificationIdx_eq_one (𝓞 K), mul_one]

/-- One inertia generator above each ramified rational prime generates the whole
Galois group. Its decomposition group acts trivially on the inertia group. -/
theorem generators (B : Pattern) (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois ℚ K] [IsGalois ℚ L] (hK : Module.finrank ℚ K = 2)
    (hr : NumberField.ramifiedPrimes K = Set.range B.p) (hu : Unr K L) (hp : IsPGroup 2 Gal(L/ℚ)) :
    ∃ x : I → Gal(L/ℚ), Subgroup.closure (Set.range x) = ⊤ ∧ (∀ i, x i ^ 2 = 1) ∧
      ∀ i, ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Q.LiesOver (Ideal.span {(B.p i : ℤ)}) ∧
        x i ∈ Q.inertia Gal(L/ℚ) ∧ (∀ y : Gal(L/ℚ), IsArithFrobAt ℤ y Q → Commute (x i) y) := by
  classical
  let Q (i : I) : Ideal.primesOver (Ideal.span {(B.p i : ℤ)}) (𝓞 L) := by
    have : Fact (B.p i).Prime := ⟨B.prime i⟩
    exact Classical.choice inferInstance
  have bound (i : I) : Nat.card ((Q i).1.inertia Gal(L/ℚ)) ≤ 2 := by
    have hn : (Ideal.span {(B.p i : ℤ)} : Ideal ℤ) ≠ ⊥ := by simpa using (B.prime i).ne_zero
    rw [inertia_card hu _ (Ideal.ne_bot_of_liesOver_of_ne_bot hn (Q i).1),
      ← Ideal.card_inertia_eq_ramificationIdx ℤ Gal(K/ℚ)]
    exact (Subgroup.card_le_card_group _).trans_eq ((IsGalois.card_aut_eq_finrank ℚ K).trans hK)
  choose x hx hsq huniq using fun i => small_generator _ (bound i)
  refine ⟨x, ?_, hsq, fun i => ⟨(Q i).1, (Q i).2.1, (Q i).2.2, hx i, ?_⟩⟩
  · -- Every maximal subgroup is normal, so it suffices to generate up to conjugacy.
    rcases eq_top_or_exists_le_coatom (Subgroup.closure (Set.range x)) with h | ⟨H, hm, hle⟩
    · exact h
    have : Group.IsNilpotent Gal(L/ℚ) := hp.isNilpotent
    have : H.Normal :=
      Subgroup.NormalizerCondition.normal_of_coatom H Group.normalizerCondition_of_isNilpotent hm
    exfalso
    apply hm.1
    apply NumberField.eq_top_of_forall_inertia_le (K := L)
    intro P hP
    have hne := Ideal.IsMaximal.ne_bot_of_isIntegral_int P
    have : NeZero P := ⟨hne⟩
    let p := Ideal.absNorm (P.under ℤ)
    have hPp : P.LiesOver (Ideal.span {(p : ℤ)}) := ⟨Int.ideal_span_absNorm_eq_self _⟩
    by_cases hrp : p ∈ ramifiedPrimes K
    · rw [hr] at hrp
      obtain ⟨i, hi⟩ := hrp
      rw [← hi] at hPp
      have hQ : (Q i).1.inertia Gal(L/ℚ) ≤ H := by
        intro z hz
        rcases eq_or_ne z 1 with rfl | hn
        · exact H.one_mem
        · rw [huniq i z hz hn]
          exact hle (Subgroup.subset_closure (Set.mem_range_self i))
      obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Ideal.span {(B.p i : ℤ)})
        (Q i).1 P Gal(L/ℚ)
      rw [← hσ, Ideal.inertia_smul]
      exact (Subgroup.map_mono hQ).trans_eq (Subgroup.Normal.map_conj_eq H σ)
    · have hnr : Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)}) :=
        by_contra fun h => hrp (mem_ramifiedPrimes_iff.mpr ⟨Nat.absNorm_under_prime P, h⟩)
      have hc : Nat.card (P.inertia Gal(L/ℚ)) = 1 :=
        (inertia_card hu P hne).trans (hnr.ramificationIdx_eq_one inferInstance)
      rw [Subgroup.eq_bot_of_card_eq _ hc]
      exact bot_le
  · intro y hy
    by_cases h : x i = 1
    · rw [h]; exact Commute.one_left _
    have hyQ : y • (Q i).1 = (Q i).1 := MulAction.mem_stabilizer_iff.mp hy.mem_stabilizer
    have hc : y⁻¹ * x i * y ∈ (Q i).1.inertia Gal(L/ℚ) :=
      Ideal.mem_inertia_pointwise_smul_iff.mp (by rw [hyQ]; exact hx i)
    have he := huniq i _ hc (by simp [mul_assoc, inv_mul_eq_iff_eq_mul, h])
    rw [mul_assoc, inv_mul_eq_iff_eq_mul] at he
    exact he

end Martinet
