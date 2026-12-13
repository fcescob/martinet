module

public import MartinetData
public import Mathlib.GroupTheory.Solvable

import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.Flat.TorsionFree
import PaperLib.NumberTheory.Iwasawa.TwoHilbertField

@[expose] public section

namespace Martinet

open MartinetCirculant NumberField IsDedekindDomain
open scoped NumberField

private theorem exists_step (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ (H : Type) (_ : Field H) (_ : NumberField H) (_ : Algebra K H),
      IsGalois ℚ H ∧ HilbertStep K H := by
  obtain ⟨H, _, _, a, _, _, g, ab, u, v, p, _, univ⟩ :=
    Iwasawa.twoHilbertClassField_exists ℚ K
  refine ⟨H, inferInstance, inferInstance, inferInstance, ?_, ⟨ab, u, v, p⟩, ?_⟩
  · convert g using 1
    exact Subsingleton.elim _ _
  · rintro L _ _ _ ⟨abL, uL, vL, pL⟩
    exact univ L uL vL pL

/-- An injection whose image lies in the `k`th derived subgroup saves `k` steps. -/
private theorem shorten {G J : Type} [Group G] [Group J] {n k : ℕ} (f : G →* J)
    (hf : Function.Injective f) (h : (⊤ : Subgroup G).map f ≤ Subgroup.derivedSeries J k)
    (hJ : Subgroup.derivedSeries J (n + k) = ⊥) : Subgroup.derivedSeries G n = ⊥ := by
  have aux (i : ℕ) : (Subgroup.derivedSeries G i).map f ≤ Subgroup.derivedSeries J (i + k) := by
    induction i with
    | zero => simpa only [Nat.zero_add, Subgroup.derivedSeries_zero] using h
    | succ i ih =>
      rw [Nat.succ_add, Subgroup.derivedSeries_succ, Subgroup.map_commutator,
        Subgroup.derivedSeries_succ]
      exact Subgroup.commutator_mono ih ih
  exact (Subgroup.map_eq_bot_iff_of_injective _ hf).mp (le_bot_iff.mp ((aux n).trans hJ.le))

section Tower

variable {K H L : Type} [Field K] [Field H] [Field L]
    [NumberField K] [NumberField H] [NumberField L]
    [Algebra K H] [Algebra H L] [Algebra K L] [IsScalarTower K H L]

private theorem two_group_trans [IsGalois K H] [IsGalois H L] [IsGalois K L]
    (p : IsPGroup 2 Gal(H/K)) (q : IsPGroup 2 Gal(L/H)) : IsPGroup 2 Gal(L/K) := by
  obtain ⟨i, hi⟩ := p.exists_card_eq
  obtain ⟨j, hj⟩ := q.exists_card_eq
  apply IsPGroup.of_card (n := i + j)
  rw [pow_add, ← hi, ← hj, IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank,
    IsGalois.card_aut_eq_finrank, Module.finrank_mul_finrank]

private theorem unr_trans (u : Unr K H) (v : Unr H L) : Unr K L := by
  intro w
  let p := w.under (𝓞 H)
  have : w.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  have := u p
  have := v w
  exact Algebra.IsUnramifiedAt.comp p.asIdeal w.asIdeal

private theorem unr_bot (u : Unr K L) : Unr K H := by
  intro w
  obtain ⟨Q, _, _⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 L)))
  have : Algebra.IsUnramifiedAt (𝓞 K) Q :=
    u ⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩
  have : Module.IsTorsionFree (𝓞 H) (𝓞 L) := IsIntegralClosure.isTorsionFree (𝓞 H) L
  exact Algebra.IsUnramifiedAt.of_liesOver (𝓞 K) w.asIdeal Q

/-- The abelianization field in `L` embeds in the Hilbert step `H`. Normality makes
its image back in `L` independent of the embedding, so every `H`-automorphism fixes it. -/
private theorem step_image [IsGalois K L] (step : HilbertStep K H) (u : Unr K L)
    (v : IsUnramifiedAtInfinitePlaces K L) (p : IsPGroup 2 Gal(L/K)) :
    (⊤ : Subgroup Gal(L/H)).map (AlgEquiv.restrictScalarsHom K) ≤ commutator Gal(L/K) := by
  let F := IntermediateField.fixedField (commutator Gal(L/K))
  have ab : IsAbelianGalois K F := by
    refine { toIsMulCommutative := ⟨⟨fun a b ↦ ?_⟩⟩ }
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective L a
    obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective L b
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement, ← MonoidHom.mem_ker,
      IntermediateField.restrictNormalHom_ker, IntermediateField.fixingSubgroup_fixedField]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top σ) (Subgroup.mem_top τ)
  obtain ⟨φ⟩ := step.2 F ⟨ab, unr_bot u, IsUnramifiedAtInfinitePlaces.bot K F L,
    p.of_surjective (AlgEquiv.restrictNormalHom F) (AlgEquiv.restrictNormalHom_surjective L)⟩
  let ψ := (IsScalarTower.toAlgHom K H L).comp φ
  rw [← IntermediateField.fixingSubgroup_fixedField (commutator Gal(L/K))]
  rintro _ ⟨σ, _, rfl⟩
  apply (IntermediateField.mem_fixingSubgroup_iff F _).mpr
  intro x hx
  rw [← ψ.fieldRange_of_normal] at hx
  obtain ⟨y, rfl⟩ := hx
  exact σ.commutes (φ y)

end Tower

/-- We only need to test extensions that are Galois over the rationals. -/
private def LengthBound (K : Type) [Field K] [NumberField K] (n : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois ℚ L],
    Unr K L → IsUnramifiedAtInfinitePlaces K L → IsPGroup 2 Gal(L/K) →
      Subgroup.derivedSeries Gal(L/K) n = ⊥

private theorem after_step {K H : Type} [Field K] [Field H] [NumberField K] [NumberField H]
    [Algebra K H] (step : HilbertStep K H) (n : ℕ)
    (bound : ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] [Algebra H L] [IsGalois ℚ L],
      Unr K L → IsUnramifiedAtInfinitePlaces K L → IsPGroup 2 Gal(L/K) →
        Subgroup.derivedSeries Gal(L/K) (n + 1) = ⊥) : LengthBound H n := by
  intro L _ _ _ _ u v p
  let : Algebra K L := ((algebraMap H L).comp (algebraMap K H)).toAlgebra
  have : IsScalarTower K H L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  have : IsGalois H L := IsGalois.tower_top_of_isGalois ℚ H L
  obtain ⟨ab, uH, vH, pH⟩ := step.1
  have uL := unr_trans uH u
  have vL := IsUnramifiedAtInfinitePlaces.trans K H L
  have pL := two_group_trans pH p
  exact shorten (k := 1) (AlgEquiv.restrictScalarsHom K) (AlgEquiv.restrictScalarsHom_injective K)
    (step_image step uL vL pL) (bound L uL vL pL)

private theorem stops_of_bound (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (n : ℕ)
    (bound : LengthBound K n) : Stops K n := by
  obtain ⟨H, _, _, _, _, step⟩ := exists_step K
  cases n with
  | zero =>
    obtain ⟨ab, u, v, p⟩ := step.1
    have h := bound H u v p
    rw [Subgroup.derivedSeries_zero, Subgroup.eq_bot_iff_card, Subgroup.card_top,
      IsGalois.card_aut_eq_finrank] at h
    rw [Stops]
    intro L _ _ _ hL
    obtain ⟨f⟩ := step.2 L hL
    exact le_antisymm ((f.toLinearMap.finrank_le_finrank_of_injective f.injective).trans h.le)
      Module.finrank_pos
  | succ n =>
    rw [Stops]
    refine ⟨H, inferInstance, inferInstance, inferInstance, step,
      stops_of_bound H n (after_step step n ?_)⟩
    intro L _ _ _ _ _
    exact bound L

/-- A derived-length bound on the extensions containing the genus roots suffices:
the first Hilbert step contains them, and each step consumes one derived subgroup. -/
theorem stops_of_length (B : Pattern) (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (hK : Module.finrank ℚ K = 2)
    (genus : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra K E),
      AbelianStep K E ∧ Roots B E)
    (bound : ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois ℚ L],
      Unr K L → IsPGroup 2 Gal(L/ℚ) → Roots B L → Subgroup.derivedSeries Gal(L/ℚ) 3 = ⊥) :
    Stops K 3 := by
  obtain ⟨H, _, _, _, _, step⟩ := exists_step K
  obtain ⟨E, _, _, _, hE, r, hr⟩ := genus
  obtain ⟨φ⟩ := step.2 E hE
  rw [Stops]
  refine ⟨H, inferInstance, inferInstance, inferInstance, step,
    stops_of_bound H 2 (after_step step 2 ?_)⟩
  intro L _ _ _ _ _ u _ p
  have : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  have q : IsPGroup 2 Gal(K/ℚ) := IsPGroup.of_card (n := 1) (by
    rw [IsGalois.card_aut_eq_finrank, hK, pow_one])
  have roots : Roots B L := by
    refine ⟨fun i ↦ algebraMap H L (φ (r i)), fun i ↦ ?_⟩
    rw [← map_pow, ← map_pow, hr]
    simp
  exact shorten (k := 0) (AlgEquiv.restrictScalarsHom ℚ) (AlgEquiv.restrictScalarsHom_injective ℚ)
    le_top (bound L u (two_group_trans q p) roots)

end Martinet
