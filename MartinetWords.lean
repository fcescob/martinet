module

public import MartinetGraded
public import MartinetSigns
public import MartinetInertia
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Read the abelianization of a Galois automorphism off its signs on the
five roots. We prove that the *chosen* inertia elements suffice. No choice
of a lift compatible across different finite extensions is needed. -/

@[expose] public section

namespace Martinet

open MartinetCirculant NumberField
open scoped NumberField

variable {L : Type} [Field L] [NumberField L]

private theorem signs {B : Pattern} {r : I → L} (hs : ∀ j, r j ^ 2 = algebraMap ℤ L (B.a j))
    (g : Gal(L/ℚ)) (j : I) : g (r j) = r j ∨ g (r j) = -r j := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow, hs]
  simp

private theorem different {B : Pattern} {r : I → L} (hs : ∀ j, r j ^ 2 = algebraMap ℤ L (B.a j))
    (j : I) : -r j ≠ r j := by
  intro he
  have hz : r j = 0 := by
    apply (mul_eq_zero.mp (show (2 : L) * r j = 0 by
      rw [two_mul, ← neg_eq_iff_add_eq_zero]; exact he)).resolve_left
    exact two_ne_zero
  have q := hs j
  simp [hz] at q
  exact (B.neg j).ne (Int.cast_eq_zero.mp q.symm)

private theorem acts_on_own_root {B : Pattern} {r : I → L}
    (hs : ∀ j, r j ^ 2 = algebraMap ℤ L (B.a j)) (x : I → Gal(L/ℚ))
    (gen : Subgroup.closure (Set.range x) = ⊤)
    (other : ∀ i j, i ≠ j → x i (r j) = r j)
    (c : Gal(L/ℚ)) (hc : ∀ j, c (r j) = -r j) (i : I) : x i (r i) = -r i := by
  refine (signs hs (x i) i).resolve_left fun hi => different hs i ?_
  rw [← hc]
  clear hc
  have cm : c ∈ Subgroup.closure (Set.range x) := by rw [gen]; trivial
  induction cm using Subgroup.closure_induction with
  | mem g h =>
    obtain ⟨j,rfl⟩ := h
    rcases eq_or_ne j i with rfl | ne
    · exact hi
    · exact other j i ne
  | one => rfl
  | mul g h _ _ a b => rw [AlgEquiv.mul_apply, b, a]
  | inv g _ a => apply g.injective; rw [← AlgEquiv.mul_apply, mul_inv_cancel, a]; rfl

open Group.Abelianization (of)

/-- On the j-th diagonal the inertia flips exactly r j. This lets us verify
the word formula on generators, then extend it using multiplicativity. -/
private theorem decode {B : Pattern} {r : I → L}
    (hs : ∀ j, r j ^ 2 = algebraMap ℤ L (B.a j)) (x : I → Gal(L/ℚ))
    (gen : Subgroup.closure (Set.range x) = ⊤) (inv : ∀ i, x i ^ 2 = 1)
    (other : ∀ i j, i ≠ j → x i (r j) = r j) (own : ∀ i, x i (r i) = -r i)
    (g : Gal(L/ℚ)) (S : Finset I) (hS : ∀ j, g (r j) ≠ r j ↔ j ∈ S) :
    of g = ∏ j ∈ S, of (x j) := by
  classical
  let bit (z : Gal(L/ℚ)) (j : I) := if z (r j) ≠ r j then of (x j) else 1
  have toggle (z w : Gal(L/ℚ)) (j : I) : bit (z*w) j = bit z j * bit w j := by
    have twice : of (x j) * of (x j) = 1 := by rw [← map_mul, ← pow_two, inv, map_one]
    rcases signs hs z j with hz | hz <;> rcases signs hs w j with hw | hw <;>
      simp [bit, AlgEquiv.mul_apply, hw, hz, different hs j, twice]
  let word : Gal(L/ℚ) →* Group.Abelianization Gal(L/ℚ) := {
    toFun z := ∏ j, bit z j
    map_one' := by simp [bit]
    map_mul' z w := by simp only [toggle, Finset.prod_mul_distrib] }
  have agree (i : I) : of (x i) = word (x i) := by
    change _ = ∏ j, bit (x i) j
    rw [Finset.prod_eq_single i]
    · simp [bit, own, different hs i]
    · exact fun j _ ne => by simp [bit, other i j ne.symm]
    · simp
  have hg : g ∈ Subgroup.closure (Set.range x) := by rw [gen]; trivial
  have e : of g = word g := by
    clear hS
    induction hg using Subgroup.closure_induction with
    | mem z hz => obtain ⟨j,rfl⟩ := hz; exact agree j
    | one => rw [map_one, map_one]
    | mul z w _ _ hz hw => rw [map_mul, map_mul, hz, hw]
    | inv z _ hz => rw [map_inv, map_inv, hz]
  rw [e]
  change (∏ j, if g (r j) ≠ r j then of (x j) else 1) = _
  rw [← Finset.prod_filter, show Finset.univ.filter (fun j => g (r j) ≠ r j) = S by
    ext j; simp [hS]]

private theorem ab {G : Type*} [Group G] {u v : G} (h : of u = of v) :
    u * v⁻¹ ∈ _root_.commutator G := by
  rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one, h]

/-- Correct only the diagonal bit of a Frobenius by multiplying by the
inertia generator. The corrected element still commutes with inertia. -/
private theorem normalize {B : Pattern} {r : I → L}
    (hs : ∀ j, r j ^ 2 = algebraMap ℤ L (B.a j)) (i : I) (x y : Gal(L/ℚ))
    (hx : x (r i) = -r i) (other : ∀ j, i ≠ j → x (r j) = r j) (hc : Commute x y)
    (hy : ∀ j, i ≠ j → (y (r j) = r j ↔ ¬ (j = i+1 ∨ j = i+2))) :
    ∃ z, Commute x z ∧ ∀ j, z (r j) ≠ r j ↔ j ∈ ({i+1, i+2} : Finset I) := by
  have choose : ∃ z, Commute x z ∧ z (r i) = r i ∧ ∀ j, i ≠ j → z (r j) = y (r j) := by
    rcases signs hs y i with h | h
    · exact ⟨y, hc, h, fun _ _ => rfl⟩
    · refine ⟨y*x, hc.mul_right (Commute.refl _), ?_, fun j ne => ?_⟩
      · rw [AlgEquiv.mul_apply, hx, map_neg, h, neg_neg]
      · rw [AlgEquiv.mul_apply, other _ ne]
  obtain ⟨z,hz,h0,ho⟩ := choose
  refine ⟨z, hz, fun j => ?_⟩
  rcases eq_or_ne i j with rfl | ne
  · have no : ∀ k : I, k ≠ k+1 ∧ k ≠ k+2 := by decide
    simp [h0, (no i).1, (no i).2]
  · simp only [ho j ne, ne_eq, hy j ne, not_not, Finset.mem_insert, Finset.mem_singleton]

/-- The arithmetic-to-group implication, also at the prime 2. -/
theorem extension_length (B : Pattern) (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois ℚ K] [IsGalois ℚ L]
    (hK : Module.finrank ℚ K = 2) (hr : NumberField.ramifiedPrimes K = Set.range B.p)
    (hu : Unr K L) (hp : IsPGroup 2 Gal(L/ℚ)) (roots : Roots B L) :
    Subgroup.derivedSeries Gal(L/ℚ) 3 = ⊥ := by
  obtain ⟨r, hs⟩ := roots
  obtain ⟨x, hgen, inv, places⟩ := generators B K L hK hr hu hp
  obtain ⟨c, hc, neg⟩ := conjugation B L r hs
  have other (i j : I) (ne : i ≠ j) : x i (r j) = r j := by
    obtain ⟨Q, _, _, hx, _⟩ := places i
    exact inertia_fixes B L r hs i Q (x i) hx j ne
  have own := acts_on_own_root hs x hgen other c neg
  have readWord := decode hs x hgen inv other own
  apply LocalWords.length _ hp
  refine { x := x, c := c, gen := hgen, inv := inv, real := hc, arch := ?_, localRow := ?_ }
  · apply ab
    rw [readWord c Finset.univ (fun j => by simp [neg j, different hs j]), Fin.prod_univ_five]
    simp only [map_mul]
  · intro i
    obtain ⟨Q, _, _, _, hcQ⟩ := places i
    obtain ⟨y, hF, hy⟩ := frobenius B L r hs i Q
    obtain ⟨z, hz, seq⟩ := normalize hs i (x i) y (own i) (other i) (hcQ y hF) hy
    refine ⟨z, hz, ab ?_⟩
    have ne : ∀ j : I, j+1 ≠ j+2 := by decide
    rw [readWord z _ seq, Finset.prod_pair (ne i), map_mul]

end Martinet
