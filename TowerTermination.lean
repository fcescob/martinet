module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Topology.Algebra.ClopenNhdofOne

@[expose] public section

/-!
# From a surjective graded commutator to a finite tower

The convention is `[x,c] = x c x⁻¹ c⁻¹`, and the first layer is `P 1 = G`.
`GradedSurjective P c N` asks for surjectivity on each layer starting at `N`,
not injectivity, and not a uniform bound on the length of the filtration.

* A correction to `x` by right multiplication by `y ∈ P n` changes `[x,c]`
  by the desired symbol `[y,c]` one level down. The extra commutator is two
  levels down. In a terminating filtration this makes each element of
  `P (N+1)` a **single** commutator. For `c² = 1`, conjugation by `c` inverts
  every such commutator, so `P (N+1)` is abelian.
* `lowerTwo_terminates` proves termination separately for each finite 2-group,
  by nilpotence and the bounded exponent of its center. In particular at
  `N = 3` we get an abelian `P 4`, without assuming a class bound.
* Consequently the finite quotients have uniformly bounded derived length.
  In a profinite group with an open FAb subgroup this implies finiteness:
  the successive closed derived subgroups of that open subgroup remain open,
  and after a fixed number of steps their images vanish in every finite quotient.

The graded computation and the arithmetic input (pro-2 and FAb) are hypotheses
of `finite_of_proTwo`, not conclusions of this file. No compatibility of the
chosen involutions between different finite quotients is required.
-/

namespace TowerTermination

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G] {P : ℕ → Subgroup G} {c : G} {N : ℕ}

/-- The extra index 0 can duplicate the whole group. -/
structure CentralFiltration (P : ℕ → Subgroup G) : Prop where
  first : P 1 = ⊤
  descending : Antitone P
  central : ∀ n, ⁅P n, ⊤⁆ ≤ P (n+1)

/-- Representative form of surjectivity onto `P (n+1) / P (n+2)`. -/
def GradedSurjective (P : ℕ → Subgroup G) (c : G) (N : ℕ) : Prop :=
  ∀ n, N ≤ n → ∀ z ∈ P (n+1), ∃ x ∈ P n, z * ⁅x, c⁆⁻¹ ∈ P (n+2)

/-- Only the last factor on the right is an error from conjugating the correction. -/
theorem correction (z x y c : G) :
    z * ⁅x * y, c⁆⁻¹ = (z * ⁅x, c⁆⁻¹ * ⁅y, c⁆⁻¹) * ⁅⁅y, c⁆, x⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul, commutatorElement_def ⁅y, c⁆ x]
  simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

/-- The accumulated lift is in the *original* source level, even after many corrections. -/
theorem GradedSurjective.approximate (h : GradedSurjective P c N) (F : CentralFiltration P)
    {z : G} (hz : z ∈ P (N+1)) (m : ℕ) : ∃ x ∈ P N, z * ⁅x, c⁆⁻¹ ∈ P m := by
  suffices ∀ k, ∃ x ∈ P N, z * ⁅x, c⁆⁻¹ ∈ P (N+k+1) by
    obtain ⟨x, hx, hr⟩ := this m
    exact ⟨x, hx, F.descending (Nat.le_succ_of_le (Nat.le_add_left m N)) hr⟩
  intro k
  induction k with
  | zero => exact ⟨1, (P N).one_mem, by simpa using hz⟩
  | succ k ih =>
    obtain ⟨x, hx, hr⟩ := ih
    obtain ⟨y, hy, he⟩ := h (N+k) (Nat.le_add_right N k) _ hr
    refine ⟨x * y, (P N).mul_mem hx (F.descending (Nat.le_add_right N k) hy), ?_⟩
    rw [correction]
    have hyc := F.central (N+k) (commutator_mem_commutator hy (mem_top c))
    exact (P (N+k+2)).mul_mem he
      (F.central (N+k+1) (commutator_mem_commutator hyc (mem_top x)))

/-- If the filtration terminates, the lifts are exact. -/
theorem GradedSurjective.single (h : GradedSurjective P c N) (F : CentralFiltration P)
    (stop : ∃ m, P m = ⊥) {z : G} (hz : z ∈ P (N+1)) : ∃ x ∈ P N, z = ⁅x, c⁆ := by
  obtain ⟨m, hm⟩ := stop
  obtain ⟨x, hx, hr⟩ := h.approximate F hz m
  rw [hm, mem_bot, mul_inv_eq_one] at hr
  exact ⟨x, hx, hr⟩

/-- This identity does not require `x` to be an involution. -/
theorem inverts_commutator (hc : c ^ 2 = 1) (x : G) :
    MulAut.conj c ⁅x, c⁆ = ⁅x, c⁆⁻¹ := by
  rw [pow_two] at hc
  rw [MulAut.conj_apply, commutatorElement_inv, commutatorElement_def, commutatorElement_def]
  simp only [inv_eq_of_mul_eq_one_right hc, mul_assoc, hc, mul_one]

theorem abelian_of_inverted {H : Subgroup G} (hi : ∀ z ∈ H, MulAut.conj c z = z⁻¹) :
    IsMulCommutative H := by
  rw [← commutator_self_eq_bot_iff, eq_bot_iff, commutator_le]
  intro x hx y hy
  rw [mem_bot, commutatorElement_eq_one_iff_mul_comm]
  apply inv_injective
  rw [← hi _ (H.mul_mem hx hy), map_mul, hi _ hx, hi _ hy, mul_inv_rev]

theorem GradedSurjective.abelian (h : GradedSurjective P c N) (F : CentralFiltration P)
    (stop : ∃ m, P m = ⊥) (hc : c ^ 2 = 1) : IsMulCommutative (P (N+1)) := by
  apply abelian_of_inverted (c := c)
  intro z hz
  obtain ⟨x, _, rfl⟩ := h.single F stop hz
  exact inverts_commutator hc x

/-- The exact lift need not exist in an incomplete group, but inversion still descends
from all the approximations when the filtration separates points. -/
theorem GradedSurjective.abelian_of_separated (h : GradedSurjective P c N)
    (F : CentralFiltration P) (sep : (⨅ n, P n) = ⊥) (hc : c ^ 2 = 1) :
    IsMulCommutative (P (N+1)) := by
  apply abelian_of_inverted (c := c)
  intro z hz
  rw [← mul_eq_one_iff_eq_inv, ← mem_bot, ← sep, mem_iInf]
  intro m
  have hn : (P m).Normal := commutator_top_right_le_iff.mp
    ((F.central m).trans (F.descending (Nat.le_succ m)))
  obtain ⟨x, _, hr⟩ := h.approximate F hz m
  have h₁ := hn.conj_mem _ hr c
  have h₂ := hn.conj_mem' _ hr ⁅x, c⁆
  rw [← MulAut.conj_apply, map_mul, map_inv, inverts_commutator hc, inv_inv] at h₁
  simpa only [mul_assoc, inv_mul_cancel, mul_one, mul_inv_cancel_left] using (P m).mul_mem h₁ h₂

/-- A uniform depth for abelianness gives a uniform derived length, not an assumed
bound on the nilpotency class of the group. -/
theorem CentralFiltration.derived_bound (F : CentralFiltration P)
    (ha : IsMulCommutative (P (N+1))) : Subgroup.derivedSeries G (N+1) = ⊥ := by
  have hle : ∀ n, Subgroup.derivedSeries G n ≤ P (n+1) := by
    intro n
    induction n with
    | zero => rw [Subgroup.derivedSeries_zero, F.first]
    | succ n ih =>
      rw [Subgroup.derivedSeries_succ]
      exact (commutator_mono ih le_top).trans (F.central (n+1))
  rw [Subgroup.derivedSeries_succ, eq_bot_iff]
  exact (commutator_mono (hle N) (hle N)).trans (commutator_self_eq_bot_iff.mpr ha).le

section LowerTwo

/-- The lower exponent-2 central series, indexed from 1. -/
def lowerTwo (G : Type*) [Group G] : ℕ → Subgroup G
  | 0 => ⊤
  | 1 => ⊤
  | n+2 => ⁅lowerTwo G (n+1), ⊤⁆ ⊔
      Subgroup.closure ((fun g : G => g ^ 2) '' (lowerTwo G (n+1) : Set G))

theorem lowerTwo_step (n : ℕ) : lowerTwo G (n+2) = ⁅lowerTwo G (n+1), ⊤⁆ ⊔
    Subgroup.closure ((fun g : G => g ^ 2) '' (lowerTwo G (n+1) : Set G)) := rfl

/-- In particular, the series calculated in a quotient is the image of the series. -/
theorem map_lowerTwo {Q : Type*} [Group Q] (f : G →* Q) (hf : Function.Surjective f) (n : ℕ) :
    (lowerTwo G n).map f = lowerTwo Q n := by
  cases n with
  | zero => exact map_top_of_surjective f hf
  | succ n =>
    induction n with
    | zero => exact map_top_of_surjective f hf
    | succ n ih =>
      rw [lowerTwo_step, lowerTwo_step, Subgroup.map_sup, Subgroup.map_commutator,
        map_top_of_surjective f hf, MonoidHom.map_closure, ← ih, coe_map, Set.image_image,
        Set.image_image]
      simp only [map_pow]

instance lowerTwo_characteristic (n : ℕ) : (lowerTwo G n).Characteristic :=
  characteristic_iff_map_eq.mpr fun e => map_lowerTwo e.toMonoidHom e.surjective n

theorem lowerTwo_filtration (G : Type*) [Group G] : CentralFiltration (lowerTwo G) where
  first := rfl
  descending := by
    apply antitone_nat_of_succ_le
    rintro (_ | n)
    · exact le_top
    rw [lowerTwo_step]
    refine sup_le (commutator_le_left _ _) ((Subgroup.closure_le _).mpr ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact (lowerTwo G (n+1)).pow_mem hx 2
  central := by
    rintro (_ | n)
    · exact le_top
    rw [lowerTwo_step]
    exact le_sup_left

/-- Once a layer is central, each further step lowers its exponent by a factor of two. -/
private theorem terminates_from_center {n k : ℕ} (hZ : lowerTwo G (n+1) ≤ center G)
    (he : ∀ x ∈ lowerTwo G (n+1), x ^ 2 ^ k = 1) : ∃ m, lowerTwo G (m+1) = ⊥ := by
  induction k generalizing n with
  | zero => exact ⟨n, (eq_bot_iff_forall _).mpr fun x hx => by simpa using he x hx⟩
  | succ k ih =>
    have hZ' := ((lowerTwo_filtration G).descending (Nat.le_succ (n+1))).trans hZ
    apply ih hZ'
    rw [lowerTwo_step, commutator_top_right_eq_bot_iff_le_center.mpr hZ, bot_sup_eq] at hZ' ⊢
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem _ hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      rw [← pow_mul, ← Nat.pow_succ']
      exact he a ha
    | one => exact one_pow _
    | mul a b _ hb ia ib =>
      have hab : Commute a b := mem_center_iff.mp (hZ' hb) a
      rw [hab.mul_pow, ia, ib, one_mul]
    | inv a _ ia => rw [inv_pow, ia, inv_one]

/-- No common class bound is used here. Pass to the quotient by the center, then
finish the central tail by the exponent argument. -/
theorem lowerTwo_terminates [Finite G] (hp : IsPGroup 2 G) : ∃ m, lowerTwo G m = ⊥ := by
  have := hp.isNilpotent
  suffices ∃ m, lowerTwo G (m+1) = ⊥ by
    obtain ⟨m, hm⟩ := this
    exact ⟨m+1, hm⟩
  refine Group.nilpotent_center_quotient_ind
    (P := fun A [_] [_] => ∀ [Finite A], IsPGroup 2 A → ∃ m, lowerTwo A (m+1) = ⊥)
    G ?_ ?_ hp
  · intro A _ _ _ _
    exact ⟨0, (eq_bot_iff_forall _).mpr fun _ _ => Subsingleton.elim _ _⟩
  · intro G _ _ ih _ hp
    obtain ⟨n, hn⟩ := ih (hp.to_quotient (center G))
    rw [← map_lowerTwo (QuotientGroup.mk' (center G)) (QuotientGroup.mk'_surjective _) (n+1),
      Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hn
    obtain ⟨k, hk⟩ := isPGroup_iff_exists_pow_pow_eq_one.mp hp
    exact terminates_from_center (k := k) hn fun x _ => hk x

end LowerTwo

section Profinite

variable [TopologicalSpace G] [IsTopologicalGroup G] {Δ : OpenSubgroup G}

/-- The closed commutator of each open subgroup of `Δ` has finite index in `G`.
Since the subgroup is itself open in the compact group, this is the finite
topological abelianization condition (FAb). No abstract FAb hypothesis is used. -/
def OpenFAb (Δ : OpenSubgroup G) : Prop :=
  ∀ H : OpenSubgroup G, H ≤ Δ → (⁅H.toSubgroup, H.toSubgroup⁆.topologicalClosure).FiniteIndex

/-- At each fixed derived depth one open subgroup works in *every* finite quotient. -/
theorem OpenFAb.open_derived (fab : OpenFAb Δ) (n : ℕ) :
    ∃ H : OpenSubgroup G, H ≤ Δ ∧ ∀ U : OpenNormalSubgroup G,
      H.toSubgroup.map (QuotientGroup.mk' U.toSubgroup) ≤
        Subgroup.derivedSeries (G ⧸ U.toSubgroup) n := by
  induction n with
  | zero => exact ⟨Δ, le_rfl, fun _ => le_top⟩
  | succ n ih =>
    obtain ⟨H, hH, him⟩ := ih
    let D := ⁅H.toSubgroup, H.toSubgroup⁆
    have : D.topologicalClosure.FiniteIndex := fab H hH
    have ho := D.topologicalClosure.isOpen_of_isClosed_of_finiteIndex D.isClosed_topologicalClosure
    refine ⟨⟨D.topologicalClosure, ho⟩, le_trans ?_ hH, ?_⟩
    · exact D.topologicalClosure_minimal (commutator_le_of_le le_rfl le_rfl) H.isClosed
    intro U
    rw [map_le_iff_le_comap]
    apply D.topologicalClosure_minimal
    · rw [← map_le_iff_le_comap, Subgroup.derivedSeries_succ]
      unfold D
      rw [map_commutator]
      exact commutator_mono (him U) (him U)
    · exact (isClosed_discrete _).preimage QuotientGroup.continuous_mk

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- Uniform derived length of the continuous finite quotients suffices for finiteness. -/
theorem OpenFAb.finite_of_derived_bound (fab : OpenFAb Δ) (n : ℕ)
    (h : ∀ U : OpenNormalSubgroup G, Subgroup.derivedSeries (G ⧸ U.toSubgroup) n = ⊥) :
    Finite G := by
  obtain ⟨H, _, him⟩ := fab.open_derived n
  have hb : H.toSubgroup = ⊥ := by
    rw [eq_bot_iff_forall]
    intro x hx
    by_contra hne
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (isOpen_compl_singleton (x := x)) (show (1 : G) ∈ ({x} : Set G)ᶜ from Ne.symm hne)
    have hi := him U
    rw [h U, ← eq_bot_iff, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hi
    exact hU (hi hx) rfl
  have hne : H.toSubgroup.index ≠ 0 := index_ne_zero_of_finite
  rw [hb, index_bot] at hne
  exact Nat.finite_of_card_ne_zero hne

/-- Main implication. `Δ` can be the open subgroup over the base field; only its
open subgroups need finite topological abelianization. `N` is uniform, whereas
the terminal depth and `c` may depend on the quotient. -/
theorem finite_of_proTwo (fab : OpenFAb Δ) (N : ℕ)
    (proTwo : ∀ U : OpenNormalSubgroup G, IsPGroup 2 (G ⧸ U.toSubgroup))
    (graded : ∀ U : OpenNormalSubgroup G, ∃ c : G ⧸ U.toSubgroup,
      c ^ 2 = 1 ∧ GradedSurjective (lowerTwo (G ⧸ U.toSubgroup)) c N) : Finite G := by
  apply fab.finite_of_derived_bound (N+1)
  intro U
  obtain ⟨c, hc, h⟩ := graded U
  have F := lowerTwo_filtration (G ⧸ U.toSubgroup)
  exact F.derived_bound (h.abelian F (lowerTwo_terminates (proTwo U)) hc)

end Profinite
end TowerTermination
