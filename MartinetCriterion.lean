module

public import MartinetCirculant
public import TowerTermination

@[expose] public section

/-!
Interface between the two proofs. `Symbols` is the standard graded Lie
calculus (Labute–Mináč §2) for the lower 2-central series, together with the
local degree-one arithmetic data. It does NOT assume that the abstract
layers span or that bracketing with c hits a layer. Both directions of the
identification with the group, the bound on derived length and the FAb
implication are proved below. MartinetGraded constructs these operations;
MartinetWords and MartinetSteps connect the result to class field theory.
-/

namespace MartinetCriterion

open TowerTermination MartinetCirculant Subgroup
open scoped commutatorElement

variable {G V : Type*} [Group G] [AddCommGroup V]

/-- `symbol n` represents the class at degree n+2, considered as a vector
in the direct sum. Values outside that subgroup are never used. -/
structure Symbols (G V : Type*) [Group G] [AddCommGroup V] where
  h : Diagram V
  x : I → G
  c : G
  gen : Subgroup.closure (Set.range x) = ⊤
  real : c ^ 2 = 1
  elementary : lowerTwo G 2 = ⁅(⊤ : Subgroup G), ⊤⁆
  symbol : ℕ → G → V
  mul : ∀ n a b, a ∈ lowerTwo G (n+2) → b ∈ lowerTwo G (n+2) →
    symbol n (a*b) = symbol n a + symbol n b
  eqv : ∀ n a b, a ∈ lowerTwo G (n+2) → b ∈ lowerTwo G (n+2) →
    (symbol n a = symbol n b ↔ a * b⁻¹ ∈ lowerTwo G (n+3))
  edge : ∀ i j, symbol 0 ⁅x i, x j⁆ = h.R i j
  act : ∀ n a, a ∈ lowerTwo G (n+2) → ∀ i, symbol (n+1) ⁅a, x i⁆ = h.D i (symbol n a)
  power : ∀ n a, a ∈ lowerTwo G (n+2) → symbol (n+1) (a^2) = h.P (symbol n a)
  conj : ∀ n a, a ∈ lowerTwo G (n+2) → symbol (n+1) ⁅a, c⁆ = h.C (symbol n a)

namespace Symbols

variable (s : Symbols G V)

private theorem comm {n : ℕ} {a : G} (ha : a ∈ lowerTwo G n) (b : G) :
    ⁅a, b⁆ ∈ lowerTwo G (n+1) :=
  (lowerTwo_filtration G).central n (commutator_mem_commutator ha (mem_top b))

private theorem sq {n : ℕ} {a : G} (ha : a ∈ lowerTwo G (n+1)) :
    a^2 ∈ lowerTwo G (n+2) :=
  (le_sup_right : Subgroup.closure ((fun g : G => g ^ 2) '' (lowerTwo G (n+1) : Set G)) ≤
    lowerTwo G (n+2)) (Subgroup.subset_closure ⟨_, ha, rfl⟩)

private theorem edges (a b : G) : ⁅a,b⁆ ∈ lowerTwo G 2 :=
  comm (n := 1) (show a ∈ lowerTwo G 1 from trivial) b

private theorem extend {S : Set G} {f : G → V} {A : V → Prop}
    (two : ∀ v : V, v + v = 0)
    (add : ∀ a b, a ∈ Subgroup.closure S → b ∈ Subgroup.closure S → f (a*b) = f a + f b)
    (init : ∀ a ∈ S, Hull A (f a)) (z) (hz : z ∈ Subgroup.closure S) : Hull A (f z) := by
  have one : f 1 = 0 := by
    simpa only [one_mul, two] using add 1 1 (one_mem _) (one_mem _)
  induction hz using Subgroup.closure_induction with
  | mem a ha => exact init a ha
  | one => rw [one]; exact Hull.zero
  | mul a b ha hb ia ib => rw [add a b ha hb]; exact Hull.add ia ib
  | inv a ha ih =>
    have e := add a a⁻¹ ha (inv_mem ha)
    rw [mul_inv_cancel, one] at e
    have he : f a⁻¹ = f a := add_left_cancel (e.symm.trans (two _).symm)
    rw [he]; exact ih

/-- Multiplication of words in the second variable adds symbols, since
conjugating a commutator changes it only in the following degree. -/
private theorem bracket_add (n : ℕ) {a} (ha : a ∈ lowerTwo G (n+1)) (b d : G) :
    s.symbol n ⁅a, b*d⁆ = s.symbol n ⁅a,b⁆ + s.symbol n ⁅a,d⁆ := by
  have hd := comm ha d
  have hn : (lowerTwo G (n+2)).Normal := inferInstance
  have hm := hn.conj_mem _ hd b
  have he : s.symbol n (b * ⁅a,d⁆ * b⁻¹) = s.symbol n ⁅a,d⁆ := by
    apply (s.eqv n _ _ hm hd).mpr
    change ⁅b, ⁅a,d⁆⁆ ∈ lowerTwo G (n+3)
    rw [← commutatorElement_inv]
    exact inv_mem (comm hd _)
  rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc ⁅a,b⁆, mul_assoc ⁅a,b⁆,
    s.mul _ _ _ (comm ha b) hm, he]

private theorem generators (n : ℕ) {A : V → Prop} {a} (ha : a ∈ lowerTwo G (n+1))
    (base : ∀ i, Hull A (s.symbol n ⁅a, s.x i⁆)) (b : G) : Hull A (s.symbol n ⁅a,b⁆) := by
  have hb : b ∈ Subgroup.closure (Set.range s.x) := by rw [s.gen]; trivial
  apply extend (f := fun t => s.symbol n ⁅a,t⁆) s.h.two (fun u v _ _ => s.bracket_add n ha u v) _ b hb
  rintro _ ⟨i,rfl⟩
  exact base i

private theorem by_relators (n : ℕ) {S : Set G} (eq : lowerTwo G (n+2) = Subgroup.closure S)
    (init : ∀ a ∈ S, s.h.layer n (s.symbol n a)) (z) (hz : z ∈ lowerTwo G (n+2)) :
    s.h.layer n (s.symbol n z) := by
  have add := s.mul n
  rw [eq] at hz add
  cases n with
  | zero => exact extend s.h.two add init z hz
  | succ n => exact extend s.h.two add init z hz

/-- No surjectivity of actual brackets is required as input. -/
theorem generated (n : ℕ) (z : G) (hz : z ∈ lowerTwo G (n+2)) :
    s.h.layer n (s.symbol n z) := by
  induction n generalizing z with
  | zero =>
    apply s.by_relators 0 (s.elementary.trans (Subgroup.commutator_def _ _)) _ z hz
    rintro _ ⟨a, _, b, _, rfl⟩
    have full (u : G) : u ∈ lowerTwo G (0+1) := trivial
    refine s.generators 0 (full a) (fun i => ?_) b
    have flip : s.symbol 0 ⁅a,s.x i⁆ = s.symbol 0 ⁅s.x i,a⁆ := by
      have e := s.mul 0 ⁅s.x i,a⁆ ⁅a,s.x i⁆ (edges _ _) (edges _ _)
      have o := s.mul 0 1 1 (one_mem _) (one_mem _)
      rw [one_mul, s.h.two] at o
      rw [← commutatorElement_inv a (s.x i), inv_mul_cancel, o,
        commutatorElement_inv] at e
      exact add_left_cancel (e.symm.trans (s.h.two _).symm)
    rw [flip]
    refine s.generators 0 (full (s.x i)) (fun j => ?_) a
    rw [s.edge]
    exact Hull.atom ⟨_, _, rfl⟩
  | succ n ih =>
    refine s.by_relators (n+1) ((lowerTwo_step (G := G) (n+1)).trans
      (Subgroup.closure_union _ _).symm) ?_ z hz
    rintro _ (⟨a, ha, b, _, rfl⟩ | ⟨a, ha, rfl⟩)
    · refine s.generators (n+1) ha (fun i => ?_) b
      rw [s.act n a ha]
      exact Hull.atom (.inl ⟨_, _, ih a ha, rfl⟩)
    · rw [s.power n a ha]
      exact Hull.atom (.inr ⟨_, ih a ha, rfl⟩)

private theorem represent {n : ℕ} {A : V → Prop}
    (init : ∀ y, A y → ∃ z ∈ lowerTwo G (n+2), s.symbol n z = y)
    (y) (hy : Hull A y) : ∃ z ∈ lowerTwo G (n+2), s.symbol n z = y := by
  induction hy with
  | zero =>
    refine ⟨1, one_mem _, ?_⟩
    simpa only [one_mul, s.h.two] using s.mul n 1 1 (one_mem _) (one_mem _)
  | atom ha => exact init _ ha
  | add _ _ u v =>
    obtain ⟨p,hp,rfl⟩ := u
    obtain ⟨q,hq,rfl⟩ := v
    exact ⟨_, mul_mem hp hq, s.mul n p q hp hq⟩

theorem realized (n : ℕ) (y : V) (hy : s.h.layer n y) :
    ∃ z ∈ lowerTwo G (n+2), s.symbol n z = y := by
  induction n generalizing y with
  | zero =>
    refine s.represent ?_ y hy
    rintro _ ⟨i,j,rfl⟩
    exact ⟨_, edges _ _, s.edge i j⟩
  | succ n ih =>
    refine s.represent ?_ y hy
    rintro _ (⟨i, u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · obtain ⟨a, ha, rfl⟩ := ih u hu
      exact ⟨_, comm ha _, s.act n a ha i⟩
    · obtain ⟨a, ha, rfl⟩ := ih u hu
      exact ⟨_, sq ha, s.power n a ha⟩

theorem graded : GradedSurjective (lowerTwo G) s.c 3 := by
  intro n hn z hz
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 3 k] at hz ⊢
  obtain ⟨u, hu, he⟩ := s.h.onto k _ (s.generated (k+2) z hz)
  obtain ⟨x, hx, rfl⟩ := s.realized (k+1) u hu
  exact ⟨x, hx, (s.eqv (k+2) z _ hz (comm hx s.c)).mp (he.symm.trans (s.conj _ x hx).symm)⟩

private theorem middle : Subgroup.derivedSeries G 2 ≤ lowerTwo G 4 := by
  let M := lowerTwo G 4
  let f := QuotientGroup.mk' M
  let T : Subgroup G := ⊤
  let A := ⁅T,T⁆
  have sub : A ≤ lowerTwo G 2 := (lowerTwo_filtration G).central 1
  have low : ⁅⁅A,T⁆,T⁆ ≤ M :=
    (commutator_mono ((commutator_mono sub le_top).trans ((lowerTwo_filtration G).central 2))
      le_top).trans ((lowerTwo_filtration G).central 3)
  have triv : ⁅⁅A.map f, T.map f⁆, T.map f⁆ = ⊥ := by
    rw [← map_commutator, ← map_commutator, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    exact low
  have rot : ⁅⁅T.map f, T.map f⁆, A.map f⁆ = ⊥ := by
    refine Subgroup.commutator_commutator_eq_bot_of_rotate ?_ triv
    rwa [Subgroup.commutator_comm (T.map f)]
  rw [← map_commutator, ← map_commutator, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at rot
  exact rot

include s in
theorem length [Finite G] (hp : IsPGroup 2 G) : Subgroup.derivedSeries G 3 = ⊥ := by
  have a := s.graded.abelian (lowerTwo_filtration G) (lowerTwo_terminates hp) s.real
  rw [Subgroup.derivedSeries_succ, eq_bot_iff]
  exact (commutator_mono middle middle).trans (commutator_self_eq_bot_iff.mpr a).le

end Symbols

/-- Applied to the full group over Q, with Δ the open subgroup over K.
The graded spaces of finite quotients can be taken in universe zero. -/
theorem finite [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] {Δ : OpenSubgroup G} (fab : OpenFAb Δ)
    (proTwo : ∀ U : OpenNormalSubgroup G, IsPGroup 2 (G ⧸ U.toSubgroup))
    (data : ∀ U : OpenNormalSubgroup G, ∃ (W : Type) (_ : AddCommGroup W),
      Nonempty (Symbols (G ⧸ U.toSubgroup) W)) : Finite G := by
  apply fab.finite_of_derived_bound 3
  intro U
  obtain ⟨W,inst,⟨s⟩⟩ := data U
  exact s.length (proTwo U)

end MartinetCriterion
