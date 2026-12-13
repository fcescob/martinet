module

public import MartinetCriterion
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.Algebra.Group.Pi.Lemmas

/-!
The part of the mixed Lie construction needed for the rank-four problem,
proved directly on the lower exponent-two central series. We use the product
of the layers as the ambient additive group; all generated symbols have
single-degree support. No Lie-algebra presentation theorem is required.
-/

@[expose] public section

noncomputable section

namespace Martinet

open TowerTermination MartinetCirculant Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- Products are specified only modulo the ordinary commutator subgroup.
In particular we do not require a Frobenius to be a word of length two. -/
structure LocalWords (G : Type*) [Group G] where
  x : I → G
  c : G
  gen : Subgroup.closure (Set.range x) = ⊤
  inv : ∀ i, x i ^ 2 = 1
  real : c ^ 2 = 1
  arch : c * (x 0 * x 1 * x 2 * x 3 * x 4)⁻¹ ∈ _root_.commutator G
  localRow : ∀ i, ∃ y : G, Commute (x i) y ∧ y * (x (i+1) * x (i+2))⁻¹ ∈ _root_.commutator G

namespace Graded

private theorem comm {n : ℕ} {a : G} (ha : a ∈ lowerTwo G n) (b : G) :
    ⁅a, b⁆ ∈ lowerTwo G (n+1) :=
  (lowerTwo_filtration G).central n (commutator_mem_commutator ha (mem_top b))

private theorem sq {n : ℕ} {a : G} (ha : a ∈ lowerTwo G (n+1)) :
    a^2 ∈ lowerTwo G (n+2) :=
  (le_sup_right : Subgroup.closure ((fun g : G => g ^ 2) '' (lowerTwo G (n+1) : Set G)) ≤
    lowerTwo G (n+2)) (Subgroup.subset_closure ⟨_, ha, rfl⟩)

private theorem edges (a b : G) : ⁅a,b⁆ ∈ lowerTwo G 2 :=
  comm (n := 1) (show a ∈ lowerTwo G 1 from trivial) b

/-- The image of P_{n+2} in G/P_{n+3}. -/
def part (G : Type*) [Group G] (n : ℕ) : Subgroup (G ⧸ lowerTwo G (n+3)) :=
  (lowerTwo G (n+2)).map (QuotientGroup.mk' _)

instance (n : ℕ) : CommGroup (part G n) where
  __ := (inferInstance : Group (part G n))
  mul_comm u v := by
    obtain ⟨a, ha, e⟩ := u.property
    obtain ⟨b, _, f⟩ := v.property
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, ← e, ← f]
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (comm ha b)

abbrev L (G : Type*) [Group G] (n : ℕ) := Additive (part G n)

open Classical in
def mark (n : ℕ) (a : G) : L G n := if ha : a ∈ lowerTwo G (n+2) then
  Additive.ofMul ⟨QuotientGroup.mk' _ a, Subgroup.mem_map_of_mem _ ha⟩ else 0

private theorem mark_val {n : ℕ} {a : G} (ha : a ∈ lowerTwo G (n+2)) :
    ((mark n a).toMul : G ⧸ lowerTwo G (n+3)) = QuotientGroup.mk' _ a := by
  rw [mark, dite_eq_left ha]; rfl

private theorem mark_ext {n : ℕ} {u v : L G n}
    (h : (u.toMul : G ⧸ lowerTwo G (n+3)) = v.toMul) : u = v :=
  Additive.toMul.injective (Subtype.ext h)

private theorem eqv {n : ℕ} {a b : G} (ha : a ∈ lowerTwo G (n+2)) (hb : b ∈ lowerTwo G (n+2)) :
    mark n a = mark n b ↔ a * b⁻¹ ∈ lowerTwo G (n+3) := by
  have e : ((mark n a).toMul : G ⧸ lowerTwo G (n+3)) = (mark n b).toMul ↔
      a * b⁻¹ ∈ lowerTwo G (n+3) := by
    rw [mark_val ha, mark_val hb, ← div_eq_mul_inv]
    exact QuotientGroup.eq_iff_div_mem
  exact ⟨fun h => e.mp (by rw [h]), fun h => mark_ext (e.mpr h)⟩

private theorem times {n : ℕ} {a b : G} (ha : a ∈ lowerTwo G (n+2)) (hb : b ∈ lowerTwo G (n+2)) :
    mark n (a*b) = mark n a + mark n b := by
  apply mark_ext
  change _ = ((mark n a).toMul : G ⧸ lowerTwo G (n+3)) * (mark n b).toMul
  rw [mark_val (mul_mem ha hb), mark_val ha, mark_val hb, map_mul]

private theorem identity (n : ℕ) : mark n (1 : G) = 0 := by
  apply mark_ext
  rw [mark_val (one_mem _)]
  rfl

private theorem kill {n : ℕ} {a : G} (ha : a ∈ lowerTwo G (n+3)) : mark n a = 0 := by
  rw [← identity, eqv ((lowerTwo_filtration G).descending (Nat.le_succ _) ha) (one_mem _)]
  simpa using ha

private theorem represents (n : ℕ) (v : L G n) :
    ∃ a ∈ lowerTwo G (n+2), mark n a = v := by
  obtain ⟨a, ha, e⟩ := v.toMul.property
  exact ⟨a, ha, mark_ext ((mark_val ha).trans e)⟩

private theorem twice {n : ℕ} (u : L G n) : u + u = 0 := by
  obtain ⟨a, ha, rfl⟩ := represents n u
  rw [← times ha ha, ← pow_two]
  exact kill (sq ha)

private theorem flip {n : ℕ} {a : G} (ha : a ∈ lowerTwo G (n+2)) :
    mark n a⁻¹ = mark n a := by
  apply add_right_cancel (b := mark n a)
  rw [← times (inv_mem ha) ha, inv_mul_cancel, identity, twice]

private theorem invariant {n : ℕ} {a : G} (ha : a ∈ lowerTwo G (n+2)) (g : G) :
    mark n (g * a * g⁻¹) = mark n a := by
  apply (eqv ((inferInstance : (lowerTwo G (n+2)).Normal).conj_mem _ ha _) ha).mpr
  change ⁅g,a⁆ ∈ lowerTwo G (n+3)
  rw [← commutatorElement_inv]
  exact inv_mem (comm ha _)

private theorem right_add {n : ℕ} {a : G} (ha : a ∈ lowerTwo G (n+1)) (b d : G) :
    mark n ⁅a,b*d⁆ = mark n ⁅a,b⁆ + mark n ⁅a,d⁆ := by
  have hd := comm ha d
  have hm := (inferInstance : (lowerTwo G (n+2)).Normal).conj_mem _ hd b
  rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc ⁅a,b⁆, mul_assoc ⁅a,b⁆,
    times (comm ha b) hm, invariant hd]

/-- This particular bracket is a homomorphism in its second entry, hence
kills both the commutator subgroup and the square subgroup. -/
private def right {n : ℕ} {a : G} (ha : a ∈ lowerTwo G (n+1)) : G →* Multiplicative (L G n) where
  toFun g := Multiplicative.ofAdd (mark n ⁅a,g⁆)
  map_one' := by rw [commutatorElement_one_right, identity]; rfl
  map_mul' b d := congrArg Multiplicative.ofAdd (right_add ha b d)

private theorem mod_ab {n : ℕ} {a b d : G} (ha : a ∈ lowerTwo G (n+1))
    (h : b * d⁻¹ ∈ _root_.commutator G) : mark n ⁅a,b⁆ = mark n ⁅a,d⁆ := by
  have e : right ha (b * d⁻¹) = 1 := Group.Abelianization.commutator_le_ker _ h
  rw [map_mul, map_inv, mul_inv_eq_one] at e
  exact Multiplicative.ofAdd.injective e

private theorem deep {n : ℕ} {a b : G} (ha : a ∈ lowerTwo G (n+1))
    (hb : b ∈ lowerTwo G 2) : ⁅a,b⁆ ∈ lowerTwo G (n+3) := by
  have sub : lowerTwo G 2 ≤ (right ha).ker := by
    rw [lowerTwo_step]
    refine sup_le (Group.Abelianization.commutator_le_ker _) ((Subgroup.closure_le _).mpr ?_)
    rintro _ ⟨x, _, rfl⟩
    change Multiplicative.ofAdd (mark n ⁅a,x^2⁆) = 1
    rw [pow_two, right_add ha, twice]; rfl
  have e : mark n ⁅a,b⁆ = 0 := Multiplicative.ofAdd.injective (sub hb)
  rw [← identity, eqv (comm ha b) (one_mem _), inv_one, mul_one] at e
  exact e

private theorem left_add {n : ℕ} {a b : G} (ha : a ∈ lowerTwo G (n+2))
    (hb : b ∈ lowerTwo G (n+2)) (g : G) :
    mark (n+1) ⁅a*b,g⁆ = mark (n+1) ⁅a,g⁆ + mark (n+1) ⁅b,g⁆ := by
  have h := comm hb g
  have h' := (inferInstance : (lowerTwo G (n+3)).Normal).conj_mem _ h a
  rw [commutatorElement_mul_left_eq_conj_mul, times h' (comm ha g), invariant h]
  exact add_comm _ _

private theorem square_add {n : ℕ} {a b : G} (ha : a ∈ lowerTwo G (n+2))
    (hb : b ∈ lowerTwo G (n+2)) :
    mark (n+1) ((a*b)^2) = mark (n+1) (a^2) + mark (n+1) (b^2) := by
  rw [← times (sq ha) (sq hb)]
  apply (eqv (sq (mul_mem ha hb)) (mul_mem (sq ha) (sq hb))).mpr
  have ba := deep hb ((lowerTwo_filtration G).descending (by omega : 2 ≤ n+2) ha)
  have e : (a*b)^2 * (a^2*b^2)⁻¹ = a * ⁅b,a⁆ * a⁻¹ := by
    simp [pow_two, commutatorElement_def, mul_assoc]
  rw [e]
  exact (inferInstance : (lowerTwo G (n+4)).Normal).conj_mem _ ba a

/-- A function raising the filtration, additive one degree up. -/
private structure Step (G : Type*) [Group G] where
  f : G → G
  up : ∀ {n a}, a ∈ lowerTwo G (n+2) → f a ∈ lowerTwo G (n+3)
  add : ∀ {n a b}, a ∈ lowerTwo G (n+2) → b ∈ lowerTwo G (n+2) →
    mark (n+1) (f (a*b)) = mark (n+1) (f a) + mark (n+1) (f b)

private def bracket (g : G) : Step G :=
  ⟨fun a => ⁅a,g⁆, fun ha => comm ha g, fun ha hb => left_add ha hb g⟩

private def power (G : Type*) [Group G] : Step G :=
  ⟨fun a => a^2, fun ha => sq ha, fun ha hb => square_add ha hb⟩

private theorem Step.well (u : Step G) {n : ℕ} {a b : G} (ha : a ∈ lowerTwo G (n+2))
    (hb : b ∈ lowerTwo G (n+2)) (he : mark n a = mark n b) :
    mark (n+1) (u.f a) = mark (n+1) (u.f b) := by
  have h := kill (u.up ((eqv ha hb).mp he))
  have k := kill (u.up (one_mem (lowerTwo G (n+3))))
  rw [u.add ha (inv_mem hb)] at h
  have k' := u.add hb (inv_mem hb)
  rw [mul_inv_cancel, k] at k'
  exact add_right_cancel (h.trans k')

private def Step.apply (u : Step G) (n : ℕ) (v : L G n) :=
  mark (n+1) (u.f (represents n v).choose)

private theorem Step.apply_mark (u : Step G) {n : ℕ} {a : G} (ha : a ∈ lowerTwo G (n+2)) :
    u.apply n (mark n a) = mark (n+1) (u.f a) :=
  u.well (represents n (mark n a)).choose_spec.1 ha (represents n (mark n a)).choose_spec.2

private def Step.act (u : Step G) (n : ℕ) : L G n →+ L G (n+1) :=
  AddMonoidHom.mk' (u.apply n) fun v w => by
    obtain ⟨a, ha, rfl⟩ := represents n v
    obtain ⟨b, hb, rfl⟩ := represents n w
    rw [← times ha hb, u.apply_mark (mul_mem ha hb), u.apply_mark ha, u.apply_mark hb,
      u.add ha hb]

private theorem Step.act_mark (u : Step G) {n : ℕ} {a : G} (ha : a ∈ lowerTwo G (n+2)) :
    u.act n (mark n a) = mark (n+1) (u.f a) := u.apply_mark ha

abbrev Space (G : Type*) [Group G] := (n : ℕ) → L G n

private def Step.onSpace (u : Step G) : Space G →+ Space G where
  toFun v
    | 0 => 0
    | n+1 => u.act n (v n)
  map_zero' := by funext n; cases n with
                  | zero => rfl
                  | succ n => exact map_zero (u.act n)
  map_add' v w := by funext n; cases n with
                     | zero => exact (zero_add (0 : L G 0)).symm
                     | succ n => exact map_add (u.act n) _ _

private def symbol (n : ℕ) (a : G) : Space G := Pi.single n (mark n a)

private theorem Step.on_symbol (u : Step G) {n : ℕ} {a : G} (ha : a ∈ lowerTwo G (n+2)) :
    u.onSpace (symbol n a) = symbol (n+1) (u.f a) := by
  funext k
  cases k with
  | zero => exact (Pi.single_eq_of_ne (Nat.zero_ne_add_one n) _).symm
  | succ k =>
    change u.act k (Pi.single n (mark n a) k) = Pi.single (n+1) (mark (n+1) (u.f a)) (k+1)
    by_cases h : k = n
    · subst k; rw [Pi.single_eq_same, Pi.single_eq_same, u.act_mark ha]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (mt Nat.succ.inj h), map_zero]

private theorem single_add (n : ℕ) (u v : L G n) :
    (Pi.single n (u+v) : Space G) = Pi.single n u + Pi.single n v := by
  funext k
  by_cases hk : k = n
  · subst k; simp
  · simp only [Pi.add_apply, Pi.single_eq_of_ne hk, zero_add]

private theorem inv_comm {x : G} (hx : x^2 = 1) (a : G) : ⁅⁅a,x⁆,x⁆ = ⁅a,x⁆ ^ 2 := by
  have e := TowerTermination.inverts_commutator hx a
  rw [MulAut.conj_apply] at e
  have q : x * ⁅a,x⁆⁻¹ * x⁻¹ = ⁅a,x⁆ := by
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using congrArg Inv.inv e
  rw [commutatorElement_def ⁅a,x⁆, mul_assoc ⁅a,x⁆, mul_assoc ⁅a,x⁆, q, pow_two]

private theorem commute_square (g : G) {n : ℕ} {a : G} (ha : a ∈ lowerTwo G (n+2)) :
    mark (n+2) ⁅a^2,g⁆ = mark (n+2) (⁅a,g⁆^2) := by
  apply (eqv (comm (sq ha) g) (sq (comm ha g))).mpr
  have h := deep (comm ha g) ((lowerTwo_filtration G).descending (by omega : 2 ≤ n+2) ha)
  rw [pow_two, commutatorElement_mul_left_eq_conj_mul, pow_two, mul_inv_rev, ← mul_assoc,
    mul_inv_cancel_right]
  change ⁅a, ⁅a,g⁆⁆ ∈ lowerTwo G (n+5)
  rw [← commutatorElement_inv]
  exact inv_mem h

private theorem consecutive (u v s t : Step G)
    (law : ∀ (n : ℕ) (a : G), a ∈ lowerTwo G (n+2) →
      mark (n+2) (u.f (v.f a)) = mark (n+2) (s.f (t.f a))) (x : Space G) :
    u.onSpace (v.onSpace x) = s.onSpace (t.onSpace x) := by
  funext n
  match n with
  | 0 => rfl
  | 1 => exact (map_zero (u.act 0)).trans (map_zero (s.act 0)).symm
  | n+2 =>
    change u.act (n+1) (v.act n (x n)) = s.act (n+1) (t.act n (x n))
    obtain ⟨a, ha, e⟩ := represents n (x n)
    rw [← e, v.act_mark ha, t.act_mark ha, u.act_mark (v.up ha), s.act_mark (t.up ha)]
    exact law n a ha

/-- Hall–Witt for three involutions, before passage to degree three. -/
private theorem hall {a b d : G} (ha : a^2 = 1) (hb : b^2 = 1) (hd : d^2 = 1) :
    ⁅d,⁅a,b⁆⁆ = a * ((d * ⁅⁅d,a⁆,b⁆ * d⁻¹) * (b * ⁅⁅b,d⁆,a⁆ * b⁻¹)) * a⁻¹ := by
  rw [pow_two] at ha hb hd
  have ia := inv_eq_of_mul_eq_one_right ha
  have ib := inv_eq_of_mul_eq_one_right hb
  have id' := inv_eq_of_mul_eq_one_right hd
  calc
    _ = a * ((d * ⁅⁅d⁻¹,a⁻¹⁆,b⁆ * d⁻¹) * (b * ⁅⁅b⁻¹,d⁆,a⁻¹⁆ * b⁻¹)) * a⁻¹ := by
      simp [commutatorElement_def, mul_assoc]
    _ = _ := by rw [id', ia, ib]

private theorem jacobi {a b d : G} (ha : a^2 = 1) (hb : b^2 = 1) (hd : d^2 = 1) :
    mark 1 ⁅⁅a,b⁆,d⁆ + mark 1 ⁅⁅b,d⁆,a⁆ + mark 1 ⁅⁅d,a⁆,b⁆ = 0 := by
  have u := comm (edges d a) b
  have v := comm (edges b d) a
  have hn : (lowerTwo G 3).Normal := inferInstance
  have j := hn.conj_mem _ u d
  have k := hn.conj_mem _ v b
  rw [← flip (comm (edges a b) d), commutatorElement_inv]
  rw [hall ha hb hd, invariant (mul_mem j k), times j k, invariant u, invariant v,
    add_assoc (mark 1 ⁅⁅d,a⁆,b⁆) (mark 1 ⁅⁅b,d⁆,a⁆), twice, add_zero, twice]

private theorem pair {a b : G} : mark 0 ⁅a,b⁆ = mark 0 ⁅b,a⁆ := by
  rw [← commutatorElement_inv a b, flip (edges a b)]

private theorem elementary (w : LocalWords G) : lowerTwo G 2 = ⁅(⊤ : Subgroup G), ⊤⁆ := by
  have h (a : G) : Group.Abelianization.of a ^ 2 = 1 := by
    have ha : a ∈ Subgroup.closure (Set.range w.x) := by rw [w.gen]; trivial
    induction ha using Subgroup.closure_induction with
    | mem a ha => obtain ⟨i,rfl⟩ := ha; rw [← map_pow, w.inv, map_one]
    | one => rw [map_one, one_pow]
    | mul _ _ _ _ ea eb => rw [map_mul, mul_pow, ea, eb, one_mul]
    | inv _ _ ea => rw [map_inv, inv_pow, ea, inv_one]
  rw [lowerTwo_step, show lowerTwo G (0+1) = ⊤ from rfl, sup_eq_left]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨a, _, rfl⟩
  change a^2 ∈ _root_.commutator G
  rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker, map_pow, h]

private theorem frob (w : LocalWords G) (i : I) :
    mark 0 ⁅w.x i, w.x (i+1)⁆ = mark 0 ⁅w.x i, w.x (i+2)⁆ := by
  obtain ⟨y,hy,he⟩ := w.localRow i
  have hx : w.x i ∈ lowerTwo G (0+1) := trivial
  have e := mod_ab hx he
  rw [hy.commutator_eq, identity, right_add hx] at e
  exact add_right_cancel (e.symm.trans (twice _).symm)

private def diagram (w : LocalWords G) : Diagram (Space G) where
  two u := funext fun n => twice (u n)
  R i j := symbol 0 ⁅w.x i,w.x j⁆
  D i := (bracket (w.x i)).onSpace
  P := (power G).onSpace
  sym i j := congrArg (Pi.single 0) pair
  diag i := by simp [symbol, identity]
  frob i := congrArg (Pi.single 0) (frob w i)
  jac i j k := by
    have e : symbol 0 ⁅w.x i,w.x k⁆ = symbol 0 ⁅w.x k,w.x i⁆ := congrArg (Pi.single 0) pair
    rw [e]
    rw [Step.on_symbol _ (edges _ _), Step.on_symbol _ (edges _ _), Step.on_symbol _ (edges _ _)]
    simp only [symbol, ← single_add]
    exact (congrArg (Pi.single 1) (jacobi (w.inv i) (w.inv j) (w.inv k))).trans (Pi.single_zero 1)
  inv i j := by
    have e : symbol 0 ⁅w.x i,w.x j⁆ = symbol 0 ⁅w.x j,w.x i⁆ := congrArg (Pi.single 0) pair
    rw [e, Step.on_symbol _ (edges _ _), Step.on_symbol _ (edges _ _)]
    exact congrArg (symbol 1) (inv_comm (w.inv i) (w.x j))
  twice i := consecutive _ _ _ _ (fun n a _ => congrArg (mark (n+2)) (inv_comm (w.inv i) a))
  shift i := consecutive _ _ _ _ (fun _ _ ha => commute_square (w.x i) ha)

private def symbols (w : LocalWords G) : MartinetCriterion.Symbols G (Space G) where
  h := diagram w
  x := w.x
  c := w.c
  gen := w.gen
  real := w.real
  elementary := elementary w
  symbol := symbol
  mul n a b ha hb := by rw [symbol, times ha hb, single_add]; rfl
  eqv n a b ha hb := by
    rw [← eqv ha hb]
    exact ⟨fun e => by simpa [symbol] using congrFun e n, congrArg (Pi.single n)⟩
  edge _ _ := rfl
  act _ _ ha i := (Step.on_symbol (bracket (w.x i)) ha).symm
  power _ _ ha := (Step.on_symbol (power G) ha).symm
  conj n a ha := by
    have e := mod_ab ha w.arch
    rw [right_add ha, right_add ha, right_add ha, right_add ha] at e
    simp only [Diagram.C, diagram, Step.on_symbol _ ha]
    simp only [symbol, ← single_add]
    exact congrArg (Pi.single (n+1)) e

end Graded

/-- A finite 2-group criterion requiring only involutions and words in the abelianization. -/
theorem LocalWords.length (w : LocalWords G) [Finite G] (hp : IsPGroup 2 G) :
    Subgroup.derivedSeries G 3 = ⊥ := (Graded.symbols w).length hp

end Martinet
