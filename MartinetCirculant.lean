module

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Data.Fin.Basic

@[expose] public section

/-!
The circulant case of the rank-four tower question: graded part.

Use the layers of degree ≥ 2 in a common space V. Only finitely supported
symbols are generated. R i j is [x_i,x_j], D i is bracketing with x_i,
P is squaring on these layers, and
C is bracketing with the vector of all ones (complex conjugation). The
hypotheses are the ordinary F₂ mixed Lie identities of Labute–Mináč §2
specialized to involutions, plus the degree-two local equations. No
independence, dimension assumption, or presentation of the group is used.
`layer 0` is degree TWO; `onto` starts with degree three mapping to four.
-/

namespace MartinetCirculant

abbrev I := Fin 5

structure Diagram (V : Type*) [AddCommGroup V] where
  two : ∀ x : V, x + x = 0
  R : I → I → V
  D : I → V →+ V
  P : V →+ V
  sym : ∀ i j, R i j = R j i
  diag : ∀ i, R i i = 0
  frob : ∀ i, R i (i+1) = R i (i+2)
  jac : ∀ i j k, D k (R i j) + D i (R j k) + D j (R i k) = 0
  inv : ∀ i j, D i (R i j) = P (R i j)
  twice : ∀ i x, D i (D i x) = P (D i x)
  shift : ∀ i x, D i (P x) = P (D i x)

variable {V : Type*} [AddCommGroup V]

/-- Finite F₂-linear combinations. -/
inductive Hull (S : V → Prop) : V → Prop
  | zero : Hull S 0
  | atom {x : V} (hx : S x) : Hull S x
  | add {x y : V} (hx : Hull S x) (hy : Hull S y) : Hull S (x + y)

namespace Diagram

variable (h : Diagram V)

def advance (A : V → Prop) : V → Prop := Hull fun y =>
  (∃ i x, A x ∧ h.D i x = y) ∨ (∃ x, A x ∧ h.P x = y)

def layer : ℕ → V → Prop
  | 0 => Hull fun x => ∃ i j, h.R i j = x
  | n+1 => h.advance (layer n)

def C (x : V) := h.D 0 x + h.D 1 x + h.D 2 x + h.D 3 x + h.D 4 x

def r (i : I) := h.R i (i+1)
def t (i : I) := h.D (i+3) (h.r i)

private theorem near (i : I) : h.D i (h.r i) = h.P (h.r i) := h.inv _ _

private theorem one (i : I) : h.D (i+1) (h.r i) = h.P (h.r i) := by
  rw [r, h.sym i, h.inv]

private theorem two_step (i : I) : h.D (i+2) (h.r i) = h.P (h.r i) := by
  rw [r, h.frob, h.sym i, h.inv]

private theorem off (i : I) : h.D (i+4) (h.r i) = 0 := by
  have j := h.jac (i+4) i (i+1)
  have f : h.R (i+4) i = h.r (i+4) := by
    rw [r, show i+4+1 = i from (by decide : ∀ a : I, a+4+1 = a) i]
  have g : h.R (i+4) (i+1) = h.r (i+4) := by
    rw [r, h.frob, show i+4+2 = i+1 from (by decide : ∀ a : I, a+4+2 = a+1) i]
  rw [f, g] at j
  have u := h.one (i+4)
  have v := h.two_step (i+4)
  rw [show i+4+1 = i from (by decide : ∀ a : I, a+4+1 = a) i] at u
  rw [show i+4+2 = i+1 from (by decide : ∀ a : I, a+4+2 = a+1) i] at v
  change h.D (i+1) (h.r (i+4)) + h.D (i+4) (h.r i) + h.D i (h.r (i+4)) = 0 at j
  rwa [v, u, add_right_comm, h.two, zero_add] at j

private theorem rotate (i : I) : h.t i = h.t (i+3) := by
  have j := h.jac i (i+1) (i+3)
  have z := h.off (i+1)
  rw [show i+1+4 = i from (by decide : ∀ a : I, a+1+4 = a) i] at z
  have e : h.R (i+1) (i+3) = h.r (i+1) := by
    rw [r, h.frob, show i+1+2 = i+3 from (by decide : ∀ a : I, a+1+2 = a+3) i]
  have f : h.R i (i+3) = h.r (i+3) := by
    rw [h.sym, r, h.frob, show i+3+2 = i from (by decide : ∀ a : I, a+3+2 = a) i]
  rw [e, z, add_zero, f] at j
  apply add_right_cancel (b := h.t (i+3))
  rw [h.two, t, t, show i+3+3 = i+1 from (by decide : ∀ a : I, a+3+3 = a+1) i]
  exact j

private theorem five : ∀ i : I, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide

theorem common (i : I) : h.t i = h.t 0 := by
  have a : h.t 2 = h.t 0 := h.rotate 2
  have b : h.t 4 = h.t 0 := (h.rotate 4).trans a
  have c : h.t 1 = h.t 0 := (h.rotate 1).trans b
  have d : h.t 3 = h.t 0 := (h.rotate 3).trans c
  rcases five i with rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact c
  · exact a
  · exact d
  · exact b

private theorem act_t (j : I) : h.D j (h.t 0) = h.P (h.t 0) := by
  rw [← h.common (j+2), t, show j+2+3 = j from (by decide : ∀ a : I, a+2+3 = a) j, h.twice]

private theorem split_index (i j : I) :
    j = i ∨ j = i+1 ∨ j = i+2 ∨ j = i+3 ∨ j = i+4 :=
  (by decide : ∀ a b : I, b = a ∨ b = a+1 ∨ b = a+2 ∨ b = a+3 ∨ b = a+4) i j

private theorem act_r (i j : I) :
    h.D j (h.r i) = h.P (h.r i) ∨ h.D j (h.r i) = h.t 0 ∨ h.D j (h.r i) = 0 := by
  rcases split_index i j with rfl | rfl | rfl | rfl | rfl
  · exact .inl (h.near _)
  · exact .inl (h.one _)
  · exact .inl (h.two_step _)
  · exact .inr (.inl (h.common i))
  · exact .inr (.inr (h.off _))

private theorem c_r (i : I) : h.C (h.r i) = h.P (h.r i) + h.t 0 := by
  have perm (f : I → V) : f 0 + f 1 + f 2 + f 3 + f 4 =
      f i + f (i+1) + f (i+2) + f (i+3) + f (i+4) := by
    rcases five i with rfl | rfl | rfl | rfl | rfl
    · rfl
    · change _ = f 1 + f 2 + f 3 + f 4 + f 0
      ac_rfl
    · change _ = f 2 + f 3 + f 4 + f 0 + f 1
      ac_rfl
    · change _ = f 3 + f 4 + f 0 + f 1 + f 2
      ac_rfl
    · change _ = f 4 + f 0 + f 1 + f 2 + f 3
      ac_rfl
  unfold C
  rw [perm (fun j => h.D j (h.r i)), h.near, h.one, h.two, zero_add,
    h.two_step, h.off, add_zero]
  exact congrArg (h.P (h.r i) + ·) (h.common i)

private theorem c_shift (x : V) : h.C (h.P x) = h.P (h.C x) := by
  simp only [C, h.shift, map_add]

private theorem c_add (x y : V) : h.C (x+y) = h.C x + h.C y := by
  simp only [C, map_add]
  ac_rfl

/-- Square and ordinary commutator lifts are kept separate. No injectivity of P. -/
private def Ready (A : V → Prop) (x : V) : Prop :=
  (∃ z, A z ∧ h.C z = h.P x) ∧ ∀ i, ∃ z, A z ∧ h.D i x = h.P z

private theorem ready_zero {A : V → Prop} (z : A 0) : h.Ready A 0 :=
  ⟨⟨0, z, by simp [C]⟩, fun _ => ⟨0, z, by simp⟩⟩

private theorem ready_add {A : V → Prop} (add : ∀ x y, A x → A y → A (x+y))
    {x y} (a : h.Ready A x) (b : h.Ready A y) : h.Ready A (x+y) := by
  obtain ⟨⟨u, hu, eu⟩, au⟩ := a
  obtain ⟨⟨v, hv, ev⟩, av⟩ := b
  refine ⟨⟨u+v, add _ _ hu hv, by rw [h.c_add, eu, ev, map_add]⟩, fun i => ?_⟩
  obtain ⟨p, hp, ep⟩ := au i
  obtain ⟨q, hq, eq⟩ := av i
  exact ⟨p+q, add _ _ hp hq, by rw [map_add, ep, eq, map_add]⟩

private theorem in_r (i) : h.layer 0 (h.r i) := Hull.atom ⟨i, i+1, rfl⟩

private theorem in_t : h.layer 1 (h.t 0) := Hull.atom (.inl ⟨3, _, h.in_r 0, rfl⟩)

private theorem add3 (x y : V) (a : h.layer 1 x) (b : h.layer 1 y) : h.layer 1 (x+y) :=
  Hull.add a b

private theorem c_t : h.C (h.t 0) = h.P (h.t 0) := by
  simp only [C, h.act_t, h.two, zero_add]

private theorem first_row (i : I) : h.Ready (h.layer 1) (h.P (h.r i)) := by
  have s : h.layer 1 (h.P (h.r i)) := Hull.atom (.inr ⟨_, h.in_r i, rfl⟩)
  refine ⟨⟨_, h.add3 _ _ s h.in_t, ?_⟩, fun j =>
    ⟨_, Hull.atom (.inl ⟨j, _, h.in_r i, rfl⟩), h.shift j _⟩⟩
  rw [h.c_add, h.c_shift, h.c_r, map_add, h.c_t, add_assoc, h.two, add_zero]

private theorem initial (x : V) (hx : h.layer 1 x) : h.Ready (h.layer 1) x := by
  let B := h.Ready (h.layer 1)
  have z : B 0 := h.ready_zero Hull.zero
  have plus {u v} (hu : B u) (hv : B v) : B (u+v) := h.ready_add h.add3 hu hv
  have onRow (u : V) (hu : h.layer 0 u) : B (h.P u) ∧ ∀ i, B (h.D i u) := by
    change Hull _ u at hu
    induction hu with
    | zero => simp only [map_zero]; exact ⟨z, fun _ => z⟩
    | add _ _ a b =>
      simp only [map_add]
      exact ⟨plus a.1 b.1, fun i => plus (a.2 i) (b.2 i)⟩
    | atom ha =>
      obtain ⟨i, j, rfl⟩ := ha
      have edge (k : I) : B (h.P (h.r k)) ∧ ∀ l, B (h.D l (h.r k)) := by
        refine ⟨h.first_row k, fun l => ?_⟩
        rcases h.act_r k l with eq | eq | eq <;> rw [eq]
        · exact h.first_row k
        · exact ⟨⟨_, h.in_t, h.c_t⟩, fun a => ⟨_, h.in_t, h.act_t a⟩⟩
        · exact z
      rcases split_index i j with rfl | rfl | rfl | rfl | rfl
      · simp only [h.diag, map_zero]; exact ⟨z, fun _ => z⟩
      · exact edge i
      · rw [← h.frob]; exact edge i
      · rw [h.sym]
        have e : h.R (i+3) i = h.r (i+3) := by
          rw [r, h.frob, show i+3+2 = i from (by decide : ∀ a : I, a+3+2 = a) i]
        rw [e]; exact edge _
      · rw [h.sym]
        have e : h.R (i+4) i = h.r (i+4) := by
          rw [r, show i+4+1 = i from (by decide : ∀ a : I, a+4+1 = a) i]
        rw [e]; exact edge _
  change Hull _ x at hx
  induction hx with
  | zero => exact z
  | add _ _ a b => exact plus a b
  | atom ha =>
    rcases ha with ⟨i, y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact (onRow y hy).2 i
    · exact (onRow y hy).1

private theorem sweep (n : ℕ) : ∀ x, h.layer (n+1) x → h.Ready (h.layer (n+1)) x := by
  induction n with
  | zero => exact h.initial
  | succ n ih =>
    have step {u} (hu : h.layer (n+1) u) : h.layer (n+2) (h.P u) :=
      Hull.atom (.inr ⟨_, hu, rfl⟩)
    have shift {u} (hu : h.layer (n+1) u) : h.Ready (h.layer (n+2)) (h.P u) := by
      obtain ⟨⟨v,hv,he⟩,hd⟩ := ih _ hu
      refine ⟨⟨_, step hv, by rw [h.c_shift, he]⟩, fun i => ?_⟩
      obtain ⟨w, hw, ew⟩ := hd i
      exact ⟨_, step hw, by rw [h.shift, ew]⟩
    intro x hx
    change Hull _ x at hx
    induction hx with
    | zero => exact h.ready_zero Hull.zero
    | add _ _ a b => exact h.ready_add (fun _ _ => Hull.add) a b
    | atom ha =>
      rcases ha with ⟨i, u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · obtain ⟨v,hv,e⟩ := (ih _ hu).2 i
        rw [e]; exact shift hv
      · exact shift hu

/-- Every graded symbol of degree n+4 is a *single* bracket with c. -/
theorem onto (n : ℕ) (y : V) (hy : h.layer (n+2) y) :
    ∃ x, h.layer (n+1) x ∧ h.C x = y := by
  change Hull _ y at hy
  induction hy with
  | zero => exact ⟨0, Hull.zero, by simp [C]⟩
  | add _ _ a b =>
    obtain ⟨u, hu, eu⟩ := a
    obtain ⟨v, hv, ev⟩ := b
    exact ⟨u+v, Hull.add hu hv, by rw [h.c_add, eu, ev]⟩
  | atom ha =>
    rcases ha with ⟨i, u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · obtain ⟨v,hv,e⟩ := (h.sweep n _ hu).2 i
      rw [e]; exact (h.sweep n _ hv).1
    · exact (h.sweep n _ hu).1

end Diagram
end MartinetCirculant
