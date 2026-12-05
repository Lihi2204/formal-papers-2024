module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mike Krebs, Maya Sankar,
"Abelian groups without 3-chromatic Cayley graphs",
arXiv:2410.11028, https://arxiv.org/abs/2410.11028.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.NeighborhoodComplex.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Walk Homotopy, the Discrete Fundamental Group, and the Neighborhood Complex

This module formalizes Section 3.1 of Mike Krebs and Maya Sankar,
*"Abelian groups without 3-chromatic Cayley graphs"* (`arXiv:2410.11028`):

* Elementary walk substitutions, insertions, and deletions (`WalkHomotopyStep`), walk homotopy
  equivalence (`WalkHomotopic`), and null-homotopic closed walks (`IsNullHomotopic`).
* The walk-homotopy groupoid (`WalkHomotopyClass`), the discrete fundamental group
  `DiscreteFundamentalGroup X v₀`, functoriality along graph homomorphisms and isomorphisms, the
  even-length subgroup `evenDiscreteFundamentalGroup X v₀`, and basepoint independence on connected
  graphs.
* The combinatorial isomorphism between `evenDiscreteFundamentalGroup X v₀` and the edge-path group
  of `X.neighborhoodComplex hdom`, yielding the group isomorphism
  `evenDiscreteFundamentalGroup X v₀ ≃* FundamentalGroup X.NeighborhoodRealization ...` for every
  connected non-bipartite simple graph `X`.

## Main declarations

* `Papers.arxiv_2410_11028.WalkHomotopyStep`: elementary substitution, insertion, and deletion
  moves on graph walks.
* `Papers.arxiv_2410_11028.WalkHomotopic`: homotopy equivalence relation on walks.
* `Papers.arxiv_2410_11028.IsNullHomotopic`: null-homotopy predicate for closed walks.
* `Papers.arxiv_2410_11028.WalkHomotopyClass`: walk homotopy classes with groupoid composition.
* `Papers.arxiv_2410_11028.DiscreteFundamentalGroup`: discrete fundamental group `π₁(X, v₀)`.
* `Papers.arxiv_2410_11028.evenDiscreteFundamentalGroup`: even-length subgroup `π₁^EVEN(X, v₀)`.
* `Papers.arxiv_2410_11028.evenDiscreteFundamentalGroupMulEquivFundamentalGroup`:
  `π₁^EVEN(X, v₀) ≃* FundamentalGroup X.NeighborhoodRealization ...`.

## Source correspondence

* `def:homotopy` (`revision-to-main.tex:248`):
  `WalkHomotopyStep`, `WalkHomotopic`, `IsNullHomotopic`, `DiscreteFundamentalGroup`,
  `evenDiscreteFundamentalGroup`, `discreteFundamentalGroupConnectedMulEquiv`,
  `evenDiscreteFundamentalGroupConnectedMulEquiv`.
* `prop:pi1even` (`revision-to-main.tex:264`):
  `evenDiscreteFundamentalGroupMulEquivEdgePathGroup`,
  `evenDiscreteFundamentalGroupMulEquivFundamentalGroup`.

## Formalization notes

None.
-/

public section

noncomputable section

open SimpleGraph

universe u v

namespace Papers.arxiv_2410_11028

section DiscretePi1

variable {V : Type u} (X : SimpleGraph V)

/-- Elementary walk homotopy moves on a simple graph `X`:
* `sub`: replace a two-edge subpath `a - b - c` with `a - b' - c` for a common neighbor `b'`;
* `ins`: insert a spur `a - w - a` at vertex `a`;
* `del`: delete a spur `a - w - a` at vertex `a`;
* `cons_left`: apply an elementary move after a leading edge. -/
inductive WalkHomotopyStep : ∀ {u v : V}, X.Walk u v → X.Walk u v → Prop
  | sub {a b b' c v : V} (hab : X.Adj a b) (hbc : X.Adj b c) (hab' : X.Adj a b')
      (hb'c : X.Adj b' c) (p : X.Walk c v) :
      WalkHomotopyStep (.cons hab (.cons hbc p)) (.cons hab' (.cons hb'c p))
  | ins {a w v : V} (haw : X.Adj a w) (p : X.Walk a v) :
      WalkHomotopyStep p (.cons haw (.cons haw.symm p))
  | del {a w v : V} (haw : X.Adj a w) (p : X.Walk a v) :
      WalkHomotopyStep (.cons haw (.cons haw.symm p)) p
  | cons_left {a b v : V} (hab : X.Adj a b) {p q : X.Walk b v} :
      WalkHomotopyStep p q → WalkHomotopyStep (.cons hab p) (.cons hab q)

/-- Two walks in `X` with the same endpoints are **homotopy equivalent** if one can be transformed
into the other via a finite sequence of substitutions, insertions, and deletions. -/
def WalkHomotopic {u v : V} (p q : X.Walk u v) : Prop :=
  Relation.ReflTransGen (WalkHomotopyStep X) p q

theorem walkHomotopic_iff {u v : V} {p q : X.Walk u v} :
    WalkHomotopic X p q ↔ Relation.ReflTransGen (WalkHomotopyStep X) p q :=
  Iff.rfl

/-- A closed walk based at `v₀` is **null-homotopic** if it is homotopy equivalent to the length-`0`
walk at `v₀`. -/
def IsNullHomotopic {v₀ : V} (p : X.Walk v₀ v₀) : Prop :=
  WalkHomotopic X p .nil

@[simp]
theorem isNullHomotopic_iff {v₀ : V} {p : X.Walk v₀ v₀} :
    IsNullHomotopic X p ↔ WalkHomotopic X p .nil :=
  Iff.rfl

variable {X}

theorem WalkHomotopyStep.symm {u v : V} {p q : X.Walk u v} (h : WalkHomotopyStep X p q) :
    WalkHomotopyStep X q p := by
  induction h with
  | sub hab hbc hab' hb'c p => exact .sub hab' hb'c hab hbc p
  | ins haw p => exact .del haw p
  | del haw p => exact .ins haw p
  | cons_left hab _ ih => exact .cons_left hab ih

theorem WalkHomotopyStep.length_mod_two_eq {u v : V} {p q : X.Walk u v}
    (h : WalkHomotopyStep X p q) : p.length % 2 = q.length % 2 := by
  induction h with
  | sub _ _ _ _ p => simp
  | ins _ p => simp; omega
  | del _ p => simp; omega
  | cons_left _ _ ih => simp only [Walk.length_cons]; omega

theorem WalkHomotopyStep.append_right {u v w : V} {p q : X.Walk u v}
    (h : WalkHomotopyStep X p q) (r : X.Walk v w) :
    WalkHomotopyStep X (p.append r) (q.append r) := by
  induction h with
  | sub hab hbc hab' hb'c p => exact .sub hab hbc hab' hb'c (p.append r)
  | ins haw p => exact .ins haw (p.append r)
  | del haw p => exact .del haw (p.append r)
  | cons_left hab _ ih => exact .cons_left hab (ih r)

theorem WalkHomotopyStep.append_left {u v w : V} (r : X.Walk u v) {p q : X.Walk v w}
    (h : WalkHomotopyStep X p q) :
    WalkHomotopyStep X (r.append p) (r.append q) := by
  induction r with
  | nil => exact h
  | cons hab _ ih => exact .cons_left hab (ih h)

theorem WalkHomotopyStep.map {W : Type v} {Y : SimpleGraph W} (f : X →g Y) {u v : V}
    {p q : X.Walk u v} (h : WalkHomotopyStep X p q) :
    WalkHomotopyStep Y (p.map f) (q.map f) := by
  induction h with
  | sub hab hbc hab' hb'c p =>
    exact .sub (f.map_adj hab) (f.map_adj hbc) (f.map_adj hab') (f.map_adj hb'c) (p.map f)
  | ins haw p => exact .ins (f.map_adj haw) (p.map f)
  | del haw p => exact .del (f.map_adj haw) (p.map f)
  | cons_left hab _ ih => exact .cons_left (f.map_adj hab) ih

namespace WalkHomotopic

theorem refl {u v : V} (p : X.Walk u v) : WalkHomotopic X p p :=
  Relation.ReflTransGen.refl

theorem single {u v : V} {p q : X.Walk u v} (h : WalkHomotopyStep X p q) :
    WalkHomotopic X p q :=
  Relation.ReflTransGen.single h

theorem trans {u v : V} {p q r : X.Walk u v} (hpq : WalkHomotopic X p q)
    (hqr : WalkHomotopic X q r) : WalkHomotopic X p r :=
  Relation.ReflTransGen.trans hpq hqr

theorem symm {u v : V} {p q : X.Walk u v} (h : WalkHomotopic X p q) :
    WalkHomotopic X q p := by
  rw [walkHomotopic_iff] at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head hstep.symm ih

theorem cons_left {a b v : V} (hab : X.Adj a b) {p q : X.Walk b v}
    (h : WalkHomotopic X p q) : WalkHomotopic X (.cons hab p) (.cons hab q) := by
  rw [walkHomotopic_iff] at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.cons_left hab hstep)

theorem append_left {u v w : V} (r : X.Walk u v) {p q : X.Walk v w}
    (h : WalkHomotopic X p q) : WalkHomotopic X (r.append p) (r.append q) := by
  rw [walkHomotopic_iff] at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hstep.append_left r)

theorem append_right {u v w : V} {p q : X.Walk u v} (h : WalkHomotopic X p q)
    (r : X.Walk v w) : WalkHomotopic X (p.append r) (q.append r) := by
  rw [walkHomotopic_iff] at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hstep.append_right r)

theorem append {u v w : V} {p₁ p₂ : X.Walk u v} {q₁ q₂ : X.Walk v w}
    (hp : WalkHomotopic X p₁ p₂) (hq : WalkHomotopic X q₁ q₂) :
    WalkHomotopic X (p₁.append q₁) (p₂.append q₂) :=
  (hp.append_right q₁).trans (hq.append_left p₂)

theorem map {W : Type v} {Y : SimpleGraph W} (f : X →g Y) {u v : V} {p q : X.Walk u v}
    (h : WalkHomotopic X p q) : WalkHomotopic Y (p.map f) (q.map f) := by
  rw [walkHomotopic_iff] at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hstep.map f)

theorem copy {u v u' v' : V} {p q : X.Walk u v} (h : WalkHomotopic X p q)
    (hu : u = u') (hv : v = v') :
    WalkHomotopic X (p.copy hu hv) (q.copy hu hv) := by
  subst hu hv; exact h

theorem append_reverse {u v : V} (p : X.Walk u v) :
    WalkHomotopic X (p.append p.reverse) .nil := by
  induction p with
  | nil => exact .refl _
  | cons hab q ih =>
    rw [Walk.cons_append, Walk.reverse_cons, Walk.append_assoc]
    refine (cons_left hab (ih.append_right (.cons hab.symm .nil))).trans ?_
    exact single (.del hab .nil)

theorem reverse_append {u v : V} (p : X.Walk u v) :
    WalkHomotopic X (p.reverse.append p) .nil := by
  have h := append_reverse p.reverse
  rwa [Walk.reverse_reverse] at h

theorem reverse {u v : V} {p q : X.Walk u v} (h : WalkHomotopic X p q) :
    WalkHomotopic X p.reverse q.reverse := by
  have h1 : WalkHomotopic X p.reverse (p.reverse.append (q.append q.reverse)) := by
    simpa only [Walk.append_nil] using (append_reverse q).symm.append_left p.reverse
  have h2 : WalkHomotopic X (p.reverse.append (q.append q.reverse))
      ((p.reverse.append p).append q.reverse) := by
    rw [Walk.append_assoc]
    exact (h.symm.append_left p.reverse).append_right q.reverse
  have h3 : WalkHomotopic X ((p.reverse.append p).append q.reverse) q.reverse := by
    simpa only [Walk.nil_append] using (reverse_append p).append_right q.reverse
  exact (h1.trans h2).trans h3

theorem length_mod_two_eq {u v : V} {p q : X.Walk u v} (h : WalkHomotopic X p q) :
    p.length % 2 = q.length % 2 := by
  rw [walkHomotopic_iff] at h
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans hstep.length_mod_two_eq

theorem even_length_iff {u v : V} {p q : X.Walk u v} (h : WalkHomotopic X p q) :
    Even p.length ↔ Even q.length := by
  rw [Nat.even_iff, Nat.even_iff, h.length_mod_two_eq]

end WalkHomotopic

variable (X)

/-- Setoid of walks from `u` to `v` modulo `WalkHomotopic`. -/
def walkHomotopySetoid (u v : V) : Setoid (X.Walk u v) where
  r := WalkHomotopic X
  iseqv := ⟨WalkHomotopic.refl, WalkHomotopic.symm, WalkHomotopic.trans⟩

/-- Quotient of walks in `X` from `u` to `v` by walk homotopy equivalence. -/
@[expose]
def WalkHomotopyClass (u v : V) : Type u :=
  Quotient (walkHomotopySetoid X u v)

namespace WalkHomotopyClass

variable {X}

/-- Homotopy equivalence class `[p]` of a walk `p : X.Walk u v`. -/
def mk {u v : V} (p : X.Walk u v) : WalkHomotopyClass X u v :=
  Quotient.mk (walkHomotopySetoid X u v) p

@[simp]
theorem mk_eq_mk {u v : V} {p q : X.Walk u v} :
    mk p = mk q ↔ WalkHomotopic X p q :=
  Quotient.eq

@[elab_as_elim]
theorem ind {u v : V} {motive : WalkHomotopyClass X u v → Prop}
    (hmk : ∀ p : X.Walk u v, motive (mk p)) (x : WalkHomotopyClass X u v) : motive x :=
  Quotient.inductionOn x hmk

@[elab_as_elim]
theorem ind₂ {u₁ v₁ u₂ v₂ : V}
    {motive : WalkHomotopyClass X u₁ v₁ → WalkHomotopyClass X u₂ v₂ → Prop}
    (hmk : ∀ p q, motive (mk p) (mk q)) (x : WalkHomotopyClass X u₁ v₁)
    (y : WalkHomotopyClass X u₂ v₂) : motive x y :=
  Quotient.inductionOn₂ x y hmk

/-- Lift a homotopy-invariant function on walks to `WalkHomotopyClass`. -/
def lift {u v : V} {α : Sort*} (f : X.Walk u v → α)
    (hf : ∀ p q : X.Walk u v, WalkHomotopic X p q → f p = f q) :
    WalkHomotopyClass X u v → α :=
  Quotient.lift f hf

@[simp]
theorem lift_mk {u v : V} {α : Sort*} (f : X.Walk u v → α)
    (hf : ∀ p q : X.Walk u v, WalkHomotopic X p q → f p = f q) (p : X.Walk u v) :
    lift f hf (mk p) = f p := by
  rfl

/-- Trivial homotopy class `[.nil]` at vertex `u`. -/
def id (u : V) : WalkHomotopyClass X u u :=
  mk .nil

theorem id_def (u : V) : id (X := X) u = mk .nil := by
  rfl

/-- Class of a single edge `hab : X.Adj u v`. -/
def ofAdj {u v : V} (hab : X.Adj u v) : WalkHomotopyClass X u v :=
  mk (.cons hab .nil)

theorem ofAdj_def {u v : V} (hab : X.Adj u v) : ofAdj hab = mk (.cons hab .nil) := by
  rfl

/-- Concatenation of composable walk homotopy classes. -/
def comp {u v w : V} :
    WalkHomotopyClass X u v → WalkHomotopyClass X v w → WalkHomotopyClass X u w :=
  Quotient.lift₂ (fun p q ↦ mk (p.append q)) fun _ _ _ _ hp hq ↦
    Quotient.sound (hp.append hq)

/-- Reversal of a walk homotopy class. -/
def inv {u v : V} : WalkHomotopyClass X u v → WalkHomotopyClass X v u :=
  lift (fun p ↦ mk p.reverse) fun _ _ h ↦ Quotient.sound h.reverse

@[simp]
theorem comp_mk {u v w : V} (p : X.Walk u v) (q : X.Walk v w) :
    comp (mk p) (mk q) = mk (p.append q) := by
  rfl

@[simp]
theorem mk_cons {u v w : V} (hab : X.Adj u v) (p : X.Walk v w) :
    mk (.cons hab p) = comp (ofAdj hab) (mk p) := by
  rfl

@[simp]
theorem inv_mk {u v : V} (p : X.Walk u v) : inv (mk p) = mk p.reverse := by
  rfl

@[simp]
theorem id_comp {u v : V} (x : WalkHomotopyClass X u v) : comp (id u) x = x := by
  induction x using ind with
  | hmk p => exact congr_arg mk (Walk.nil_append p)

@[simp]
theorem comp_id {u v : V} (x : WalkHomotopyClass X u v) : comp x (id v) = x := by
  induction x using ind with
  | hmk p => exact congr_arg mk (Walk.append_nil p)

theorem comp_assoc {u v w z : V} (x : WalkHomotopyClass X u v) (y : WalkHomotopyClass X v w)
    (t : WalkHomotopyClass X w z) : comp (comp x y) t = comp x (comp y t) := by
  induction x, y using ind₂ with
  | hmk p q =>
    induction t using ind with
    | hmk r => exact congr_arg mk (Walk.append_assoc p q r).symm

@[simp]
theorem comp_inv {u v : V} (x : WalkHomotopyClass X u v) : comp x (inv x) = id u := by
  induction x using ind with
  | hmk p => exact Quotient.sound (WalkHomotopic.append_reverse p)

@[simp]
theorem inv_comp {u v : V} (x : WalkHomotopyClass X u v) : comp (inv x) x = id v := by
  induction x using ind with
  | hmk p => exact Quotient.sound (WalkHomotopic.reverse_append p)

/-- Transport a `WalkHomotopyClass` along endpoint equalities. -/
def cast {u u' v v' : V} (hu : u = u') (hv : v = v') (x : WalkHomotopyClass X u v) :
    WalkHomotopyClass X u' v' :=
  hu ▸ hv ▸ x

@[simp]
theorem cast_rfl {u v : V} (x : WalkHomotopyClass X u v) : x.cast rfl rfl = x := by
  rfl

theorem cast_heq {u u' v v' : V} (hu : u = u') (hv : v = v') (x : WalkHomotopyClass X u v) :
    HEq (x.cast hu hv) x := by
  subst hu hv; rfl

theorem mk_copy_heq {u u' v v' : V} (p : X.Walk u v) (hu : u = u') (hv : v = v') :
    HEq (mk (p.copy hu hv)) (mk p) := by
  subst hu hv; rfl

theorem comp_heq {u₁ u₂ v₁ v₂ w₁ w₂ : V} (hu : u₁ = u₂) (hv : v₁ = v₂) (hw : w₁ = w₂)
    {x₁ : WalkHomotopyClass X u₁ v₁} {x₂ : WalkHomotopyClass X u₂ v₂}
    {y₁ : WalkHomotopyClass X v₁ w₁} {y₂ : WalkHomotopyClass X v₂ w₂}
    (hx : HEq x₁ x₂) (hy : HEq y₁ y₂) :
    HEq (comp x₁ y₁) (comp x₂ y₂) := by
  subst hu hv hw
  cases hx; cases hy
  rfl

/-- Predicate that a walk homotopy class is represented by walks of even length. -/
def EvenLength {u v : V} : WalkHomotopyClass X u v → Prop :=
  lift (fun p ↦ Even p.length) fun _ _ h ↦ propext h.even_length_iff

@[simp]
theorem evenLength_mk {u v : V} (p : X.Walk u v) : EvenLength (mk p) ↔ Even p.length := by
  rfl

@[simp]
theorem evenLength_id (u : V) : EvenLength (id (X := X) u) := by
  rw [id_def, evenLength_mk]
  exact ⟨0, rfl⟩

end WalkHomotopyClass

/-- The **discrete fundamental group** `π₁(X, v₀)` of a simple graph `X` at base vertex `v₀`:
closed walks based at `v₀` modulo `WalkHomotopic`, with multiplication given by walk concatenation
`[W₁] * [W₂] = [W₁.append W₂]`. -/
abbrev DiscreteFundamentalGroup (v₀ : V) : Type u :=
  WalkHomotopyClass X v₀ v₀

namespace DiscreteFundamentalGroup

variable {X}

/-- Homotopy class `[p]` in `DiscreteFundamentalGroup X v₀` of a closed walk `p : X.Walk v₀ v₀`. -/
def mk {v₀ : V} (p : X.Walk v₀ v₀) : DiscreteFundamentalGroup X v₀ :=
  WalkHomotopyClass.mk p

theorem mk_def {v₀ : V} (p : X.Walk v₀ v₀) : mk p = WalkHomotopyClass.mk p := by
  rfl

@[simp]
theorem mk_eq_mk {v₀ : V} {p q : X.Walk v₀ v₀} :
    mk p = mk q ↔ WalkHomotopic X p q :=
  WalkHomotopyClass.mk_eq_mk

@[elab_as_elim]
theorem ind {v₀ : V} {motive : DiscreteFundamentalGroup X v₀ → Prop}
    (hmk : ∀ p : X.Walk v₀ v₀, motive (mk p)) (g : DiscreteFundamentalGroup X v₀) : motive g :=
  WalkHomotopyClass.ind hmk g

/-- Group structure on `DiscreteFundamentalGroup X v₀`. -/
instance instGroup {v₀ : V} : Group (DiscreteFundamentalGroup X v₀) where
  mul := WalkHomotopyClass.comp
  mul_assoc := WalkHomotopyClass.comp_assoc
  one := WalkHomotopyClass.id v₀
  one_mul := WalkHomotopyClass.id_comp
  mul_one := WalkHomotopyClass.comp_id
  inv := WalkHomotopyClass.inv
  inv_mul_cancel := WalkHomotopyClass.inv_comp

theorem mul_def {v₀ : V} (a b : DiscreteFundamentalGroup X v₀) :
    a * b = WalkHomotopyClass.comp a b := by
  rfl

theorem one_def {v₀ : V} : (1 : DiscreteFundamentalGroup X v₀) = WalkHomotopyClass.id v₀ := by
  rfl

theorem inv_def {v₀ : V} (a : DiscreteFundamentalGroup X v₀) :
    a⁻¹ = WalkHomotopyClass.inv a := by
  rfl

@[simp]
theorem mk_nil {v₀ : V} : mk (.nil : X.Walk v₀ v₀) = 1 := by
  rfl

@[simp]
theorem mk_append {v₀ : V} (p q : X.Walk v₀ v₀) : mk (p.append q) = mk p * mk q := by
  rfl

@[simp]
theorem mk_reverse {v₀ : V} (p : X.Walk v₀ v₀) : mk p.reverse = (mk p)⁻¹ := by
  rfl

theorem mk_eq_one_iff {v₀ : V} {p : X.Walk v₀ v₀} :
    mk p = 1 ↔ IsNullHomotopic X p := by
  rw [one_def, WalkHomotopyClass.id_def, mk_def, WalkHomotopyClass.mk_eq_mk, isNullHomotopic_iff]

end DiscreteFundamentalGroup

/-- Functorial pushforward `f_* : π₁(X, v₀) →* π₁(Y, f v₀)` of discrete fundamental groups along a
graph homomorphism `f : X →g Y`. -/
def discreteFundamentalGroupMap {W : Type v} {X : SimpleGraph V} {Y : SimpleGraph W}
    (f : X →g Y) (v₀ : V) :
    DiscreteFundamentalGroup X v₀ →* DiscreteFundamentalGroup Y (f v₀) where
  toFun := WalkHomotopyClass.lift (fun p ↦ DiscreteFundamentalGroup.mk (p.map f))
    fun _ _ h ↦ DiscreteFundamentalGroup.mk_eq_mk.mpr (h.map f)
  map_one' := by
    rw [DiscreteFundamentalGroup.one_def, WalkHomotopyClass.id_def, WalkHomotopyClass.lift_mk]
    rfl
  map_mul' a b := by
    induction a using DiscreteFundamentalGroup.ind with
    | hmk p =>
      induction b using DiscreteFundamentalGroup.ind with
      | hmk q =>
        rw [← DiscreteFundamentalGroup.mk_append]
        simp only [DiscreteFundamentalGroup.mk_def, WalkHomotopyClass.lift_mk]
        rw [Walk.map_append, ← WalkHomotopyClass.comp_mk, ← DiscreteFundamentalGroup.mul_def]

@[simp]
theorem discreteFundamentalGroupMap_mk {W : Type v} {X : SimpleGraph V} {Y : SimpleGraph W}
    (f : X →g Y) {v₀ : V} (p : X.Walk v₀ v₀) :
    discreteFundamentalGroupMap f v₀ (DiscreteFundamentalGroup.mk p) =
      DiscreteFundamentalGroup.mk (p.map f) := by
  rfl

/-- A graph isomorphism `e : X ≃g Y` induces a group isomorphism
`π₁(X, v₀) ≃* π₁(Y, e v₀)`. -/
def discreteFundamentalGroupIsoMulEquiv {W : Type v} {X : SimpleGraph V} {Y : SimpleGraph W}
    (e : X ≃g Y) (v₀ : V) :
    DiscreteFundamentalGroup X v₀ ≃* DiscreteFundamentalGroup Y (e v₀) where
  toFun := discreteFundamentalGroupMap e.toHom v₀
  invFun h := (discreteFundamentalGroupMap e.symm.toHom (e v₀) h).cast
    (e.symm_apply_apply v₀) (e.symm_apply_apply v₀)
  left_inv g := by
    induction g using DiscreteFundamentalGroup.ind with
    | hmk p =>
      dsimp only
      rw [discreteFundamentalGroupMap_mk, discreteFundamentalGroupMap_mk]
      apply eq_of_heq
      refine (WalkHomotopyClass.cast_heq _ _ _).trans ?_
      have hheq : ∀ {a b : V} (w : X.Walk a b),
          HEq (WalkHomotopyClass.mk ((w.map e.toHom).map e.symm.toHom))
            (WalkHomotopyClass.mk w) := by
        intro a b w
        induction w with
        | @nil u =>
          have hu : e.symm.toHom (e.toHom u) = u := e.symm_apply_apply u
          change HEq (WalkHomotopyClass.mk (.nil : X.Walk (e.symm.toHom (e.toHom u)) _))
            (WalkHomotopyClass.mk (.nil : X.Walk u u))
          rw [hu]
        | @cons a b c hab w' ih =>
          simp only [Walk.map_cons, WalkHomotopyClass.mk_cons]
          have ha : e.symm.toHom (e.toHom a) = a := e.symm_apply_apply a
          have hb : e.symm.toHom (e.toHom b) = b := e.symm_apply_apply b
          have hc : e.symm.toHom (e.toHom c) = c := e.symm_apply_apply c
          refine WalkHomotopyClass.comp_heq ha hb hc ?_ ih
          have hgen : ∀ (a' b' : V) (ha' : a' = a) (hb' : b' = b) (h' : X.Adj a' b'),
              HEq (WalkHomotopyClass.ofAdj h') (WalkHomotopyClass.ofAdj hab) := by
            intro a' b' ha' hb' h'
            subst ha' hb'
            rfl
          exact hgen _ _ ha hb _
      exact hheq p
  right_inv h := by
    induction h using DiscreteFundamentalGroup.ind with
    | hmk q =>
      have hcast_map : ∀ (x : DiscreteFundamentalGroup X (e.symm (e v₀))),
          discreteFundamentalGroupMap e.toHom v₀
            (x.cast (e.symm_apply_apply v₀) (e.symm_apply_apply v₀)) =
          (discreteFundamentalGroupMap e.toHom (e.symm (e v₀)) x).cast
            (by change e (e.symm (e v₀)) = e v₀; rw [e.apply_symm_apply])
            (by change e (e.symm (e v₀)) = e v₀; rw [e.apply_symm_apply]) := by
        intro x
        apply eq_of_heq
        refine (HEq.trans ?_ (WalkHomotopyClass.cast_heq _ _ _).symm)
        have hgen : ∀ (z : V) (hz : z = v₀) (y : DiscreteFundamentalGroup X z),
            HEq (discreteFundamentalGroupMap e.toHom v₀ (y.cast hz hz))
              (discreteFundamentalGroupMap e.toHom z y) := by
          intro z hz y
          subst hz
          rfl
        exact hgen _ (e.symm_apply_apply v₀) x
      dsimp only
      rw [hcast_map, discreteFundamentalGroupMap_mk, discreteFundamentalGroupMap_mk]
      apply eq_of_heq
      refine (WalkHomotopyClass.cast_heq _ _ _).trans ?_
      have hheq : ∀ {a b : W} (w : Y.Walk a b),
          HEq (WalkHomotopyClass.mk ((w.map e.symm.toHom).map e.toHom))
            (WalkHomotopyClass.mk w) := by
        intro a b w
        induction w with
        | @nil u =>
          have hu : e.toHom (e.symm.toHom u) = u := e.apply_symm_apply u
          change HEq (WalkHomotopyClass.mk (.nil : Y.Walk (e.toHom (e.symm.toHom u)) _))
            (WalkHomotopyClass.mk (.nil : Y.Walk u u))
          rw [hu]
        | @cons a b c hab w' ih =>
          simp only [Walk.map_cons, WalkHomotopyClass.mk_cons]
          have ha : e.toHom (e.symm.toHom a) = a := e.apply_symm_apply a
          have hb : e.toHom (e.symm.toHom b) = b := e.apply_symm_apply b
          have hc : e.toHom (e.symm.toHom c) = c := e.apply_symm_apply c
          refine WalkHomotopyClass.comp_heq ha hb hc ?_ ih
          have hgen : ∀ (a' b' : W) (ha' : a' = a) (hb' : b' = b) (h' : Y.Adj a' b'),
              HEq (WalkHomotopyClass.ofAdj h') (WalkHomotopyClass.ofAdj hab) := by
            intro a' b' ha' hb' h'
            subst ha' hb'
            rfl
          exact hgen _ _ ha hb _
      exact hheq q
  map_mul' := (discreteFundamentalGroupMap e.toHom v₀).map_mul'

/-- The **even discrete fundamental group** `π₁^EVEN(X, v₀)`, the subgroup of
`DiscreteFundamentalGroup X v₀` consisting of classes represented by closed walks of even length. -/
def evenDiscreteFundamentalGroup (v₀ : V) : Subgroup (DiscreteFundamentalGroup X v₀) where
  carrier := {g | WalkHomotopyClass.EvenLength g}
  mul_mem' {a b} := by
    induction a using DiscreteFundamentalGroup.ind with
    | hmk p =>
      induction b using DiscreteFundamentalGroup.ind with
      | hmk q =>
        intro hp hq
        rw [← DiscreteFundamentalGroup.mk_append]
        simp only [Set.mem_ofPred_eq, DiscreteFundamentalGroup.mk_def,
          WalkHomotopyClass.evenLength_mk, Walk.length_append] at hp hq ⊢
        exact hp.add hq
  one_mem' := by
    rw [DiscreteFundamentalGroup.one_def]
    exact WalkHomotopyClass.evenLength_id v₀
  inv_mem' {a} := by
    induction a using DiscreteFundamentalGroup.ind with
    | hmk p =>
      intro hp
      rw [← DiscreteFundamentalGroup.mk_reverse]
      simp only [Set.mem_ofPred_eq, DiscreteFundamentalGroup.mk_def,
        WalkHomotopyClass.evenLength_mk, Walk.length_reverse] at hp ⊢
      exact hp

@[simp]
theorem mem_evenDiscreteFundamentalGroup_mk {v₀ : V} (p : X.Walk v₀ v₀) :
    DiscreteFundamentalGroup.mk p ∈ evenDiscreteFundamentalGroup X v₀ ↔ Even p.length := by
  change WalkHomotopyClass.EvenLength (WalkHomotopyClass.mk p) ↔ Even p.length
  exact WalkHomotopyClass.evenLength_mk p

/-- Change-of-basepoint isomorphism `π₁(X, v₀) ≃* π₁(X, v₁)` induced by conjugation along a walk
homotopy class `γ` from `v₀` to `v₁`. -/
def discreteFundamentalGroupBasepointMulEquiv {v₀ v₁ : V} (γ : WalkHomotopyClass X v₀ v₁) :
    DiscreteFundamentalGroup X v₀ ≃* DiscreteFundamentalGroup X v₁ where
  toFun g := WalkHomotopyClass.comp (WalkHomotopyClass.inv γ) (WalkHomotopyClass.comp g γ)
  invFun h := WalkHomotopyClass.comp γ (WalkHomotopyClass.comp h (WalkHomotopyClass.inv γ))
  left_inv g := by
    dsimp only
    rw [WalkHomotopyClass.comp_assoc γ.inv (g.comp γ) γ.inv,
      WalkHomotopyClass.comp_assoc g γ γ.inv,
      WalkHomotopyClass.comp_inv, WalkHomotopyClass.comp_id,
      ← WalkHomotopyClass.comp_assoc γ γ.inv g,
      WalkHomotopyClass.comp_inv, WalkHomotopyClass.id_comp]
  right_inv h := by
    dsimp only
    rw [WalkHomotopyClass.comp_assoc γ (h.comp γ.inv) γ,
      WalkHomotopyClass.comp_assoc h γ.inv γ,
      WalkHomotopyClass.inv_comp, WalkHomotopyClass.comp_id,
      ← WalkHomotopyClass.comp_assoc γ.inv γ h,
      WalkHomotopyClass.inv_comp, WalkHomotopyClass.id_comp]
  map_mul' g₁ g₂ := by
    rw [DiscreteFundamentalGroup.mul_def, DiscreteFundamentalGroup.mul_def]
    simp only [WalkHomotopyClass.comp_assoc]
    rw [← WalkHomotopyClass.comp_assoc γ γ.inv (g₂.comp γ),
      WalkHomotopyClass.comp_inv, WalkHomotopyClass.id_comp]

/-- On a connected graph `X`, `DiscreteFundamentalGroup X v₀` is independent of the base vertex up
to group isomorphism. -/
def discreteFundamentalGroupConnectedMulEquiv (hconn : X.Connected) (v₀ v₁ : V) :
    DiscreteFundamentalGroup X v₀ ≃* DiscreteFundamentalGroup X v₁ :=
  discreteFundamentalGroupBasepointMulEquiv X (WalkHomotopyClass.mk (hconn v₀ v₁).some)

/-- On a connected graph `X`, `evenDiscreteFundamentalGroup X v₀` is also independent of the base
vertex up to group isomorphism. -/
def evenDiscreteFundamentalGroupConnectedMulEquiv (hconn : X.Connected) (v₀ v₁ : V) :
    evenDiscreteFundamentalGroup X v₀ ≃* evenDiscreteFundamentalGroup X v₁ := by
  let w := (hconn v₀ v₁).some
  let γ := WalkHomotopyClass.mk w
  let e := discreteFundamentalGroupBasepointMulEquiv X γ
  refine
    { toFun := fun g ↦ ⟨e g.1, ?_⟩
      invFun := fun h ↦ ⟨e.symm h.1, ?_⟩
      left_inv := fun g ↦ Subtype.ext (e.left_inv g.1)
      right_inv := fun h ↦ Subtype.ext (e.right_inv h.1)
      map_mul' := fun g₁ g₂ ↦ Subtype.ext (e.map_mul' g₁.1 g₂.1) }
  · rcases g with ⟨g_val, hg⟩
    induction g_val using DiscreteFundamentalGroup.ind with
    | hmk p =>
      have hp : Even p.length := (mem_evenDiscreteFundamentalGroup_mk X p).mp hg
      change WalkHomotopyClass.EvenLength
        (WalkHomotopyClass.comp (WalkHomotopyClass.inv (WalkHomotopyClass.mk w))
          (WalkHomotopyClass.comp (WalkHomotopyClass.mk p) (WalkHomotopyClass.mk w)))
      rw [WalkHomotopyClass.inv_mk, WalkHomotopyClass.comp_mk, WalkHomotopyClass.comp_mk,
        WalkHomotopyClass.evenLength_mk, Walk.length_append, Walk.length_append,
        Walk.length_reverse]
      obtain ⟨k, hk⟩ := hp
      exact ⟨w.length + k, by omega⟩
  · rcases h with ⟨h_val, hh⟩
    induction h_val using DiscreteFundamentalGroup.ind with
    | hmk q =>
      have hq : Even q.length := (mem_evenDiscreteFundamentalGroup_mk X q).mp hh
      change WalkHomotopyClass.EvenLength
        (WalkHomotopyClass.comp (WalkHomotopyClass.mk w)
          (WalkHomotopyClass.comp (WalkHomotopyClass.mk q)
            (WalkHomotopyClass.inv (WalkHomotopyClass.mk w))))
      rw [WalkHomotopyClass.inv_mk, WalkHomotopyClass.comp_mk, WalkHomotopyClass.comp_mk,
        WalkHomotopyClass.evenLength_mk, Walk.length_append, Walk.length_append,
        Walk.length_reverse]
      obtain ⟨k, hk⟩ := hq
      exact ⟨w.length + k, by omega⟩

private def evenWalkToEdgePathClass {X : SimpleGraph V} (hdom : ∀ v : V, ∃ u : V, X.Adj u v) :
    ∀ {u v : V} (p : X.Walk u v), Even p.length →
      (X.neighborhoodComplex hdom).EdgePathClass u v
  | _, _, .nil, _ => .id _
  | _, _, .cons _ .nil, hp => absurd hp (by simp)
  | _, _, .cons h₁ (.cons h₂ p'), hp =>
    have hp' : Even p'.length := by
      simp only [Walk.length_cons] at hp
      obtain ⟨k, hk⟩ := hp
      exact ⟨k - 1, by omega⟩
    .comp (.ofEdge ((X.isEdge_neighborhoodComplex_iff hdom).mpr ⟨_, h₁.symm, h₂⟩))
      (evenWalkToEdgePathClass hdom p' hp')

private theorem evenWalkToEdgePathClass_append {X : SimpleGraph V}
    (hdom : ∀ v : V, ∃ u : V, X.Adj u v) :
    ∀ {u v w : V} (p : X.Walk u v) (q : X.Walk v w) (hp : Even p.length) (hq : Even q.length),
      evenWalkToEdgePathClass hdom (p.append q) (by rw [Walk.length_append]; exact hp.add hq) =
        .comp (evenWalkToEdgePathClass hdom p hp) (evenWalkToEdgePathClass hdom q hq)
  | _, _, _, .nil, _, _, _ => (AbstractSimplicialComplex.EdgePathClass.id_comp _).symm
  | _, _, _, .cons _ .nil, _, hp, _ => absurd hp (by simp)
  | _, _, _, .cons h₁ (.cons h₂ p'), q, hp, hq => by
    have hp' : Even p'.length := by
      simp only [Walk.length_cons] at hp
      obtain ⟨k, hk⟩ := hp
      exact ⟨k - 1, by omega⟩
    simp only [Walk.cons_append, evenWalkToEdgePathClass,
      evenWalkToEdgePathClass_append hdom p' q hp' hq,
      AbstractSimplicialComplex.EdgePathClass.comp_assoc]

private theorem evenWalkToEdgePathClass_step_pair {X : SimpleGraph V}
    (hdom : ∀ v : V, ∃ u : V, X.Adj u v) :
    ∀ {u v : V} {p q : X.Walk u v}, WalkHomotopyStep X p q →
      (∀ (hp : Even p.length) (hq : Even q.length),
        evenWalkToEdgePathClass hdom p hp = evenWalkToEdgePathClass hdom q hq) ∧
      (∀ {a : V} (ha : X.Adj a u) (hp : Even (Walk.cons ha p).length)
        (hq : Even (Walk.cons ha q).length),
        evenWalkToEdgePathClass hdom (.cons ha p) hp =
          evenWalkToEdgePathClass hdom (.cons ha q) hq) := by
  intro u v p q hstep
  induction hstep with
  | @sub a b b' c v hab hbc hab' hb'c r =>
    refine ⟨fun _ _ ↦ rfl, fun {a₀} ha₀ hp _ ↦ ?_⟩
    cases r with
    | nil =>
      simp only [Walk.length_cons, Walk.length_nil] at hp
      exfalso; obtain ⟨k, hk⟩ := hp; omega
    | @cons _ d _ hcd r' =>
      simp only [evenWalkToEdgePathClass, ← AbstractSimplicialComplex.EdgePathClass.comp_assoc]
      congr 1
      have h_ab : (X.neighborhoodComplex hdom).IsEdge a₀ b :=
        (X.isEdge_neighborhoodComplex_iff hdom).mpr ⟨a, ha₀.symm, hab⟩
      have h_ab' : (X.neighborhoodComplex hdom).IsEdge a₀ b' :=
        (X.isEdge_neighborhoodComplex_iff hdom).mpr ⟨a, ha₀.symm, hab'⟩
      have h_bb' : (X.neighborhoodComplex hdom).IsEdge b b' :=
        (X.isEdge_neighborhoodComplex_iff hdom).mpr ⟨a, hab, hab'⟩
      have h_bd : (X.neighborhoodComplex hdom).IsEdge b d :=
        (X.isEdge_neighborhoodComplex_iff hdom).mpr ⟨c, hbc.symm, hcd⟩
      have h_b'd : (X.neighborhoodComplex hdom).IsEdge b' d :=
        (X.isEdge_neighborhoodComplex_iff hdom).mpr ⟨c, hb'c.symm, hcd⟩
      have ht1 : (X.neighborhoodComplex hdom).IsTriangle a₀ b b' :=
        (X.isTriangle_neighborhoodComplex_iff hdom).mpr ⟨a, ha₀.symm, hab, hab'⟩
      have ht2 : (X.neighborhoodComplex hdom).IsTriangle b b' d :=
        (X.isTriangle_neighborhoodComplex_iff hdom).mpr ⟨c, hbc.symm, hb'c.symm, hcd⟩
      rw [← AbstractSimplicialComplex.EdgePathClass.ofEdge_comp_ofEdge h_bb' h_b'd h_bd ht2,
        ← AbstractSimplicialComplex.EdgePathClass.comp_assoc,
        AbstractSimplicialComplex.EdgePathClass.ofEdge_comp_ofEdge h_ab h_bb' h_ab' ht1]
  | @ins a w v haw r =>
    refine ⟨fun _ _ ↦ ?_, fun {a₀} ha₀ hp _ ↦ ?_⟩
    · simp only [evenWalkToEdgePathClass, AbstractSimplicialComplex.EdgePathClass.ofEdge_self,
        AbstractSimplicialComplex.EdgePathClass.id_comp]
    · cases r with
      | nil =>
        simp only [Walk.length_cons, Walk.length_nil] at hp
        exfalso; obtain ⟨k, hk⟩ := hp; omega
      | @cons _ b _ hab r' =>
        simp only [evenWalkToEdgePathClass, ← AbstractSimplicialComplex.EdgePathClass.comp_assoc]
        congr 1
        have h_aw : (X.neighborhoodComplex hdom).IsEdge a₀ w :=
          (X.isEdge_neighborhoodComplex_iff hdom).mpr ⟨a, ha₀.symm, haw⟩
        have h_wb : (X.neighborhoodComplex hdom).IsEdge w b :=
          (X.isEdge_neighborhoodComplex_iff hdom).mpr ⟨a, haw, hab⟩
        have h_ab : (X.neighborhoodComplex hdom).IsEdge a₀ b :=
          (X.isEdge_neighborhoodComplex_iff hdom).mpr ⟨a, ha₀.symm, hab⟩
        have ht : (X.neighborhoodComplex hdom).IsTriangle a₀ w b :=
          (X.isTriangle_neighborhoodComplex_iff hdom).mpr ⟨a, ha₀.symm, haw, hab⟩
        exact (AbstractSimplicialComplex.EdgePathClass.ofEdge_comp_ofEdge h_aw h_wb h_ab ht).symm
  | @del a w v haw r =>
    refine ⟨fun _ _ ↦ ?_, fun {a₀} ha₀ _ hq ↦ ?_⟩
    · simp only [evenWalkToEdgePathClass, AbstractSimplicialComplex.EdgePathClass.ofEdge_self,
        AbstractSimplicialComplex.EdgePathClass.id_comp]
    · cases r with
      | nil =>
        simp only [Walk.length_cons, Walk.length_nil] at hq
        exfalso; obtain ⟨k, hk⟩ := hq; omega
      | @cons _ b _ hab r' =>
        simp only [evenWalkToEdgePathClass, ← AbstractSimplicialComplex.EdgePathClass.comp_assoc]
        congr 1
        have h_aw : (X.neighborhoodComplex hdom).IsEdge a₀ w :=
          (X.isEdge_neighborhoodComplex_iff hdom).mpr ⟨a, ha₀.symm, haw⟩
        have h_wb : (X.neighborhoodComplex hdom).IsEdge w b :=
          (X.isEdge_neighborhoodComplex_iff hdom).mpr ⟨a, haw, hab⟩
        have h_ab : (X.neighborhoodComplex hdom).IsEdge a₀ b :=
          (X.isEdge_neighborhoodComplex_iff hdom).mpr ⟨a, ha₀.symm, hab⟩
        have ht : (X.neighborhoodComplex hdom).IsTriangle a₀ w b :=
          (X.isTriangle_neighborhoodComplex_iff hdom).mpr ⟨a, ha₀.symm, haw, hab⟩
        exact AbstractSimplicialComplex.EdgePathClass.ofEdge_comp_ofEdge h_aw h_wb h_ab ht
  | @cons_left a b v hab p' q' _ ih =>
    refine ⟨fun hp hq ↦ ih.2 hab hp hq, fun {a₀} ha₀ hp hq ↦ ?_⟩
    have hp' : Even p'.length := by
      simp only [Walk.length_cons] at hp
      obtain ⟨k, hk⟩ := hp
      exact ⟨k - 1, by omega⟩
    have hq' : Even q'.length := by
      simp only [Walk.length_cons] at hq
      obtain ⟨k, hk⟩ := hq
      exact ⟨k - 1, by omega⟩
    simp only [evenWalkToEdgePathClass, ih.1 hp' hq']

private theorem evenWalkToEdgePathClass_homotopic {X : SimpleGraph V}
    (hdom : ∀ v : V, ∃ u : V, X.Adj u v) {u v : V} {p q : X.Walk u v}
    (h : WalkHomotopic X p q) (hp : Even p.length) (hq : Even q.length) :
    evenWalkToEdgePathClass hdom p hp = evenWalkToEdgePathClass hdom q hq := by
  rw [walkHomotopic_iff] at h
  induction h with
  | refl => rfl
  | @tail r t hr hstep ih =>
    have hr_ev : Even r.length := (WalkHomotopic.even_length_iff hr).mp hp
    exact (ih hr_ev).trans ((evenWalkToEdgePathClass_step_pair hdom hstep).1 hr_ev hq)

private def edgeToEvenWalkClass {X : SimpleGraph V} (hdom : ∀ v : V, ∃ u : V, X.Adj u v)
    {a b : V} (h : (X.neighborhoodComplex hdom).IsEdge a b) : WalkHomotopyClass X a b :=
  let hu := ((X.isEdge_neighborhoodComplex_iff hdom).mp h).choose_spec
  WalkHomotopyClass.mk (.cons hu.1.symm (.cons hu.2 .nil))

private theorem edgeToEvenWalkClass_eq_of_common_neighbor {X : SimpleGraph V}
    (hdom : ∀ v : V, ∃ u : V, X.Adj u v) {a b w : V}
    (h : (X.neighborhoodComplex hdom).IsEdge a b) (hwa : X.Adj w a) (hwb : X.Adj w b) :
    edgeToEvenWalkClass hdom h = WalkHomotopyClass.mk (.cons hwa.symm (.cons hwb .nil)) := by
  let hu := ((X.isEdge_neighborhoodComplex_iff hdom).mp h).choose_spec
  exact WalkHomotopyClass.mk_eq_mk.mpr
    (WalkHomotopic.single (.sub hu.1.symm hu.2 hwa.symm hwb .nil))

private def edgePathToWalkClass {X : SimpleGraph V} (hdom : ∀ v : V, ∃ u : V, X.Adj u v) :
    ∀ {u v : V}, (X.neighborhoodComplex hdom).EdgePath u v → WalkHomotopyClass X u v
  | _, _, .nil => .id _
  | _, _, .cons h p => .comp (edgeToEvenWalkClass hdom h) (edgePathToWalkClass hdom p)

private theorem edgePathToWalkClass_append {X : SimpleGraph V}
    (hdom : ∀ v : V, ∃ u : V, X.Adj u v) :
    ∀ {u v w : V} (p : (X.neighborhoodComplex hdom).EdgePath u v)
      (q : (X.neighborhoodComplex hdom).EdgePath v w),
      edgePathToWalkClass hdom (p.append q) =
        .comp (edgePathToWalkClass hdom p) (edgePathToWalkClass hdom q)
  | _, _, _, .nil, _ => by simp [edgePathToWalkClass]
  | _, _, _, .cons h p, q => by
    simp only [AbstractSimplicialComplex.EdgePath.cons_append, edgePathToWalkClass,
      edgePathToWalkClass_append hdom p q, WalkHomotopyClass.comp_assoc]

private theorem edgePathToWalkClass_evenLength {X : SimpleGraph V}
    (hdom : ∀ v : V, ∃ u : V, X.Adj u v) :
    ∀ {u v : V} (p : (X.neighborhoodComplex hdom).EdgePath u v),
      WalkHomotopyClass.EvenLength (edgePathToWalkClass hdom p)
  | _, _, .nil => WalkHomotopyClass.evenLength_id _
  | _, _, .cons _ p => by
    have ih := edgePathToWalkClass_evenLength hdom p
    dsimp only [edgePathToWalkClass, edgeToEvenWalkClass]
    induction ep_cl : edgePathToWalkClass hdom p using WalkHomotopyClass.ind with
    | hmk q =>
      rw [ep_cl, WalkHomotopyClass.evenLength_mk] at ih
      rw [WalkHomotopyClass.comp_mk, WalkHomotopyClass.evenLength_mk, Walk.length_append]
      exact Even.add ⟨1, rfl⟩ ih

private theorem edgePathToWalkClass_step {X : SimpleGraph V}
    (hdom : ∀ v : V, ∃ u : V, X.Adj u v) {u v : V}
    {p q : (X.neighborhoodComplex hdom).EdgePath u v}
    (h : (X.neighborhoodComplex hdom).EdgePathStep p q) :
    edgePathToWalkClass hdom p = edgePathToWalkClass hdom q := by
  cases h with
  | loop_del pre ha suf =>
    obtain ⟨w, hwa, _⟩ := (X.isEdge_neighborhoodComplex_iff hdom).mp ha
    rw [edgePathToWalkClass_append, edgePathToWalkClass_append, edgePathToWalkClass,
      edgeToEvenWalkClass_eq_of_common_neighbor hdom ha hwa hwa]
    have hdel : WalkHomotopyClass.mk (.cons hwa.symm (.cons hwa .nil)) = WalkHomotopyClass.id _ :=
      WalkHomotopyClass.mk_eq_mk.mpr (WalkHomotopic.single (.del hwa.symm .nil))
    rw [hdel, WalkHomotopyClass.id_comp]
  | loop_ins pre ha suf =>
    obtain ⟨w, hwa, _⟩ := (X.isEdge_neighborhoodComplex_iff hdom).mp ha
    rw [edgePathToWalkClass_append, edgePathToWalkClass_append, edgePathToWalkClass,
      edgeToEvenWalkClass_eq_of_common_neighbor hdom ha hwa hwa]
    have hdel : WalkHomotopyClass.mk (.cons hwa.symm (.cons hwa .nil)) = WalkHomotopyClass.id _ :=
      WalkHomotopyClass.mk_eq_mk.mpr (WalkHomotopic.single (.del hwa.symm .nil))
    rw [hdel, WalkHomotopyClass.id_comp]
  | triangle_contract pre hab hbc hac htri suf =>
    obtain ⟨w, hwa, hwb, hwc⟩ := (X.isTriangle_neighborhoodComplex_iff hdom).mp htri
    rw [edgePathToWalkClass_append, edgePathToWalkClass_append]
    congr 1
    simp only [edgePathToWalkClass, ← WalkHomotopyClass.comp_assoc]
    congr 1
    rw [edgeToEvenWalkClass_eq_of_common_neighbor hdom hab hwa hwb,
      edgeToEvenWalkClass_eq_of_common_neighbor hdom hbc hwb hwc,
      edgeToEvenWalkClass_eq_of_common_neighbor hdom hac hwa hwc,
      WalkHomotopyClass.comp_mk]
    exact WalkHomotopyClass.mk_eq_mk.mpr
      (WalkHomotopic.single (.cons_left hwa.symm (.del hwb (.cons hwc .nil))))
  | triangle_expand pre hab hbc hac htri suf =>
    obtain ⟨w, hwa, hwb, hwc⟩ := (X.isTriangle_neighborhoodComplex_iff hdom).mp htri
    rw [edgePathToWalkClass_append, edgePathToWalkClass_append]
    congr 1
    simp only [edgePathToWalkClass, ← WalkHomotopyClass.comp_assoc]
    congr 1
    rw [edgeToEvenWalkClass_eq_of_common_neighbor hdom hab hwa hwb,
      edgeToEvenWalkClass_eq_of_common_neighbor hdom hbc hwb hwc,
      edgeToEvenWalkClass_eq_of_common_neighbor hdom hac hwa hwc,
      WalkHomotopyClass.comp_mk]
    exact WalkHomotopyClass.mk_eq_mk.mpr
      (WalkHomotopic.single (.cons_left hwa.symm (.ins hwb (.cons hwc .nil))))

private theorem edgePathToWalkClass_homotopic {X : SimpleGraph V}
    (hdom : ∀ v : V, ∃ u : V, X.Adj u v) {u v : V}
    {p q : (X.neighborhoodComplex hdom).EdgePath u v}
    (h : (X.neighborhoodComplex hdom).EdgePathHomotopic p q) :
    edgePathToWalkClass hdom p = edgePathToWalkClass hdom q := by
  rw [AbstractSimplicialComplex.edgePathHomotopic_iff] at h
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (edgePathToWalkClass_step hdom hstep)

private def liftEdgePathClassToWalkClass {X : SimpleGraph V}
    (hdom : ∀ v : V, ∃ u : V, X.Adj u v) {u v : V} :
    (X.neighborhoodComplex hdom).EdgePathClass u v → WalkHomotopyClass X u v :=
  AbstractSimplicialComplex.EdgePathClass.lift (edgePathToWalkClass hdom)
    fun _ _ h ↦ edgePathToWalkClass_homotopic hdom h

private theorem liftEdgePathClassToWalkClass_id {X : SimpleGraph V}
    (hdom : ∀ v : V, ∃ u : V, X.Adj u v) (u : V) :
    liftEdgePathClassToWalkClass hdom (.id u) = WalkHomotopyClass.id u := by
  rw [liftEdgePathClassToWalkClass, AbstractSimplicialComplex.EdgePathClass.id_def,
    AbstractSimplicialComplex.EdgePathClass.lift_mk]
  rfl

private theorem liftEdgePathClassToWalkClass_ofEdge {X : SimpleGraph V}
    (hdom : ∀ v : V, ∃ u : V, X.Adj u v) {a b : V}
    (h : (X.neighborhoodComplex hdom).IsEdge a b) :
    liftEdgePathClassToWalkClass hdom (.ofEdge h) = edgeToEvenWalkClass hdom h := by
  rw [liftEdgePathClassToWalkClass, AbstractSimplicialComplex.EdgePathClass.ofEdge_def,
    AbstractSimplicialComplex.EdgePathClass.lift_mk,
    AbstractSimplicialComplex.EdgePath.single_def]
  simp [edgePathToWalkClass]

private theorem liftEdgePathClassToWalkClass_comp {X : SimpleGraph V}
    (hdom : ∀ v : V, ∃ u : V, X.Adj u v) {u v w : V}
    (x : (X.neighborhoodComplex hdom).EdgePathClass u v)
    (y : (X.neighborhoodComplex hdom).EdgePathClass v w) :
    liftEdgePathClassToWalkClass hdom (.comp x y) =
      .comp (liftEdgePathClassToWalkClass hdom x) (liftEdgePathClassToWalkClass hdom y) := by
  induction x, y using AbstractSimplicialComplex.EdgePathClass.ind₂ with
  | hmk p q =>
    simp [liftEdgePathClassToWalkClass, edgePathToWalkClass_append]

private theorem lift_evenWalkToEdgePathClass {X : SimpleGraph V}
    (hdom : ∀ v : V, ∃ u : V, X.Adj u v) :
    ∀ {u v : V} (w : X.Walk u v) (hw : Even w.length),
      liftEdgePathClassToWalkClass hdom (evenWalkToEdgePathClass hdom w hw) =
        WalkHomotopyClass.mk w
  | _, _, .nil, _ => liftEdgePathClassToWalkClass_id hdom _
  | _, _, .cons _ .nil, hw => absurd hw (by simp)
  | _, _, .cons h₁ (.cons h₂ w₂), hw => by
    have hw₂ : Even w₂.length := by
      simp only [Walk.length_cons] at hw
      obtain ⟨k, hk⟩ := hw
      exact ⟨k - 1, by omega⟩
    rw [evenWalkToEdgePathClass, liftEdgePathClassToWalkClass_comp,
      liftEdgePathClassToWalkClass_ofEdge,
      edgeToEvenWalkClass_eq_of_common_neighbor hdom _ h₁.symm h₂,
      lift_evenWalkToEdgePathClass hdom w₂ hw₂, WalkHomotopyClass.comp_mk]
    rfl

private def walkClassToEdgePathGroupAux {X : SimpleGraph V}
    (hdom : ∀ v : V, ∃ u : V, X.Adj u v) (v₀ : V) :
    DiscreteFundamentalGroup X v₀ → (X.neighborhoodComplex hdom).EdgePathGroup v₀ :=
  WalkHomotopyClass.lift
    (fun p ↦ if hp : Even p.length then evenWalkToEdgePathClass hdom p hp else .id v₀)
    (fun p q hpq ↦ by
      have hpq_iff := hpq.even_length_iff
      by_cases hp : Even p.length
      · have hq : Even q.length := hpq_iff.mp hp
        simp only [hp, hq, ↓reduceDIte]
        exact evenWalkToEdgePathClass_homotopic hdom hpq hp hq
      · have hq : ¬ Even q.length := fun hq ↦ hp (hpq_iff.mpr hq)
        simp only [hp, hq, ↓reduceDIte])

/-- Combinatorial group isomorphism between `evenDiscreteFundamentalGroup X v₀` and the edge-path
group `(X.neighborhoodComplex hdom).EdgePathGroup v₀` whenever every vertex of `X` has a neighbor.
-/
def evenDiscreteFundamentalGroupMulEquivEdgePathGroup
    (hdom : ∀ v : V, ∃ u : V, X.Adj u v) (v₀ : V) :
    evenDiscreteFundamentalGroup X v₀ ≃* (X.neighborhoodComplex hdom).EdgePathGroup v₀ where
  toFun g := walkClassToEdgePathGroupAux hdom v₀ g.1
  invFun e :=
    ⟨liftEdgePathClassToWalkClass hdom e, by
      induction e using AbstractSimplicialComplex.EdgePathClass.ind with
      | hmk ep =>
        change WalkHomotopyClass.EvenLength
          (liftEdgePathClassToWalkClass hdom (AbstractSimplicialComplex.EdgePathClass.mk ep))
        rw [liftEdgePathClassToWalkClass, AbstractSimplicialComplex.EdgePathClass.lift_mk]
        exact edgePathToWalkClass_evenLength hdom ep⟩
  left_inv g := by
    rcases g with ⟨g_val, hg_ev⟩
    apply Subtype.ext
    induction g_val using DiscreteFundamentalGroup.ind with
    | hmk p =>
      have hp : Even p.length := (mem_evenDiscreteFundamentalGroup_mk X p).mp hg_ev
      dsimp only [walkClassToEdgePathGroupAux]
      rw [DiscreteFundamentalGroup.mk_def, WalkHomotopyClass.lift_mk]
      simp only [hp, ↓reduceDIte]
      exact lift_evenWalkToEdgePathClass hdom p hp
  right_inv e := by
    induction e using AbstractSimplicialComplex.EdgePathClass.ind with
    | hmk ep =>
      have hgen : ∀ {u v : V} (r : (X.neighborhoodComplex hdom).EdgePath u v)
          (w : X.Walk u v) (hw : Even w.length),
          WalkHomotopyClass.mk w = edgePathToWalkClass hdom r →
          evenWalkToEdgePathClass hdom w hw = AbstractSimplicialComplex.EdgePathClass.mk r := by
        intro u v r
        induction r with
        | nil =>
          intro w hw hmk
          have hhom : WalkHomotopic X w .nil := WalkHomotopyClass.mk_eq_mk.mp hmk
          rw [evenWalkToEdgePathClass_homotopic hdom hhom hw ⟨0, rfl⟩]
          simp only [evenWalkToEdgePathClass]
          exact AbstractSimplicialComplex.EdgePathClass.id_def _
        | @cons a b c hab r' ih =>
          intro w hw hmk
          let hu := ((X.isEdge_neighborhoodComplex_iff hdom).mp hab).choose_spec
          let stepW : X.Walk a b := .cons hu.1.symm (.cons hu.2 .nil)
          induction rcl : edgePathToWalkClass hdom r' using WalkHomotopyClass.ind with
          | hmk w' =>
            have hw' : Even w'.length := by
              have hev := edgePathToWalkClass_evenLength hdom r'
              rw [rcl, WalkHomotopyClass.evenLength_mk] at hev
              exact hev
            have hcomp : WalkHomotopyClass.mk w = WalkHomotopyClass.mk (stepW.append w') := by
              rw [hmk, edgePathToWalkClass, rcl]
              rfl
            have hhom : WalkHomotopic X w (stepW.append w') :=
              WalkHomotopyClass.mk_eq_mk.mp hcomp
            have hsum_ev : Even (stepW.append w').length := by
              rw [Walk.length_append]
              exact Even.add ⟨1, rfl⟩ hw'
            rw [evenWalkToEdgePathClass_homotopic hdom hhom hw hsum_ev,
              evenWalkToEdgePathClass_append hdom stepW w' ⟨1, rfl⟩ hw',
              ih w' hw' rcl.symm, AbstractSimplicialComplex.EdgePathClass.mk_cons]
            congr 1
            simp only [stepW, evenWalkToEdgePathClass,
              AbstractSimplicialComplex.EdgePathClass.comp_id]
      dsimp only [walkClassToEdgePathGroupAux, liftEdgePathClassToWalkClass]
      rw [AbstractSimplicialComplex.EdgePathClass.lift_mk]
      induction wcl : edgePathToWalkClass hdom ep using WalkHomotopyClass.ind with
      | hmk w =>
        have hw : Even w.length := by
          have hev := edgePathToWalkClass_evenLength hdom ep
          rw [wcl, WalkHomotopyClass.evenLength_mk] at hev
          exact hev
        rw [WalkHomotopyClass.lift_mk]
        simp only [hw, ↓reduceDIte]
        exact hgen ep w hw wcl.symm
  map_mul' g₁ g₂ := by
    rcases g₁ with ⟨g₁_val, hg₁⟩
    rcases g₂ with ⟨g₂_val, hg₂⟩
    induction g₁_val using DiscreteFundamentalGroup.ind with
    | hmk p₁ =>
      induction g₂_val using DiscreteFundamentalGroup.ind with
      | hmk p₂ =>
        have hp₁ : Even p₁.length := (mem_evenDiscreteFundamentalGroup_mk X p₁).mp hg₁
        have hp₂ : Even p₂.length := (mem_evenDiscreteFundamentalGroup_mk X p₂).mp hg₂
        have hp₁₂ : Even (p₁.append p₂).length := by
          rw [Walk.length_append]; exact hp₁.add hp₂
        rw [AbstractSimplicialComplex.EdgePathGroup.mul_def]
        dsimp only [Subgroup.coe_mul, walkClassToEdgePathGroupAux]
        rw [← DiscreteFundamentalGroup.mk_append]
        simp only [DiscreteFundamentalGroup.mk_def, WalkHomotopyClass.lift_mk,
          hp₁, hp₂, hp₁₂, ↓reduceDIte]
        exact evenWalkToEdgePathClass_append hdom p₁ p₂ hp₁ hp₂

/-- For any connected non-bipartite simple graph `X` and base vertex `v₀`, the even discrete
fundamental group `evenDiscreteFundamentalGroup X v₀` is isomorphic to the topological fundamental
group `FundamentalGroup X.NeighborhoodRealization ...` of the neighborhood complex realization. -/
def evenDiscreteFundamentalGroupMulEquivFundamentalGroup
    (hconn : X.Connected) (hnb : ¬ X.IsBipartite) (v₀ : V) :
    evenDiscreteFundamentalGroup X v₀ ≃*
      FundamentalGroup X.NeighborhoodRealization
        (X.neighborhoodVertex (X.exists_adj_of_connected_not_isBipartite hconn hnb) v₀) :=
  let hdom := X.exists_adj_of_connected_not_isBipartite hconn hnb
  (evenDiscreteFundamentalGroupMulEquivEdgePathGroup X hdom v₀).trans
    (X.neighborhoodEdgePathGroupMulEquivFundamentalGroup hdom v₀)

end DiscretePi1

end Papers.arxiv_2410_11028
