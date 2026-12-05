module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Epstein, "Hypercubes,
   $n$-groupoids, and mixtures", arXiv:2409.10730, https://arxiv.org/abs/2409.10730. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10730.OneJetGroupoid
public import Papers.arxiv_2409_10730.CoarseDoubleAndCore
public import Mathlib.CategoryTheory.Groupoid.Subgroupoid
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Walks, Circuits, 2-Face Commutativity, and Conservative $n$-Skeletons

This module formalizes paths, circuits, edge/walk weights, 2-face commutativity, and the
equivalence between conservativity (vanishing of total circuit weights) and 2-face commutativity
for objective $n$-skeletons built from wide subgroupoids of an ambient groupoid (including the
1-jet groupoid $\Pi^1(\mathcal{B}) \rightrightarrows \mathcal{B}$ and chart representations in
$GL(3, \mathbb{R})$) from Marcelo Epstein, *Hypercubes, $n$-groupoids, and mixtures*
(`arXiv:2409.10730`), proved under standard Lean axioms.

## Main declarations

- **Wide subgroupoid family bridge**:
  - `Papers.arxiv_2409_10730.wideToGroupoid`, `Papers.arxiv_2409_10730.wideFamilyGroupoid`:
    induced `CategoryTheory.Groupoid` structures on an ambient groupoid `G` from a family of wide
    subgroupoids.
- **Paths, step weights, walk weights, and 2-face commutativity**:
  - `Papers.arxiv_2409_10730.directedEdgeWeight`, `Papers.arxiv_2409_10730.stepWeight`,
    `Papers.arxiv_2409_10730.walkWeight`: oriented and unoriented step weights and composite
    walk weights in `G` along walks in `SimpleGraph.hypercubeGraph n`.
  - `Papers.arxiv_2409_10730.IsConservative`, `Papers.arxiv_2409_10730.TwoFaceCommutes`,
    `Papers.arxiv_2409_10730.AllTwoFacesCommute`,
    `Papers.arxiv_2409_10730.twoFaceCycle`: conservativity of objective $n$-skeletons,
    2-face commutativity, and 4-cycle boundary walks.
- **Inductive proof and characterization of conservative skeletons**:
  - `Papers.arxiv_2409_10730.allTwoFacesCommute_tildeAlpha`,
    `Papers.arxiv_2409_10730.allTwoFacesCommute_tildeBeta`,
    `Papers.arxiv_2409_10730.walkWeight_liftFacetWalk_false`,
    `Papers.arxiv_2409_10730.walkWeight_liftFacetWalk_true`,
    `Papers.arxiv_2409_10730.walkWeight_of_mem_facet`: facet containment reduction.
  - `Papers.arxiv_2409_10730.bridgeCount`,
    `Papers.arxiv_2409_10730.odd_bridgeCount_iff_coord_ne`,
    `Papers.arxiv_2409_10730.even_bridgeCount_of_circuit`,
    `Papers.arxiv_2409_10730.stepWeight_comp_symm`: $X_I$-bridge traversal parity and
    same-edge cancellation.
  - `Papers.arxiv_2409_10730.bridgeStep`,
    `Papers.arxiv_2409_10730.bridgeStep_comp_liftFacetWalk_true`,
    `Papers.arxiv_2409_10730.toLowerFacet_conj_walkWeight`: parallel-facet path sliding along
    2-faces.
  - `Papers.arxiv_2409_10730.isConservative_iff_allTwoFacesCommute`,
    `Papers.arxiv_2409_10730.oneJet_isConservative_iff_allTwoFacesCommute`,
    `Papers.arxiv_2409_10730.walkChartMatrix`,
    `Papers.arxiv_2409_10730.forall_circuit_walkChartMatrix_eq_one_iff_allTwoFacesCommute`:
    equivalence of conservativity and 2-face commutativity at general `G`, on `OneJetObj I B`, and
    in $GL(3, \mathbb{R})$ charts.

## Source correspondence

Anchored to `main.tex` (`arXiv:2409.10730`, Section 4, lines
389–442, Theorem 4.1 and `\label{fig:proof}`).

## Formalization Notes

None.
-/

public section

open CategoryTheory
open scoped ContDiff Manifold

namespace Papers.arxiv_2409_10730

universe v u

section WideSubgroupoids

/-- The `CategoryTheory.Groupoid` structure on `G` induced by a wide subgroupoid `S`. -/
@[instance_reducible, expose]
def wideToGroupoid {G : Type u} [Groupoid.{v, u} G] (S : Subgroupoid G) (hS : S.IsWide) :
    Groupoid.{v, u} G where
  Hom X Y := {f : X ⟶ Y // f ∈ S.arrows X Y}
  id X := ⟨𝟙 X, hS.id_mem X⟩
  comp f g := ⟨f.1 ≫ g.1, S.mul f.2 g.2⟩
  inv f := ⟨Groupoid.inv f.1, S.inv f.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)
  inv_comp f := Subtype.ext (Groupoid.inv_comp f.1)
  comp_inv f := Subtype.ext (Groupoid.comp_inv f.1)

/-- The family of groupoids on `G` induced by a family of wide subgroupoids `Z`. -/
abbrev wideFamilyGroupoid {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    (Z : Fin n → Subgroupoid G) (hWide : ∀ I : Fin n, (Z I).IsWide) :
    Fin n → Groupoid.{v, u} G :=
  fun I ↦ wideToGroupoid (Z I) (hWide I)

@[simp]
theorem wideFamilyGroupoid_zId_val {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    (Z : Fin n → Subgroupoid G) (hWide : ∀ I : Fin n, (Z I).IsWide) (I : Fin n) (x : G) :
    Subtype.val (zId (wideFamilyGroupoid Z hWide) I x) = 𝟙 x := by
  rw [zId_def]; rfl

@[simp]
theorem wideFamilyGroupoid_zComp_val {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    (Z : Fin n → Subgroupoid G) (hWide : ∀ I : Fin n, (Z I).IsWide) (I : Fin n)
    {x y z : G} (f : zHom (wideFamilyGroupoid Z hWide) I x y)
    (g : zHom (wideFamilyGroupoid Z hWide) I y z) :
    Subtype.val (zComp (wideFamilyGroupoid Z hWide) I f g) =
      Subtype.val f ≫ Subtype.val g := by
  rw [zComp_def]; rfl

@[simp]
theorem wideFamilyGroupoid_zInv_val {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    (Z : Fin n → Subgroupoid G) (hWide : ∀ I : Fin n, (Z I).IsWide) (I : Fin n)
    {x y : G} (f : zHom (wideFamilyGroupoid Z hWide) I x y) :
    Subtype.val (zInv (wideFamilyGroupoid Z hWide) I f) =
      Groupoid.inv (Subtype.val f) := by
  rw [zInv_def]; rfl

@[simp]
theorem wideFamilyGroupoid_zEqToHom_val {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    (Z : Fin n → Subgroupoid G) (hWide : ∀ I : Fin n, (Z I).IsWide) (I : Fin n)
    {x y : G} (h : x = y) :
    Subtype.val (zEqToHom (wideFamilyGroupoid Z hWide) I h) = eqToHom h := by
  subst h; rw [zEqToHom_def]; rfl

/-- Transports the underlying ambient morphism of a `wideFamilyGroupoid` arrow across endpoint
equalities and `HEq`. -/
theorem wideFamilyGroupoid_val_eq_of_heq {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide} {I : Fin n}
    {x₁ x₂ y₁ y₂ : G} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {f : zHom (wideFamilyGroupoid Z hWide) I x₁ y₁}
    {g : zHom (wideFamilyGroupoid Z hWide) I x₂ y₂} (hfg : HEq f g) :
    eqToHom hx.symm ≫ Subtype.val f ≫ eqToHom hy = Subtype.val g := by
  subst hx hy; cases hfg; simp

private lemma zHom_heq_val_eq {G : Type u} [Groupoid.{v, u} G]
    (S₁ S₂ : Subgroupoid G) {x₁ x₂ y₁ y₂ : G} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {f : { e : x₁ ⟶ y₁ // e ∈ S₁.arrows x₁ y₁ }}
    {g : { e : x₂ ⟶ y₂ // e ∈ S₂.arrows x₂ y₂ }}
    (hS : S₁ = S₂) (hfg : HEq f g) :
    Subtype.val f = eqToHom hx ≫ Subtype.val g ≫ eqToHom hy.symm := by
  subst hx hy hS; cases hfg; simp

/-- Transports the underlying ambient morphism across equal wide subgroupoids, endpoint equalities,
and `HEq`. -/
theorem zHom_lhs_eq_of_heq {G : Type u} [Groupoid.{v, u} G] {n₁ n₂ : ℕ}
    {Z₁ : Fin n₁ → Subgroupoid G} (hW₁ : ∀ I, (Z₁ I).IsWide)
    {Z₂ : Fin n₂ → Subgroupoid G} (hW₂ : ∀ I, (Z₂ I).IsWide)
    {I₁ : Fin n₁} {I₂ : Fin n₂}
    {x₁ x₂ y₁ y₂ : G} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {f : zHom (wideFamilyGroupoid Z₁ hW₁) I₁ x₁ y₁}
    {g : zHom (wideFamilyGroupoid Z₂ hW₂) I₂ x₂ y₂}
    (hZ : Z₁ I₁ = Z₂ I₂) (hfg : HEq f g) :
    Subtype.val f = eqToHom hx ≫ Subtype.val g ≫ eqToHom hy.symm :=
  zHom_heq_val_eq (Z₁ I₁) (Z₂ I₂) hx hy hZ hfg

end WideSubgroupoids

section WalkWeights

private theorem hypercubeAdj_iff_adjFrom_or_symm {n : ℕ} {u v : Fin n → Bool} :
    (SimpleGraph.hypercubeGraph n).Adj u v ↔ AdjFrom u v ∨ AdjFrom v u :=
  vertexAdj_iff.symm.trans vertexAdj_iff_adjFrom_or_symm

/-- Weight in the ambient groupoid `G` of an oriented edge `AdjFrom u v` in $S_n$. -/
noncomputable def directedEdgeWeight {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide))
    {u v : Fin n → Bool} (h : AdjFrom u v) : s.vertex u ⟶ s.vertex v :=
  let I : Fin n := Classical.choose (adjFrom_iff.mp h)
  let hI : AdjFromAt I u v := Classical.choose_spec (adjFrom_iff.mp h)
  let huv := adjFromAt_iff_eq_update.mp hI
  Subtype.val (s.edge I u huv.1) ≫ eqToHom (congrArg s.vertex huv.2.symm)

/-- Explicit formula for `directedEdgeWeight` when the coordinate direction `I` is known. -/
theorem directedEdgeWeight_eq_of_adjFromAt {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide))
    {I : Fin n} {u v : Fin n → Bool} (h : AdjFrom u v) (hI : AdjFromAt I u v) :
    directedEdgeWeight s h =
      Subtype.val (s.edge I u (adjFromAt_iff_eq_update.mp hI).1) ≫
        eqToHom (congrArg s.vertex (adjFromAt_iff_eq_update.mp hI).2.symm) := by
  dsimp only [directedEdgeWeight]
  have hspec : AdjFromAt (Classical.choose (adjFrom_iff.mp h)) u v :=
    Classical.choose_spec (adjFrom_iff.mp h)
  have hEq : Classical.choose (adjFrom_iff.mp h) = I := adjFromAt_unique hspec hI
  subst hEq
  rfl

@[simp]
theorem directedEdgeWeight_update {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide))
    {I : Fin n} {u : Fin n → Bool} (hu : u I = false)
    (h : AdjFrom u (Function.update u I true)) :
    directedEdgeWeight s h = Subtype.val (s.edge I u hu) := by
  rw [directedEdgeWeight_eq_of_adjFromAt s h (adjFromAt_update hu), eqToHom_refl, Category.comp_id]

/-- Weight in `G` of an undirected step `hAdj` in `SimpleGraph.hypercubeGraph n`, taking the edge
arrow along its orientation and its groupoid inverse against orientation. -/
noncomputable def stepWeight {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide))
    {u v : Fin n → Bool} (hAdj : (SimpleGraph.hypercubeGraph n).Adj u v) :
    s.vertex u ⟶ s.vertex v :=
  if h : AdjFrom u v then
    directedEdgeWeight s h
  else
    Groupoid.inv
      (directedEdgeWeight s ((hypercubeAdj_iff_adjFrom_or_symm.mp hAdj).resolve_left h))

@[simp]
theorem stepWeight_of_adjFrom {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide))
    {u v : Fin n → Bool} (hAdj : (SimpleGraph.hypercubeGraph n).Adj u v) (h : AdjFrom u v) :
    stepWeight s hAdj = directedEdgeWeight s h :=
  dite_eq_left h

@[simp]
theorem stepWeight_of_adjFrom_symm {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide))
    {u v : Fin n → Bool} (hAdj : (SimpleGraph.hypercubeGraph n).Adj u v) (h : AdjFrom v u) :
    stepWeight s hAdj = Groupoid.inv (directedEdgeWeight s h) :=
  dite_eq_right (adjFrom_asymm h)

private lemma groupoid_inv_inv {C : Type u} [Groupoid.{v, u} C] {x y : C} (f : x ⟶ y) :
    Groupoid.inv (Groupoid.inv f) = f := by
  simp only [Groupoid.inv_eq_inv, IsIso.inv_inv]

private lemma groupoid_inv_comp {C : Type u} [Groupoid.{v, u} C] {x y z : C}
    (f : x ⟶ y) (g : y ⟶ z) :
    Groupoid.inv (f ≫ g) = Groupoid.inv g ≫ Groupoid.inv f := by
  simp only [Groupoid.inv_eq_inv, IsIso.inv_comp]

private lemma groupoid_inv_id {C : Type u} [Groupoid.{v, u} C] (x : C) :
    Groupoid.inv (𝟙 x) = 𝟙 x := by
  simp only [Groupoid.inv_eq_inv, IsIso.inv_id]

private lemma stepWeight_congr {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide))
    {u u' v v' : Fin n → Bool} (hu : u = u') (hv : v = v')
    (hAdj : (SimpleGraph.hypercubeGraph n).Adj u v)
    (hAdj' : (SimpleGraph.hypercubeGraph n).Adj u' v') :
    stepWeight s hAdj =
      eqToHom (congrArg s.vertex hu) ≫ stepWeight s hAdj' ≫
        eqToHom (congrArg s.vertex hv.symm) := by
  subst hu hv; simp

/-- Reversing an edge inverts its step weight in `G`. -/
theorem stepWeight_symm {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide))
    {u v : Fin n → Bool} (hAdj : (SimpleGraph.hypercubeGraph n).Adj u v) :
    stepWeight s hAdj.symm = Groupoid.inv (stepWeight s hAdj) := by
  rcases hypercubeAdj_iff_adjFrom_or_symm.mp hAdj with h | h
  · rw [stepWeight_of_adjFrom s hAdj h, stepWeight_of_adjFrom_symm s hAdj.symm h]
  · rw [stepWeight_of_adjFrom_symm s hAdj h, stepWeight_of_adjFrom s hAdj.symm h, groupoid_inv_inv]

/-- Traversing an edge forward and immediately backward contributes the identity morphism. -/
@[simp]
theorem stepWeight_comp_symm {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide))
    {u v : Fin n → Bool} (hAdj : (SimpleGraph.hypercubeGraph n).Adj u v) :
    stepWeight s hAdj ≫ stepWeight s hAdj.symm = 𝟙 (s.vertex u) := by
  rw [stepWeight_symm s hAdj, Groupoid.comp_inv]

/-- Total weight in `G` of a walk `p : (SimpleGraph.hypercubeGraph n).Walk u v` in $S_n$. -/
noncomputable def walkWeight {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)) :
    ∀ {u v : Fin n → Bool}, (SimpleGraph.hypercubeGraph n).Walk u v → (s.vertex u ⟶ s.vertex v)
  | u, _, .nil => 𝟙 (s.vertex u)
  | _, _, .cons hAdj q => stepWeight s hAdj ≫ walkWeight s q

@[simp]
theorem walkWeight_nil {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)) (u : Fin n → Bool) :
    walkWeight s (@SimpleGraph.Walk.nil _ _ u) = 𝟙 (s.vertex u) := by rfl

@[simp]
theorem walkWeight_cons {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)) {u v w : Fin n → Bool}
    (hAdj : (SimpleGraph.hypercubeGraph n).Adj u v) (q : (SimpleGraph.hypercubeGraph n).Walk v w) :
    walkWeight s (.cons hAdj q) = stepWeight s hAdj ≫ walkWeight s q := by rfl

@[simp]
theorem walkWeight_append {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)) {u v w : Fin n → Bool}
    (p : (SimpleGraph.hypercubeGraph n).Walk u v) (q : (SimpleGraph.hypercubeGraph n).Walk v w) :
    walkWeight s (p.append q) = walkWeight s p ≫ walkWeight s q := by
  induction p with
  | nil => simp
  | cons hAdj p ih => simp [ih, Category.assoc]

@[simp]
theorem walkWeight_reverse {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)) {u v : Fin n → Bool}
    (p : (SimpleGraph.hypercubeGraph n).Walk u v) :
    walkWeight s p.reverse = Groupoid.inv (walkWeight s p) := by
  induction p with
  | nil => simp
  | cons hAdj q ih =>
    simp [ih]

end WalkWeights

section TwoFaceCommutativity

/-- Conservativity of an objective $n$-skeleton: every circuit in $S_n$ has total weight equal to
the identity arrow at its base vertex. -/
def IsConservative {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)) : Prop :=
  ∀ (u : Fin n → Bool) (p : (SimpleGraph.hypercubeGraph n).Walk u u),
    walkWeight s p = 𝟙 (s.vertex u)

/-- Definitional expansion of `IsConservative`. -/
theorem isConservative_def {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)) :
    IsConservative s =
      (∀ (u : Fin n → Bool) (p : (SimpleGraph.hypercubeGraph n).Walk u u),
        walkWeight s p = 𝟙 (s.vertex u)) := by rfl

/-- Commutativity of the `(I, J)` 2-face (`I ≠ J`) rooted at `x₀` (`x₀ I = false`, `x₀ J = false`).
-/
def TwoFaceCommutes {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide))
    {I J : Fin n} (hIJ : I ≠ J) (x₀ : Fin n → Bool)
    (hxI : x₀ I = false) (hxJ : x₀ J = false) : Prop :=
  (s.edge I x₀ hxI).1 ≫
      (s.edge J (Function.update x₀ I true)
        (by rw [Function.update_of_ne hIJ.symm]; exact hxJ)).1 =
    (s.edge J x₀ hxJ).1 ≫
      (s.edge I (Function.update x₀ J true)
        (by rw [Function.update_of_ne hIJ]; exact hxI)).1 ≫
      eqToHom (congrArg s.vertex (Function.update_comm hIJ.symm true true x₀))

/-- Definitional expansion of `TwoFaceCommutes`. -/
theorem twoFaceCommutes_def {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide))
    {I J : Fin n} (hIJ : I ≠ J) (x₀ : Fin n → Bool)
    (hxI : x₀ I = false) (hxJ : x₀ J = false) :
    TwoFaceCommutes s hIJ x₀ hxI hxJ =
      ((s.edge I x₀ hxI).1 ≫
          (s.edge J (Function.update x₀ I true)
            (by rw [Function.update_of_ne hIJ.symm]; exact hxJ)).1 =
        (s.edge J x₀ hxJ).1 ≫
          (s.edge I (Function.update x₀ J true)
            (by rw [Function.update_of_ne hIJ]; exact hxI)).1 ≫
          eqToHom (congrArg s.vertex (Function.update_comm hIJ.symm true true x₀))) := by
  rfl

/-- Every 2-face of the objective $n$-skeleton `s` commutes. -/
def AllTwoFacesCommute {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)) : Prop :=
  ∀ (I J : Fin n) (hIJ : I ≠ J) (x₀ : Fin n → Bool)
    (hxI : x₀ I = false) (hxJ : x₀ J = false),
    TwoFaceCommutes s hIJ x₀ hxI hxJ

/-- Definitional expansion of `AllTwoFacesCommute`. -/
theorem allTwoFacesCommute_def {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)) :
    AllTwoFacesCommute s =
      (∀ (I J : Fin n) (hIJ : I ≠ J) (x₀ : Fin n → Bool)
        (hxI : x₀ I = false) (hxJ : x₀ J = false),
        TwoFaceCommutes s hIJ x₀ hxI hxJ) := by rfl

/-- The 4-cycle walk around an `(I, J)` 2-face (`I ≠ J`) rooted at `x₀`. -/
def twoFaceCycle {n : ℕ} {I J : Fin n} (hIJ : I ≠ J) (x₀ : Fin n → Bool)
    (hxI : x₀ I = false) (hxJ : x₀ J = false) :
    (SimpleGraph.hypercubeGraph n).Walk x₀ x₀ :=
  let xI := Function.update x₀ I true
  let xJ := Function.update x₀ J true
  let xIJ := Function.update xI J true
  have hxIJ_eq : Function.update xJ I true = xIJ := Function.update_comm hIJ.symm true true x₀
  have hxI_J : xI J = false := by simpa [xI, hIJ.symm] using hxJ
  have hxJ_I : xJ I = false := by simpa [xJ, hIJ] using hxI
  have h1 : (SimpleGraph.hypercubeGraph n).Adj x₀ xI :=
    hypercubeAdj_iff_adjFrom_or_symm.mpr (Or.inl (adjFrom_iff.mpr ⟨I, adjFromAt_update hxI⟩))
  have h2 : (SimpleGraph.hypercubeGraph n).Adj xI xIJ :=
    hypercubeAdj_iff_adjFrom_or_symm.mpr (Or.inl (adjFrom_iff.mpr ⟨J, adjFromAt_update hxI_J⟩))
  have h3 : (SimpleGraph.hypercubeGraph n).Adj xIJ xJ :=
    hypercubeAdj_iff_adjFrom_or_symm.mpr
      (Or.inr (adjFrom_iff.mpr ⟨I, adjFromAt_iff_eq_update.mpr ⟨hxJ_I, hxIJ_eq.symm⟩⟩))
  have h4 : (SimpleGraph.hypercubeGraph n).Adj xJ x₀ :=
    hypercubeAdj_iff_adjFrom_or_symm.mpr (Or.inr (adjFrom_iff.mpr ⟨J, adjFromAt_update hxJ⟩))
  .cons h1 (.cons h2 (.cons h3 (.cons h4 .nil)))

/-- Any conservative objective $n$-skeleton has commutative 2-faces. -/
theorem allTwoFacesCommute_of_isConservative {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide}
    {s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)} (hs : IsConservative s) :
    AllTwoFacesCommute s := by
  intro I J hIJ x₀ hxI hxJ
  have hxIJ_eq : Function.update (Function.update x₀ J true) I true =
      Function.update (Function.update x₀ I true) J true :=
    Function.update_comm hIJ.symm true true x₀
  have hxI_J : Function.update x₀ I true J = false := by
    rw [Function.update_of_ne hIJ.symm]; exact hxJ
  have hxJ_I : Function.update x₀ J true I = false := by
    rw [Function.update_of_ne hIJ]; exact hxI
  have h1 : AdjFrom x₀ (Function.update x₀ I true) :=
    adjFrom_iff.mpr ⟨I, adjFromAt_update hxI⟩
  have h2 : AdjFrom (Function.update x₀ I true)
      (Function.update (Function.update x₀ I true) J true) :=
    adjFrom_iff.mpr ⟨J, adjFromAt_update hxI_J⟩
  have h3 : AdjFrom (Function.update x₀ J true)
      (Function.update (Function.update x₀ I true) J true) :=
    adjFrom_iff.mpr ⟨I, adjFromAt_iff_eq_update.mpr ⟨hxJ_I, hxIJ_eq.symm⟩⟩
  have h4 : AdjFrom x₀ (Function.update x₀ J true) :=
    adjFrom_iff.mpr ⟨J, adjFromAt_update hxJ⟩
  have hc := hs x₀ (twoFaceCycle hIJ x₀ hxI hxJ)
  dsimp only [twoFaceCycle] at hc
  rw [walkWeight_cons, walkWeight_cons, walkWeight_cons, walkWeight_cons, walkWeight_nil,
    stepWeight_of_adjFrom _ _ h1, stepWeight_of_adjFrom _ _ h2,
    stepWeight_of_adjFrom_symm _ _ h3, stepWeight_of_adjFrom_symm _ _ h4,
    directedEdgeWeight_update s hxI h1,
    directedEdgeWeight_update s hxI_J h2,
    directedEdgeWeight_eq_of_adjFromAt s h3
      (adjFromAt_iff_eq_update.mpr ⟨hxJ_I, hxIJ_eq.symm⟩),
    directedEdgeWeight_update s hxJ h4] at hc
  have hc' := (hc =≫ (s.edge J x₀ hxJ).1) =≫
    ((s.edge I (Function.update x₀ J true) hxJ_I).1 ≫
      eqToHom (congrArg s.vertex hxIJ_eq))
  simp only [Groupoid.inv_eq_inv, IsIso.inv_comp, inv_eqToHom, Category.assoc,
    IsIso.inv_hom_id_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    Category.id_comp] at hc'
  exact hc'

end TwoFaceCommutativity

section FacetParityAndSliding

/-- Facet subgroupoid family excluding coordinate `I : Fin (n + 1)`. -/
abbrev facetSubgroupoids {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    (Z : Fin (n + 1) → Subgroupoid G) (I : Fin (n + 1)) : Fin n → Subgroupoid G :=
  Z ∘ I.succAbove

/-- Wide witness for `facetSubgroupoids Z I`. -/
theorem facetSubgroupoids_isWide {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} (hWide : ∀ K : Fin (n + 1), (Z K).IsWide)
    (I : Fin (n + 1)) (k : Fin n) : (facetSubgroupoids Z I k).IsWide :=
  hWide (I.succAbove k)

private lemma insertCoord_update_succAbove_eq {n : ℕ} (I : Fin (n + 1)) (b : Bool)
    (u : Fin n → Bool) (j : Fin n) (c : Bool) :
    insertCoord I b (Function.update u j c) =
      Function.update (insertCoord I b u) (I.succAbove j) c := by
  ext m
  rcases Fin.eq_self_or_eq_succAbove I m with rfl | ⟨r, rfl⟩
  · simp
  · by_cases hrj : r = j
    · subst hrj; simp
    · simp [Fin.succAbove_right_injective.ne hrj, hrj]

private theorem tildeAlpha_edge_val_eq {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} {hWide : ∀ K : Fin (n + 1), (Z K).IsWide}
    (I : Fin (n + 1)) (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide))
    (k : Fin n) (u : Fin n → Bool) (hu : u k = false) :
    ((tildeAlpha I s).edge k u hu).1 =
      eqToHom (tildeAlpha_vertex I s u) ≫
        (s.edge (I.succAbove k) (insertCoord I false u) (by simpa using hu)).1 ≫
        eqToHom (congrArg s.vertex (insertCoord_update_succAbove_eq I false u k true).symm) ≫
        eqToHom (tildeAlpha_vertex I s (Function.update u k true)).symm := by
  have h1 := zHom_lhs_eq_of_heq (facetSubgroupoids_isWide hWide I) hWide (tildeAlpha_vertex I s u)
    ((tildeAlpha_vertex I s (Function.update u k true)).trans
      (congrArg s.vertex (insertCoord_update_succAbove_eq I false u k true)))
    rfl (tildeAlpha_edge_heq I s k u hu)
  rw [h1]
  simp

private theorem tildeBeta_edge_val_eq {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} {hWide : ∀ K : Fin (n + 1), (Z K).IsWide}
    (I : Fin (n + 1)) (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide))
    (k : Fin n) (u : Fin n → Bool) (hu : u k = false) :
    ((tildeBeta I s).edge k u hu).1 =
      eqToHom (tildeBeta_vertex I s u) ≫
        (s.edge (I.succAbove k) (insertCoord I true u) (by simpa using hu)).1 ≫
        eqToHom (congrArg s.vertex (insertCoord_update_succAbove_eq I true u k true).symm) ≫
        eqToHom (tildeBeta_vertex I s (Function.update u k true)).symm := by
  have h1 := zHom_lhs_eq_of_heq (facetSubgroupoids_isWide hWide I) hWide (tildeBeta_vertex I s u)
    ((tildeBeta_vertex I s (Function.update u k true)).trans
      (congrArg s.vertex (insertCoord_update_succAbove_eq I true u k true)))
    rfl (tildeBeta_edge_heq I s k u hu)
  rw [h1]
  simp

/-- The lower source facet `tildeAlpha I s` preserves 2-face commutativity. -/
theorem allTwoFacesCommute_tildeAlpha {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} {hWide : ∀ K : Fin (n + 1), (Z K).IsWide}
    (I : Fin (n + 1)) {s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)}
    (hs : AllTwoFacesCommute s) :
    AllTwoFacesCommute (hWide := facetSubgroupoids_isWide hWide I) (tildeAlpha I s) := by
  intro j k hjk u₀ huj huk
  have hIjk : I.succAbove j ≠ I.succAbove k := Fin.succAbove_right_injective.ne hjk
  have hxI_j : (insertCoord I false u₀) (I.succAbove j) = false := by simpa using huj
  have hxI_k : (insertCoord I false u₀) (I.succAbove k) = false := by simpa using huk
  have h2f := hs (I.succAbove j) (I.succAbove k) hIjk (insertCoord I false u₀) hxI_j hxI_k
  dsimp only [TwoFaceCommutes]
  rw [tildeAlpha_edge_val_eq I s j u₀ huj,
    tildeAlpha_edge_val_eq I s k (Function.update u₀ j true)
      (by rw [Function.update_of_ne hjk.symm]; exact huk),
    tildeAlpha_edge_val_eq I s k u₀ huk,
    tildeAlpha_edge_val_eq I s j (Function.update u₀ k true)
      (by rw [Function.update_of_ne hjk]; exact huj)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have he_jk :
      (s.edge (I.succAbove k) (insertCoord I false (Function.update u₀ j true))
        (by rw [insertCoord_apply_succAbove, Function.update_of_ne hjk.symm]; exact huk)).1 =
      eqToHom (congrArg s.vertex (insertCoord_update_succAbove_eq I false u₀ j true)) ≫
        (s.edge (I.succAbove k) (Function.update (insertCoord I false u₀) (I.succAbove j) true)
          (by rw [Function.update_of_ne hIjk.symm]; exact hxI_k)).1 ≫
        eqToHom (congrArg s.vertex
          (congrFun (congrFun (congrArg Function.update
            (insertCoord_update_succAbove_eq I false u₀ j true).symm) (I.succAbove k)) true)) :=
    zHom_lhs_eq_of_heq hWide hWide
      (congrArg s.vertex (insertCoord_update_succAbove_eq I false u₀ j true))
      (congrArg s.vertex (congrFun (congrFun (congrArg Function.update
        (insertCoord_update_succAbove_eq I false u₀ j true)) (I.succAbove k)) true))
      rfl (ObjectiveSkeleton.edge_congr_heq s rfl
        (insertCoord_update_succAbove_eq I false u₀ j true) _ _)
  have he_kj :
      (s.edge (I.succAbove j) (insertCoord I false (Function.update u₀ k true))
        (by rw [insertCoord_apply_succAbove, Function.update_of_ne hjk]; exact huj)).1 =
      eqToHom (congrArg s.vertex (insertCoord_update_succAbove_eq I false u₀ k true)) ≫
        (s.edge (I.succAbove j) (Function.update (insertCoord I false u₀) (I.succAbove k) true)
          (by rw [Function.update_of_ne hIjk]; exact hxI_j)).1 ≫
        eqToHom (congrArg s.vertex
          (congrFun (congrFun (congrArg Function.update
            (insertCoord_update_succAbove_eq I false u₀ k true).symm) (I.succAbove j)) true)) :=
    zHom_lhs_eq_of_heq hWide hWide
      (congrArg s.vertex (insertCoord_update_succAbove_eq I false u₀ k true))
      (congrArg s.vertex (congrFun (congrFun (congrArg Function.update
        (insertCoord_update_succAbove_eq I false u₀ k true)) (I.succAbove j)) true))
      rfl (ObjectiveSkeleton.edge_congr_heq s rfl
        (insertCoord_update_succAbove_eq I false u₀ k true) _ _)
  rw [he_jk, he_kj]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have h2f' := reassoc_of% h2f
  simp only [h2f', eqToHom_trans]

/-- The upper target facet `tildeBeta I s` preserves 2-face commutativity. -/
theorem allTwoFacesCommute_tildeBeta {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} {hWide : ∀ K : Fin (n + 1), (Z K).IsWide}
    (I : Fin (n + 1)) {s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)}
    (hs : AllTwoFacesCommute s) :
    AllTwoFacesCommute (hWide := facetSubgroupoids_isWide hWide I) (tildeBeta I s) := by
  intro j k hjk u₀ huj huk
  have hIjk : I.succAbove j ≠ I.succAbove k := Fin.succAbove_right_injective.ne hjk
  have hxI_j : (insertCoord I true u₀) (I.succAbove j) = false := by simpa using huj
  have hxI_k : (insertCoord I true u₀) (I.succAbove k) = false := by simpa using huk
  have h2f := hs (I.succAbove j) (I.succAbove k) hIjk (insertCoord I true u₀) hxI_j hxI_k
  dsimp only [TwoFaceCommutes]
  rw [tildeBeta_edge_val_eq I s j u₀ huj,
    tildeBeta_edge_val_eq I s k (Function.update u₀ j true)
      (by rw [Function.update_of_ne hjk.symm]; exact huk),
    tildeBeta_edge_val_eq I s k u₀ huk,
    tildeBeta_edge_val_eq I s j (Function.update u₀ k true)
      (by rw [Function.update_of_ne hjk]; exact huj)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have he_jk :
      (s.edge (I.succAbove k) (insertCoord I true (Function.update u₀ j true))
        (by rw [insertCoord_apply_succAbove, Function.update_of_ne hjk.symm]; exact huk)).1 =
      eqToHom (congrArg s.vertex (insertCoord_update_succAbove_eq I true u₀ j true)) ≫
        (s.edge (I.succAbove k) (Function.update (insertCoord I true u₀) (I.succAbove j) true)
          (by rw [Function.update_of_ne hIjk.symm]; exact hxI_k)).1 ≫
        eqToHom (congrArg s.vertex
          (congrFun (congrFun (congrArg Function.update
            (insertCoord_update_succAbove_eq I true u₀ j true).symm) (I.succAbove k)) true)) :=
    zHom_lhs_eq_of_heq hWide hWide
      (congrArg s.vertex (insertCoord_update_succAbove_eq I true u₀ j true))
      (congrArg s.vertex (congrFun (congrFun (congrArg Function.update
        (insertCoord_update_succAbove_eq I true u₀ j true)) (I.succAbove k)) true))
      rfl (ObjectiveSkeleton.edge_congr_heq s rfl
        (insertCoord_update_succAbove_eq I true u₀ j true) _ _)
  have he_kj :
      (s.edge (I.succAbove j) (insertCoord I true (Function.update u₀ k true))
        (by rw [insertCoord_apply_succAbove, Function.update_of_ne hjk]; exact huj)).1 =
      eqToHom (congrArg s.vertex (insertCoord_update_succAbove_eq I true u₀ k true)) ≫
        (s.edge (I.succAbove j) (Function.update (insertCoord I true u₀) (I.succAbove k) true)
          (by rw [Function.update_of_ne hIjk]; exact hxI_j)).1 ≫
        eqToHom (congrArg s.vertex
          (congrFun (congrFun (congrArg Function.update
            (insertCoord_update_succAbove_eq I true u₀ k true).symm) (I.succAbove j)) true)) :=
    zHom_lhs_eq_of_heq hWide hWide
      (congrArg s.vertex (insertCoord_update_succAbove_eq I true u₀ k true))
      (congrArg s.vertex (congrFun (congrFun (congrArg Function.update
        (insertCoord_update_succAbove_eq I true u₀ k true)) (I.succAbove j)) true))
      rfl (ObjectiveSkeleton.edge_congr_heq s rfl
        (insertCoord_update_succAbove_eq I true u₀ k true) _ _)
  rw [he_jk, he_kj]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have h2f' := reassoc_of% h2f
  simp only [h2f', eqToHom_trans]

/-- Adjacency in $S_n$ lifts via `insertCoord I b` to adjacency in the `(I, b)`-facet of $S_{n+1}$.
-/
theorem adj_insertCoord {n : ℕ} (I : Fin (n + 1)) (b : Bool) {u v : Fin n → Bool}
    (hAdj : (SimpleGraph.hypercubeGraph n).Adj u v) :
    (SimpleGraph.hypercubeGraph (n + 1)).Adj (insertCoord I b u) (insertCoord I b v) := by
  rcases hypercubeAdj_iff_adjFrom_or_symm.mp hAdj with h | h
  · exact hypercubeAdj_iff_adjFrom_or_symm.mpr (Or.inl (adjFrom_insertCoord_of_adjFrom I b h))
  · exact hypercubeAdj_iff_adjFrom_or_symm.mpr (Or.inr (adjFrom_insertCoord_of_adjFrom I b h))

/-- Lift a walk in $S_n$ to the `(I, b)`-facet of $S_{n+1}$. -/
def liftFacetWalk {n : ℕ} (I : Fin (n + 1)) (b : Bool) :
    ∀ {u v : Fin n → Bool}, (SimpleGraph.hypercubeGraph n).Walk u v →
      (SimpleGraph.hypercubeGraph (n + 1)).Walk (insertCoord I b u) (insertCoord I b v)
  | _, _, .nil => .nil
  | _, _, .cons hAdj q => .cons (adj_insertCoord I b hAdj) (liftFacetWalk I b q)

@[simp]
theorem liftFacetWalk_nil {n : ℕ} (I : Fin (n + 1)) (b : Bool) (u : Fin n → Bool) :
    liftFacetWalk I b (@SimpleGraph.Walk.nil _ _ u) = .nil := by rfl

@[simp]
theorem liftFacetWalk_cons {n : ℕ} (I : Fin (n + 1)) (b : Bool) {u v w : Fin n → Bool}
    (hAdj : (SimpleGraph.hypercubeGraph n).Adj u v) (q : (SimpleGraph.hypercubeGraph n).Walk v w) :
    liftFacetWalk I b (.cons hAdj q) = .cons (adj_insertCoord I b hAdj) (liftFacetWalk I b q) := by
  rfl

private lemma directedEdgeWeight_adj_insertCoord_false {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} {hWide : ∀ K : Fin (n + 1), (Z K).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)) (I : Fin (n + 1))
    {u v : Fin n → Bool} (h : AdjFrom u v) :
    directedEdgeWeight s (adjFrom_insertCoord_of_adjFrom I false h) =
      eqToHom (tildeAlpha_vertex I s u).symm ≫
        directedEdgeWeight (hWide := facetSubgroupoids_isWide hWide I) (tildeAlpha I s) h ≫
        eqToHom (tildeAlpha_vertex I s v) := by
  obtain ⟨k, hk⟩ := adjFrom_iff.mp h
  have hk' : AdjFromAt (I.succAbove k) (insertCoord I false u) (insertCoord I false v) :=
    adjFromAt_insertCoord_succAbove.mpr hk
  rw [directedEdgeWeight_eq_of_adjFromAt s _ hk',
    directedEdgeWeight_eq_of_adjFromAt (tildeAlpha I s) h hk,
    tildeAlpha_edge_val_eq I s k u (adjFromAt_iff_eq_update.mp hk).1]
  simp [Category.assoc]

private lemma directedEdgeWeight_adj_insertCoord_true {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} {hWide : ∀ K : Fin (n + 1), (Z K).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)) (I : Fin (n + 1))
    {u v : Fin n → Bool} (h : AdjFrom u v) :
    directedEdgeWeight s (adjFrom_insertCoord_of_adjFrom I true h) =
      eqToHom (tildeBeta_vertex I s u).symm ≫
        directedEdgeWeight (hWide := facetSubgroupoids_isWide hWide I) (tildeBeta I s) h ≫
        eqToHom (tildeBeta_vertex I s v) := by
  obtain ⟨k, hk⟩ := adjFrom_iff.mp h
  have hk' : AdjFromAt (I.succAbove k) (insertCoord I true u) (insertCoord I true v) :=
    adjFromAt_insertCoord_succAbove.mpr hk
  rw [directedEdgeWeight_eq_of_adjFromAt s _ hk',
    directedEdgeWeight_eq_of_adjFromAt (tildeBeta I s) h hk,
    tildeBeta_edge_val_eq I s k u (adjFromAt_iff_eq_update.mp hk).1]
  simp [Category.assoc]

private lemma stepWeight_adj_insertCoord_false {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} {hWide : ∀ K : Fin (n + 1), (Z K).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)) (I : Fin (n + 1))
    {u v : Fin n → Bool} (hAdj : (SimpleGraph.hypercubeGraph n).Adj u v) :
    stepWeight s (adj_insertCoord I false hAdj) =
      eqToHom (tildeAlpha_vertex I s u).symm ≫
        stepWeight (hWide := facetSubgroupoids_isWide hWide I) (tildeAlpha I s) hAdj ≫
        eqToHom (tildeAlpha_vertex I s v) := by
  rcases hypercubeAdj_iff_adjFrom_or_symm.mp hAdj with h | h
  · rw [stepWeight_of_adjFrom s _ (adjFrom_insertCoord_of_adjFrom I false h),
      stepWeight_of_adjFrom (tildeAlpha I s) hAdj h,
      directedEdgeWeight_adj_insertCoord_false s I h]
  · rw [stepWeight_of_adjFrom_symm s (adj_insertCoord I false hAdj)
        (adjFrom_insertCoord_of_adjFrom I false h),
      stepWeight_of_adjFrom_symm (tildeAlpha I s) hAdj h,
      directedEdgeWeight_adj_insertCoord_false s I h]
    simp [Category.assoc]

private lemma stepWeight_adj_insertCoord_true {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} {hWide : ∀ K : Fin (n + 1), (Z K).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)) (I : Fin (n + 1))
    {u v : Fin n → Bool} (hAdj : (SimpleGraph.hypercubeGraph n).Adj u v) :
    stepWeight s (adj_insertCoord I true hAdj) =
      eqToHom (tildeBeta_vertex I s u).symm ≫
        stepWeight (hWide := facetSubgroupoids_isWide hWide I) (tildeBeta I s) hAdj ≫
        eqToHom (tildeBeta_vertex I s v) := by
  rcases hypercubeAdj_iff_adjFrom_or_symm.mp hAdj with h | h
  · rw [stepWeight_of_adjFrom s _ (adjFrom_insertCoord_of_adjFrom I true h),
      stepWeight_of_adjFrom (tildeBeta I s) hAdj h,
      directedEdgeWeight_adj_insertCoord_true s I h]
  · rw [stepWeight_of_adjFrom_symm s (adj_insertCoord I true hAdj)
        (adjFrom_insertCoord_of_adjFrom I true h),
      stepWeight_of_adjFrom_symm (tildeBeta I s) hAdj h,
      directedEdgeWeight_adj_insertCoord_true s I h]
    simp [Category.assoc]

/-- The weight of a walk lifted into the lower `(I, false)`-facet equals its weight in
`tildeAlpha I s`. -/
theorem walkWeight_liftFacetWalk_false {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} {hWide : ∀ K : Fin (n + 1), (Z K).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)) (I : Fin (n + 1))
    {u v : Fin n → Bool} (q : (SimpleGraph.hypercubeGraph n).Walk u v) :
    walkWeight s (liftFacetWalk I false q) =
      eqToHom (tildeAlpha_vertex I s u).symm ≫
        walkWeight (hWide := facetSubgroupoids_isWide hWide I) (tildeAlpha I s) q ≫
        eqToHom (tildeAlpha_vertex I s v) := by
  induction q with
  | nil => simp [liftFacetWalk]
  | cons hAdj q ih =>
    rw [liftFacetWalk, walkWeight_cons, stepWeight_adj_insertCoord_false s I hAdj, ih,
      walkWeight_cons]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The weight of a walk lifted into the upper `(I, true)`-facet equals its weight in
`tildeBeta I s`. -/
theorem walkWeight_liftFacetWalk_true {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} {hWide : ∀ K : Fin (n + 1), (Z K).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)) (I : Fin (n + 1))
    {u v : Fin n → Bool} (q : (SimpleGraph.hypercubeGraph n).Walk u v) :
    walkWeight s (liftFacetWalk I true q) =
      eqToHom (tildeBeta_vertex I s u).symm ≫
        walkWeight (hWide := facetSubgroupoids_isWide hWide I) (tildeBeta I s) q ≫
        eqToHom (tildeBeta_vertex I s v) := by
  induction q with
  | nil => simp [liftFacetWalk]
  | cons hAdj q ih =>
    rw [liftFacetWalk, walkWeight_cons, stepWeight_adj_insertCoord_true s I hAdj, ih,
      walkWeight_cons]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private lemma adj_slice_of_coord_eq {n : ℕ} (I : Fin (n + 1)) {x y : Fin (n + 1) → Bool}
    (hAdj : (SimpleGraph.hypercubeGraph (n + 1)).Adj x y) (hxy : x I = y I) :
    (SimpleGraph.hypercubeGraph n).Adj
      (fun j ↦ x (I.succAbove j)) (fun j ↦ y (I.succAbove j)) := by
  rcases hypercubeAdj_iff_adjFrom_or_symm.mp hAdj with h | h
  · obtain ⟨K, hK⟩ := adjFrom_iff.mp h
    rcases Fin.eq_self_or_eq_succAbove I K with rfl | ⟨j, rfl⟩
    · exact absurd hxy
        (by rw [(adjFromAt_iff.mp hK).1, (adjFromAt_iff.mp hK).2.1]; exact Bool.false_ne_true)
    · exact hypercubeAdj_iff_adjFrom_or_symm.mpr (Or.inl (adjFrom_iff.mpr ⟨j, by
        rw [adjFromAt_iff] at hK ⊢
        exact ⟨hK.1, hK.2.1, fun m hm ↦ hK.2.2 _ (Fin.succAbove_right_injective.ne hm)⟩⟩))
  · obtain ⟨K, hK⟩ := adjFrom_iff.mp h
    rcases Fin.eq_self_or_eq_succAbove I K with rfl | ⟨j, rfl⟩
    · exact absurd hxy.symm
        (by rw [(adjFromAt_iff.mp hK).1, (adjFromAt_iff.mp hK).2.1]; exact Bool.false_ne_true)
    · exact hypercubeAdj_iff_adjFrom_or_symm.mpr (Or.inr (adjFrom_iff.mpr ⟨j, by
        rw [adjFromAt_iff] at hK ⊢
        exact ⟨hK.1, hK.2.1, fun m hm ↦ hK.2.2 _ (Fin.succAbove_right_injective.ne hm)⟩⟩))

/-- Facet containment reduction: if every vertex visited by a walk `p` in $S_{n+1}$ has constant
`I`-th coordinate `b`, its weight reduces to a walk weight in the `(n - 1)`-facet `tildeAlpha I s`
(`b = false`) or `tildeBeta I s` (`b = true`). -/
theorem walkWeight_of_mem_facet {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} {hWide : ∀ K : Fin (n + 1), (Z K).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)) (I : Fin (n + 1)) (b : Bool)
    {x y : Fin (n + 1) → Bool} (p : (SimpleGraph.hypercubeGraph (n + 1)).Walk x y)
    (hp : ∀ z ∈ p.support, z I = b) :
    ∃ q : (SimpleGraph.hypercubeGraph n).Walk
        (fun j ↦ x (I.succAbove j)) (fun j ↦ y (I.succAbove j)),
      walkWeight s p =
        eqToHom (congrArg s.vertex
          ((eq_insertCoord_self I x).symm.trans
            (congrFun (congrArg (insertCoord I) (hp x p.start_mem_support))
              (fun j ↦ x (I.succAbove j))))) ≫
          (if hb : b = false then
            eqToHom (congrArg (fun c ↦ s.vertex (insertCoord I c (fun j ↦ x (I.succAbove j)))) hb) ≫
              eqToHom (tildeAlpha_vertex I s (fun j ↦ x (I.succAbove j))).symm ≫
              walkWeight (hWide := facetSubgroupoids_isWide hWide I) (tildeAlpha I s) q ≫
              eqToHom (tildeAlpha_vertex I s (fun j ↦ y (I.succAbove j))) ≫
              eqToHom
                (congrArg (fun c ↦ s.vertex (insertCoord I c (fun j ↦ y (I.succAbove j)))) hb.symm)
          else
            have hb' : b = true := Bool.eq_true_of_not_eq_false hb
            eqToHom
                (congrArg (fun c ↦ s.vertex (insertCoord I c (fun j ↦ x (I.succAbove j)))) hb') ≫
              eqToHom (tildeBeta_vertex I s (fun j ↦ x (I.succAbove j))).symm ≫
              walkWeight (hWide := facetSubgroupoids_isWide hWide I) (tildeBeta I s) q ≫
              eqToHom (tildeBeta_vertex I s (fun j ↦ y (I.succAbove j))) ≫
              eqToHom (congrArg (fun c ↦ s.vertex (insertCoord I c (fun j ↦ y (I.succAbove j))))
                hb'.symm)) ≫
          eqToHom (congrArg s.vertex
            ((congrFun (congrArg (insertCoord I) (hp y p.end_mem_support).symm)
              (fun j ↦ y (I.succAbove j))).trans (eq_insertCoord_self I y))) := by
  induction p with
  | nil =>
    refine ⟨.nil, ?_⟩
    cases b <;> simp
  | @cons x z y hAdj p ih =>
    have hx : x I = b := hp x (by simp)
    have hz : z I = b := hp z (by simp)
    have hp' : ∀ w ∈ p.support, w I = b := fun w hw ↦ hp w (by simp [hw])
    have hadj_sub := adj_slice_of_coord_eq I hAdj (hx.trans hz.symm)
    obtain ⟨q, hq⟩ := ih hp'
    refine ⟨.cons hadj_sub q, ?_⟩
    rw [walkWeight_cons, hq]
    cases b
    · have hx' : insertCoord I false (fun j ↦ x (I.succAbove j)) = x := by
        rw [← hx, eq_insertCoord_self]
      have hz' : insertCoord I false (fun j ↦ z (I.succAbove j)) = z := by
        rw [← hz, eq_insertCoord_self]
      rw [stepWeight_congr s hx'.symm hz'.symm hAdj (adj_insertCoord I false hadj_sub),
        stepWeight_adj_insertCoord_false s I hadj_sub]
      simp [Category.assoc]
    · have hx' : insertCoord I true (fun j ↦ x (I.succAbove j)) = x := by
        rw [← hx, eq_insertCoord_self]
      have hz' : insertCoord I true (fun j ↦ z (I.succAbove j)) = z := by
        rw [← hz, eq_insertCoord_self]
      rw [stepWeight_congr s hx'.symm hz'.symm hAdj (adj_insertCoord I true hadj_sub),
        stepWeight_adj_insertCoord_true s I hadj_sub]
      simp [Category.assoc]

/-- Number of $X_I$-bridge traversals (steps changing coordinate `I`) along a walk in $S_{n+1}$. -/
def bridgeCount {n : ℕ} (I : Fin (n + 1)) :
    ∀ {x y : Fin (n + 1) → Bool}, (SimpleGraph.hypercubeGraph (n + 1)).Walk x y → ℕ
  | _, _, .nil => 0
  | _, _, .cons (u := u) (v := v) _ q => (if u I ≠ v I then 1 else 0) + bridgeCount I q

/-- Parity of $X_I$-bridge traversals along a walk equals inequality of the `I`-th coordinates of
its endpoints. -/
theorem odd_bridgeCount_iff_coord_ne {n : ℕ} (I : Fin (n + 1))
    {x y : Fin (n + 1) → Bool} (p : (SimpleGraph.hypercubeGraph (n + 1)).Walk x y) :
    Odd (bridgeCount I p) ↔ x I ≠ y I := by
  induction p with
  | nil => simp [bridgeCount]
  | @cons x z y _ p ih =>
    dsimp only [bridgeCount]
    by_cases hxz : x I ≠ z I
    · rw [ite_eq_left hxz, Nat.odd_add, iff_true_intro odd_one, true_iff, ← not_iff_not,
        Nat.not_even_iff_odd, ih]
      cases hx : x I <;> cases hz : z I <;> cases hy : y I <;> simp_all
    · rw [ite_eq_right hxz, zero_add, ih]
      have hxz' : x I = z I := not_ne_iff.mp hxz
      rw [hxz']

/-- Every circuit in $S_{n+1}$ traverses an even number of $X_I$-bridge edges. -/
theorem even_bridgeCount_of_circuit {n : ℕ} (I : Fin (n + 1))
    {x : Fin (n + 1) → Bool} (p : (SimpleGraph.hypercubeGraph (n + 1)).Walk x x) :
    Even (bridgeCount I p) := by
  rw [← Nat.not_odd_iff_even]
  intro hodd
  exact (odd_bridgeCount_iff_coord_ne I p).mp hodd rfl

/-- Weight in `G` of the $X_I$-bridge edge joining `insertCoord I false u` to
`insertCoord I true u`. -/
noncomputable def bridgeStep {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} {hWide : ∀ K : Fin (n + 1), (Z K).IsWide}
    (I : Fin (n + 1)) (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide))
    (u : Fin n → Bool) :
    s.vertex (insertCoord I false u) ⟶ s.vertex (insertCoord I true u) :=
  (s.edge I (insertCoord I false u) (insertCoord_apply_self I false u)).1 ≫
    eqToHom (congrArg s.vertex (by
      ext j
      rcases Fin.eq_self_or_eq_succAbove I j with rfl | ⟨m, rfl⟩
      · simp
      · simp [Fin.succAbove_ne I m]))

/-- Defining formula for `bridgeStep`. -/
theorem bridgeStep_def {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} {hWide : ∀ K : Fin (n + 1), (Z K).IsWide}
    (I : Fin (n + 1)) (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide))
    (u : Fin n → Bool) :
    bridgeStep I s u =
      (s.edge I (insertCoord I false u) (insertCoord_apply_self I false u)).1 ≫
        eqToHom (congrArg s.vertex (adjFromAt_iff_eq_update.mp
          (adjFromAt_insertCoord_self I u)).2.symm) := by
  rfl

/-- `stepWeight` on the canonical $X_I$-bridge `insertCoord I false u ~ insertCoord I true u`
evaluates to `bridgeStep I s u`. -/
theorem stepWeight_bridgeStep {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} {hWide : ∀ K : Fin (n + 1), (Z K).IsWide}
    (I : Fin (n + 1)) (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide))
    (u : Fin n → Bool)
    (hAdj : (SimpleGraph.hypercubeGraph (n + 1)).Adj
      (insertCoord I false u) (insertCoord I true u)) :
    stepWeight s hAdj = bridgeStep I s u := by
  have h : AdjFrom (insertCoord I false u) (insertCoord I true u) :=
    adjFrom_iff.mpr ⟨I, adjFromAt_insertCoord_self I u⟩
  rw [stepWeight_of_adjFrom s hAdj h,
    directedEdgeWeight_eq_of_adjFromAt s h (adjFromAt_insertCoord_self I u)]
  dsimp only [bridgeStep]

/-- Single-step 2-face conjugation: sliding an $X_I$-bridge across an edge `u ~ w` in $S_n$
intertwines the upper and lower facet step weights. -/
theorem bridgeStep_comp_upper_step {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} {hWide : ∀ K : Fin (n + 1), (Z K).IsWide}
    (I : Fin (n + 1)) {s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)}
    (hs : AllTwoFacesCommute s) {u w : Fin n → Bool}
    (hAdj : (SimpleGraph.hypercubeGraph n).Adj u w) :
    bridgeStep I s u ≫ stepWeight s (adj_insertCoord I true hAdj) =
      stepWeight s (adj_insertCoord I false hAdj) ≫ bridgeStep I s w := by
  have forward_case : ∀ {a b : Fin n → Bool} (h : AdjFrom a b)
      (hAdj' : (SimpleGraph.hypercubeGraph n).Adj a b),
      bridgeStep I s a ≫ stepWeight s (adj_insertCoord I true hAdj') =
        stepWeight s (adj_insertCoord I false hAdj') ≫ bridgeStep I s b := by
    intro a b h hAdj'
    obtain ⟨k, hk⟩ := adjFrom_iff.mp h
    obtain ⟨ha_k, rfl⟩ := adjFromAt_iff_eq_update.mp hk
    have hIk : I ≠ I.succAbove k := (Fin.succAbove_ne I k).symm
    let x₀ := insertCoord I false a
    have hx₀_I : x₀ I = false := insertCoord_apply_self I false a
    have hx₀_k : x₀ (I.succAbove k) = false := by simpa [x₀] using ha_k
    have h2f := hs I (I.succAbove k) hIk x₀ hx₀_I hx₀_k
    have hup_I : Function.update x₀ I true = insertCoord I true a := by
      ext m
      rcases Fin.eq_self_or_eq_succAbove I m with rfl | ⟨r, rfl⟩
      · simp [x₀]
      · simp [x₀, Fin.succAbove_ne I r]
    have hup_k : Function.update x₀ (I.succAbove k) true =
        insertCoord I false (Function.update a k true) :=
      (insertCoord_update_succAbove_eq I false a k true).symm
    have hup_Ik : Function.update (Function.update x₀ (I.succAbove k) true) I true =
        insertCoord I true (Function.update a k true) := by
      rw [hup_k]
      ext m
      rcases Fin.eq_self_or_eq_succAbove I m with rfl | ⟨r, rfl⟩
      · simp
      · simp [Fin.succAbove_ne I r]
    have hk_true : AdjFromAt (I.succAbove k) (insertCoord I true a)
        (insertCoord I true (Function.update a k true)) :=
      adjFromAt_insertCoord_succAbove.mpr (adjFromAt_update ha_k)
    have hk_false : AdjFromAt (I.succAbove k) (insertCoord I false a)
        (insertCoord I false (Function.update a k true)) :=
      adjFromAt_insertCoord_succAbove.mpr (adjFromAt_update ha_k)
    rw [stepWeight_of_adjFrom s _ (adjFrom_iff.mpr ⟨I.succAbove k, hk_true⟩),
      stepWeight_of_adjFrom s _ (adjFrom_iff.mpr ⟨I.succAbove k, hk_false⟩),
      directedEdgeWeight_eq_of_adjFromAt s _ hk_true,
      directedEdgeWeight_eq_of_adjFromAt s _ hk_false]
    dsimp only [bridgeStep]
    have hup_Ik_swap :
        Function.update (insertCoord I true a) (I.succAbove k) true =
          Function.update (Function.update x₀ I true) (I.succAbove k) true := by
      rw [hup_I]
    have hup_Ik_right :
        Function.update (insertCoord I false (Function.update a k true)) I true =
          Function.update (Function.update x₀ (I.succAbove k) true) I true :=
      congrFun (congrFun (congrArg Function.update hup_k.symm) I) true
    have he_top : (s.edge (I.succAbove k) (insertCoord I true a)
        (adjFromAt_iff_eq_update.mp hk_true).1).1 =
        eqToHom (congrArg s.vertex hup_I.symm) ≫
          (s.edge (I.succAbove k) (Function.update x₀ I true)
            (by rw [Function.update_of_ne hIk.symm]; exact hx₀_k)).1 ≫
          eqToHom (congrArg s.vertex hup_Ik_swap.symm) :=
      zHom_lhs_eq_of_heq hWide hWide (congrArg s.vertex hup_I.symm)
        (congrArg s.vertex hup_Ik_swap)
        rfl (ObjectiveSkeleton.edge_congr_heq s rfl hup_I.symm
          (by rw [insertCoord_apply_succAbove]; exact ha_k)
          (by rw [Function.update_of_ne hIk.symm]; exact hx₀_k))
    have he_right : (s.edge I (insertCoord I false (Function.update a k true))
        (insertCoord_apply_self I false (Function.update a k true))).1 =
        eqToHom (congrArg s.vertex hup_k.symm) ≫
          (s.edge I (Function.update x₀ (I.succAbove k) true)
            (by rw [Function.update_of_ne hIk]; exact hx₀_I)).1 ≫
          eqToHom (congrArg s.vertex hup_Ik_right.symm) :=
      zHom_lhs_eq_of_heq hWide hWide (congrArg s.vertex hup_k.symm)
        (congrArg s.vertex hup_Ik_right)
        rfl (ObjectiveSkeleton.edge_congr_heq s rfl hup_k.symm
          (insertCoord_apply_self I false (Function.update a k true))
          (by rw [Function.update_of_ne hIk]; exact hx₀_I))
    rw [he_top, he_right]
    have h2f' := reassoc_of% h2f
    simp only [x₀] at h2f'
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, x₀]
    simp only [h2f', eqToHom_trans]
  rcases hypercubeAdj_iff_adjFrom_or_symm.mp hAdj with h | h
  · exact forward_case h hAdj
  · have hfwd := forward_case h hAdj.symm
    rw [stepWeight_symm s (adj_insertCoord I true hAdj.symm),
      stepWeight_symm s (adj_insertCoord I false hAdj.symm)]
    have h1 := Groupoid.inv (stepWeight s (adj_insertCoord I false hAdj.symm)) ≫=
      (hfwd =≫ Groupoid.inv (stepWeight s (adj_insertCoord I true hAdj.symm)))
    simpa [Category.assoc] using h1.symm

/-- Parallel-facet path sliding along 2-faces: conjugating an upper-facet walk `q` by the
endpoint $X_I$-bridges yields the parallel lower-facet walk. -/
theorem bridgeStep_comp_liftFacetWalk_true {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} {hWide : ∀ K : Fin (n + 1), (Z K).IsWide}
    (I : Fin (n + 1)) {s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)}
    (hs : AllTwoFacesCommute s) {u v : Fin n → Bool}
    (q : (SimpleGraph.hypercubeGraph n).Walk u v) :
    bridgeStep I s u ≫ walkWeight s (liftFacetWalk I true q) =
      walkWeight s (liftFacetWalk I false q) ≫ bridgeStep I s v := by
  induction q with
  | nil => simp [liftFacetWalk]
  | cons hAdj q ih =>
    simp only [liftFacetWalk, walkWeight_cons, ← Category.assoc,
      bridgeStep_comp_upper_step I hs hAdj]
    rw [Category.assoc, ih, ← Category.assoc]

/-- Canonical descent morphism in `G` from any vertex `z` of $S_{n+1}$ to its shadow
`insertCoord I false (fun j ↦ z (I.succAbove j))` in the lower `(I, false)`-facet. -/
noncomputable def toLowerFacet {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} {hWide : ∀ K : Fin (n + 1), (Z K).IsWide}
    (I : Fin (n + 1)) (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide))
    (z : Fin (n + 1) → Bool) :
    s.vertex z ⟶ s.vertex (insertCoord I false (fun j ↦ z (I.succAbove j))) :=
  if hz : z I = false then
    eqToHom (congrArg s.vertex (by rw [← hz, eq_insertCoord_self]))
  else
    eqToHom (congrArg s.vertex (by
      have hz' : z I = true := Bool.eq_true_of_not_eq_false hz
      rw [← hz', eq_insertCoord_self])) ≫
      Groupoid.inv (bridgeStep I s (fun j ↦ z (I.succAbove j)))

private lemma slice_eq_of_adj_coord_ne {n : ℕ} (I : Fin (n + 1)) {x y : Fin (n + 1) → Bool}
    (hAdj : (SimpleGraph.hypercubeGraph (n + 1)).Adj x y) (hxy : x I ≠ y I) :
    (fun j ↦ x (I.succAbove j)) = (fun j ↦ y (I.succAbove j)) := by
  ext j
  rcases hypercubeAdj_iff_adjFrom_or_symm.mp hAdj with h | h
  · obtain ⟨K, hK⟩ := adjFrom_iff.mp h
    rcases Fin.eq_self_or_eq_succAbove I K with hKI | ⟨m, rfl⟩
    · rw [hKI] at hK
      exact (adjFromAt_iff.mp hK).2.2 _ (Fin.succAbove_ne I j)
    · exact absurd ((adjFromAt_iff.mp hK).2.2 I (Fin.succAbove_ne I m).symm) hxy
  · obtain ⟨K, hK⟩ := adjFrom_iff.mp h
    rcases Fin.eq_self_or_eq_succAbove I K with hKI | ⟨m, rfl⟩
    · rw [hKI] at hK
      exact ((adjFromAt_iff.mp hK).2.2 _ (Fin.succAbove_ne I j)).symm
    · exact absurd ((adjFromAt_iff.mp hK).2.2 I (Fin.succAbove_ne I m).symm).symm hxy

private lemma stepWeight_bridgeStep_of_coord_false_true {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} {hWide : ∀ K : Fin (n + 1), (Z K).IsWide}
    (I : Fin (n + 1)) (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide))
    {x y : Fin (n + 1) → Bool} (hAdj : (SimpleGraph.hypercubeGraph (n + 1)).Adj x y)
    (hx : x I = false) (hy : y I = true) :
    stepWeight s hAdj =
      eqToHom (congrArg s.vertex
        ((eq_insertCoord_self I x).symm.trans
          (congrFun (congrArg (insertCoord I) hx) (fun j ↦ x (I.succAbove j))))) ≫
        bridgeStep I s (fun j ↦ x (I.succAbove j)) ≫
        eqToHom (congrArg s.vertex
          ((congrFun (congrArg (insertCoord I) hy.symm) (fun j ↦ x (I.succAbove j))).trans
            ((congrArg (insertCoord I (y I))
              (slice_eq_of_adj_coord_ne I hAdj (by rw [hx, hy]; exact Bool.false_ne_true))).trans
              (eq_insertCoord_self I y)))) := by
  have hslice := slice_eq_of_adj_coord_ne I hAdj (by rw [hx, hy]; exact Bool.false_ne_true)
  have hx' : insertCoord I false (fun j ↦ x (I.succAbove j)) = x := by
    rw [← hx, eq_insertCoord_self]
  have hy' : insertCoord I true (fun j ↦ x (I.succAbove j)) = y := by
    rw [hslice, ← hy, eq_insertCoord_self]
  have hAdj' : (SimpleGraph.hypercubeGraph (n + 1)).Adj
      (insertCoord I false (fun j ↦ x (I.succAbove j)))
      (insertCoord I true (fun j ↦ x (I.succAbove j))) := by
    rw [hx', hy']
    exact hAdj
  rw [stepWeight_congr s hx'.symm hy'.symm hAdj hAdj',
    stepWeight_bridgeStep I s (fun j ↦ x (I.succAbove j)) hAdj']

private lemma toLowerFacet_conj_step {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} {hWide : ∀ K : Fin (n + 1), (Z K).IsWide}
    (I : Fin (n + 1)) {s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)}
    (hs : AllTwoFacesCommute s) {x y : Fin (n + 1) → Bool}
    (hAdj : (SimpleGraph.hypercubeGraph (n + 1)).Adj x y) :
    ∃ q : (SimpleGraph.hypercubeGraph n).Walk
        (fun j ↦ x (I.succAbove j)) (fun j ↦ y (I.succAbove j)),
      Groupoid.inv (toLowerFacet I s x) ≫ stepWeight s hAdj ≫ toLowerFacet I s y =
        eqToHom (tildeAlpha_vertex I s (fun j ↦ x (I.succAbove j))).symm ≫
          walkWeight (hWide := facetSubgroupoids_isWide hWide I) (tildeAlpha I s) q ≫
          eqToHom (tildeAlpha_vertex I s (fun j ↦ y (I.succAbove j))) := by
  have hnil : ∀ {u v : Fin n → Bool} (huv : u = v),
      walkWeight (hWide := facetSubgroupoids_isWide hWide I) (tildeAlpha I s)
        ((@SimpleGraph.Walk.nil _ _ u).copy rfl huv) =
      eqToHom (congrArg (tildeAlpha I s).vertex huv) := by
    rintro u v rfl
    simp
  have hbridge_congr : ∀ {u v : Fin n → Bool} (huv : u = v),
      bridgeStep I s u ≫
        eqToHom (congrArg s.vertex (congrArg (insertCoord I true) huv)) ≫
        Groupoid.inv (bridgeStep I s v) =
      eqToHom (congrArg s.vertex (congrArg (insertCoord I false) huv)) := by
    rintro u v rfl
    simp
  cases hx : x I <;> cases hy : y I
  · have hadj_sub := adj_slice_of_coord_eq I hAdj (hx.trans hy.symm)
    refine ⟨.cons hadj_sub .nil, ?_⟩
    dsimp only [toLowerFacet]
    rw [dite_eq_left hx, dite_eq_left hy]
    have hx' : insertCoord I false (fun j ↦ x (I.succAbove j)) = x := by
      rw [← hx, eq_insertCoord_self]
    have hy' : insertCoord I false (fun j ↦ y (I.succAbove j)) = y := by
      rw [← hy, eq_insertCoord_self]
    rw [stepWeight_congr s hx'.symm hy'.symm hAdj (adj_insertCoord I false hadj_sub),
      stepWeight_adj_insertCoord_false s I hadj_sub]
    simp [Category.assoc]
  · have hslice := slice_eq_of_adj_coord_ne I hAdj (by rw [hx, hy]; exact Bool.false_ne_true)
    refine ⟨(@SimpleGraph.Walk.nil _ _ (fun j ↦ x (I.succAbove j))).copy rfl hslice, ?_⟩
    dsimp only [toLowerFacet]
    rw [dite_eq_left hx, dite_eq_right (by simp [hy]),
      stepWeight_bridgeStep_of_coord_false_true I s hAdj hx hy, hnil hslice]
    simp only [Category.assoc, eqToHom_trans_assoc]
    have hb := hbridge_congr hslice
    simpa [Category.assoc] using hb
  · have hslice :=
      slice_eq_of_adj_coord_ne I hAdj (by rw [hx, hy]; exact Bool.false_ne_true.symm)
    refine ⟨(@SimpleGraph.Walk.nil _ _ (fun j ↦ x (I.succAbove j))).copy rfl hslice, ?_⟩
    dsimp only [toLowerFacet]
    rw [dite_eq_right (by simp [hx]), dite_eq_left hy, ← groupoid_inv_inv (stepWeight s hAdj),
      ← stepWeight_symm s hAdj, stepWeight_bridgeStep_of_coord_false_true I s hAdj.symm hy hx,
      hnil hslice]
    simp only [groupoid_inv_comp, groupoid_inv_inv, Category.assoc, eqToHom_trans_assoc]
    have hb := hbridge_congr hslice
    simpa [Category.assoc] using hb
  · have hadj_sub := adj_slice_of_coord_eq I hAdj (hx.trans hy.symm)
    refine ⟨.cons hadj_sub .nil, ?_⟩
    dsimp only [toLowerFacet]
    rw [dite_eq_right (by simp [hx]), dite_eq_right (by simp [hy])]
    have hx' : insertCoord I true (fun j ↦ x (I.succAbove j)) = x := by
      rw [← hx, eq_insertCoord_self]
    have hy' : insertCoord I true (fun j ↦ y (I.succAbove j)) = y := by
      rw [← hy, eq_insertCoord_self]
    rw [stepWeight_congr s hx'.symm hy'.symm hAdj (adj_insertCoord I true hadj_sub)]
    simp only [groupoid_inv_comp, groupoid_inv_inv, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp, walkWeight_cons, walkWeight_nil, Category.comp_id,
      ← stepWeight_adj_insertCoord_false s I hadj_sub]
    have hslide := bridgeStep_comp_upper_step I hs hadj_sub
    have hslide' := (hslide =≫ Groupoid.inv (bridgeStep I s (fun j ↦ y (I.succAbove j))))
    simpa [Category.assoc] using hslide'

/-- Parallel-facet projection of any walk in $S_{n+1}$: conjugating `walkWeight s p` by
`toLowerFacet` projects `p` onto a walk in the lower facet `tildeAlpha I s`. -/
theorem toLowerFacet_conj_walkWeight {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin (n + 1) → Subgroupoid G} {hWide : ∀ K : Fin (n + 1), (Z K).IsWide}
    (I : Fin (n + 1)) {s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)}
    (hs : AllTwoFacesCommute s) {x y : Fin (n + 1) → Bool}
    (p : (SimpleGraph.hypercubeGraph (n + 1)).Walk x y) :
    ∃ q : (SimpleGraph.hypercubeGraph n).Walk
        (fun j ↦ x (I.succAbove j)) (fun j ↦ y (I.succAbove j)),
      Groupoid.inv (toLowerFacet I s x) ≫ walkWeight s p ≫ toLowerFacet I s y =
        eqToHom (tildeAlpha_vertex I s (fun j ↦ x (I.succAbove j))).symm ≫
          walkWeight (hWide := facetSubgroupoids_isWide hWide I) (tildeAlpha I s) q ≫
          eqToHom (tildeAlpha_vertex I s (fun j ↦ y (I.succAbove j))) := by
  induction p with
  | nil =>
    refine ⟨.nil, ?_⟩
    simp
  | @cons x z y hAdj p ih =>
    obtain ⟨q₁, hq₁⟩ := toLowerFacet_conj_step I hs hAdj
    obtain ⟨q₂, hq₂⟩ := ih
    refine ⟨q₁.append q₂, ?_⟩
    have hstep :
        Groupoid.inv (toLowerFacet I s x) ≫
          (stepWeight s hAdj ≫ walkWeight s p) ≫ toLowerFacet I s y =
        (Groupoid.inv (toLowerFacet I s x) ≫ stepWeight s hAdj ≫ toLowerFacet I s z) ≫
          (Groupoid.inv (toLowerFacet I s z) ≫ walkWeight s p ≫ toLowerFacet I s y) := by
      simp [Category.assoc]
    rw [walkWeight_cons, walkWeight_append, hstep, hq₁, hq₂]
    simp [Category.assoc]

end FacetParityAndSliding

section MainCharacterization

/-- Every objective $n$-skeleton with commutative 2-faces is conservative. -/
theorem isConservative_of_allTwoFacesCommute {G : Type u} [Groupoid.{v, u} G] :
    ∀ {n : ℕ} {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide}
      {s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)},
      AllTwoFacesCommute s → IsConservative s
  | 0, Z, hWide, s, _ => by
    intro u p
    cases p with
    | nil => rfl
    | cons hAdj _ =>
      rcases hypercubeAdj_iff_adjFrom_or_symm.mp hAdj with h | h
      · obtain ⟨I, _⟩ := adjFrom_iff.mp h
        exact Fin.elim0 I
      · obtain ⟨I, _⟩ := adjFrom_iff.mp h
        exact Fin.elim0 I
  | n + 1, Z, hWide, s, hs => by
    intro x p
    have hα : AllTwoFacesCommute (hWide := facetSubgroupoids_isWide hWide 0) (tildeAlpha 0 s) :=
      allTwoFacesCommute_tildeAlpha 0 hs
    have ih := isConservative_of_allTwoFacesCommute hα
    obtain ⟨q, hq⟩ := toLowerFacet_conj_walkWeight 0 hs p
    rw [ih _ q] at hq
    simp only [Category.id_comp, eqToHom_trans, eqToHom_refl] at hq
    have hconj := toLowerFacet 0 s x ≫= (hq =≫ Groupoid.inv (toLowerFacet 0 s x))
    simp only [Category.assoc, Groupoid.comp_inv, Category.id_comp, Category.comp_id] at hconj
    rw [← Category.assoc, Groupoid.comp_inv, Category.id_comp] at hconj
    exact hconj

/-- An objective $n$-skeleton is conservative if and only if every 2-face commutes. -/
theorem isConservative_iff_allTwoFacesCommute {G : Type u} [Groupoid.{v, u} G] {n : ℕ}
    {Z : Fin n → Subgroupoid G} {hWide : ∀ I : Fin n, (Z I).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)) :
    IsConservative s ↔ AllTwoFacesCommute s :=
  ⟨allTwoFacesCommute_of_isConservative, isConservative_of_allTwoFacesCommute⟩

/-- Specialization of conservativity vs. 2-face commutativity to objective $n$-skeletons over
wide subgroupoids of the 1-jet groupoid $\Pi^1(\mathcal{B}) \rightrightarrows \mathcal{B}$. -/
theorem oneJet_isConservative_iff_allTwoFacesCommute
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
    {n : ℕ} {Z : Fin n → Subgroupoid (OneJetObj I B)}
    {hWide : ∀ K : Fin n, (Z K).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide)) :
    IsConservative s ↔ AllTwoFacesCommute s :=
  isConservative_iff_allTwoFacesCommute s

section ChartMatrixWalks

variable {B₃ : Type*} [TopologicalSpace B₃] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) B₃]

/-- Chart matrix in $GL(3, \mathbb{R})$ of the total weight of a walk `p` in $S_n$ when all
vertices of `s` lie in the domain of a single chart `e`. -/
noncomputable def walkChartMatrix
    (e : OpenPartialHomeomorph B₃ (EuclideanSpace ℝ (Fin 3)))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ B₃)
    {n : ℕ} {Z : Fin n → Subgroupoid (OneJetObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) B₃)}
    {hWide : ∀ K : Fin n, (Z K).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide))
    (hs_chart : ∀ w : Fin n → Bool, (s.vertex w).as ∈ e.source)
    {u v : Fin n → Bool} (p : (SimpleGraph.hypercubeGraph n).Walk u v) : GL (Fin 3) ℝ :=
  singleChartMatrix e he (hs_chart u) (hs_chart v) (walkWeight s p)

@[simp]
theorem walkChartMatrix_nil
    (e : OpenPartialHomeomorph B₃ (EuclideanSpace ℝ (Fin 3)))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ B₃)
    {n : ℕ} {Z : Fin n → Subgroupoid (OneJetObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) B₃)}
    {hWide : ∀ K : Fin n, (Z K).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide))
    (hs_chart : ∀ w : Fin n → Bool, (s.vertex w).as ∈ e.source) (u : Fin n → Bool) :
    walkChartMatrix e he s hs_chart (@SimpleGraph.Walk.nil _ _ u) = 1 :=
  singleChartMatrix_id e he (hs_chart u)

@[simp]
theorem walkChartMatrix_append
    (e : OpenPartialHomeomorph B₃ (EuclideanSpace ℝ (Fin 3)))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ B₃)
    {n : ℕ} {Z : Fin n → Subgroupoid (OneJetObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) B₃)}
    {hWide : ∀ K : Fin n, (Z K).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide))
    (hs_chart : ∀ w : Fin n → Bool, (s.vertex w).as ∈ e.source)
    {u v w : Fin n → Bool} (p : (SimpleGraph.hypercubeGraph n).Walk u v)
    (q : (SimpleGraph.hypercubeGraph n).Walk v w) :
    walkChartMatrix e he s hs_chart (p.append q) =
      walkChartMatrix e he s hs_chart q * walkChartMatrix e he s hs_chart p := by
  dsimp only [walkChartMatrix]
  rw [walkWeight_append, singleChartMatrix_comp]

@[simp]
theorem walkChartMatrix_reverse
    (e : OpenPartialHomeomorph B₃ (EuclideanSpace ℝ (Fin 3)))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ B₃)
    {n : ℕ} {Z : Fin n → Subgroupoid (OneJetObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) B₃)}
    {hWide : ∀ K : Fin n, (Z K).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide))
    (hs_chart : ∀ w : Fin n → Bool, (s.vertex w).as ∈ e.source)
    {u v : Fin n → Bool} (p : (SimpleGraph.hypercubeGraph n).Walk u v) :
    walkChartMatrix e he s hs_chart p.reverse = (walkChartMatrix e he s hs_chart p)⁻¹ := by
  dsimp only [walkChartMatrix]
  rw [walkWeight_reverse, singleChartMatrix_inv]

/-- In a single chart `e`, the $GL(3, \mathbb{R})$ weight of every circuit in $S_n$ equals `1` if
and only if every 2-face commutes. -/
theorem forall_circuit_walkChartMatrix_eq_one_iff_allTwoFacesCommute
    (e : OpenPartialHomeomorph B₃ (EuclideanSpace ℝ (Fin 3)))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ B₃)
    {n : ℕ} {Z : Fin n → Subgroupoid (OneJetObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) B₃)}
    {hWide : ∀ K : Fin n, (Z K).IsWide}
    (s : ObjectiveSkeleton (wideFamilyGroupoid Z hWide))
    (hs_chart : ∀ w : Fin n → Bool, (s.vertex w).as ∈ e.source) :
    (∀ (u : Fin n → Bool) (p : (SimpleGraph.hypercubeGraph n).Walk u u),
      walkChartMatrix e he s hs_chart p = 1) ↔ AllTwoFacesCommute s := by
  rw [← isConservative_iff_allTwoFacesCommute s, isConservative_def]
  refine forall_congr' fun u ↦ forall_congr' fun p ↦ ?_
  exact singleChartMatrix_eq_one_iff e he (hs_chart u) (walkWeight s p)

end ChartMatrixWalks

end MainCharacterization

end Papers.arxiv_2409_10730
