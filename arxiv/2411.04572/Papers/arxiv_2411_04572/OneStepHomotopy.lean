module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Chaplin, Heather A. Harrington,
   Ulrike Tillmann, "A notion of homotopy for directed graphs and their flag complexes",
   arXiv:2411.04572 (v1), https://arxiv.org/abs/2411.04572v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Components
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.NatTrans

/-!
# Systems of One-Step Homotopies and Digraph Map Primitives

This module formalizes shared digraph relation and morphism primitives from Section 2.2 together
with the categorical framework of systems of one-step homotopies from Section 3 of Chaplin,
Harrington, and Tillmann (`arXiv:2411.04572v1`), proved under standard Lean axioms:

1. **Digraph adjacency-or-equality and weak/strong maps**: `adjOrEq` (`u = v ∨ G.Adj u v`),
   `HasReciprocalEdge` (`G.Adj u v ∧ G.Adj v u`, characterizing `Digraph.IsOriented`),
   `IsWeakDigraphMap`, and `IsStrongDigraphMap` on canonical `Digraph V` carriers.
2. **Systems of one-step homotopies (`OneStepSystem C`)**: hom-set digraph families `homDigraph`
   on any category `C`, directional `OneStep`, symmetric `OneStepHomotopic`, equivalence closure
   `Homotopic`, equivalence with weak path components (`Digraph.toWCC`) and finite multi-step
   zig-zag sequences, and setoid packaging. Allowing self-loops on `homDigraph` ensures that
   pull-backs of cylinder systems along faithful functors satisfy exact equality of systems while
   recovering loopless digraph embeddings and isomorphisms on `.loopless`.
3. **Pull-back systems (`OneStepSystem.pullback`)**: functorial contravariance `(μ ⋙ ν)* = μ* ν*`,
   characterization as the largest hom-set digraph making `μ.map` a weak digraph map, strong-map
   and isomorphism properties for faithful and full-and-faithful functors, and preservation and
   reflection of `Homotopic` along full functors.
4. **Object homotopy equivalence and transitive systems**: `ObjHomotopyEquiv`, `IsTransitive`,
   equivalence-relation structure on objects for transitive systems, and pull-back preservation of
   transitivity and object homotopy equivalence.
5. **Cylinder functors (`CylinderFunctor C`)**: endofunctors equipped with endpoint inclusions
   `ι₀, ι₁` and retraction `ρ`, their associated reflexive systems of one-step homotopies, and
   transitivity of every cylinder-induced one-step system.

## Main declarations

- `Papers.arxiv_2411_04572.adjOrEq`, `Papers.arxiv_2411_04572.HasReciprocalEdge`,
  `Papers.arxiv_2411_04572.IsWeakDigraphMap`, `Papers.arxiv_2411_04572.IsStrongDigraphMap`
- `Papers.arxiv_2411_04572.OneStepSystem`, `Papers.arxiv_2411_04572.OneStepSystem.OneStep`,
  `Papers.arxiv_2411_04572.OneStepSystem.OneStepHomotopic`,
  `Papers.arxiv_2411_04572.OneStepSystem.Homotopic`,
  `Papers.arxiv_2411_04572.OneStepSystem.homotopic_iff_toWCC_eq`,
  `Papers.arxiv_2411_04572.OneStepSystem.homotopic_iff_exists_zigZag`
- `Papers.arxiv_2411_04572.OneStepSystem.pullback`,
  `Papers.arxiv_2411_04572.OneStepSystem.pullback_comp`,
  `Papers.arxiv_2411_04572.OneStepSystem.Homotopic.map_of_pullback`,
  `Papers.arxiv_2411_04572.OneStepSystem.pullback_homotopic_iff_of_full`
- `Papers.arxiv_2411_04572.OneStepSystem.ObjHomotopyEquiv`,
  `Papers.arxiv_2411_04572.OneStepSystem.IsTransitive`,
  `Papers.arxiv_2411_04572.OneStepSystem.IsTransitive.equivalence_objHomotopyEquiv`,
  `Papers.arxiv_2411_04572.OneStepSystem.IsTransitive.pullback`,
  `Papers.arxiv_2411_04572.OneStepSystem.pullback_objHomotopyEquiv_iff_of_full`
- `Papers.arxiv_2411_04572.CylinderFunctor`,
  `Papers.arxiv_2411_04572.CylinderFunctor.IsOneStepHomotopy`,
  `Papers.arxiv_2411_04572.CylinderFunctor.toOneStepSystem`,
  `Papers.arxiv_2411_04572.CylinderFunctor.isTransitive_toOneStepSystem`

## Source correspondence

- `ms.tex` (`arXiv:2411.04572v1`):
  - Section 2.2 (`\label{sec:background_from_Dgr}`, lines 316–337): `adjOrEq`,
    `HasReciprocalEdge`, `isOriented_iff_not_hasReciprocalEdge`, and Definition 2.15(1, 3)
    (`IsWeakDigraphMap`, `IsStrongDigraphMap`).
  - Section 3 (`\label{sec:abstract_1sh}`, lines 589–783):
    - Definition 3.1 & Remark 3.2 (lines 594–613): `OneStepSystem`, `OneStepSystem.OneStep`,
      `OneStepSystem.OneStepHomotopic`, `OneStepSystem.Homotopic`, `homotopic_iff_toWCC_eq`,
      `homotopic_iff_exists_zigZag`, `equivalence_homotopic`, `homotopicSetoid`.
    - Definition 3.3, Remark 3.4, & digraph-map properties (lines 618–634):
      `OneStepSystem.pullback`, `pullback_comp`, `isWeakDigraphMap_pullback`,
      `isWeakDigraphMap_map_iff_le_pullback`, `isStrongDigraphMap_pullback_loopless`,
      `pullbackLooplessEmbedding`, `pullbackLooplessIso`, `pullbackIsoOfRefl`.
    - Lemma 3.5 (`\label{lem:system_pullback}`, lines 636–667): `Homotopic.map_of_pullback`,
      `pullback_homotopic_iff_of_full`.
    - Definitions 3.6–3.7 & Lemma 3.8 (`\label{lem:system_transitive}`, lines 672–730):
      `ObjHomotopyEquiv`, `IsTransitive`, `IsTransitive.equivalence_objHomotopyEquiv`.
    - Corollary 3.9 (`\label{cor:pullback_transitivity}`, lines 734–736) & Corollary 3.10
      (lines 738–747): `IsTransitive.pullback`, `ObjHomotopyEquiv.map_of_pullback`,
      `pullback_objHomotopyEquiv_iff_of_full`.
    - Definition 3.11 & Lemma 3.12 (lines 751–780): `CylinderFunctor`, `IsOneStepHomotopy`,
      `toOneStepSystem`, `oneStep_refl`, `isTransitive_toOneStepSystem`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_04572

open CategoryTheory Relation

universe v₁ v₂ v₃ u₁ u₂ u₃

/-! ### Digraph relation and map primitives -/

section DigraphPrimitives

/-- Reflexive adjacency in a digraph `G`: either `u = v` or there is a directed edge `u → v`. -/
def adjOrEq {V : Type*} (G : Digraph V) (u v : V) : Prop := u = v ∨ G.Adj u v
lemma adjOrEq_def {V : Type*} (G : Digraph V) (u v : V) :
    adjOrEq G u v = (u = v ∨ G.Adj u v) := rfl
@[simp, grind =] theorem adjOrEq_iff {V : Type*} {G : Digraph V} {u v : V} :
    adjOrEq G u v ↔ u = v ∨ G.Adj u v := .rfl
/-- Reflexive adjacency holds between every vertex and itself. -/
theorem adjOrEq_refl {V : Type*} (G : Digraph V) (u : V) : adjOrEq G u u := .inl rfl
/-- Equal vertices satisfy `adjOrEq`. -/
theorem adjOrEq_of_eq {V : Type*} {G : Digraph V} {u v : V} (h : u = v) : adjOrEq G u v := .inl h
/-- Every directed edge `u → v` satisfies `adjOrEq G u v`. -/
theorem adjOrEq_of_adj {V : Type*} {G : Digraph V} {u v : V} (h : G.Adj u v) : adjOrEq G u v :=
  .inr h
/-- Monotonicity of `adjOrEq` under spanning subdigraph inclusion. -/
theorem adjOrEq_mono {V : Type*} {G₁ G₂ : Digraph V} (hle : G₁ ≤ G₂) {u v : V}
    (h : adjOrEq G₁ u v) : adjOrEq G₂ u v :=
  h.imp id (@hle u v)

/-- Two vertices `u, v` carry a reciprocal edge in `G` if `G.Adj u v` and `G.Adj v u` hold. -/
def HasReciprocalEdge {V : Type*} (G : Digraph V) (u v : V) : Prop := G.Adj u v ∧ G.Adj v u
lemma hasReciprocalEdge_def {V : Type*} (G : Digraph V) (u v : V) :
    HasReciprocalEdge G u v = (G.Adj u v ∧ G.Adj v u) := rfl
@[simp, grind =] theorem hasReciprocalEdge_iff {V : Type*} {G : Digraph V} {u v : V} :
    HasReciprocalEdge G u v ↔ G.Adj u v ∧ G.Adj v u := .rfl
/-- Symmetry of the reciprocal-edge relation. -/
@[symm] theorem hasReciprocalEdge_symm {V : Type*} {G : Digraph V} {u v : V}
    (h : HasReciprocalEdge G u v) : HasReciprocalEdge G v u := ⟨h.2, h.1⟩
/-- Commutativity of `HasReciprocalEdge` in its vertex arguments. -/
theorem hasReciprocalEdge_comm {V : Type*} {G : Digraph V} {u v : V} :
    HasReciprocalEdge G u v ↔ HasReciprocalEdge G v u := and_comm
/-- A digraph is oriented (asymmetric) if and only if it contains no reciprocal edges. -/
theorem isOriented_iff_not_hasReciprocalEdge {V : Type*} {G : Digraph V} :
    G.IsOriented ↔ ∀ u v : V, ¬ HasReciprocalEdge G u v := by
  simp [Digraph.isOriented_iff]

/-- A vertex map `f : V₁ → V₂` is a weak digraph map from `G₁` to `G₂` if every directed edge
`u → v` in `G₁` maps either to a single vertex `f u = f v` or to a directed edge `f u → f v` in
`G₂`. -/
def IsWeakDigraphMap {V₁ V₂ : Type*} (G₁ : Digraph V₁) (G₂ : Digraph V₂) (f : V₁ → V₂) : Prop :=
  ∀ ⦃u v : V₁⦄, G₁.Adj u v → adjOrEq G₂ (f u) (f v)
lemma isWeakDigraphMap_def {V₁ V₂ : Type*} (G₁ : Digraph V₁) (G₂ : Digraph V₂) (f : V₁ → V₂) :
    IsWeakDigraphMap G₁ G₂ f = ∀ ⦃u v : V₁⦄, G₁.Adj u v → adjOrEq G₂ (f u) (f v) := rfl
@[grind =] theorem isWeakDigraphMap_iff {V₁ V₂ : Type*} {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    {f : V₁ → V₂} :
    IsWeakDigraphMap G₁ G₂ f ↔ ∀ ⦃u v : V₁⦄, G₁.Adj u v → adjOrEq G₂ (f u) (f v) := .rfl
/-- The identity map on vertices is a weak digraph map. -/
@[simp] theorem isWeakDigraphMap_id {V : Type*} (G : Digraph V) : IsWeakDigraphMap G G id :=
  fun _ _ h ↦ adjOrEq_of_adj h
/-- Every constant map on vertices is a weak digraph map. -/
@[simp] theorem isWeakDigraphMap_const {V₁ V₂ : Type*} (G₁ : Digraph V₁) (G₂ : Digraph V₂)
    (c : V₂) : IsWeakDigraphMap G₁ G₂ (fun _ ↦ c) :=
  fun _ _ _ ↦ adjOrEq_refl G₂ c
/-- Weak digraph maps preserve `adjOrEq`. -/
theorem IsWeakDigraphMap.adjOrEq {V₁ V₂ : Type*} {G₁ : Digraph V₁} {G₂ : Digraph V₂} {f : V₁ → V₂}
    (hf : IsWeakDigraphMap G₁ G₂ f) {u v : V₁} (h : adjOrEq G₁ u v) : adjOrEq G₂ (f u) (f v) :=
  h.elim (fun heq ↦ adjOrEq_of_eq (congrArg f heq)) fun hadj ↦ hf hadj
/-- Weak digraph maps compose under function composition. -/
theorem IsWeakDigraphMap.comp {V₁ V₂ V₃ : Type*} {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    {G₃ : Digraph V₃} {g : V₂ → V₃} {f : V₁ → V₂} (hg : IsWeakDigraphMap G₂ G₃ g)
    (hf : IsWeakDigraphMap G₁ G₂ f) : IsWeakDigraphMap G₁ G₃ (g ∘ f) :=
  fun _ _ huv ↦ hg.adjOrEq (hf huv)
/-- Weak digraph maps preserve weakly connected components. -/
theorem IsWeakDigraphMap.toWCC_eq {V₁ V₂ : Type*} {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    {f : V₁ → V₂} (hf : IsWeakDigraphMap G₁ G₂ f) {u v : V₁} (h : G₁.toWCC u = G₁.toWCC v) :
    G₂.toWCC (f u) = G₂.toWCC (f v) := by
  obtain ⟨w⟩ := Digraph.toWCC_eq_iff_reachable.mp h; clear h
  induction w with
  | nil => rfl
  | @cons x y _ hadj _ ih =>
    have hstep : G₂.toWCC (f x) = G₂.toWCC (f y) :=
      hadj.2.elim (fun hxy ↦ (hf hxy).elim (congrArg G₂.toWCC) G₂.toWCC_eq_of_adj)
        fun hyx ↦ ((hf hyx).elim (congrArg G₂.toWCC) G₂.toWCC_eq_of_adj).symm
    exact hstep.trans ih

/-- A vertex map `f : V₁ → V₂` is a strong digraph map from `G₁` to `G₂` if every directed edge
`u → v` in `G₁` maps to a directed edge `f u → f v` in `G₂`. -/
def IsStrongDigraphMap {V₁ V₂ : Type*} (G₁ : Digraph V₁) (G₂ : Digraph V₂) (f : V₁ → V₂) : Prop :=
  ∀ ⦃u v : V₁⦄, G₁.Adj u v → G₂.Adj (f u) (f v)
lemma isStrongDigraphMap_def {V₁ V₂ : Type*} (G₁ : Digraph V₁) (G₂ : Digraph V₂) (f : V₁ → V₂) :
    IsStrongDigraphMap G₁ G₂ f = ∀ ⦃u v : V₁⦄, G₁.Adj u v → G₂.Adj (f u) (f v) := rfl
@[grind =] theorem isStrongDigraphMap_iff {V₁ V₂ : Type*} {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    {f : V₁ → V₂} :
    IsStrongDigraphMap G₁ G₂ f ↔ ∀ ⦃u v : V₁⦄, G₁.Adj u v → G₂.Adj (f u) (f v) := .rfl
/-- Every strong digraph map is a weak digraph map. -/
theorem IsStrongDigraphMap.isWeakDigraphMap {V₁ V₂ : Type*} {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    {f : V₁ → V₂} (hf : IsStrongDigraphMap G₁ G₂ f) : IsWeakDigraphMap G₁ G₂ f :=
  fun _ _ huv ↦ adjOrEq_of_adj (hf huv)
/-- The identity map on vertices is a strong digraph map. -/
@[simp] theorem isStrongDigraphMap_id {V : Type*} (G : Digraph V) : IsStrongDigraphMap G G id :=
  fun _ _ h ↦ h
/-- Strong digraph maps compose under function composition. -/
theorem IsStrongDigraphMap.comp {V₁ V₂ V₃ : Type*} {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    {G₃ : Digraph V₃} {g : V₂ → V₃} {f : V₁ → V₂} (hg : IsStrongDigraphMap G₂ G₃ g)
    (hf : IsStrongDigraphMap G₁ G₂ f) : IsStrongDigraphMap G₁ G₃ (g ∘ f) :=
  fun _ _ huv ↦ hg (hf huv)
/-- Bundle a strong digraph map `f` as a canonical `Digraph.Hom`. -/
def IsStrongDigraphMap.toHom {V₁ V₂ : Type*} {G₁ : Digraph V₁} {G₂ : Digraph V₂} {f : V₁ → V₂}
    (hf : IsStrongDigraphMap G₁ G₂ f) : G₁.Hom G₂ := ⟨f, @hf⟩
@[simp] theorem IsStrongDigraphMap.coe_toHom {V₁ V₂ : Type*} {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    {f : V₁ → V₂} (hf : IsStrongDigraphMap G₁ G₂ f) : (hf.toHom : V₁ → V₂) = f := rfl
/-- An injective weak digraph map out of a loopless digraph is a strong digraph map. -/
theorem IsWeakDigraphMap.isStrongDigraphMap_of_injective {V₁ V₂ : Type*} {G₁ : Digraph V₁}
    {G₂ : Digraph V₂} {f : V₁ → V₂} (hG₁ : G₁.IsLoopless) (hf : IsWeakDigraphMap G₁ G₂ f)
    (hinj : Function.Injective f) : IsStrongDigraphMap G₁ G₂ f :=
  fun _ _ huv ↦ (hf huv).resolve_left (hinj.ne (hG₁.ne_of_adj huv))

end DigraphPrimitives

/-! ### Systems of one-step homotopies -/

/-- A system of one-step homotopies on a category `C`, assigning to every pair of objects
`C₁, C₂ : C` a directed graph on the morphism type `C₁ ⟶ C₂`. -/
@[ext] structure OneStepSystem (C : Type u₁) [Category.{v₁} C] where
  /-- The directed graph of directional one-step homotopies on `C₁ ⟶ C₂`. -/
  homDigraph : ∀ (C₁ C₂ : C), Digraph (C₁ ⟶ C₂)

namespace OneStepSystem

section Basic
variable {C : Type u₁} [Category.{v₁} C]

/-- A directional one-step `S`-homotopy from `f` to `g` is a directed edge `f → g` in
`S.homDigraph C₁ C₂`. -/
def OneStep (S : OneStepSystem C) {C₁ C₂ : C} (f g : C₁ ⟶ C₂) : Prop :=
  (S.homDigraph C₁ C₂).Adj f g
lemma oneStep_def (S : OneStepSystem C) {C₁ C₂ : C} (f g : C₁ ⟶ C₂) :
    S.OneStep f g = (S.homDigraph C₁ C₂).Adj f g := rfl
@[grind =] theorem oneStep_iff {S : OneStepSystem C} {C₁ C₂ : C} {f g : C₁ ⟶ C₂} :
    S.OneStep f g ↔ (S.homDigraph C₁ C₂).Adj f g := .rfl
/-- Extensionality of systems of one-step homotopies via `OneStep`. -/
theorem ext_oneStep {S₁ S₂ : OneStepSystem C}
    (h : ∀ ⦃C₁ C₂ : C⦄ (f g : C₁ ⟶ C₂), S₁.OneStep f g ↔ S₂.OneStep f g) : S₁ = S₂ := by
  ext C₁ C₂ f g; exact h f g

/-- Two morphisms `f, g : C₁ ⟶ C₂` are one-step `S`-homotopic (`f ≃_{S, 1} g`) if there is a
one-step homotopy from `f` to `g` or from `g` to `f`. -/
def OneStepHomotopic (S : OneStepSystem C) {C₁ C₂ : C} (f g : C₁ ⟶ C₂) : Prop :=
  S.OneStep f g ∨ S.OneStep g f
lemma oneStepHomotopic_def (S : OneStepSystem C) {C₁ C₂ : C} (f g : C₁ ⟶ C₂) :
    S.OneStepHomotopic f g = (S.OneStep f g ∨ S.OneStep g f) := rfl
@[grind =] theorem oneStepHomotopic_iff {S : OneStepSystem C} {C₁ C₂ : C} {f g : C₁ ⟶ C₂} :
    S.OneStepHomotopic f g ↔ S.OneStep f g ∨ S.OneStep g f := .rfl
/-- A forward one-step homotopy `f → g` yields `S.OneStepHomotopic f g`. -/
theorem OneStep.oneStepHomotopic {S : OneStepSystem C} {C₁ C₂ : C} {f g : C₁ ⟶ C₂}
    (h : S.OneStep f g) : S.OneStepHomotopic f g := .inl h
/-- A backward one-step homotopy `g → f` yields `S.OneStepHomotopic f g`. -/
theorem OneStep.oneStepHomotopic_symm {S : OneStepSystem C} {C₁ C₂ : C} {f g : C₁ ⟶ C₂}
    (h : S.OneStep g f) : S.OneStepHomotopic f g := .inr h
/-- Symmetry of `OneStepHomotopic`. -/
@[symm] theorem OneStepHomotopic.symm {S : OneStepSystem C} {C₁ C₂ : C} {f g : C₁ ⟶ C₂}
    (h : S.OneStepHomotopic f g) : S.OneStepHomotopic g f := Or.symm h
/-- Commutativity of `OneStepHomotopic`. -/
theorem oneStepHomotopic_comm {S : OneStepSystem C} {C₁ C₂ : C} {f g : C₁ ⟶ C₂} :
    S.OneStepHomotopic f g ↔ S.OneStepHomotopic g f := or_comm

/-- Two morphisms `f, g : C₁ ⟶ C₂` are `S`-homotopic (`f ≃_S g`) if they are related by the
equivalence closure of `S.OneStep`. -/
def Homotopic (S : OneStepSystem C) {C₁ C₂ : C} (f g : C₁ ⟶ C₂) : Prop :=
  EqvGen (S.homDigraph C₁ C₂).Adj f g
lemma homotopic_def (S : OneStepSystem C) {C₁ C₂ : C} (f g : C₁ ⟶ C₂) :
    S.Homotopic f g = EqvGen (S.homDigraph C₁ C₂).Adj f g := rfl
@[grind =] theorem homotopic_iff_eqvGen {S : OneStepSystem C} {C₁ C₂ : C} {f g : C₁ ⟶ C₂} :
    S.Homotopic f g ↔ EqvGen S.OneStep f g := .rfl
/-- Reflexivity of `S`-homotopy on morphisms. -/
@[refl] theorem Homotopic.refl {S : OneStepSystem C} {C₁ C₂ : C} (f : C₁ ⟶ C₂) :
    S.Homotopic f f := EqvGen.refl f
@[simp] theorem homotopic_self (S : OneStepSystem C) {C₁ C₂ : C} (f : C₁ ⟶ C₂) :
    S.Homotopic f f := .refl f
/-- Symmetry of `S`-homotopy on morphisms. -/
@[symm] theorem Homotopic.symm {S : OneStepSystem C} {C₁ C₂ : C} {f g : C₁ ⟶ C₂}
    (h : S.Homotopic f g) : S.Homotopic g f := EqvGen.symm _ _ h
/-- Transitivity of `S`-homotopy on morphisms. -/
@[trans] theorem Homotopic.trans {S : OneStepSystem C} {C₁ C₂ : C} {f g h : C₁ ⟶ C₂}
    (hfg : S.Homotopic f g) (hgh : S.Homotopic g h) : S.Homotopic f h :=
  EqvGen.trans _ _ _ hfg hgh
/-- `Trans` instance enabling `calc` chains with `S.Homotopic`. -/
instance instTransHomotopic (S : OneStepSystem C) (C₁ C₂ : C) :
    Trans (S.Homotopic (C₁ := C₁) (C₂ := C₂)) S.Homotopic S.Homotopic := ⟨Homotopic.trans⟩
/-- Every directional one-step homotopy induces an `S`-homotopy. -/
theorem OneStep.homotopic {S : OneStepSystem C} {C₁ C₂ : C} {f g : C₁ ⟶ C₂}
    (h : S.OneStep f g) : S.Homotopic f g := EqvGen.rel _ _ h
/-- Every symmetric one-step homotopy induces an `S`-homotopy. -/
theorem OneStepHomotopic.homotopic {S : OneStepSystem C} {C₁ C₂ : C} {f g : C₁ ⟶ C₂}
    (h : S.OneStepHomotopic f g) : S.Homotopic f g :=
  h.elim OneStep.homotopic fun hgf ↦ hgf.homotopic.symm
/-- `Homotopic` is an equivalence relation on `C₁ ⟶ C₂`. -/
theorem equivalence_homotopic (S : OneStepSystem C) (C₁ C₂ : C) :
    Equivalence (S.Homotopic (C₁ := C₁) (C₂ := C₂)) :=
  ⟨Homotopic.refl, Homotopic.symm, Homotopic.trans⟩
/-- Setoid of `S`-homotopic morphisms between `C₁` and `C₂`. -/
def homotopicSetoid (S : OneStepSystem C) (C₁ C₂ : C) : Setoid (C₁ ⟶ C₂) :=
  ⟨S.Homotopic, S.equivalence_homotopic C₁ C₂⟩
@[simp] theorem homotopicSetoid_r_iff {S : OneStepSystem C} {C₁ C₂ : C} {f g : C₁ ⟶ C₂} :
    (S.homotopicSetoid C₁ C₂).r f g ↔ S.Homotopic f g := .rfl

/-- Two morphisms are `S`-homotopic if and only if they belong to the same weakly connected
component of `S.homDigraph C₁ C₂`. -/
theorem homotopic_iff_toWCC_eq {S : OneStepSystem C} {C₁ C₂ : C} {f g : C₁ ⟶ C₂} :
    S.Homotopic f g ↔ (S.homDigraph C₁ C₂).toWCC f = (S.homDigraph C₁ C₂).toWCC g := by
  constructor
  · intro h; induction h with
    | rel _ _ hadj => exact (S.homDigraph C₁ C₂).toWCC_eq_of_adj hadj
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h; obtain ⟨w⟩ := Digraph.toWCC_eq_iff_reachable.mp h; clear h
    induction w with
    | nil => exact .refl _
    | cons hadj _ ih => exact (OneStepHomotopic.homotopic hadj.2).trans ih

/-- Two morphisms are `S`-homotopic if and only if they are connected by a finite multi-step
`S`-homotopy zig-zag `f = seq 0, ..., seq m = g` of one-step `S`-homotopies. -/
theorem homotopic_iff_exists_zigZag {S : OneStepSystem C} {C₁ C₂ : C} {f g : C₁ ⟶ C₂} :
    S.Homotopic f g ↔
      ∃ (m : ℕ) (seq : Fin (m + 1) → (C₁ ⟶ C₂)),
        seq 0 = f ∧ seq (Fin.last m) = g ∧
          ∀ i : Fin m, S.OneStepHomotopic (seq i.castSucc) (seq i.succ) := by
  constructor
  · rw [homotopic_iff_toWCC_eq, Digraph.toWCC_eq_iff_reachable]; rintro ⟨w⟩
    induction w with
    | @nil u => exact ⟨0, fun _ ↦ u, rfl, rfl, fun i ↦ Fin.elim0 i⟩
    | @cons u v _ hadj _ ih =>
      obtain ⟨m, seq, h0, hm, hstep⟩ := ih
      refine ⟨m + 1, Fin.cons u seq, rfl, ?_, fun i ↦ ?_⟩
      · rw [← Fin.succ_last, Fin.cons_succ, hm]
      · refine Fin.cases ?_ (fun j ↦ ?_) i
        · simpa [h0, oneStepHomotopic_iff, oneStep_iff] using hadj.2
        · simpa [Fin.castSucc_succ] using hstep j
  · rintro ⟨m, seq, rfl, rfl, hstep⟩
    induction m with
    | zero => exact .refl (seq 0)
    | succ m ih =>
      have hprefix : S.Homotopic (seq 0) (seq (Fin.last m).castSucc) :=
        ih (fun j ↦ seq j.castSucc) (fun j ↦ by rw [Fin.castSucc_succ]; exact hstep j.castSucc)
      have hlast : S.Homotopic (seq (Fin.last m).castSucc) (seq (Fin.last (m + 1))) := by
        simpa [Fin.succ_last] using (hstep (Fin.last m)).homotopic
      exact hprefix.trans hlast

end Basic

/-! ### Pull-back systems of one-step homotopies -/

section Pullback
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- The pull-back system `μ* S` of one-step homotopies along a functor `μ : C ⥤ D`, with a
one-step homotopy `f → g` whenever `μ.map f = μ.map g` or `S.OneStep (μ.map f) (μ.map g)`. -/
def pullback (μ : C ⥤ D) (S : OneStepSystem D) : OneStepSystem C where
  homDigraph C₁ C₂ := ⟨fun f g ↦ adjOrEq (S.homDigraph (μ.obj C₁) (μ.obj C₂)) (μ.map f) (μ.map g)⟩
lemma pullback_def (μ : C ⥤ D) (S : OneStepSystem D) :
    S.pullback μ =
      ⟨fun C₁ C₂ ↦ ⟨fun f g ↦
        adjOrEq (S.homDigraph (μ.obj C₁) (μ.obj C₂)) (μ.map f) (μ.map g)⟩⟩ := rfl
@[simp, grind =] theorem pullback_homDigraph_adj (μ : C ⥤ D) (S : OneStepSystem D) {C₁ C₂ : C}
    (f g : C₁ ⟶ C₂) :
    ((S.pullback μ).homDigraph C₁ C₂).Adj f g ↔
      μ.map f = μ.map g ∨ S.OneStep (μ.map f) (μ.map g) := .rfl
@[simp, grind =] theorem pullback_oneStep_iff (μ : C ⥤ D) (S : OneStepSystem D) {C₁ C₂ : C}
    {f g : C₁ ⟶ C₂} :
    (S.pullback μ).OneStep f g ↔ μ.map f = μ.map g ∨ S.OneStep (μ.map f) (μ.map g) := .rfl
/-- Characterization of `(S.pullback μ).OneStep` directly in terms of `adjOrEq`. -/
theorem pullback_oneStep_iff_adjOrEq (μ : C ⥤ D) (S : OneStepSystem D) {C₁ C₂ : C}
    {f g : C₁ ⟶ C₂} :
    (S.pullback μ).OneStep f g ↔
      adjOrEq (S.homDigraph (μ.obj C₁) (μ.obj C₂)) (μ.map f) (μ.map g) := .rfl
/-- Every pull-back system is reflexive on morphisms. -/
theorem pullback_oneStep_refl (μ : C ⥤ D) (S : OneStepSystem D) {C₁ C₂ : C} (f : C₁ ⟶ C₂) :
    (S.pullback μ).OneStep f f := .inl rfl
/-- Characterization of symmetric one-step homotopy in `S.pullback μ`. -/
theorem pullback_oneStepHomotopic_iff (μ : C ⥤ D) (S : OneStepSystem D) {C₁ C₂ : C}
    {f g : C₁ ⟶ C₂} :
    (S.pullback μ).OneStepHomotopic f g ↔
      μ.map f = μ.map g ∨ S.OneStepHomotopic (μ.map f) (μ.map g) := by
  simp only [oneStepHomotopic_iff, pullback_oneStep_iff]
  exact ⟨fun | .inl (.inl h) => .inl h | .inl (.inr h) => .inr (.inl h)
             | .inr (.inl h) => .inl h.symm | .inr (.inr h) => .inr (.inr h),
    fun | .inl h => .inl (.inl h) | .inr (.inl h) => .inl (.inr h)
        | .inr (.inr h) => .inr (.inr h)⟩

/-- When `μ` is faithful, `(S.pullback μ).OneStep f g` holds iff `f = g` or
`S.OneStep (μ.map f) (μ.map g)`. -/
theorem pullback_oneStep_iff_of_faithful (μ : C ⥤ D) [μ.Faithful] (S : OneStepSystem D)
    {C₁ C₂ : C} {f g : C₁ ⟶ C₂} :
    (S.pullback μ).OneStep f g ↔ f = g ∨ S.OneStep (μ.map f) (μ.map g) := by
  rw [pullback_oneStep_iff, μ.map_injective.eq_iff]

/-- When `S` is reflexive on morphisms, `(S.pullback μ).OneStep f g` coincides with
`S.OneStep (μ.map f) (μ.map g)`. -/
theorem pullback_oneStep_iff_of_refl {μ : C ⥤ D} {S : OneStepSystem D}
    (hrefl : ∀ ⦃X Y : D⦄ (h : X ⟶ Y), S.OneStep h h) {C₁ C₂ : C} {f g : C₁ ⟶ C₂} :
    (S.pullback μ).OneStep f g ↔ S.OneStep (μ.map f) (μ.map g) :=
  ⟨fun h ↦ h.elim (fun heq ↦ heq ▸ hrefl (μ.map g)) id, .inr⟩

/-- A reflexive system `T` on `C` equals `S.pullback μ` along a faithful functor `μ` iff
`T.OneStep` and `S.OneStep (μ.map ·) (μ.map ·)` agree on all distinct morphism pairs `f ≠ g`. -/
theorem eq_pullback_iff_of_faithful_of_refl (μ : C ⥤ D) [μ.Faithful] {T : OneStepSystem C}
    (hT : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), T.OneStep f f) (S : OneStepSystem D) :
    T = S.pullback μ ↔
      ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, f ≠ g → (T.OneStep f g ↔ S.OneStep (μ.map f) (μ.map g)) := by
  constructor
  · rintro rfl X Y f g hne; rw [pullback_oneStep_iff_of_faithful]; exact or_iff_right hne
  · intro h; apply ext_oneStep; intro X Y f g
    by_cases hfg : f = g
    · subst hfg; exact iff_of_true (hT f) (pullback_oneStep_refl μ S f)
    · rw [pullback_oneStep_iff_of_faithful, or_iff_right hfg]; exact h hfg

/-- Contravariant functoriality of pull-back systems: `(μ ⋙ ν)* S = μ* (ν* S)`. -/
theorem pullback_comp {C₀ : Type u₁} [Category.{v₁} C₀] {C₁ : Type u₂} [Category.{v₂} C₁]
    {C₂ : Type u₃} [Category.{v₃} C₂] (μ : C₀ ⥤ C₁) (ν : C₁ ⥤ C₂) (S : OneStepSystem C₂) :
    S.pullback (μ ⋙ ν) = (S.pullback ν).pullback μ := by
  apply ext_oneStep; intro X Y f g
  simp only [pullback_oneStep_iff, Functor.comp_map]
  exact ⟨fun h ↦ .inr h, fun h ↦ h.elim (fun heq ↦ .inl (congrArg ν.map heq)) id⟩

/-- Pulling back along the identity functor `𝟭 C` fixes `S` if and only if `S` is reflexive. -/
theorem pullback_id_eq_self_iff {S : OneStepSystem C} :
    S.pullback (𝟭 C) = S ↔ ∀ ⦃C₁ C₂ : C⦄ (f : C₁ ⟶ C₂), S.OneStep f f := by
  refine ⟨fun h C₁ C₂ f ↦ h ▸ pullback_oneStep_refl (𝟭 C) S f, fun hrefl ↦ ?_⟩
  apply ext_oneStep; intro C₁ C₂ f g; exact pullback_oneStep_iff_of_refl hrefl

/-- For every pair of objects, `μ.map` is a weak digraph map from
`(S.pullback μ).homDigraph C₁ C₂` to `S.homDigraph (μ.obj C₁) (μ.obj C₂)`. -/
theorem isWeakDigraphMap_pullback (μ : C ⥤ D) (S : OneStepSystem D) (C₁ C₂ : C) :
    IsWeakDigraphMap ((S.pullback μ).homDigraph C₁ C₂)
      (S.homDigraph (μ.obj C₁) (μ.obj C₂)) μ.map := fun _ _ h ↦ h

/-- Universal maximality of `S.pullback μ`: `(S.pullback μ).homDigraph C₁ C₂` is the largest
digraph on `C₁ ⟶ C₂` for which `μ.map` is a weak digraph map into
`S.homDigraph (μ.obj C₁) (μ.obj C₂)`. -/
theorem isWeakDigraphMap_map_iff_le_pullback (μ : C ⥤ D) (S : OneStepSystem D) {C₁ C₂ : C}
    (G : Digraph (C₁ ⟶ C₂)) :
    IsWeakDigraphMap G (S.homDigraph (μ.obj C₁) (μ.obj C₂)) μ.map ↔
      G ≤ (S.pullback μ).homDigraph C₁ C₂ := .rfl

/-- If `μ` is faithful and `G` is a loopless subdigraph of `(S.pullback μ).homDigraph C₁ C₂`, then
`μ.map` is a strong digraph map from `G` to `S.homDigraph (μ.obj C₁) (μ.obj C₂)`. -/
theorem isStrongDigraphMap_of_loopless_le_pullback (μ : C ⥤ D) [μ.Faithful] (S : OneStepSystem D)
    {C₁ C₂ : C} {G : Digraph (C₁ ⟶ C₂)} (hG : G.IsLoopless)
    (hle : G ≤ (S.pullback μ).homDigraph C₁ C₂) :
    IsStrongDigraphMap G (S.homDigraph (μ.obj C₁) (μ.obj C₂)) μ.map :=
  IsWeakDigraphMap.isStrongDigraphMap_of_injective hG hle μ.map_injective

/-- When `μ` is faithful, `μ.map` defines a strong digraph map between the loopless truncations of
`(S.pullback μ).homDigraph C₁ C₂` and `S.homDigraph (μ.obj C₁) (μ.obj C₂)`. -/
theorem isStrongDigraphMap_pullback_loopless (μ : C ⥤ D) [μ.Faithful] (S : OneStepSystem D)
    (C₁ C₂ : C) :
    IsStrongDigraphMap (((S.pullback μ).homDigraph C₁ C₂).loopless)
      ((S.homDigraph (μ.obj C₁) (μ.obj C₂)).loopless) μ.map := by
  intro f g hfg; rw [Digraph.loopless_adj] at hfg ⊢
  exact ⟨(hfg.1).resolve_left (μ.map_injective.ne hfg.2), μ.map_injective.ne hfg.2⟩

/-- When `μ` is faithful, `μ.map` embeds the loopless hom-digraph of `S.pullback μ` into the
loopless hom-digraph of `S`. -/
def pullbackLooplessEmbedding (μ : C ⥤ D) [μ.Faithful] (S : OneStepSystem D) (C₁ C₂ : C) :
    (((S.pullback μ).homDigraph C₁ C₂).loopless).Embedding
      ((S.homDigraph (μ.obj C₁) (μ.obj C₂)).loopless) where
  toFun := μ.map
  inj' := μ.map_injective
  map_rel_iff' {f g} := by
    simp only [Function.Embedding.coeFn_mk, Digraph.loopless_adj, pullback_homDigraph_adj,
      μ.map_injective.eq_iff]
    exact ⟨fun ⟨hadj, hne⟩ ↦ ⟨.inr hadj, ne_of_apply_ne μ.map hne⟩,
      fun ⟨hor, hne⟩ ↦ ⟨hor.resolve_left hne, μ.map_injective.ne hne⟩⟩

/-- When `μ` is full and faithful, `μ.map` induces a digraph isomorphism between the loopless
truncations of `(S.pullback μ).homDigraph C₁ C₂` and `S.homDigraph (μ.obj C₁) (μ.obj C₂)`. -/
noncomputable def pullbackLooplessIso (μ : C ⥤ D) [μ.Full] [μ.Faithful] (S : OneStepSystem D)
    (C₁ C₂ : C) :
    (((S.pullback μ).homDigraph C₁ C₂).loopless).Iso
      ((S.homDigraph (μ.obj C₁) (μ.obj C₂)).loopless) where
  toFun := μ.map
  invFun := μ.preimage
  left_inv f := μ.map_injective (μ.map_preimage (μ.map f))
  right_inv g := μ.map_preimage g
  map_rel_iff' := (pullbackLooplessEmbedding μ S C₁ C₂).map_rel_iff
@[simp] theorem pullbackLooplessIso_apply (μ : C ⥤ D) [μ.Full] [μ.Faithful] (S : OneStepSystem D)
    (C₁ C₂ : C) (f : C₁ ⟶ C₂) : pullbackLooplessIso μ S C₁ C₂ f = μ.map f := rfl

/-- When `μ` is full and faithful and `S` is reflexive, `μ.map` induces a digraph isomorphism
between `(S.pullback μ).homDigraph C₁ C₂` and `S.homDigraph (μ.obj C₁) (μ.obj C₂)`. -/
noncomputable def pullbackIsoOfRefl (μ : C ⥤ D) [μ.Full] [μ.Faithful] (S : OneStepSystem D)
    (hrefl : ∀ ⦃X Y : D⦄ (h : X ⟶ Y), S.OneStep h h) (C₁ C₂ : C) :
    ((S.pullback μ).homDigraph C₁ C₂).Iso (S.homDigraph (μ.obj C₁) (μ.obj C₂)) where
  toFun := μ.map
  invFun := μ.preimage
  left_inv f := μ.map_injective (μ.map_preimage (μ.map f))
  right_inv g := μ.map_preimage g
  map_rel_iff' := (pullback_oneStep_iff_of_refl hrefl).symm
@[simp] theorem pullbackIsoOfRefl_apply (μ : C ⥤ D) [μ.Full] [μ.Faithful] (S : OneStepSystem D)
    (hrefl : ∀ ⦃X Y : D⦄ (h : X ⟶ Y), S.OneStep h h) (C₁ C₂ : C) (f : C₁ ⟶ C₂) :
    pullbackIsoOfRefl μ S hrefl C₁ C₂ f = μ.map f := rfl

/-- Every functor `μ : C ⥤ D` maps `(S.pullback μ)`-homotopic morphisms to `S`-homotopic
morphisms. -/
theorem Homotopic.map_of_pullback {μ : C ⥤ D} {S : OneStepSystem D} {C₁ C₂ : C} {f g : C₁ ⟶ C₂}
    (h : (S.pullback μ).Homotopic f g) : S.Homotopic (μ.map f) (μ.map g) := by
  induction h with
  | rel _ _ hadj => exact hadj.elim (fun heq ↦ heq ▸ .refl _) OneStep.homotopic
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- When `μ : C ⥤ D` is full, `f` and `g` are `(S.pullback μ)`-homotopic if and only if `μ.map f`
and `μ.map g` are `S`-homotopic. -/
theorem pullback_homotopic_iff_of_full {μ : C ⥤ D} [μ.Full] {S : OneStepSystem D} {C₁ C₂ : C}
    {f g : C₁ ⟶ C₂} :
    (S.pullback μ).Homotopic f g ↔ S.Homotopic (μ.map f) (μ.map g) := by
  refine ⟨Homotopic.map_of_pullback, fun h ↦ ?_⟩
  have hpre : ∀ {x y : μ.obj C₁ ⟶ μ.obj C₂},
      S.Homotopic x y → (S.pullback μ).Homotopic (μ.preimage x) (μ.preimage y) := by
    intro x y hxy; induction hxy with
    | rel a b hab =>
      refine OneStep.homotopic ((pullback_oneStep_iff μ S).mpr (.inr ?_))
      simpa [oneStep_iff, μ.map_preimage] using hab
    | refl => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hleft : (S.pullback μ).Homotopic f (μ.preimage (μ.map f)) :=
    OneStep.homotopic ((pullback_oneStep_iff μ S).mpr (.inl (μ.map_preimage (μ.map f)).symm))
  have hright : (S.pullback μ).Homotopic (μ.preimage (μ.map g)) g :=
    OneStep.homotopic ((pullback_oneStep_iff μ S).mpr (.inl (μ.map_preimage (μ.map g))))
  exact hleft.trans ((hpre h).trans hright)

end Pullback

/-! ### Object homotopy equivalence and transitive systems -/

section Transitive
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Two objects `C₁, C₂ : C` are `S`-homotopy equivalent (`C₁ ≃_S C₂`) if there exist morphisms
`f : C₁ ⟶ C₂` and `g : C₂ ⟶ C₁` whose composites `f ≫ g` and `g ≫ f` are `S`-homotopic to `𝟙 C₁`
and `𝟙 C₂`. -/
def ObjHomotopyEquiv (S : OneStepSystem C) (C₁ C₂ : C) : Prop :=
  ∃ (f : C₁ ⟶ C₂) (g : C₂ ⟶ C₁), S.Homotopic (f ≫ g) (𝟙 C₁) ∧ S.Homotopic (g ≫ f) (𝟙 C₂)
lemma objHomotopyEquiv_def (S : OneStepSystem C) (C₁ C₂ : C) :
    S.ObjHomotopyEquiv C₁ C₂ =
      ∃ (f : C₁ ⟶ C₂) (g : C₂ ⟶ C₁),
        S.Homotopic (f ≫ g) (𝟙 C₁) ∧ S.Homotopic (g ≫ f) (𝟙 C₂) := rfl
@[grind =] theorem objHomotopyEquiv_iff {S : OneStepSystem C} {C₁ C₂ : C} :
    S.ObjHomotopyEquiv C₁ C₂ ↔
      ∃ (f : C₁ ⟶ C₂) (g : C₂ ⟶ C₁),
        S.Homotopic (f ≫ g) (𝟙 C₁) ∧ S.Homotopic (g ≫ f) (𝟙 C₂) := .rfl
/-- Reflexivity of `ObjHomotopyEquiv`. -/
@[refl] theorem ObjHomotopyEquiv.refl {S : OneStepSystem C} (C₁ : C) : S.ObjHomotopyEquiv C₁ C₁ :=
  ⟨𝟙 C₁, 𝟙 C₁, by simp, by simp⟩
@[simp] theorem objHomotopyEquiv_self (S : OneStepSystem C) (C₁ : C) : S.ObjHomotopyEquiv C₁ C₁ :=
  .refl C₁
/-- Symmetry of `ObjHomotopyEquiv`. -/
@[symm] theorem ObjHomotopyEquiv.symm {S : OneStepSystem C} {C₁ C₂ : C}
    (h : S.ObjHomotopyEquiv C₁ C₂) : S.ObjHomotopyEquiv C₂ C₁ :=
  let ⟨f, g, hfg, hgf⟩ := h; ⟨g, f, hgf, hfg⟩
/-- Every categorical isomorphism `C₁ ≅ C₂` induces an `S`-homotopy equivalence. -/
theorem ObjHomotopyEquiv.of_iso {S : OneStepSystem C} {C₁ C₂ : C} (e : C₁ ≅ C₂) :
    S.ObjHomotopyEquiv C₁ C₂ := ⟨e.hom, e.inv, by simp, by simp⟩

/-- A system `S` of one-step homotopies is transitive if `S`-homotopy of morphisms is preserved by
pre-composition and post-composition. -/
def IsTransitive (S : OneStepSystem C) : Prop :=
  ∀ ⦃C₀ C₁ C₂ C₃ : C⦄ ⦃g₁ g₂ : C₁ ⟶ C₂⦄ (f : C₀ ⟶ C₁) (h : C₂ ⟶ C₃),
    S.Homotopic g₁ g₂ → S.Homotopic (f ≫ g₁) (f ≫ g₂) ∧ S.Homotopic (g₁ ≫ h) (g₂ ≫ h)
lemma isTransitive_def (S : OneStepSystem C) :
    S.IsTransitive =
      ∀ ⦃C₀ C₁ C₂ C₃ : C⦄ ⦃g₁ g₂ : C₁ ⟶ C₂⦄ (f : C₀ ⟶ C₁) (h : C₂ ⟶ C₃),
        S.Homotopic g₁ g₂ →
          S.Homotopic (f ≫ g₁) (f ≫ g₂) ∧ S.Homotopic (g₁ ≫ h) (g₂ ≫ h) := rfl
@[grind =] theorem isTransitive_iff {S : OneStepSystem C} :
    S.IsTransitive ↔
      ∀ ⦃C₀ C₁ C₂ C₃ : C⦄ ⦃g₁ g₂ : C₁ ⟶ C₂⦄ (f : C₀ ⟶ C₁) (h : C₂ ⟶ C₃),
        S.Homotopic g₁ g₂ →
          S.Homotopic (f ≫ g₁) (f ≫ g₂) ∧ S.Homotopic (g₁ ≫ h) (g₂ ≫ h) := .rfl
/-- Pre-composition (left whiskering) preserves `S`-homotopy in a transitive system. -/
theorem IsTransitive.whiskerLeft {S : OneStepSystem C} (hS : S.IsTransitive) {C₀ C₁ C₂ : C}
    (f : C₀ ⟶ C₁) {g₁ g₂ : C₁ ⟶ C₂} (hg : S.Homotopic g₁ g₂) : S.Homotopic (f ≫ g₁) (f ≫ g₂) :=
  (hS f (𝟙 C₂) hg).1
/-- Post-composition (right whiskering) preserves `S`-homotopy in a transitive system. -/
theorem IsTransitive.whiskerRight {S : OneStepSystem C} (hS : S.IsTransitive) {C₁ C₂ C₃ : C}
    {g₁ g₂ : C₁ ⟶ C₂} (hg : S.Homotopic g₁ g₂) (h : C₂ ⟶ C₃) : S.Homotopic (g₁ ≫ h) (g₂ ≫ h) :=
  (hS (𝟙 C₁) h hg).2
/-- Horizontal composition preserves `S`-homotopy in both arguments when `S` is transitive. -/
theorem IsTransitive.comp {S : OneStepSystem C} (hS : S.IsTransitive) {C₀ C₁ C₂ : C}
    {f₁ f₂ : C₀ ⟶ C₁} {g₁ g₂ : C₁ ⟶ C₂} (hf : S.Homotopic f₁ f₂) (hg : S.Homotopic g₁ g₂) :
    S.Homotopic (f₁ ≫ g₁) (f₂ ≫ g₂) :=
  (hS.whiskerRight hf g₁).trans (hS.whiskerLeft f₂ hg)

/-- Sufficient criterion for `IsTransitive`: pre- and post-composing any one-step homotopy yields
`S`-homotopic composites. -/
theorem IsTransitive.of_oneStep_homotopic {S : OneStepSystem C}
    (hleft : ∀ ⦃C₀ C₁ C₂ : C⦄ (f : C₀ ⟶ C₁) ⦃g₁ g₂ : C₁ ⟶ C₂⦄,
      S.OneStep g₁ g₂ → S.Homotopic (f ≫ g₁) (f ≫ g₂))
    (hright : ∀ ⦃C₁ C₂ C₃ : C⦄ ⦃g₁ g₂ : C₁ ⟶ C₂⦄ (h : C₂ ⟶ C₃),
      S.OneStep g₁ g₂ → S.Homotopic (g₁ ≫ h) (g₂ ≫ h)) :
    S.IsTransitive := by
  intro C₀ C₁ C₂ C₃ g₁ g₂ f h hg; induction hg with
  | rel _ _ hstep => exact ⟨hleft f hstep, hright h hstep⟩
  | refl => exact ⟨.refl _, .refl _⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ _ _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₁.2.trans ih₂.2⟩
/-- Sufficient criterion for `IsTransitive`: pre- and post-composition preserve directional
one-step homotopies. -/
theorem IsTransitive.of_oneStep {S : OneStepSystem C}
    (hleft : ∀ ⦃C₀ C₁ C₂ : C⦄ (f : C₀ ⟶ C₁) ⦃g₁ g₂ : C₁ ⟶ C₂⦄,
      S.OneStep g₁ g₂ → S.OneStep (f ≫ g₁) (f ≫ g₂))
    (hright : ∀ ⦃C₁ C₂ C₃ : C⦄ ⦃g₁ g₂ : C₁ ⟶ C₂⦄ (h : C₂ ⟶ C₃),
      S.OneStep g₁ g₂ → S.OneStep (g₁ ≫ h) (g₂ ≫ h)) :
    S.IsTransitive :=
  IsTransitive.of_oneStep_homotopic (fun ⦃_ _ _⦄ f ⦃_ _⦄ hg ↦ (hleft f hg).homotopic)
    (fun ⦃_ _ _⦄ ⦃_ _⦄ h hg ↦ (hright h hg).homotopic)

/-- Transitivity of `ObjHomotopyEquiv` when `S` is a transitive system. -/
theorem IsTransitive.objHomotopyEquiv_trans {S : OneStepSystem C} (hS : S.IsTransitive)
    {C₀ C₁ C₂ : C} (h₀₁ : S.ObjHomotopyEquiv C₀ C₁) (h₁₂ : S.ObjHomotopyEquiv C₁ C₂) :
    S.ObjHomotopyEquiv C₀ C₂ := by
  obtain ⟨f₁, g₁, hf₁g₁, hg₁f₁⟩ := h₀₁; obtain ⟨f₂, g₂, hf₂g₂, hg₂f₂⟩ := h₁₂
  refine ⟨f₁ ≫ f₂, g₂ ≫ g₁, ?_, ?_⟩
  · have hmid : S.Homotopic ((f₁ ≫ f₂) ≫ (g₂ ≫ g₁)) (f₁ ≫ g₁) := by
      simpa [Category.assoc] using hS.whiskerLeft f₁ (hS.whiskerRight hf₂g₂ g₁)
    exact hmid.trans hf₁g₁
  · have hmid : S.Homotopic ((g₂ ≫ g₁) ≫ (f₁ ≫ f₂)) (g₂ ≫ f₂) := by
      simpa [Category.assoc] using hS.whiskerLeft g₂ (hS.whiskerRight hg₁f₁ f₂)
    exact hmid.trans hg₂f₂
/-- When `S` is transitive, `S.ObjHomotopyEquiv` is an equivalence relation on the objects of
`C`. -/
theorem IsTransitive.equivalence_objHomotopyEquiv {S : OneStepSystem C} (hS : S.IsTransitive) :
    Equivalence S.ObjHomotopyEquiv :=
  ⟨ObjHomotopyEquiv.refl, ObjHomotopyEquiv.symm, hS.objHomotopyEquiv_trans⟩
/-- Setoid of `S`-homotopy equivalent objects for a transitive system `S`. -/
def IsTransitive.objHomotopyEquivSetoid {S : OneStepSystem C} (hS : S.IsTransitive) : Setoid C :=
  ⟨S.ObjHomotopyEquiv, hS.equivalence_objHomotopyEquiv⟩
@[simp] theorem IsTransitive.objHomotopyEquivSetoid_r_iff {S : OneStepSystem C}
    (hS : S.IsTransitive) {C₁ C₂ : C} :
    hS.objHomotopyEquivSetoid.r C₁ C₂ ↔ S.ObjHomotopyEquiv C₁ C₂ := .rfl

/-- Pulling back a transitive system of one-step homotopies along a full functor yields a
transitive system. -/
theorem IsTransitive.pullback {S : OneStepSystem D} (hS : S.IsTransitive) (μ : C ⥤ D) [μ.Full] :
    (S.pullback μ).IsTransitive := by
  intro C₀ C₁ C₂ C₃ g₁ g₂ f h hg
  simp only [pullback_homotopic_iff_of_full, μ.map_comp] at hg ⊢
  exact hS (μ.map f) (μ.map h) hg
/-- Every functor `μ : C ⥤ D` maps `(S.pullback μ)`-homotopy equivalent objects to `S`-homotopy
equivalent objects. -/
theorem ObjHomotopyEquiv.map_of_pullback {μ : C ⥤ D} {S : OneStepSystem D} {C₁ C₂ : C}
    (h : (S.pullback μ).ObjHomotopyEquiv C₁ C₂) : S.ObjHomotopyEquiv (μ.obj C₁) (μ.obj C₂) := by
  obtain ⟨f, g, hfg, hgf⟩ := h
  exact ⟨μ.map f, μ.map g, by simpa [μ.map_comp, μ.map_id] using hfg.map_of_pullback,
    by simpa [μ.map_comp, μ.map_id] using hgf.map_of_pullback⟩
/-- When `μ : C ⥤ D` is full, `C₁` and `C₂` are `(S.pullback μ)`-homotopy equivalent if and only
if `μ.obj C₁` and `μ.obj C₂` are `S`-homotopy equivalent. -/
theorem pullback_objHomotopyEquiv_iff_of_full {μ : C ⥤ D} [μ.Full] {S : OneStepSystem D}
    {C₁ C₂ : C} :
    (S.pullback μ).ObjHomotopyEquiv C₁ C₂ ↔ S.ObjHomotopyEquiv (μ.obj C₁) (μ.obj C₂) := by
  refine ⟨ObjHomotopyEquiv.map_of_pullback, fun ⟨f', g', hf'g', hg'f'⟩ ↦ ?_⟩
  refine ⟨μ.preimage f', μ.preimage g', ?_, ?_⟩
  · rw [pullback_homotopic_iff_of_full]; simpa [μ.map_comp, μ.map_preimage] using hf'g'
  · rw [pullback_homotopic_iff_of_full]; simpa [μ.map_comp, μ.map_preimage] using hg'f'

end Transitive

end OneStepSystem

/-! ### Cylinder functors and associated systems of one-step homotopies -/

/-- A cylinder functor on a category `C`, consisting of an endofunctor `cyl : C ⥤ C` equipped
with natural endpoint inclusions `ι₀, ι₁ : 𝟭 C ⟶ cyl` and a natural retraction `ρ : cyl ⟶ 𝟭 C`
satisfying `ι₀ ≫ ρ = 𝟙 (𝟭 C)` and `ι₁ ≫ ρ = 𝟙 (𝟭 C)`. -/
structure CylinderFunctor (C : Type u₁) [Category.{v₁} C] where
  /-- The underlying cylinder endofunctor `C ⥤ C`. -/
  cyl : C ⥤ C
  /-- The zero-endpoint natural inclusion `𝟭 C ⟶ cyl`. -/
  ι₀ : 𝟭 C ⟶ cyl
  /-- The one-endpoint natural inclusion `𝟭 C ⟶ cyl`. -/
  ι₁ : 𝟭 C ⟶ cyl
  /-- The natural retraction `cyl ⟶ 𝟭 C`. -/
  ρ : cyl ⟶ 𝟭 C
  /-- Retraction identity on the zero endpoint: `ι₀ ≫ ρ = 𝟙 (𝟭 C)`. -/
  ι₀_ρ : ι₀ ≫ ρ = 𝟙 (𝟭 C)
  /-- Retraction identity on the one endpoint: `ι₁ ≫ ρ = 𝟙 (𝟭 C)`. -/
  ι₁_ρ : ι₁ ≫ ρ = 𝟙 (𝟭 C)

namespace CylinderFunctor

variable {C : Type u₁} [Category.{v₁} C]

attribute [reassoc (attr := simp)] CylinderFunctor.ι₀_ρ CylinderFunctor.ι₁_ρ

@[reassoc (attr := simp)] theorem ι₀_app_ρ_app (Cyl : CylinderFunctor C) (X : C) :
    Cyl.ι₀.app X ≫ Cyl.ρ.app X = 𝟙 X := congrArg (fun α ↦ α.app X) Cyl.ι₀_ρ
@[reassoc (attr := simp)] theorem ι₁_app_ρ_app (Cyl : CylinderFunctor C) (X : C) :
    Cyl.ι₁.app X ≫ Cyl.ρ.app X = 𝟙 X := congrArg (fun α ↦ α.app X) Cyl.ι₁_ρ

/-- The trivial identity cylinder functor `𝟭 C` on any category `C`. -/
def id (C : Type u₁) [Category.{v₁} C] : CylinderFunctor C where
  cyl := 𝟭 C
  ι₀ := 𝟙 (𝟭 C)
  ι₁ := 𝟙 (𝟭 C)
  ρ := 𝟙 (𝟭 C)
  ι₀_ρ := Category.id_comp _
  ι₁_ρ := Category.id_comp _

/-- A morphism `F : Cyl.cyl.obj C₁ ⟶ C₂` is a one-step homotopy from `f` to `g` with respect to
`Cyl` if `Cyl.ι₀.app C₁ ≫ F = f` and `Cyl.ι₁.app C₁ ≫ F = g`. -/
def IsOneStepHomotopy (Cyl : CylinderFunctor C) {C₁ C₂ : C} (f g : C₁ ⟶ C₂)
    (F : Cyl.cyl.obj C₁ ⟶ C₂) : Prop :=
  Cyl.ι₀.app C₁ ≫ F = f ∧ Cyl.ι₁.app C₁ ≫ F = g
lemma isOneStepHomotopy_def (Cyl : CylinderFunctor C) {C₁ C₂ : C} (f g : C₁ ⟶ C₂)
    (F : Cyl.cyl.obj C₁ ⟶ C₂) :
    Cyl.IsOneStepHomotopy f g F = (Cyl.ι₀.app C₁ ≫ F = f ∧ Cyl.ι₁.app C₁ ≫ F = g) := rfl
@[simp, grind =] theorem isOneStepHomotopy_iff {Cyl : CylinderFunctor C} {C₁ C₂ : C}
    {f g : C₁ ⟶ C₂} {F : Cyl.cyl.obj C₁ ⟶ C₂} :
    Cyl.IsOneStepHomotopy f g F ↔ Cyl.ι₀.app C₁ ≫ F = f ∧ Cyl.ι₁.app C₁ ≫ F = g := .rfl
/-- Composing the cylinder retraction `Cyl.ρ.app C₁` with `f` gives a constant one-step homotopy
from `f` to `f`. -/
theorem isOneStepHomotopy_refl (Cyl : CylinderFunctor C) {C₁ C₂ : C} (f : C₁ ⟶ C₂) :
    Cyl.IsOneStepHomotopy f f (Cyl.ρ.app C₁ ≫ f) := ⟨by simp, by simp⟩
/-- Pre-composing a cylinder one-step homotopy `F` with `f : C₀ ⟶ C₁` via `Cyl.cyl.map f ≫ F`
yields a one-step homotopy from `f ≫ g₁` to `f ≫ g₂`. -/
theorem IsOneStepHomotopy.whiskerLeft {Cyl : CylinderFunctor C} {C₀ C₁ C₂ : C} (f : C₀ ⟶ C₁)
    {g₁ g₂ : C₁ ⟶ C₂} {F : Cyl.cyl.obj C₁ ⟶ C₂} (hF : Cyl.IsOneStepHomotopy g₁ g₂ F) :
    Cyl.IsOneStepHomotopy (f ≫ g₁) (f ≫ g₂) (Cyl.cyl.map f ≫ F) := by
  refine ⟨?_, ?_⟩
  · rw [← Category.assoc, ← Cyl.ι₀.naturality f, Functor.id_map, Category.assoc, hF.1]
  · rw [← Category.assoc, ← Cyl.ι₁.naturality f, Functor.id_map, Category.assoc, hF.2]
/-- Post-composing a cylinder one-step homotopy `F` with `h : C₂ ⟶ C₃` yields a one-step homotopy
from `g₁ ≫ h` to `g₂ ≫ h`. -/
theorem IsOneStepHomotopy.whiskerRight {Cyl : CylinderFunctor C} {C₁ C₂ C₃ : C}
    {g₁ g₂ : C₁ ⟶ C₂} {F : Cyl.cyl.obj C₁ ⟶ C₂} (hF : Cyl.IsOneStepHomotopy g₁ g₂ F)
    (h : C₂ ⟶ C₃) : Cyl.IsOneStepHomotopy (g₁ ≫ h) (g₂ ≫ h) (F ≫ h) :=
  ⟨by rw [← Category.assoc, hF.1], by rw [← Category.assoc, hF.2]⟩

/-- The system of one-step homotopies associated to a cylinder functor `Cyl`, with a directed
edge `f → g` whenever there exists `F : Cyl.cyl.obj C₁ ⟶ C₂` satisfying
`Cyl.IsOneStepHomotopy f g F`. -/
def toOneStepSystem (Cyl : CylinderFunctor C) : OneStepSystem C where
  homDigraph C₁ C₂ := ⟨fun f g ↦ ∃ F : Cyl.cyl.obj C₁ ⟶ C₂, Cyl.IsOneStepHomotopy f g F⟩
lemma toOneStepSystem_def (Cyl : CylinderFunctor C) :
    Cyl.toOneStepSystem =
      ⟨fun C₁ C₂ ↦ ⟨fun f g ↦ ∃ F : Cyl.cyl.obj C₁ ⟶ C₂, Cyl.IsOneStepHomotopy f g F⟩⟩ := rfl
@[simp, grind =] theorem toOneStepSystem_homDigraph_adj (Cyl : CylinderFunctor C) {C₁ C₂ : C}
    (f g : C₁ ⟶ C₂) :
    (Cyl.toOneStepSystem.homDigraph C₁ C₂).Adj f g ↔
      ∃ F : Cyl.cyl.obj C₁ ⟶ C₂, Cyl.IsOneStepHomotopy f g F := .rfl
@[simp, grind =] theorem toOneStepSystem_oneStep_iff (Cyl : CylinderFunctor C) {C₁ C₂ : C}
    {f g : C₁ ⟶ C₂} :
    Cyl.toOneStepSystem.OneStep f g ↔
      ∃ F : Cyl.cyl.obj C₁ ⟶ C₂, Cyl.IsOneStepHomotopy f g F := .rfl
/-- The system of one-step homotopies associated to any cylinder functor is reflexive on
morphisms. -/
theorem oneStep_refl (Cyl : CylinderFunctor C) {C₁ C₂ : C} (f : C₁ ⟶ C₂) :
    Cyl.toOneStepSystem.OneStep f f :=
  ⟨Cyl.ρ.app C₁ ≫ f, Cyl.isOneStepHomotopy_refl f⟩
/-- The system of one-step homotopies associated to any cylinder functor is transitive. -/
theorem isTransitive_toOneStepSystem (Cyl : CylinderFunctor C) :
    Cyl.toOneStepSystem.IsTransitive :=
  OneStepSystem.IsTransitive.of_oneStep
    (fun ⦃_ _ _⦄ f ⦃_ _⦄ ⟨F, hF⟩ ↦ ⟨Cyl.cyl.map f ≫ F, hF.whiskerLeft f⟩)
    (fun ⦃_ _ _⦄ ⦃_ _⦄ h ⟨F, hF⟩ ↦ ⟨F ≫ h, hF.whiskerRight h⟩)
/-- Object homotopy equivalence with respect to `Cyl.toOneStepSystem` is an equivalence
relation. -/
theorem equivalence_objHomotopyEquiv (Cyl : CylinderFunctor C) :
    Equivalence Cyl.toOneStepSystem.ObjHomotopyEquiv :=
  Cyl.isTransitive_toOneStepSystem.equivalence_objHomotopyEquiv

end CylinderFunctor

end Papers.arxiv_2411_04572
