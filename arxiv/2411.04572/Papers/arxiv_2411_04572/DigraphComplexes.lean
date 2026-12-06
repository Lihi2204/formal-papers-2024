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

public import PaperLib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2411_04572.OneStepHomotopy
public import Papers.arxiv_2411_04572.PathCategories

/-!
# Regular Path Complexes and Directed Flag Complexes from Digraphs

This module formalizes Section 2.2 of Chaplin, Harrington, and Tillmann (`arXiv:2411.04572v1`),
constructing ordered simplicial complexes and regular path complexes from directed graphs and
relating their categories of morphisms under standard Lean axioms:

1. **Directed cliques and the directed flag complex (`dFl`)**: `IsDirectedClique`, simplification
   on loopless digraphs (`isDirectedClique_iff_of_isLoopless`), and the ordered simplicial complex
   `dFl G : OrderedSimplicialComplex V` with degree-`0`, `1`, `2`, and general-`k` membership.
2. **Triangle-collapsing digraph maps and categories of simple digraphs**:
   `IsTriangleCollapsingDigraphMap` and the bundled large categories `WkDgr`, `TcDgr`, and `StDgr`
   of simple (`Digraph.IsLoopless`) digraphs together with wide subcategory inclusions
   `stDgrToTcDgr`, `tcDgrToWkDgr`, and `stDgrToWkDgr`.
3. **Functoriality of the directed flag complex**: characterizations of weak, strong, and
   triangle-collapsing digraph maps via simplicial morphisms into `dFl H` (for any intermediate
   `1`-skeleton subcomplex `(dFl G).skeleton 1 ≤ K ≤ dFl G`), and full-and-faithful functors
   `dFlWkFunctor`, `dFlTcFunctor`, and `dFlStFunctor`.
4. **Allowed path complexes (`allowedPathComplex`) and the compass digraph**:
   `allowedPathComplex G`, regularity characterization
   `(allowedPathComplex G).IsRegular ↔ G.IsLoopless`, and the public four-vertex `compassDigraph`
   on `CompassVertex` (`{N, S, E, W}`) separating `allowedPathComplex` from `dFl`.
5. **Functoriality of `allowedPathComplex`, subfunctor inclusion, and diagram commutativity**:
   weak and strong path-morphism characterizations of digraph maps, full-and-faithful functors
   `allowedWkFunctor` and `allowedStFunctor`, the monic subfunctor transformations
   `dFlSubfunctorAllowed` and `dFlStSubfunctorAllowed`, and commutativity of all subcategory and
   functor squares.

## Main declarations

- `IsDirectedClique`, `dFl`, `IsTriangleCollapsingDigraphMap`
- `WkDgr`, `TcDgr`, `StDgr`, `stDgrToTcDgr`, `tcDgrToWkDgr`, `stDgrToWkDgr`
- `dFlWkFunctor`, `dFlTcFunctor`, `dFlStFunctor`
- `allowedPathComplex`, `isRegular_allowedPathComplex`, `CompassVertex`, `compassDigraph`
- `allowedWkFunctor`, `allowedStFunctor`, `dFlSubfunctorAllowed`, `dFlStSubfunctorAllowed`

## Source correspondence (`ms.tex`, Section 2.2, lines 307–475)

- Directed cliques & `dFl` (lines 323–328): `IsDirectedClique`,
  `isDirectedClique_iff_of_isLoopless`, `dFl`.
- Digraph maps & categories (lines 331–339): `IsTriangleCollapsingDigraphMap`, `WkDgr`, `TcDgr`,
  `StDgr`, `stDgrToTcDgr`, `tcDgrToWkDgr`, `stDgrToWkDgr`.
- Lemma 2.16 (lines 341–367):
  `isWeakDigraphMap_iff_isWeakSimplicialMorphism_of_skeleton_le`,
  `isWeakDigraphMap_iff_exists_isWeakSimplicialMorphism`,
  `isStrongDigraphMap_iff_isStrongSimplicialMorphism_of_skeleton_le`,
  `isStrongDigraphMap_iff_exists_isStrongSimplicialMorphism`,
  `isTriangleCollapsingDigraphMap_iff_isTriangleCollapsingSimplicialMorphism_dFl`,
  `dFlWkFunctor`, `dFlTcFunctor`, `dFlStFunctor`.
- Allowed path complex & Example 2.18 (Figure 1, lines 373–417):
  `allowedPathComplex`, `isRegular_allowedPathComplex`, `CompassVertex`, `compassDigraph`,
  `allowedPathComplex_compassDigraph_ne_dFl`, `triple_NEW_and_NWE_mem_dFl_compassDigraph`.
- Lemma 2.19 (lines 420–427):
  `isWeakDigraphMap_iff_isWeakPathMorphism_of_skeleton_le`,
  `isWeakDigraphMap_iff_exists_isWeakPathMorphism`,
  `isStrongDigraphMap_iff_isStrongPathMorphism_of_skeleton_le`,
  `isStrongDigraphMap_iff_exists_isStrongPathMorphism`, `allowedWkFunctor`, `allowedStFunctor`.
- Lemma 2.20 & Figure 2 (lines 432–475):
  `dFl_toPathComplex_le_allowedPathComplex`, `dFlSubfunctorAllowed`, `dFlStSubfunctorAllowed`,
  and functor square commutativity theorems.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_04572

open CategoryTheory

universe u v w

/-! ### Directed cliques and the directed flag complex -/

section DirectedFlagComplex
variable {V : Type u}

/-- An elementary `k`-path `p` is a directed clique in `G` if its vertices are pairwise distinct
and `G.Adj (p i) (p j)` holds whenever `i < j`. -/
@[expose] def IsDirectedClique (G : Digraph V) {k : ℕ} (p : ElementaryPath V k) : Prop :=
  p.IsSimplicial ∧ ∀ ⦃i j : Fin (k + 1)⦄, i < j → G.Adj (p i) (p j)
lemma isDirectedClique_def (G : Digraph V) {k : ℕ} (p : ElementaryPath V k) :
    IsDirectedClique G p = (p.IsSimplicial ∧ ∀ ⦃i j : Fin (k + 1)⦄, i < j → G.Adj (p i) (p j)) :=
  rfl
@[grind =] theorem isDirectedClique_iff {G : Digraph V} {k : ℕ} {p : ElementaryPath V k} :
    IsDirectedClique G p ↔ p.IsSimplicial ∧ ∀ ⦃i j : Fin (k + 1)⦄, i < j → G.Adj (p i) (p j) :=
  .rfl

/-- On a loopless digraph `G`, the simpliciality condition in `IsDirectedClique G p` follows
automatically from strict monotonicity along directed edges. -/
theorem isDirectedClique_iff_of_isLoopless {G : Digraph V} (hG : G.IsLoopless) {k : ℕ}
    {p : ElementaryPath V k} :
    IsDirectedClique G p ↔ ∀ ⦃i j : Fin (k + 1)⦄, i < j → G.Adj (p i) (p j) := by
  refine ⟨fun hp ↦ hp.2, fun hadj ↦ ⟨fun i j hij ↦ ?_, hadj⟩⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim (hG.ne_of_adj (hadj hlt) hij)
  · rfl
  · exact False.elim (hG.ne_of_adj (hadj hgt) hij.symm)

/-- Loopless truncation leaves `IsDirectedClique` unchanged. -/
@[simp] theorem isDirectedClique_loopless_iff {G : Digraph V} {k : ℕ} {p : ElementaryPath V k} :
    IsDirectedClique G.loopless p ↔ IsDirectedClique G p :=
  ⟨fun ⟨hsim, hadj⟩ ↦ ⟨hsim, fun _ _ hij ↦ (hadj hij).1⟩,
    fun ⟨hsim, hadj⟩ ↦ ⟨hsim, fun _ _ hij ↦ ⟨hadj hij, fun heq ↦ hij.ne (hsim heq)⟩⟩⟩
/-- Deleting any vertex of a directed `(k + 1)`-clique produces a directed `k`-clique. -/
theorem IsDirectedClique.deleteVertex {G : Digraph V} {k : ℕ} {p : ElementaryPath V (k + 1)}
    (hp : IsDirectedClique G p) (m : Fin (k + 2)) : IsDirectedClique G (p.deleteVertex m) :=
  ⟨hp.1.deleteVertex m, fun _ _ hij ↦ hp.2 ((Fin.succAboveOrderEmb m).strictMono hij)⟩
/-- Every singleton `0`-path is a directed clique. -/
@[simp] theorem isDirectedClique_singleton (G : Digraph V) (v : V) :
    IsDirectedClique G (ElementaryPath.singleton v) :=
  ⟨ElementaryPath.isSimplicial_singleton v,
    fun i j hij ↦ absurd ((Fin.eq_zero i).trans (Fin.eq_zero j).symm ▸ hij) (lt_irrefl _)⟩

/-- An elementary `1`-path `(u, v)` is a directed clique iff `u ≠ v` and `G.Adj u v`. -/
@[simp, grind =] theorem isDirectedClique_pair_iff {G : Digraph V} {u v : V} :
    IsDirectedClique G (ElementaryPath.pair u v) ↔ u ≠ v ∧ G.Adj u v := by
  rw [isDirectedClique_iff, ElementaryPath.isSimplicial_pair_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ by simpa using h (show (0 : Fin 2) < 1 by decide), ?_⟩
  rintro huv ⟨i, hi⟩ ⟨j, hj⟩ hij; have hij' : i < j := hij
  match i, hi, j, hj with
  | 0, _, 1, _ => exact huv
  | 0, _, 0, _ | 1, _, 0, _ | 1, _, 1, _ => omega

/-- An elementary `2`-path `(u, v, w)` is a directed clique iff `u, v, w` are pairwise distinct
and `G.Adj u v`, `G.Adj u w`, and `G.Adj v w` hold. -/
@[grind =] theorem isDirectedClique_triple_iff {G : Digraph V} {u v w : V} :
    IsDirectedClique G (ElementaryPath.triple u v w) ↔
      u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ G.Adj u v ∧ G.Adj u w ∧ G.Adj v w := by
  constructor
  · rintro ⟨hsim, hadj⟩
    exact ⟨fun h ↦ absurd (@hsim 0 1 h) (by decide), fun h ↦ absurd (@hsim 0 2 h) (by decide),
      fun h ↦ absurd (@hsim 1 2 h) (by decide),
      by simpa using hadj (show (0 : Fin 3) < 1 by decide),
      by simpa using hadj (show (0 : Fin 3) < 2 by decide),
      by simpa using hadj (show (1 : Fin 3) < 2 by decide)⟩
  · rintro ⟨huv, huw, hvw, hadj01, hadj02, hadj12⟩
    refine ⟨fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ ?_, fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ ?_⟩
    · match i, hi, j, hj with
      | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ => rfl
      | 0, _, 1, _ => exact absurd hij huv | 1, _, 0, _ => exact absurd hij.symm huv
      | 0, _, 2, _ => exact absurd hij huw | 2, _, 0, _ => exact absurd hij.symm huw
      | 1, _, 2, _ => exact absurd hij hvw | 2, _, 1, _ => exact absurd hij.symm hvw
    · have hij' : i < j := hij
      match i, hi, j, hj with
      | 0, _, 1, _ => exact hadj01 | 0, _, 2, _ => exact hadj02 | 1, _, 2, _ => exact hadj12
      | 0, _, 0, _ | 1, _, 0, _ | 1, _, 1, _ | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ => omega

/-- The directed flag complex `dFl G` of a digraph `G`, whose `k`-simplices are all directed
cliques of length `k` in `G`. -/
@[expose] def dFl (G : Digraph V) : OrderedSimplicialComplex V where
  simplices _ := {p | IsDirectedClique G p}
  isSimplicial hp := hp.1
  singleton_mem := isDirectedClique_singleton G
  deleteVertex_mem m hp := hp.deleteVertex m
@[simp, grind =] theorem mem_dFl_simplices {G : Digraph V} {k : ℕ} {p : ElementaryPath V k} :
    p ∈ (dFl G).simplices k ↔ IsDirectedClique G p := .rfl
/-- On a loopless digraph `G`, `p ∈ (dFl G).simplices k` iff `G.Adj (p i) (p j)` whenever
`i < j`. -/
theorem mem_dFl_simplices_of_isLoopless {G : Digraph V} (hG : G.IsLoopless) {k : ℕ}
    {p : ElementaryPath V k} :
    p ∈ (dFl G).simplices k ↔ ∀ ⦃i j : Fin (k + 1)⦄, i < j → G.Adj (p i) (p j) :=
  isDirectedClique_iff_of_isLoopless hG
/-- Every singleton `0`-path belongs to `(dFl G).simplices 0`. -/
theorem singleton_mem_dFl (G : Digraph V) (v : V) :
    ElementaryPath.singleton v ∈ (dFl G).simplices 0 := (dFl G).singleton_mem v
/-- Membership of a `1`-path `(u, v)` in `(dFl G).simplices 1`. -/
@[grind =] theorem pair_mem_dFl_iff {G : Digraph V} {u v : V} :
    ElementaryPath.pair u v ∈ (dFl G).simplices 1 ↔ u ≠ v ∧ G.Adj u v :=
  isDirectedClique_pair_iff
/-- On a loopless digraph `G`, `(u, v) ∈ (dFl G).simplices 1` iff `G.Adj u v`. -/
theorem pair_mem_dFl_iff_of_isLoopless {G : Digraph V} (hG : G.IsLoopless) {u v : V} :
    ElementaryPath.pair u v ∈ (dFl G).simplices 1 ↔ G.Adj u v := by
  rw [pair_mem_dFl_iff]; exact ⟨fun h ↦ h.2, fun huv ↦ ⟨hG.ne_of_adj huv, huv⟩⟩
/-- Membership of a `2`-path `(u, v, w)` in `(dFl G).simplices 2`. -/
@[grind =] theorem triple_mem_dFl_iff {G : Digraph V} {u v w : V} :
    ElementaryPath.triple u v w ∈ (dFl G).simplices 2 ↔
      u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ G.Adj u v ∧ G.Adj u w ∧ G.Adj v w :=
  isDirectedClique_triple_iff
/-- On a loopless digraph `G`, `(u, v, w) ∈ (dFl G).simplices 2` iff `G.Adj u v`, `G.Adj u w`,
and `G.Adj v w`. -/
theorem triple_mem_dFl_iff_of_isLoopless {G : Digraph V} (hG : G.IsLoopless) {u v w : V} :
    ElementaryPath.triple u v w ∈ (dFl G).simplices 2 ↔ G.Adj u v ∧ G.Adj u w ∧ G.Adj v w := by
  rw [triple_mem_dFl_iff]
  exact ⟨fun h ↦ ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩,
    fun ⟨huv, huw, hvw⟩ ↦ ⟨hG.ne_of_adj huv, hG.ne_of_adj huw, hG.ne_of_adj hvw, huv, huw, hvw⟩⟩

end DirectedFlagComplex

/-! ### Triangle-collapsing digraph maps and categories of simple digraphs -/

section DigraphCategories

/-- A vertex map `f : V₁ → V₂` is a triangle-collapsing digraph map from `G₁` to `G₂` if it is a
weak digraph map and collapses every directed `3`-clique `(v₀, v₁, v₂)` in `G₁` satisfying
`f v₀ = f v₂` to a single vertex `f v₀ = f v₁ = f v₂`. -/
@[expose] def IsTriangleCollapsingDigraphMap {V₁ : Type u} {V₂ : Type v} (G₁ : Digraph V₁)
    (G₂ : Digraph V₂) (f : V₁ → V₂) : Prop :=
  IsWeakDigraphMap G₁ G₂ f ∧
    ∀ v₀ v₁ v₂ : V₁, ElementaryPath.triple v₀ v₁ v₂ ∈ (dFl G₁).simplices 2 →
      f v₀ = f v₂ → f v₀ = f v₁ ∧ f v₁ = f v₂
lemma isTriangleCollapsingDigraphMap_def {V₁ : Type u} {V₂ : Type v} (G₁ : Digraph V₁)
    (G₂ : Digraph V₂) (f : V₁ → V₂) :
    IsTriangleCollapsingDigraphMap G₁ G₂ f =
      (IsWeakDigraphMap G₁ G₂ f ∧
        ∀ v₀ v₁ v₂ : V₁, ElementaryPath.triple v₀ v₁ v₂ ∈ (dFl G₁).simplices 2 →
          f v₀ = f v₂ → f v₀ = f v₁ ∧ f v₁ = f v₂) := rfl
@[grind =] theorem isTriangleCollapsingDigraphMap_iff {V₁ : Type u} {V₂ : Type v}
    {G₁ : Digraph V₁} {G₂ : Digraph V₂} {f : V₁ → V₂} :
    IsTriangleCollapsingDigraphMap G₁ G₂ f ↔
      IsWeakDigraphMap G₁ G₂ f ∧
        ∀ v₀ v₁ v₂ : V₁, ElementaryPath.triple v₀ v₁ v₂ ∈ (dFl G₁).simplices 2 →
          f v₀ = f v₂ → f v₀ = f v₁ ∧ f v₁ = f v₂ := .rfl
/-- Every triangle-collapsing digraph map is a weak digraph map. -/
theorem IsTriangleCollapsingDigraphMap.isWeakDigraphMap {V₁ : Type u} {V₂ : Type v}
    {G₁ : Digraph V₁} {G₂ : Digraph V₂} {f : V₁ → V₂}
    (hf : IsTriangleCollapsingDigraphMap G₁ G₂ f) : IsWeakDigraphMap G₁ G₂ f := hf.1
/-- The identity vertex map is a triangle-collapsing digraph map. -/
@[simp] theorem isTriangleCollapsingDigraphMap_id {V : Type u} (G : Digraph V) :
    IsTriangleCollapsingDigraphMap G G id :=
  ⟨isWeakDigraphMap_id G, fun _ _ _ hp h02 ↦ absurd h02 (triple_mem_dFl_iff.mp hp).2.1⟩
/-- Every constant vertex map is a triangle-collapsing digraph map. -/
@[simp] theorem isTriangleCollapsingDigraphMap_const {V₁ : Type u} {V₂ : Type v}
    (G₁ : Digraph V₁) (G₂ : Digraph V₂) (c : V₂) :
    IsTriangleCollapsingDigraphMap G₁ G₂ (fun _ ↦ c) :=
  ⟨isWeakDigraphMap_const G₁ G₂ c, fun _ _ _ _ _ ↦ ⟨rfl, rfl⟩⟩
/-- Every injective weak digraph map is triangle-collapsing. -/
theorem IsWeakDigraphMap.isTriangleCollapsingDigraphMap_of_injective {V₁ : Type u} {V₂ : Type v}
    {G₁ : Digraph V₁} {G₂ : Digraph V₂} {f : V₁ → V₂} (hf : IsWeakDigraphMap G₁ G₂ f)
    (hinj : Function.Injective f) : IsTriangleCollapsingDigraphMap G₁ G₂ f :=
  ⟨hf, fun _ _ _ hp h02 ↦ absurd (hinj h02) (triple_mem_dFl_iff.mp hp).2.1⟩
/-- Every strong digraph map into a loopless digraph is triangle-collapsing. -/
theorem IsStrongDigraphMap.isTriangleCollapsingDigraphMap {V₁ : Type u} {V₂ : Type v}
    {G₁ : Digraph V₁} {G₂ : Digraph V₂} {f : V₁ → V₂} (hf : IsStrongDigraphMap G₁ G₂ f)
    (hG₂ : G₂.IsLoopless) : IsTriangleCollapsingDigraphMap G₁ G₂ f :=
  ⟨hf.isWeakDigraphMap, fun _ _ _ hp h02 ↦
    absurd h02 (hG₂.ne_of_adj (hf (triple_mem_dFl_iff.mp hp).2.2.2.2.1))⟩

/-- Triangle-collapsing digraph maps compose under function composition. -/
theorem IsTriangleCollapsingDigraphMap.comp {V₁ : Type u} {V₂ : Type v} {V₃ : Type w}
    {G₁ : Digraph V₁} {G₂ : Digraph V₂} {G₃ : Digraph V₃} {g : V₂ → V₃} {f : V₁ → V₂}
    (hg : IsTriangleCollapsingDigraphMap G₂ G₃ g)
    (hf : IsTriangleCollapsingDigraphMap G₁ G₂ f) :
    IsTriangleCollapsingDigraphMap G₁ G₃ (g ∘ f) := by
  refine ⟨hg.1.comp hf.1, fun v₀ v₁ v₂ hp h02 ↦ ?_⟩
  by_cases hf02 : f v₀ = f v₂
  · obtain ⟨h01, h12⟩ := hf.2 v₀ v₁ v₂ hp hf02
    exact ⟨congrArg g h01, congrArg g h12⟩
  · by_cases hf01 : f v₀ = f v₁
    · exact ⟨congrArg g hf01, (congrArg g hf01).symm.trans h02⟩
    · by_cases hf12 : f v₁ = f v₂
      · exact ⟨h02.trans (congrArg g hf12).symm, congrArg g hf12⟩
      · obtain ⟨_, _, _, hadj01, hadj02, hadj12⟩ := triple_mem_dFl_iff.mp hp
        have htr : ElementaryPath.triple (f v₀) (f v₁) (f v₂) ∈ (dFl G₂).simplices 2 :=
          triple_mem_dFl_iff.mpr ⟨hf01, hf02, hf12, (hf.1 hadj01).resolve_left hf01,
            (hf.1 hadj02).resolve_left hf02, (hf.1 hadj12).resolve_left hf12⟩
        exact hg.2 (f v₀) (f v₁) (f v₂) htr h02

/-- Bundled object of `WkDgr`: a simple (`IsLoopless`) digraph with weak digraph maps. -/
structure WkDgr : Type (u + 1) where
  /-- Underlying vertex type. -/
  V : Type u
  /-- Underlying directed graph on `V`. -/
  digraph : Digraph V
  /-- Absence of self-loops (`simple` digraph assumption). -/
  isLoopless : digraph.IsLoopless

namespace WkDgr
/-- Morphisms in `WkDgr` are weak digraph maps. -/
@[ext] structure Hom (X Y : WkDgr.{u}) : Type u where
  /-- Underlying vertex map. -/
  toFun : X.V → Y.V
  /-- Weak digraph map property. -/
  isWeakDigraphMap : IsWeakDigraphMap X.digraph Y.digraph toFun
/-- Coercion of a `WkDgr` morphism to its underlying vertex map. -/
instance instCoeFunHom {X Y : WkDgr.{u}} : CoeFun (Hom X Y) (fun _ ↦ X.V → Y.V) := ⟨Hom.toFun⟩
/-- Large category of simple digraphs with weak digraph maps. -/
instance instLargeCategory : LargeCategory WkDgr.{u} where
  Hom := Hom
  id X := ⟨id, isWeakDigraphMap_id X.digraph⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.isWeakDigraphMap.comp f.isWeakDigraphMap⟩
@[simp, grind =] lemma id_toFun (X : WkDgr.{u}) : Hom.toFun (𝟙 X) = id := rfl
@[simp, grind =] lemma comp_toFun {X Y Z : WkDgr.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.toFun (f ≫ g) = g.toFun ∘ f.toFun := rfl
end WkDgr

/-- Bundled object of `TcDgr`: a simple (`IsLoopless`) digraph with triangle-collapsing digraph
maps. -/
structure TcDgr : Type (u + 1) where
  /-- Underlying vertex type. -/
  V : Type u
  /-- Underlying directed graph on `V`. -/
  digraph : Digraph V
  /-- Absence of self-loops (`simple` digraph assumption). -/
  isLoopless : digraph.IsLoopless

namespace TcDgr
/-- Morphisms in `TcDgr` are triangle-collapsing digraph maps. -/
@[ext] structure Hom (X Y : TcDgr.{u}) : Type u where
  /-- Underlying vertex map. -/
  toFun : X.V → Y.V
  /-- Triangle-collapsing digraph map property. -/
  isTriangleCollapsingDigraphMap : IsTriangleCollapsingDigraphMap X.digraph Y.digraph toFun
/-- Coercion of a `TcDgr` morphism to its underlying vertex map. -/
instance instCoeFunHom {X Y : TcDgr.{u}} : CoeFun (Hom X Y) (fun _ ↦ X.V → Y.V) := ⟨Hom.toFun⟩
/-- Large category of simple digraphs with triangle-collapsing digraph maps. -/
instance instLargeCategory : LargeCategory TcDgr.{u} where
  Hom := Hom
  id X := ⟨id, isTriangleCollapsingDigraphMap_id X.digraph⟩
  comp f g :=
    ⟨g.toFun ∘ f.toFun, g.isTriangleCollapsingDigraphMap.comp f.isTriangleCollapsingDigraphMap⟩
@[simp, grind =] lemma id_toFun (X : TcDgr.{u}) : Hom.toFun (𝟙 X) = id := rfl
@[simp, grind =] lemma comp_toFun {X Y Z : TcDgr.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.toFun (f ≫ g) = g.toFun ∘ f.toFun := rfl
end TcDgr

/-- Bundled object of `StDgr`: a simple (`IsLoopless`) digraph with strong digraph maps. -/
structure StDgr : Type (u + 1) where
  /-- Underlying vertex type. -/
  V : Type u
  /-- Underlying directed graph on `V`. -/
  digraph : Digraph V
  /-- Absence of self-loops (`simple` digraph assumption). -/
  isLoopless : digraph.IsLoopless

namespace StDgr
/-- Morphisms in `StDgr` are strong digraph maps. -/
@[ext] structure Hom (X Y : StDgr.{u}) : Type u where
  /-- Underlying vertex map. -/
  toFun : X.V → Y.V
  /-- Strong digraph map property. -/
  isStrongDigraphMap : IsStrongDigraphMap X.digraph Y.digraph toFun
/-- Coercion of a `StDgr` morphism to its underlying vertex map. -/
instance instCoeFunHom {X Y : StDgr.{u}} : CoeFun (Hom X Y) (fun _ ↦ X.V → Y.V) := ⟨Hom.toFun⟩
/-- Large category of simple digraphs with strong digraph maps. -/
instance instLargeCategory : LargeCategory StDgr.{u} where
  Hom := Hom
  id X := ⟨id, isStrongDigraphMap_id X.digraph⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.isStrongDigraphMap.comp f.isStrongDigraphMap⟩
@[simp, grind =] lemma id_toFun (X : StDgr.{u}) : Hom.toFun (𝟙 X) = id := rfl
@[simp, grind =] lemma comp_toFun {X Y Z : StDgr.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.toFun (f ≫ g) = g.toFun ∘ f.toFun := rfl
end StDgr

/-- Wide subcategory inclusion `StDgr ⥤ TcDgr`. -/
@[expose] def stDgrToTcDgr : StDgr.{u} ⥤ TcDgr.{u} where
  obj X := ⟨X.V, X.digraph, X.isLoopless⟩
  map {X Y} f := ⟨f.toFun, f.isStrongDigraphMap.isTriangleCollapsingDigraphMap Y.isLoopless⟩
/-- Faithfulness of `stDgrToTcDgr`. -/
instance instFaithfulStDgrToTcDgr : stDgrToTcDgr.{u}.Faithful :=
  ⟨fun h ↦ StDgr.Hom.ext (congrArg TcDgr.Hom.toFun h)⟩

/-- Wide subcategory inclusion `TcDgr ⥤ WkDgr`. -/
@[expose] def tcDgrToWkDgr : TcDgr.{u} ⥤ WkDgr.{u} where
  obj X := ⟨X.V, X.digraph, X.isLoopless⟩
  map f := ⟨f.toFun, f.isTriangleCollapsingDigraphMap.isWeakDigraphMap⟩
/-- Faithfulness of `tcDgrToWkDgr`. -/
instance instFaithfulTcDgrToWkDgr : tcDgrToWkDgr.{u}.Faithful :=
  ⟨fun h ↦ TcDgr.Hom.ext (congrArg WkDgr.Hom.toFun h)⟩

/-- Wide subcategory inclusion `StDgr ⥤ WkDgr`. -/
@[expose] def stDgrToWkDgr : StDgr.{u} ⥤ WkDgr.{u} where
  obj X := ⟨X.V, X.digraph, X.isLoopless⟩
  map f := ⟨f.toFun, f.isStrongDigraphMap.isWeakDigraphMap⟩
/-- Faithfulness of `stDgrToWkDgr`. -/
instance instFaithfulStDgrToWkDgr : stDgrToWkDgr.{u}.Faithful :=
  ⟨fun h ↦ StDgr.Hom.ext (congrArg WkDgr.Hom.toFun h)⟩

@[simp] theorem stDgrToTcDgr_comp_tcDgrToWkDgr :
    stDgrToTcDgr.{u} ⋙ tcDgrToWkDgr.{u} = stDgrToWkDgr.{u} := rfl

end DigraphCategories

/-! ### Functoriality of the directed flag complex -/

section DFlFunctoriality
variable {V₁ : Type u} {V₂ : Type v}

/-- Every weak digraph map `f : G → H` induces a weak simplicial morphism `dFl G → dFl H`. -/
theorem IsWeakDigraphMap.isWeakSimplicialMorphism_dFl {G : Digraph V₁} {H : Digraph V₂}
    {f : V₁ → V₂} (hf : IsWeakDigraphMap G H f) : IsWeakSimplicialMorphism (dFl G) (dFl H) f := by
  intro k p hp; by_cases hsim : (p.map f).IsSimplicial
  · exact .inr ⟨hsim, fun _ _ hij ↦ (hf (hp.2 hij)).resolve_left fun heq ↦ hij.ne (hsim heq)⟩
  · exact .inl hsim

/-- For any simplicial complex `K` satisfying `(dFl G).skeleton 1 ≤ K ≤ dFl G`, `f` is a weak
digraph map `G → H` if and only if `f` is a weak simplicial morphism `K → dFl H`. -/
theorem isWeakDigraphMap_iff_isWeakSimplicialMorphism_of_skeleton_le {G : Digraph V₁}
    {H : Digraph V₂} {K : OrderedSimplicialComplex V₁} (hlo : (dFl G).skeleton 1 ≤ K)
    (hhi : K ≤ dFl G) {f : V₁ → V₂} :
    IsWeakDigraphMap G H f ↔ IsWeakSimplicialMorphism K (dFl H) f := by
  refine ⟨fun hf k p hp ↦ hf.isWeakSimplicialMorphism_dFl k p (hhi k p hp), fun hf u v huv ↦ ?_⟩
  by_cases huv_eq : u = v
  · exact .inl (congrArg f huv_eq)
  · have hmem := hlo 1 _ ⟨pair_mem_dFl_iff.mpr ⟨huv_eq, huv⟩, le_rfl⟩
    rcases hf 1 _ hmem with hns | hclq
    · rw [ElementaryPath.map_pair, ElementaryPath.isSimplicial_pair_iff, Classical.not_not] at hns
      exact .inl hns
    · rw [ElementaryPath.map_pair, mem_dFl_simplices, isDirectedClique_pair_iff] at hclq
      exact .inr hclq.2

/-- A vertex map `f` is a weak digraph map `G → H` iff `f` is a weak simplicial morphism
`K → dFl H` for some ordered simplicial complex `(dFl G).skeleton 1 ≤ K ≤ dFl G`. -/
theorem isWeakDigraphMap_iff_exists_isWeakSimplicialMorphism {G : Digraph V₁} {H : Digraph V₂}
    {f : V₁ → V₂} :
    IsWeakDigraphMap G H f ↔
      ∃ K : OrderedSimplicialComplex V₁,
        (dFl G).skeleton 1 ≤ K ∧ K ≤ dFl G ∧ IsWeakSimplicialMorphism K (dFl H) f :=
  ⟨fun hf ↦ ⟨dFl G, fun _ _ hp ↦ hp.1, le_rfl, hf.isWeakSimplicialMorphism_dFl⟩,
    fun ⟨_, hlo, hhi, hf⟩ ↦
      (isWeakDigraphMap_iff_isWeakSimplicialMorphism_of_skeleton_le hlo hhi).mpr hf⟩
/-- Specialization of `isWeakDigraphMap_iff_isWeakSimplicialMorphism_of_skeleton_le` to
`K = dFl G`. -/
theorem isWeakDigraphMap_iff_isWeakSimplicialMorphism_dFl {G : Digraph V₁} {H : Digraph V₂}
    {f : V₁ → V₂} : IsWeakDigraphMap G H f ↔ IsWeakSimplicialMorphism (dFl G) (dFl H) f :=
  isWeakDigraphMap_iff_isWeakSimplicialMorphism_of_skeleton_le (fun _ _ hp ↦ hp.1) le_rfl

/-- Every strong digraph map `f : G → H` into a loopless digraph `H` induces a strong simplicial
morphism `dFl G → dFl H`. -/
theorem IsStrongDigraphMap.isStrongSimplicialMorphism_dFl {G : Digraph V₁} {H : Digraph V₂}
    (hH : H.IsLoopless) {f : V₁ → V₂} (hf : IsStrongDigraphMap G H f) :
    IsStrongSimplicialMorphism (dFl G) (dFl H) f :=
  fun _ _ hp ↦ (mem_dFl_simplices_of_isLoopless hH).mpr fun _ _ hij ↦ hf (hp.2 hij)

/-- Between loopless digraphs `G` and `H`, for any `(dFl G).skeleton 1 ≤ K ≤ dFl G`, `f` is a
strong digraph map `G → H` iff `f` is a strong simplicial morphism `K → dFl H`. -/
theorem isStrongDigraphMap_iff_isStrongSimplicialMorphism_of_skeleton_le {G : Digraph V₁}
    {H : Digraph V₂} (hG : G.IsLoopless) (hH : H.IsLoopless) {K : OrderedSimplicialComplex V₁}
    (hlo : (dFl G).skeleton 1 ≤ K) (hhi : K ≤ dFl G) {f : V₁ → V₂} :
    IsStrongDigraphMap G H f ↔ IsStrongSimplicialMorphism K (dFl H) f := by
  refine ⟨fun hf k p hp ↦ hf.isStrongSimplicialMorphism_dFl hH k p (hhi k p hp),
    fun hf u v huv ↦ ?_⟩
  have himg := hf 1 _ (hlo 1 _ ⟨(pair_mem_dFl_iff_of_isLoopless hG).mpr huv, le_rfl⟩)
  rw [ElementaryPath.map_pair, mem_dFl_simplices, isDirectedClique_pair_iff] at himg
  exact himg.2

/-- Between loopless digraphs `G` and `H`, `f` is a strong digraph map `G → H` iff `f` is a
strong simplicial morphism `K → dFl H` for some `(dFl G).skeleton 1 ≤ K ≤ dFl G`. -/
theorem isStrongDigraphMap_iff_exists_isStrongSimplicialMorphism {G : Digraph V₁} {H : Digraph V₂}
    (hG : G.IsLoopless) (hH : H.IsLoopless) {f : V₁ → V₂} :
    IsStrongDigraphMap G H f ↔
      ∃ K : OrderedSimplicialComplex V₁,
        (dFl G).skeleton 1 ≤ K ∧ K ≤ dFl G ∧ IsStrongSimplicialMorphism K (dFl H) f :=
  ⟨fun hf ↦ ⟨dFl G, fun _ _ hp ↦ hp.1, le_rfl, hf.isStrongSimplicialMorphism_dFl hH⟩,
    fun ⟨_, hlo, hhi, hf⟩ ↦
      (isStrongDigraphMap_iff_isStrongSimplicialMorphism_of_skeleton_le hG hH hlo hhi).mpr hf⟩
/-- Between loopless digraphs `G` and `H`, `f` is a strong digraph map `G → H` iff `f` is a
strong simplicial morphism `dFl G → dFl H`. -/
theorem isStrongDigraphMap_iff_isStrongSimplicialMorphism_dFl {G : Digraph V₁} {H : Digraph V₂}
    (hG : G.IsLoopless) (hH : H.IsLoopless) {f : V₁ → V₂} :
    IsStrongDigraphMap G H f ↔ IsStrongSimplicialMorphism (dFl G) (dFl H) f :=
  isStrongDigraphMap_iff_isStrongSimplicialMorphism_of_skeleton_le hG hH
    (fun _ _ hp ↦ hp.1) le_rfl

/-- A vertex map `f` is a triangle-collapsing digraph map `G → H` iff `f` is a
triangle-collapsing simplicial morphism `dFl G → dFl H`. -/
theorem isTriangleCollapsingDigraphMap_iff_isTriangleCollapsingSimplicialMorphism_dFl
    {G : Digraph V₁} {H : Digraph V₂} {f : V₁ → V₂} :
    IsTriangleCollapsingDigraphMap G H f ↔
      IsTriangleCollapsingSimplicialMorphism (dFl G) (dFl H) f :=
  and_congr_left' isWeakDigraphMap_iff_isWeakSimplicialMorphism_dFl

/-- Directed flag complex functor `dFl : WkDgr ⥤ WkOSC`. -/
@[expose] def dFlWkFunctor : WkDgr.{u} ⥤ WkOSC.{u} where
  obj X := ⟨X.V, dFl X.digraph⟩
  map f := ⟨f.toFun, f.isWeakDigraphMap.isWeakSimplicialMorphism_dFl⟩
/-- Faithfulness of `dFlWkFunctor`. -/
instance instFaithfulDFlWkFunctor : dFlWkFunctor.{u}.Faithful :=
  ⟨fun h ↦ WkDgr.Hom.ext (congrArg WkOSC.Hom.toFun h)⟩
/-- Fullness of `dFlWkFunctor`. -/
instance instFullDFlWkFunctor : dFlWkFunctor.{u}.Full :=
  ⟨fun f ↦ ⟨⟨f.toFun, isWeakDigraphMap_iff_isWeakSimplicialMorphism_dFl.mpr
    f.isWeakSimplicialMorphism⟩, rfl⟩⟩

/-- Directed flag complex functor `dFl : TcDgr ⥤ TcOSC`. -/
@[expose] def dFlTcFunctor : TcDgr.{u} ⥤ TcOSC.{u} where
  obj X := ⟨X.V, dFl X.digraph⟩
  map f := ⟨f.toFun,
    isTriangleCollapsingDigraphMap_iff_isTriangleCollapsingSimplicialMorphism_dFl.mp
      f.isTriangleCollapsingDigraphMap⟩
/-- Faithfulness of `dFlTcFunctor`. -/
instance instFaithfulDFlTcFunctor : dFlTcFunctor.{u}.Faithful :=
  ⟨fun h ↦ TcDgr.Hom.ext (congrArg TcOSC.Hom.toFun h)⟩
/-- Fullness of `dFlTcFunctor`. -/
instance instFullDFlTcFunctor : dFlTcFunctor.{u}.Full :=
  ⟨fun f ↦ ⟨⟨f.toFun,
    isTriangleCollapsingDigraphMap_iff_isTriangleCollapsingSimplicialMorphism_dFl.mpr
      f.isTriangleCollapsingSimplicialMorphism⟩, rfl⟩⟩

/-- Directed flag complex functor `dFl : StDgr ⥤ StOSC`. -/
@[expose] def dFlStFunctor : StDgr.{u} ⥤ StOSC.{u} where
  obj X := ⟨X.V, dFl X.digraph⟩
  map {X Y} f := ⟨f.toFun, f.isStrongDigraphMap.isStrongSimplicialMorphism_dFl Y.isLoopless⟩
/-- Faithfulness of `dFlStFunctor`. -/
instance instFaithfulDFlStFunctor : dFlStFunctor.{u}.Faithful :=
  ⟨fun h ↦ StDgr.Hom.ext (congrArg StOSC.Hom.toFun h)⟩
/-- Fullness of `dFlStFunctor`. -/
instance instFullDFlStFunctor : dFlStFunctor.{u}.Full where
  map_surjective {X Y} f :=
    ⟨⟨f.toFun, (isStrongDigraphMap_iff_isStrongSimplicialMorphism_dFl X.isLoopless
      Y.isLoopless).mpr f.isStrongSimplicialMorphism⟩, rfl⟩

end DFlFunctoriality

/-! ### Allowed path complexes and the compass digraph example -/

section AllowedPathComplex

/-- The allowed path complex `𝒜(G)` of a digraph `G`, whose `k`-paths are all elementary paths
`v₀ … vₖ` satisfying `G.Adj vᵢ vᵢ₊₁` for every `0 ≤ i < k`. -/
@[expose] def allowedPathComplex {V : Type u} (G : Digraph V) : PathComplex V where
  paths k := {p | ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ)}
  singleton_mem _ i := Fin.elim0 i
  dropFirst_mem hp i := by
    simpa only [ElementaryPath.dropFirst_apply, Fin.castSucc_succ] using hp i.succ
  dropLast_mem hp i := by
    simpa only [ElementaryPath.dropLast_apply, Fin.castSucc_succ] using hp i.castSucc
@[grind =] theorem mem_allowedPathComplex_paths {V : Type u} {G : Digraph V} {k : ℕ}
    {p : ElementaryPath V k} :
    p ∈ (allowedPathComplex G).paths k ↔ ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ) := .rfl
/-- Every singleton `0`-path belongs to `(allowedPathComplex G).paths 0`. -/
theorem singleton_mem_allowedPathComplex {V : Type u} (G : Digraph V) (v : V) :
    ElementaryPath.singleton v ∈ (allowedPathComplex G).paths 0 :=
  (allowedPathComplex G).singleton_mem v
/-- A `1`-path `(u, v)` belongs to `(allowedPathComplex G).paths 1` iff `G.Adj u v`. -/
@[simp, grind =] theorem pair_mem_allowedPathComplex_iff {V : Type u} {G : Digraph V} {u v : V} :
    ElementaryPath.pair u v ∈ (allowedPathComplex G).paths 1 ↔ G.Adj u v :=
  ⟨fun h ↦ by simpa using h 0, fun huv i ↦ by rw [Fin.eq_zero i]; exact huv⟩
/-- An elementary `2`-path `(u, v, w)` belongs to `(allowedPathComplex G).paths 2` iff
`G.Adj u v` and `G.Adj v w`. -/
@[simp, grind =] theorem triple_mem_allowedPathComplex_iff {V : Type u} {G : Digraph V}
    {u v w : V} :
    ElementaryPath.triple u v w ∈ (allowedPathComplex G).paths 2 ↔ G.Adj u v ∧ G.Adj v w := by
  refine ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩, fun ⟨huv, hvw⟩ ⟨i, hi⟩ ↦ ?_⟩
  match i, hi with | 0, _ => exact huv | 1, _ => exact hvw
/-- For every loopless digraph `G`, `allowedPathComplex G` is a regular path complex. -/
theorem isRegular_allowedPathComplex {V : Type u} {G : Digraph V} (hG : G.IsLoopless) :
    (allowedPathComplex G).IsRegular :=
  fun _ _ hp ↦ ElementaryPath.isRegular_iff_forall_fin.mpr fun i ↦ hG.ne_of_adj (hp i)
/-- `allowedPathComplex G` is regular if and only if `G` is loopless. -/
theorem isRegular_allowedPathComplex_iff {V : Type u} {G : Digraph V} :
    (allowedPathComplex G).IsRegular ↔ G.IsLoopless :=
  ⟨fun hreg _ hvv ↦ ElementaryPath.isRegular_pair_iff.mp
    (hreg (pair_mem_allowedPathComplex_iff.mpr hvv)) rfl, isRegular_allowedPathComplex⟩

/-- The four compass-point vertices `{N, S, E, W}` of the benchmark digraph separating
`allowedPathComplex` from `dFl`. -/
inductive CompassVertex : Type
  /-- North vertex `N`. -/
  | N
  /-- South vertex `S`. -/
  | S
  /-- East vertex `E`. -/
  | E
  /-- West vertex `W`. -/
  | W
  deriving DecidableEq, Repr
/-- Finite enumeration of `CompassVertex`. -/
instance instFintypeCompassVertex : Fintype CompassVertex where
  elems := {.N, .S, .E, .W}
  complete x := by cases x <;> decide
/-- Boolean adjacency predicate of `compassDigraph` (`E ↔ W`, `N → W`, `N → E`, `S → W`,
`S → E`). -/
@[expose] def compassAdjBool : CompassVertex → CompassVertex → Bool
  | .E, .W | .W, .E | .N, .W | .N, .E | .S, .W | .S, .E => true
  | _, _ => false

/-- The four-vertex simple digraph on `CompassVertex` with reciprocal edge `E ↔ W` coned from both
`N` and `S`. -/
@[expose] def compassDigraph : Digraph CompassVertex where
  Adj u v := compassAdjBool u v = true
/-- Decidability of adjacency in `compassDigraph`. -/
instance instDecidableRelCompassDigraphAdj : DecidableRel compassDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (compassAdjBool u v = true))
@[simp, grind =] theorem compassDigraph_adj_iff {u v : CompassVertex} :
    compassDigraph.Adj u v ↔
      (u = .E ∧ v = .W) ∨ (u = .W ∧ v = .E) ∨ (u = .N ∧ v = .W) ∨
      (u = .N ∧ v = .E) ∨ (u = .S ∧ v = .W) ∨ (u = .S ∧ v = .E) := by
  cases u <;> cases v <;> decide
/-- `compassDigraph` is loopless (simple). -/
theorem isLoopless_compassDigraph : compassDigraph.IsLoopless := by
  intro v; cases v <;> decide
/-- The back-and-forth path `(E, W, E)` is an allowed `2`-path in `compassDigraph`. -/
theorem triple_EWE_mem_allowedPathComplex_compassDigraph :
    ElementaryPath.triple .E .W .E ∈ (allowedPathComplex compassDigraph).paths 2 := by simp
/-- The path `(E, W, E)` does not belong to `(dFl compassDigraph).toPathComplex`. -/
theorem triple_EWE_notMem_dFl_compassDigraph :
    ElementaryPath.triple .E .W .E ∉ (dFl compassDigraph).toPathComplex.paths 2 := by
  simp [isDirectedClique_triple_iff]
/-- On `compassDigraph`, the allowed path complex strictly differs from `(dFl compassDigraph)`. -/
theorem allowedPathComplex_compassDigraph_ne_dFl :
    allowedPathComplex compassDigraph ≠ (dFl compassDigraph).toPathComplex :=
  fun h ↦ triple_EWE_notMem_dFl_compassDigraph
    (h ▸ triple_EWE_mem_allowedPathComplex_compassDigraph)
/-- Both ordered triangles `(N, E, W)` and `(N, W, E)` on `{N, E, W}` belong to
`(dFl compassDigraph).simplices 2`. -/
theorem triple_NEW_and_NWE_mem_dFl_compassDigraph :
    ElementaryPath.triple .N .E .W ∈ (dFl compassDigraph).simplices 2 ∧
      ElementaryPath.triple .N .W .E ∈ (dFl compassDigraph).simplices 2 := by
  simp [isDirectedClique_triple_iff]

end AllowedPathComplex

/-! ### Functoriality of `allowedPathComplex`, subfunctor inclusion, and diagram commutativity -/

section AllowedFunctorialityAndSubfunctor
variable {V₁ : Type u} {V₂ : Type v}

/-- Every weak digraph map `f : G → H` induces a weak path morphism
`allowedPathComplex G → allowedPathComplex H`. -/
theorem IsWeakDigraphMap.isWeakPathMorphism_allowedPathComplex {G : Digraph V₁} {H : Digraph V₂}
    {f : V₁ → V₂} (hf : IsWeakDigraphMap G H f) :
    IsWeakPathMorphism (allowedPathComplex G) (allowedPathComplex H) f := by
  intro k p hp; by_cases hreg : (p.map f).IsRegular
  · have hreg' := ElementaryPath.isRegular_iff_forall_fin.mp hreg
    exact .inr fun i ↦ (hf (hp i)).resolve_left (hreg' i)
  · exact .inl (ElementaryPath.not_isRegular_iff_isIrregular.mp hreg)

/-- For any `(allowedPathComplex G).skeleton 1 ≤ P ≤ allowedPathComplex G`, `f` is a weak digraph
map `G → H` iff `f` is a weak path morphism `P → allowedPathComplex H`. -/
theorem isWeakDigraphMap_iff_isWeakPathMorphism_of_skeleton_le {G : Digraph V₁} {H : Digraph V₂}
    {P : PathComplex V₁} (hlo : (allowedPathComplex G).skeleton 1 ≤ P)
    (hhi : P ≤ allowedPathComplex G) {f : V₁ → V₂} :
    IsWeakDigraphMap G H f ↔ IsWeakPathMorphism P (allowedPathComplex H) f := by
  refine ⟨fun hf k p hp ↦ hf.isWeakPathMorphism_allowedPathComplex k p (hhi k p hp),
    fun hf u v huv ↦ ?_⟩
  rcases hf 1 _ (hlo 1 _ ⟨pair_mem_allowedPathComplex_iff.mpr huv, le_rfl⟩) with hirr | hadj
  · rw [ElementaryPath.map_pair, ElementaryPath.isIrregular_pair_iff] at hirr; exact .inl hirr
  · rw [ElementaryPath.map_pair, pair_mem_allowedPathComplex_iff] at hadj; exact .inr hadj

/-- A vertex map `f` is a weak digraph map `G → H` iff `f` is a weak path morphism
`P → allowedPathComplex H` for some `(allowedPathComplex G).skeleton 1 ≤ P` with
`P ≤ allowedPathComplex G`. -/
theorem isWeakDigraphMap_iff_exists_isWeakPathMorphism {G : Digraph V₁} {H : Digraph V₂}
    {f : V₁ → V₂} :
    IsWeakDigraphMap G H f ↔
      ∃ P : PathComplex V₁,
        (allowedPathComplex G).skeleton 1 ≤ P ∧ P ≤ allowedPathComplex G ∧
          IsWeakPathMorphism P (allowedPathComplex H) f :=
  ⟨fun hf ↦ ⟨allowedPathComplex G, PathComplex.skeleton_le 1 _, le_rfl,
    hf.isWeakPathMorphism_allowedPathComplex⟩,
    fun ⟨_, hlo, hhi, hf⟩ ↦
      (isWeakDigraphMap_iff_isWeakPathMorphism_of_skeleton_le hlo hhi).mpr hf⟩
/-- Specialization of `isWeakDigraphMap_iff_isWeakPathMorphism_of_skeleton_le` to
`P = allowedPathComplex G`. -/
theorem isWeakDigraphMap_iff_isWeakPathMorphism_allowedPathComplex {G : Digraph V₁}
    {H : Digraph V₂} {f : V₁ → V₂} :
    IsWeakDigraphMap G H f ↔ IsWeakPathMorphism (allowedPathComplex G) (allowedPathComplex H) f :=
  isWeakDigraphMap_iff_isWeakPathMorphism_of_skeleton_le (PathComplex.skeleton_le 1 _) le_rfl

/-- Every strong digraph map `f : G → H` induces a strong path morphism
`allowedPathComplex G → allowedPathComplex H`. -/
theorem IsStrongDigraphMap.isStrongPathMorphism_allowedPathComplex {G : Digraph V₁}
    {H : Digraph V₂} {f : V₁ → V₂} (hf : IsStrongDigraphMap G H f) :
    IsStrongPathMorphism (allowedPathComplex G) (allowedPathComplex H) f :=
  fun _ _ hp i ↦ hf (hp i)

/-- For any `(allowedPathComplex G).skeleton 1 ≤ P ≤ allowedPathComplex G`, `f` is a strong
digraph map `G → H` iff `f` is a strong path morphism `P → allowedPathComplex H`. -/
theorem isStrongDigraphMap_iff_isStrongPathMorphism_of_skeleton_le {G : Digraph V₁}
    {H : Digraph V₂} {P : PathComplex V₁} (hlo : (allowedPathComplex G).skeleton 1 ≤ P)
    (hhi : P ≤ allowedPathComplex G) {f : V₁ → V₂} :
    IsStrongDigraphMap G H f ↔ IsStrongPathMorphism P (allowedPathComplex H) f := by
  refine ⟨fun hf k p hp ↦ hf.isStrongPathMorphism_allowedPathComplex k p (hhi k p hp),
    fun hf u v huv ↦ ?_⟩
  have hadj := hf 1 _ (hlo 1 _ ⟨pair_mem_allowedPathComplex_iff.mpr huv, le_rfl⟩)
  rwa [ElementaryPath.map_pair, pair_mem_allowedPathComplex_iff] at hadj

/-- A vertex map `f` is a strong digraph map `G → H` iff `f` is a strong path morphism
`P → allowedPathComplex H` for some `(allowedPathComplex G).skeleton 1 ≤ P` with
`P ≤ allowedPathComplex G`. -/
theorem isStrongDigraphMap_iff_exists_isStrongPathMorphism {G : Digraph V₁} {H : Digraph V₂}
    {f : V₁ → V₂} :
    IsStrongDigraphMap G H f ↔
      ∃ P : PathComplex V₁,
        (allowedPathComplex G).skeleton 1 ≤ P ∧ P ≤ allowedPathComplex G ∧
          IsStrongPathMorphism P (allowedPathComplex H) f :=
  ⟨fun hf ↦ ⟨allowedPathComplex G, PathComplex.skeleton_le 1 _, le_rfl,
    hf.isStrongPathMorphism_allowedPathComplex⟩,
    fun ⟨_, hlo, hhi, hf⟩ ↦
      (isStrongDigraphMap_iff_isStrongPathMorphism_of_skeleton_le hlo hhi).mpr hf⟩
/-- Specialization of `isStrongDigraphMap_iff_isStrongPathMorphism_of_skeleton_le` to
`P = allowedPathComplex G`. -/
theorem isStrongDigraphMap_iff_isStrongPathMorphism_allowedPathComplex {G : Digraph V₁}
    {H : Digraph V₂} {f : V₁ → V₂} :
    IsStrongDigraphMap G H f ↔
      IsStrongPathMorphism (allowedPathComplex G) (allowedPathComplex H) f :=
  isStrongDigraphMap_iff_isStrongPathMorphism_of_skeleton_le (PathComplex.skeleton_le 1 _) le_rfl

/-- Allowed path complex functor `𝒜 : WkDgr ⥤ WkRPC`. -/
@[expose] def allowedWkFunctor : WkDgr.{u} ⥤ WkRPC.{u} where
  obj X := ⟨X.V, allowedPathComplex X.digraph, isRegular_allowedPathComplex X.isLoopless⟩
  map f := ⟨f.toFun, f.isWeakDigraphMap.isWeakPathMorphism_allowedPathComplex⟩
/-- Faithfulness of `allowedWkFunctor`. -/
instance instFaithfulAllowedWkFunctor : allowedWkFunctor.{u}.Faithful :=
  ⟨fun h ↦ WkDgr.Hom.ext (congrArg WkRPC.Hom.toFun h)⟩
/-- Fullness of `allowedWkFunctor`. -/
instance instFullAllowedWkFunctor : allowedWkFunctor.{u}.Full :=
  ⟨fun f ↦ ⟨⟨f.toFun, isWeakDigraphMap_iff_isWeakPathMorphism_allowedPathComplex.mpr
    f.isWeakPathMorphism⟩, rfl⟩⟩

/-- Allowed path complex functor `𝒜 : StDgr ⥤ StRPC`. -/
@[expose] def allowedStFunctor : StDgr.{u} ⥤ StRPC.{u} where
  obj X := ⟨X.V, allowedPathComplex X.digraph, isRegular_allowedPathComplex X.isLoopless⟩
  map f := ⟨f.toFun, f.isStrongDigraphMap.isStrongPathMorphism_allowedPathComplex⟩
/-- Faithfulness of `allowedStFunctor`. -/
instance instFaithfulAllowedStFunctor : allowedStFunctor.{u}.Faithful :=
  ⟨fun h ↦ StDgr.Hom.ext (congrArg StRPC.Hom.toFun h)⟩
/-- Fullness of `allowedStFunctor`. -/
instance instFullAllowedStFunctor : allowedStFunctor.{u}.Full :=
  ⟨fun f ↦ ⟨⟨f.toFun, isStrongDigraphMap_iff_isStrongPathMorphism_allowedPathComplex.mpr
    f.isStrongPathMorphism⟩, rfl⟩⟩

/-- Every directed clique is an allowed path: `(dFl G).toPathComplex ≤ allowedPathComplex G`. -/
theorem dFl_toPathComplex_le_allowedPathComplex {V : Type u} (G : Digraph V) :
    (dFl G).toPathComplex ≤ allowedPathComplex G :=
  fun _ _ hp _ ↦ hp.2 Fin.castSucc_lt_succ
/-- The identity map on vertices is a strong path morphism from `(dFl G).toPathComplex` into
`allowedPathComplex G`. -/
theorem isStrongPathMorphism_id_dFl_to_allowedPathComplex {V : Type u} (G : Digraph V) :
    IsStrongPathMorphism (dFl G).toPathComplex (allowedPathComplex G) id :=
  fun k p hp ↦ by simpa using dFl_toPathComplex_le_allowedPathComplex G k p hp

/-- Subfunctor inclusion `dFl ↪ 𝒜` viewed as functors `TcDgr ⥤ WkRPC`. -/
@[expose] def dFlSubfunctorAllowed :
    dFlTcFunctor.{u} ⋙ tcOSCToWkRPC.{u} ⟶ tcDgrToWkDgr.{u} ⋙ allowedWkFunctor.{u} where
  app X := ⟨id, (isStrongPathMorphism_id_dFl_to_allowedPathComplex X.digraph).isWeakPathMorphism⟩
  naturality _ _ _ := WkRPC.Hom.ext rfl
@[simp, grind =] theorem dFlSubfunctorAllowed_app_toFun (X : TcDgr.{u}) :
    (dFlSubfunctorAllowed.app X).toFun = id := rfl
/-- Each component of `dFlSubfunctorAllowed` is a monomorphism in `WkRPC`. -/
instance instMonoDFlSubfunctorAllowedApp (X : TcDgr.{u}) : Mono (dFlSubfunctorAllowed.app X) where
  right_cancellation _ _ h :=
    WkRPC.Hom.ext (funext fun v ↦ congrFun (congrArg WkRPC.Hom.toFun h) v)
/-- `dFlSubfunctorAllowed` is a monomorphism in `TcDgr ⥤ WkRPC`. -/
instance instMonoDFlSubfunctorAllowed : Mono dFlSubfunctorAllowed.{u} where
  right_cancellation _ _ h := NatTrans.ext (funext fun X ↦
    (cancel_mono (dFlSubfunctorAllowed.app X)).mp (congrArg (fun α ↦ α.app X) h))

/-- Subfunctor inclusion `dFl ↪ 𝒜` viewed as functors `StDgr ⥤ StRPC`. -/
@[expose] def dFlStSubfunctorAllowed :
    dFlStFunctor.{u} ⋙ stOSCToStRPC.{u} ⟶ allowedStFunctor.{u} where
  app X := ⟨id, isStrongPathMorphism_id_dFl_to_allowedPathComplex X.digraph⟩
  naturality _ _ _ := StRPC.Hom.ext rfl
@[simp, grind =] theorem dFlStSubfunctorAllowed_app_toFun (X : StDgr.{u}) :
    (dFlStSubfunctorAllowed.app X).toFun = id := rfl
/-- Each component of `dFlStSubfunctorAllowed` is a monomorphism in `StRPC`. -/
instance instMonoDFlStSubfunctorAllowedApp (X : StDgr.{u}) :
    Mono (dFlStSubfunctorAllowed.app X) where
  right_cancellation _ _ h :=
    StRPC.Hom.ext (funext fun v ↦ congrFun (congrArg StRPC.Hom.toFun h) v)
/-- `dFlStSubfunctorAllowed` is a monomorphism in `StDgr ⥤ StRPC`. -/
instance instMonoDFlStSubfunctorAllowed : Mono dFlStSubfunctorAllowed.{u} where
  right_cancellation _ _ h := NatTrans.ext (funext fun X ↦
    (cancel_mono (dFlStSubfunctorAllowed.app X)).mp (congrArg (fun α ↦ α.app X) h))

/-- Commutativity of `dFl` with `TcDgr ⥤ WkDgr` and `TcOSC ⥤ WkOSC`. -/
theorem tcDgrToWkDgr_comp_dFlWkFunctor :
    tcDgrToWkDgr.{u} ⋙ dFlWkFunctor.{u} = dFlTcFunctor.{u} ⋙ tcOSCToWkOSC.{u} := rfl
/-- Commutativity of `dFl` with `StDgr ⥤ TcDgr` and `StOSC ⥤ TcOSC`. -/
theorem stDgrToTcDgr_comp_dFlTcFunctor :
    stDgrToTcDgr.{u} ⋙ dFlTcFunctor.{u} = dFlStFunctor.{u} ⋙ stOSCToTcOSC.{u} := rfl
/-- Commutativity of the subcategory inclusions between `StOSC`, `TcOSC`, `StRPC`, and `WkRPC`. -/
theorem stOSCToTcOSC_comp_tcOSCToWkRPC :
    stOSCToTcOSC.{u} ⋙ tcOSCToWkRPC.{u} = stOSCToStRPC.{u} ⋙ stRPCToWkRPC.{u} := rfl
/-- Commutativity of `𝒜` with `StDgr ⥤ WkDgr` and `StRPC ⥤ WkRPC`. -/
theorem stDgrToWkDgr_comp_allowedWkFunctor :
    stDgrToWkDgr.{u} ⋙ allowedWkFunctor.{u} = allowedStFunctor.{u} ⋙ stRPCToWkRPC.{u} := rfl
/-- Compatibility of the subfunctor inclusions `dFl ↪ 𝒜` along `StDgr ⥤ TcDgr` and
`StRPC ⥤ WkRPC`. -/
@[simp] theorem stRPCToWkRPC_map_dFlStSubfunctorAllowed_app (X : StDgr.{u}) :
    stRPCToWkRPC.map (dFlStSubfunctorAllowed.app X) =
      dFlSubfunctorAllowed.app (stDgrToTcDgr.obj X) := rfl

end AllowedFunctorialityAndSubfunctor

end Papers.arxiv_2411_04572
