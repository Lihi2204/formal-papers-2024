module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MurphyKate Montee,
   "Finding Fibonacci in the Hyperbolic Plane", arXiv:2404.04389 (v1),
   https://arxiv.org/abs/2404.04389v1. Original paper copyright (c) 2024 MurphyKate Montee,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or copyright holders is implied.
   See README.md. -/

public import PaperLib.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Combinatorial Triangle Complexes $X_n$, Combinatorial Disks $D_n(r)$, and Boundary Structure

This module defines the combinatorial disk $D_n(r)$, its pseudomanifold boundary $\partial D_n(r)$,
combinatorial perimeter $P_n(r)$, and combinatorial area $A_n(r)$ on any `AbstractSimplicialComplex`
`K`, and constructs concrete closed triangulated surface models for:

- the finite Platonic triangular complexes $X_3$ (tetrahedron, $4$ vertices), $X_4$ (octahedron,
  $6$ vertices), and $X_5$ (icosahedron, $12$ vertices), and
- the Euclidean equilateral triangle tiling $X_6$ on $\mathbb{Z} \times \mathbb{Z}$ with $6$
  triangles at every vertex.

## Main declarations

- `Papers.arxiv_2404_04389.triangles`, `Papers.arxiv_2404_04389.combDisk`,
  `Papers.arxiv_2404_04389.combBoundaryEdges`,
  `Papers.arxiv_2404_04389.combBoundaryVertices`, `Papers.arxiv_2404_04389.combPerimeter`,
  `Papers.arxiv_2404_04389.combArea`: general inductive combinatorial disk $D_K(v_0, r)$,
  boundary edges and vertices via `PreAbstractSimplicialComplex.pseudomanifoldBoundary`,
  combinatorial perimeter $P_K(v_0, r)$, and combinatorial area $A_K(v_0, r)$.
- `Papers.arxiv_2404_04389.X3`, `Papers.arxiv_2404_04389.X4`, `Papers.arxiv_2404_04389.X5`:
  the finite Platonic complexes with $3$, $4$, and $5$ triangles at every vertex.
- `Papers.arxiv_2404_04389.X6`, `Papers.arxiv_2404_04389.X6_vertex_triangle_ncard`: the
  Euclidean $6$-valent triangulation on `ℤ × ℤ` with `6` triangles at every vertex.

## Source correspondence

Anchored to `main.tex` (`arXiv:2404.04389v1`), Sections 1–2
(lines 56–148):

- Complexes $X_n$ for $n = 3, 4, 5, 6$ (`main.tex` lines 58–78): `X3`, `X4`, `X5`, `X6`.
- Inductive combinatorial disk $D_n(r)$ and perimeter $P_n(r)$ (`main.tex` lines 76–78):
  `combDisk`, `combPerimeter`, `combArea`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_04389

open Finset Set

/-! ### 1. Combinatorial Disks, Boundary, Perimeter, and Area -/

section GeneralDisks

variable {V : Type*}

/-- The set of $2$-simplices (triangles, i.e., faces of cardinality `3`) of an abstract simplicial
complex `K`. -/
def triangles (K : AbstractSimplicialComplex V) : Set (Finset V) :=
  {σ ∈ K | σ.card = 3}

/-- Definitional characterization of `triangles`. -/
theorem triangles_def (K : AbstractSimplicialComplex V) :
    triangles K = {σ ∈ K | σ.card = 3} :=
  rfl

@[simp, grind =]
theorem mem_triangles_iff {K : AbstractSimplicialComplex V} {σ : Finset V} :
    σ ∈ triangles K ↔ σ ∈ K ∧ σ.card = 3 :=
  Iff.rfl

/-- The inductive combinatorial disk $D_K(v_0, r)$ of radius $r$ around vertex $v_0$ in `K`:
$D_K(v_0, 0) = \{v_0\}$, and $D_K(v_0, r + 1)$ is the union of $D_K(v_0, r)$ and all nonempty
subfaces of triangles of `K` sharing a vertex with $D_K(v_0, r)$. -/
def combDisk (K : AbstractSimplicialComplex V) (v₀ : V) : ℕ → PreAbstractSimplicialComplex V
  | 0 =>
    { faces := { {v₀} }
      isRelLowerSet_faces := by
        rintro _ rfl
        refine ⟨Finset.singleton_nonempty v₀, fun t hts ht ↦ ?_⟩
        rcases Finset.subset_singleton_iff.mp hts with rfl | rfl
        · exact absurd rfl ht.ne_empty
        · rfl }
  | r + 1 =>
    { faces := (combDisk K v₀ r).faces ∪
        { τ : Finset V | τ.Nonempty ∧
          ∃ T ∈ triangles K, τ ⊆ T ∧ ∃ u, {u} ∈ (combDisk K v₀ r).faces ∧ u ∈ T }
      isRelLowerSet_faces := by
        refine IsRelLowerSet.union (combDisk K v₀ r).isRelLowerSet_faces ?_
        rintro τ ⟨hτ, T, hT, hτT, u, hu, huT⟩
        exact ⟨hτ, fun ω hωτ hω ↦ ⟨hω, T, hT, hωτ.trans hτT, u, hu, huT⟩⟩ }

/-- Base case `r = 0` for `combDisk`: its only face is `{v₀}`. -/
@[simp, grind =]
theorem mem_combDisk_zero_iff (K : AbstractSimplicialComplex V) (v₀ : V) (τ : Finset V) :
    τ ∈ combDisk K v₀ 0 ↔ τ = {v₀} :=
  Iff.rfl

/-- Inductive step `r + 1` for `combDisk`. -/
@[simp, grind =]
theorem mem_combDisk_succ_iff (K : AbstractSimplicialComplex V) (v₀ : V) (r : ℕ) (τ : Finset V) :
    τ ∈ combDisk K v₀ (r + 1) ↔
      τ ∈ combDisk K v₀ r ∨
        (τ.Nonempty ∧ ∃ T ∈ triangles K, τ ⊆ T ∧ ∃ u, {u} ∈ combDisk K v₀ r ∧ u ∈ T) :=
  Iff.rfl

/-- Monotonicity of `combDisk` in the radius `r`. -/
theorem combDisk_mono (K : AbstractSimplicialComplex V) (v₀ : V) {r s : ℕ} (hrs : r ≤ s) :
    combDisk K v₀ r ≤ combDisk K v₀ s := by
  induction hrs with
  | refl => exact le_rfl
  | step _ ih => exact fun τ hτ ↦ Or.inl (ih hτ)

/-- Every face of `combDisk K v₀ r` is a face of `K`. -/
theorem combDisk_subset_complex (K : AbstractSimplicialComplex V) (v₀ : V) (r : ℕ) :
    (combDisk K v₀ r).faces ⊆ K.faces := by
  induction r with
  | zero =>
    rintro τ rfl
    exact K.singleton_mem v₀
  | succ r ih =>
    rintro τ (hτ | ⟨hτ, T, ⟨hTK, _⟩, hτT, _⟩)
    · exact ih hτ
    · exact (K.isRelLowerSet_faces hTK).2 hτT hτ

/-- The set of boundary edges ($1$-simplices of `pseudomanifoldBoundary 2`) of $D_K(v_0, r)$. -/
def combBoundaryEdges (K : AbstractSimplicialComplex V) (v₀ : V) (r : ℕ) : Set (Finset V) :=
  {e ∈ (combDisk K v₀ r).pseudomanifoldBoundary 2 | e.card = 2}

/-- Characterization of membership in `combBoundaryEdges`. -/
@[simp, grind =]
theorem mem_combBoundaryEdges_iff {K : AbstractSimplicialComplex V} {v₀ : V} {r : ℕ}
    {e : Finset V} :
    e ∈ combBoundaryEdges K v₀ r ↔
      e ∈ (combDisk K v₀ r).pseudomanifoldBoundary 2 ∧ e.card = 2 :=
  Iff.rfl

/-- The set of boundary vertices ($0$-simplices of `pseudomanifoldBoundary 2`) of $D_K(v_0, r)$. -/
def combBoundaryVertices (K : AbstractSimplicialComplex V) (v₀ : V) (r : ℕ) : Set V :=
  {u : V | {u} ∈ (combDisk K v₀ r).pseudomanifoldBoundary 2}

/-- Characterization of membership in `combBoundaryVertices`. -/
@[simp, grind =]
theorem mem_combBoundaryVertices_iff {K : AbstractSimplicialComplex V} {v₀ : V} {r : ℕ} {u : V} :
    u ∈ combBoundaryVertices K v₀ r ↔ {u} ∈ (combDisk K v₀ r).pseudomanifoldBoundary 2 :=
  Iff.rfl

/-- The combinatorial perimeter $P_K(v_0, r)$ of $D_K(v_0, r)$, defined as the number of boundary
edges in $\partial D_K(v_0, r)$. -/
noncomputable def combPerimeter (K : AbstractSimplicialComplex V) (v₀ : V) (r : ℕ) : ℕ :=
  (combBoundaryEdges K v₀ r).ncard

/-- Unfolding equation for `combPerimeter`. -/
theorem combPerimeter_def (K : AbstractSimplicialComplex V) (v₀ : V) (r : ℕ) :
    combPerimeter K v₀ r = (combBoundaryEdges K v₀ r).ncard :=
  rfl

/-- The combinatorial area $A_K(v_0, r)$ of $D_K(v_0, r)$, defined as the number of triangles
($2$-simplices) in $D_K(v_0, r)$. -/
noncomputable def combArea (K : AbstractSimplicialComplex V) (v₀ : V) (r : ℕ) : ℕ :=
  {T ∈ combDisk K v₀ r | T.card = 3}.ncard

/-- Unfolding equation for `combArea`. -/
theorem combArea_def (K : AbstractSimplicialComplex V) (v₀ : V) (r : ℕ) :
    combArea K v₀ r = {T ∈ combDisk K v₀ r | T.card = 3}.ncard :=
  rfl

/-- At radius `r = 0`, `combArea K v₀ 0 = 0`. -/
@[simp]
theorem combArea_zero (K : AbstractSimplicialComplex V) (v₀ : V) :
    combArea K v₀ 0 = 0 := by
  have hemp : {T ∈ combDisk K v₀ 0 | T.card = 3} = ∅ := by
    ext T
    simp only [Set.mem_ofPred_eq, mem_combDisk_zero_iff, Set.mem_empty_iff_false, iff_false,
      not_and]
    rintro rfl
    simp
  rw [combArea_def, hemp, Set.ncard_empty]

/-- At radius `r = 0`, `combPerimeter K v₀ 0 = 0`. -/
@[simp]
theorem combPerimeter_zero (K : AbstractSimplicialComplex V) (v₀ : V) :
    combPerimeter K v₀ 0 = 0 := by
  have hemp : combBoundaryEdges K v₀ 0 = ∅ := by
    ext e
    simp only [mem_combBoundaryEdges_iff,
      PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_iff,
      PreAbstractSimplicialComplex.isBoundaryRidge_iff, PreAbstractSimplicialComplex.isRidge_iff,
      mem_combDisk_zero_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨-, ρ, ⟨⟨hρeq, hρc⟩, -⟩, -⟩, -⟩
    rw [hρeq, Finset.card_singleton] at hρc
    omega
  rw [combPerimeter_def, hemp, Set.ncard_empty]

end GeneralDisks

/-! ### 2. Finite Platonic Complexes $X_3, X_4, X_5$ and Euclidean $X_6$ -/

/-- Helper: downward closure of a generating family of triangles plus all singletons forms an
`AbstractSimplicialComplex V`. -/
def simplicialComplexOfTriangles {V : Type*} (tris : Set (Finset V)) :
    AbstractSimplicialComplex V where
  faces := {τ : Finset V | τ.Nonempty ∧ ((∃ v, τ = {v}) ∨ ∃ T ∈ tris, τ ⊆ T)}
  isRelLowerSet_faces := by
    rintro τ ⟨hτ, hcase⟩
    refine ⟨hτ, fun ω hωτ hω ↦ ⟨hω, ?_⟩⟩
    rcases hcase with ⟨v, hv⟩ | ⟨T, hT, hτT⟩
    · left
      rcases Finset.subset_singleton_iff.mp (hv ▸ hωτ) with rfl | rfl
      · exact absurd rfl hω.ne_empty
      · exact ⟨v, rfl⟩
    · right
      exact ⟨T, hT, hωτ.trans hτT⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, Or.inl ⟨v, rfl⟩⟩

@[simp, grind =]
theorem mem_simplicialComplexOfTriangles_iff {V : Type*} (tris : Set (Finset V)) (τ : Finset V) :
    τ ∈ simplicialComplexOfTriangles tris ↔
      τ.Nonempty ∧ ((∃ v, τ = {v}) ∨ ∃ T ∈ tris, τ ⊆ T) :=
  Iff.rfl

/-- The $3$-valent Platonic complex $X_3$: the boundary of the $3$-simplex on `Fin 4`
(tetrahedron), which is a closed $2$-pseudomanifold with $3$ triangles at every vertex. -/
def X3 : AbstractSimplicialComplex (Fin 4) :=
  AbstractSimplicialComplex.standardSuccSimplexBoundary 2

/-- `X3` is a closed weak $2$-pseudomanifold. -/
theorem X3_isClosedWeakPseudomanifold : X3.IsClosedWeakPseudomanifold 2 :=
  AbstractSimplicialComplex.isClosedWeakPseudomanifold_standardSuccSimplexBoundary 2

/-- Every vertex of `X3` lies in `3` triangles. -/
theorem X3_vertex_triangle_ncard (v : Fin 4) :
    {T ∈ triangles X3 | v ∈ T}.ncard = 3 := by
  have hset : {T ∈ triangles X3 | v ∈ T} =
      ((Finset.univ.filter fun T : Finset (Fin 4) ↦ T.card = 3 ∧ v ∈ T) :
        Set (Finset (Fin 4))) := by
    ext T
    simp only [Set.mem_ofPred_eq, mem_triangles_iff, X3,
      AbstractSimplicialComplex.mem_standardSuccSimplexBoundary_iff, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨⟨_, hc⟩, hv⟩ ↦ ⟨hc, hv⟩, fun ⟨hc, hv⟩ ↦ ⟨⟨?_, hc⟩, hv⟩⟩
    refine ⟨Finset.card_pos.mp (by omega), (Finset.subset_univ T).ssubset_of_ne fun h ↦ ?_⟩
    have hc4 := congrArg Finset.card h
    simp at hc4
    omega
  rw [hset, Set.ncard_coe_finset]
  fin_cases v <;> decide

/-- The $4$-valent Platonic complex $X_4$ (octahedron) on `Fin 3 × Bool`: faces are nonempty
subsets choosing at most one vertex from each antipodal pair `i : Fin 3`. -/
def X4 : AbstractSimplicialComplex (Fin 3 × Bool) where
  faces := {τ : Finset (Fin 3 × Bool) |
    τ.Nonempty ∧ ∀ x ∈ τ, ∀ y ∈ τ, x.1 = y.1 → x = y}
  isRelLowerSet_faces := by
    rintro τ ⟨hτ, huniq⟩
    exact ⟨hτ, fun ω hωτ hω ↦ ⟨hω, fun x hx y hy hxy ↦ huniq x (hωτ hx) y (hωτ hy) hxy⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by simp⟩

/-- Every vertex of `X4` lies in `4` triangles. -/
theorem X4_vertex_triangle_ncard (v : Fin 3 × Bool) :
    {T ∈ triangles X4 | v ∈ T}.ncard = 4 := by
  have hset : {T ∈ triangles X4 | v ∈ T} =
      ((Finset.univ.filter fun T : Finset (Fin 3 × Bool) ↦
        (∀ x ∈ T, ∀ y ∈ T, x.1 = y.1 → x = y) ∧ T.card = 3 ∧ v ∈ T) :
        Set (Finset (Fin 3 × Bool))) := by
    ext T
    simp only [Set.mem_ofPred_eq, mem_triangles_iff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and]
    change (T ∈ X4.faces ∧ T.card = 3) ∧ v ∈ T ↔ _
    simp only [X4, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨⟨_, hu⟩, hc⟩, hv⟩ ↦ ⟨hu, hc, hv⟩,
      fun ⟨hu, hc, hv⟩ ↦ ⟨⟨⟨Finset.card_pos.mp (by omega), hu⟩, hc⟩, hv⟩⟩
  rw [hset, Set.ncard_coe_finset]
  fin_cases v <;> decide

/-- The $5$-valent Platonic complex $X_5$ (icosahedron) on `(Fin 5 ⊕ Fin 5) ⊕ Bool` (upper
$5$-cycle, lower $5$-cycle, and north/south poles). -/
abbrev IcosaVertex : Type := (Fin 5 ⊕ Fin 5) ⊕ Bool

/-- The `20` generating triangles of the icosahedron `X5`. -/
def icosaTriFinset : Finset (Finset IcosaVertex) :=
  Finset.univ.biUnion fun i : Fin 5 ↦
    { {Sum.inl (Sum.inl i), Sum.inl (Sum.inl (i + 1)), Sum.inr true},
      {Sum.inl (Sum.inl i), Sum.inl (Sum.inl (i + 1)), Sum.inl (Sum.inr i)},
      {Sum.inl (Sum.inl (i + 1)), Sum.inl (Sum.inr i), Sum.inl (Sum.inr (i + 1))},
      {Sum.inl (Sum.inr i), Sum.inl (Sum.inr (i + 1)), Sum.inr false} }

private lemma icosaTriFinset_card_three :
    ∀ T ∈ icosaTriFinset, T.card = 3 := by
  simp only [icosaTriFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  rintro T ⟨i, rfl | rfl | rfl | rfl⟩ <;> fin_cases i <;> decide

/-- The $5$-valent Platonic complex $X_5$ (icosahedron) with $12$ vertices, $30$ edges, and $20$
triangles. -/
def X5 : AbstractSimplicialComplex IcosaVertex :=
  simplicialComplexOfTriangles (icosaTriFinset : Set (Finset IcosaVertex))

/-- Every vertex of `X5` lies in `5` triangles. -/
theorem X5_vertex_triangle_ncard (v : IcosaVertex) :
    {T ∈ triangles X5 | v ∈ T}.ncard = 5 := by
  have hset : {T ∈ triangles X5 | v ∈ T} =
      ((icosaTriFinset.filter fun T : Finset IcosaVertex ↦ v ∈ T) :
        Set (Finset IcosaVertex)) := by
    ext T
    simp only [Set.mem_ofPred_eq, mem_triangles_iff, X5, mem_simplicialComplexOfTriangles_iff,
      Finset.mem_coe, Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨_, ⟨w, hw⟩ | ⟨T₀, hT₀, hsub⟩⟩, hc⟩, hv⟩
      · rw [hw, Finset.card_singleton] at hc
        omega
      · have hT₀_card := icosaTriFinset_card_three T₀ hT₀
        have heq : T = T₀ := Finset.eq_of_subset_of_card_le hsub (by omega)
        subst heq
        exact ⟨hT₀, hv⟩
    · rintro ⟨hT, hv⟩
      have hT_card := icosaTriFinset_card_three T hT
      exact ⟨⟨⟨Finset.card_pos.mp (by omega), Or.inr ⟨T, hT, Finset.Subset.refl T⟩⟩,
        hT_card⟩, hv⟩
  rw [hset, Set.ncard_coe_finset]
  rcases v with (i | i) | b
  · fin_cases i <;> decide
  · fin_cases i <;> decide
  · fin_cases b <;> decide

/-- The generating triangles of the regular $6$-valent Euclidean triangulation $X_6$ on `ℤ × ℤ`.
-/
def x6GeneratingTriangles : Set (Finset (ℤ × ℤ)) :=
  {T | ∃ x y : ℤ,
    T = {(x, y), (x + 1, y), (x, y + 1)} ∨
      T = {(x + 1, y + 1), (x + 1, y), (x, y + 1)}}

/-- The Euclidean $6$-valent equilateral triangle complex $X_6$ on `ℤ × ℤ`. -/
def X6 : AbstractSimplicialComplex (ℤ × ℤ) :=
  simplicialComplexOfTriangles x6GeneratingTriangles

private lemma card_x6_tri_lower (a b : ℤ) :
    ({(a, b), (a + 1, b), (a, b + 1)} : Finset (ℤ × ℤ)).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
    Finset.card_singleton]

private lemma card_x6_tri_upper (a b : ℤ) :
    ({(a + 1, b + 1), (a + 1, b), (a, b + 1)} : Finset (ℤ × ℤ)).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
    Finset.card_singleton]

/-- Every vertex `(x, y)` of `X6` lies in `6` triangles. -/
theorem X6_vertex_triangle_ncard (p : ℤ × ℤ) :
    {T ∈ triangles X6 | p ∈ T}.ncard = 6 := by
  obtain ⟨x, y⟩ := p
  have hset : {T ∈ triangles X6 | (x, y) ∈ T} =
      { {(x, y), (x + 1, y), (x, y + 1)},
        {(x, y), (x, y + 1), (x - 1, y + 1)},
        {(x, y), (x - 1, y + 1), (x - 1, y)},
        {(x, y), (x - 1, y), (x, y - 1)},
        {(x, y), (x, y - 1), (x + 1, y - 1)},
        {(x, y), (x + 1, y - 1), (x + 1, y)} } := by
    ext T
    simp only [Set.mem_ofPred_eq, mem_triangles_iff, X6, mem_simplicialComplexOfTriangles_iff,
      x6GeneratingTriangles, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨⟨_, ⟨v, hv⟩ | ⟨_, ⟨a, b, rfl | rfl⟩, hsub⟩⟩, hcard⟩, hp⟩
      · rw [hv, Finset.card_singleton] at hcard
        omega
      · have hT : T = {(a, b), (a + 1, b), (a, b + 1)} :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hcard, card_x6_tri_lower])
        subst hT
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, rfl⟩ | ⟨h1, rfl⟩ | ⟨rfl, h2⟩
        · exact Or.inl rfl
        · have ha : a = x - 1 := by omega
          subst ha
          right; right; left
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; grind
        · have hb : b = y - 1 := by omega
          subst hb
          right; right; right; right; left
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; grind
      · have hT : T = {(a + 1, b + 1), (a + 1, b), (a, b + 1)} :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hcard, card_x6_tri_upper])
        subst hT
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
        rcases hp with ⟨h1, h2⟩ | ⟨h1, rfl⟩ | ⟨rfl, h2⟩
        · have ha : a = x - 1 := by omega
          have hb : b = y - 1 := by omega
          subst ha; subst hb
          right; right; right; left
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; grind
        · have ha : a = x - 1 := by omega
          subst ha
          right; left
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; grind
        · have hb : b = y - 1 := by omega
          subst hb
          right; right; right; right; right
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; grind
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨⟨⟨by simp, Or.inr ⟨_, ⟨x, y, Or.inl rfl⟩, Finset.Subset.refl _⟩⟩,
          card_x6_tri_lower x y⟩, by simp⟩
      · refine ⟨⟨⟨by simp, Or.inr ⟨_, ⟨x - 1, y, Or.inr ?_⟩, Finset.Subset.refl _⟩⟩, ?_⟩, by simp⟩
        · ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; grind
        · rw [Finset.card_insert_of_notMem (by grind),
            Finset.card_insert_of_notMem (by grind), Finset.card_singleton]
      · refine ⟨⟨⟨by simp, Or.inr ⟨_, ⟨x - 1, y, Or.inl ?_⟩, Finset.Subset.refl _⟩⟩, ?_⟩, by simp⟩
        · ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; grind
        · rw [Finset.card_insert_of_notMem (by grind),
            Finset.card_insert_of_notMem (by grind), Finset.card_singleton]
      · refine ⟨⟨⟨by simp, Or.inr ⟨_, ⟨x - 1, y - 1, Or.inr ?_⟩, Finset.Subset.refl _⟩⟩, ?_⟩,
          by simp⟩
        · ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; grind
        · rw [Finset.card_insert_of_notMem (by grind),
            Finset.card_insert_of_notMem (by grind), Finset.card_singleton]
      · refine ⟨⟨⟨by simp, Or.inr ⟨_, ⟨x, y - 1, Or.inl ?_⟩, Finset.Subset.refl _⟩⟩, ?_⟩, by simp⟩
        · ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; grind
        · rw [Finset.card_insert_of_notMem (by grind),
            Finset.card_insert_of_notMem (by grind), Finset.card_singleton]
      · refine ⟨⟨⟨by simp, Or.inr ⟨_, ⟨x, y - 1, Or.inr ?_⟩, Finset.Subset.refl _⟩⟩, ?_⟩, by simp⟩
        · ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; grind
        · rw [Finset.card_insert_of_notMem (by grind),
            Finset.card_insert_of_notMem (by grind), Finset.card_singleton]
  rw [hset]
  have hne1 : ({(x, y), (x + 1, y), (x, y + 1)} : Finset (ℤ × ℤ)) ∉
      ({{(x, y), (x, y + 1), (x - 1, y + 1)},
        {(x, y), (x - 1, y + 1), (x - 1, y)},
        {(x, y), (x - 1, y), (x, y - 1)},
        {(x, y), (x, y - 1), (x + 1, y - 1)},
        {(x, y), (x + 1, y - 1), (x + 1, y)}} : Set (Finset (ℤ × ℤ))) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.ext_iff, Finset.mem_insert,
      Finset.mem_singleton]
    push Not
    refine ⟨⟨(x + 1, y), by grind⟩, ⟨(x + 1, y), by grind⟩, ⟨(x + 1, y), by grind⟩,
      ⟨(x, y + 1), by grind⟩, ⟨(x, y + 1), by grind⟩⟩
  have hne2 : ({(x, y), (x, y + 1), (x - 1, y + 1)} : Finset (ℤ × ℤ)) ∉
      ({{(x, y), (x - 1, y + 1), (x - 1, y)},
        {(x, y), (x - 1, y), (x, y - 1)},
        {(x, y), (x, y - 1), (x + 1, y - 1)},
        {(x, y), (x + 1, y - 1), (x + 1, y)}} : Set (Finset (ℤ × ℤ))) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.ext_iff, Finset.mem_insert,
      Finset.mem_singleton]
    push Not
    refine ⟨⟨(x, y + 1), by grind⟩, ⟨(x, y + 1), by grind⟩, ⟨(x, y + 1), by grind⟩,
      ⟨(x, y + 1), by grind⟩⟩
  have hne3 : ({(x, y), (x - 1, y + 1), (x - 1, y)} : Finset (ℤ × ℤ)) ∉
      ({{(x, y), (x - 1, y), (x, y - 1)},
        {(x, y), (x, y - 1), (x + 1, y - 1)},
        {(x, y), (x + 1, y - 1), (x + 1, y)}} : Set (Finset (ℤ × ℤ))) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.ext_iff, Finset.mem_insert,
      Finset.mem_singleton]
    push Not
    refine ⟨⟨(x - 1, y + 1), by grind⟩, ⟨(x - 1, y + 1), by grind⟩, ⟨(x - 1, y + 1), by grind⟩⟩
  have hne4 : ({(x, y), (x - 1, y), (x, y - 1)} : Finset (ℤ × ℤ)) ∉
      ({{(x, y), (x, y - 1), (x + 1, y - 1)},
        {(x, y), (x + 1, y - 1), (x + 1, y)}} : Set (Finset (ℤ × ℤ))) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.ext_iff, Finset.mem_insert,
      Finset.mem_singleton]
    push Not
    refine ⟨⟨(x - 1, y), by grind⟩, ⟨(x - 1, y), by grind⟩⟩
  have hne5 : ({(x, y), (x, y - 1), (x + 1, y - 1)} : Finset (ℤ × ℤ)) ≠
      ({(x, y), (x + 1, y - 1), (x + 1, y)} : Finset (ℤ × ℤ)) := by
    simp only [ne_eq, Finset.ext_iff, Finset.mem_insert, Finset.mem_singleton]
    push Not
    exact ⟨(x, y - 1), by grind⟩
  rw [Set.ncard_insert_of_notMem hne1, Set.ncard_insert_of_notMem hne2,
    Set.ncard_insert_of_notMem hne3, Set.ncard_insert_of_notMem hne4,
    Set.ncard_insert_of_notMem hne5, Set.ncard_singleton]

end Papers.arxiv_2404_04389
