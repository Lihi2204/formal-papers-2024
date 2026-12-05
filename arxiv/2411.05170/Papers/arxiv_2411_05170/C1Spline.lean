module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Grošelj, Hendrik Speleers, "Using
   Geometric Symmetries to Achieve Super-Smoothness for Cubic Powell-Sabin Splines",
   arXiv:2411.05170 (v1), https://arxiv.org/abs/2411.05170. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05170.Refinement
public import Papers.arxiv_2411_05170.EdgeSmoothness

/-!
# The $C^1$ Cubic Powell--Sabin Spline Space and Dual Functionals

This module formalizes the $C^1$ cubic Powell--Sabin spline space
$\mathbb{S}_3^1(\Delta_{\mathrm{PS}})$ (`C1SplineSpace`), piecewise cubic polynomial restriction
(`piecePoly`, `subTriPoly`), vertex enclosing triangles $q_i^v$ (`VertexTriangles`) and their
existence (`nonempty_vertexTriangles`), and the dual functionals
$\mathcal{S}^* = \{\beta_{i,r}^v, \beta_{i,j,k}^t, \beta_{i,j}^e\}$ (`betaVertex`,
`betaSubTri`, `betaBdryEdge`, `dualFunctional`) under standard Lean axioms.

## Main declarations (`namespace Papers.arxiv_2411_05170`)

- **Spline space & piecewise polynomials**: `C1SplineSpace`
  ($\mathbb{S}_3^1(\Delta_{\mathrm{PS}})$), `mem_c1SplineSpace_iff`, `piecePoly`,
  `piecePoly_apply`, `eq_piecePoly_of_eq_on_closedSimplex`, `subTriPoly`, `subTriPoly_apply`,
  `subTriPoly_blossom_eq_swap`, `subTriPoly_blossom_eq_adjacent`,
  `subTriPoly_blossom_eq_other`.
- **Vertex triangles**: `VertexTriangles` ($q_i^v$), `nonempty_vertexTriangles`.
- **Dual functionals**: `psBoundaryEdgeVertex`, `psBoundaryEdgeSplit`, `DualIdx`,
  `betaVertex` ($\beta_{i,r}^v$), `betaSubTri` ($\beta_{i,j,k}^t$),
  `betaBdryEdge` ($\beta_{i,j}^e$), `dualFunctional`.

## Source correspondence

- `ps3_symmetries.tex` (arXiv:2411.05170v1):
  - Section 2.3 (`\label{sec:c1_basis}`, lines 204--238): definition of
    $\mathbb{S}_3^1(\Delta_{\mathrm{PS}})$ (`C1SplineSpace`), vertex triangles $q_i^v$
    (`VertexTriangles`), dual functionals $\beta_{i,r}^v$ (`betaVertex`, `\eqref{eq:beta_v}`),
    $\beta_{i,j,k}^t$ (`betaSubTri`, `\eqref{eq:beta_t}`), and $\beta_{i,j}^e$ (`betaBdryEdge`,
    `\eqref{eq:beta_e}`).

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2411_05170

/-! ### 1. The $C^1$ Cubic Powell--Sabin Spline Space $\mathbb{S}_3^1(\Delta_{\mathrm{PS}})$ -/

section ExtendDomain

variable {ι : Type*}
variable {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}

/-- Zero-extension of a function on `SimplexSpline.triDomain F` to `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def extendDomain (S : SimplexSpline.triDomain F → ℝ) :
    EuclideanSpace ℝ (Fin 2) → ℝ :=
  Function.extend Subtype.val S 0

/-- Definitional unfolding of `extendDomain`. -/
theorem extendDomain_def (S : SimplexSpline.triDomain F → ℝ) :
    extendDomain S = Function.extend Subtype.val S 0 := rfl

@[simp, grind =]
theorem extendDomain_apply_coe (S : SimplexSpline.triDomain F → ℝ)
    (x : SimplexSpline.triDomain F) : extendDomain S x.1 = S x :=
  Subtype.val_injective.extend_apply S 0 x

theorem extendDomain_apply_mem (S : SimplexSpline.triDomain F → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ SimplexSpline.triDomain F) :
    extendDomain S x = S ⟨x, hx⟩ :=
  extendDomain_apply_coe S ⟨x, hx⟩

theorem extendDomain_zero : extendDomain (0 : SimplexSpline.triDomain F → ℝ) = 0 := by
  ext x
  by_cases hx : x ∈ SimplexSpline.triDomain F
  · simp [extendDomain_apply_mem _ hx]
  · have hne : ¬ ∃ y : SimplexSpline.triDomain F, y.1 = x :=
      fun ⟨y, hy⟩ ↦ hx (hy ▸ y.2)
    simp [extendDomain_def,
      Function.extend_apply' (0 : SimplexSpline.triDomain F → ℝ)
        (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x hne]

theorem extendDomain_add (S₁ S₂ : SimplexSpline.triDomain F → ℝ) :
    extendDomain (S₁ + S₂) = extendDomain S₁ + extendDomain S₂ := by
  ext x
  by_cases hx : x ∈ SimplexSpline.triDomain F
  · simp [extendDomain_apply_mem _ hx]
  · have hne : ¬ ∃ y : SimplexSpline.triDomain F, y.1 = x :=
      fun ⟨y, hy⟩ ↦ hx (hy ▸ y.2)
    simp [extendDomain_def,
      Function.extend_apply' (S₁ + S₂) (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x hne,
      Function.extend_apply' S₁ (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x hne,
      Function.extend_apply' S₂ (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x hne]

theorem extendDomain_smul (c : ℝ) (S : SimplexSpline.triDomain F → ℝ) :
    extendDomain (c • S) = c • extendDomain S := by
  ext x
  by_cases hx : x ∈ SimplexSpline.triDomain F
  · simp [extendDomain_apply_mem _ hx]
  · have hne : ¬ ∃ y : SimplexSpline.triDomain F, y.1 = x :=
      fun ⟨y, hy⟩ ↦ hx (hy ▸ y.2)
    simp [extendDomain_def,
      Function.extend_apply' (c • S) (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x hne,
      Function.extend_apply' S (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x hne]

end ExtendDomain

section C1Space

variable {ι : Type*} [Fintype ι]
variable {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
variable (Δ : PowellSabinRefinement F)

/-- Membership of `x ∈ (Δ.psTriangle a).closedSimplex` inside `SimplexSpline.triDomain F`. -/
theorem psTriangle_mem_triDomain (a : ι × SubTriIdx) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (Δ.psTriangle a).closedSimplex) : x ∈ SimplexSpline.triDomain F :=
  Δ.triDomain_psTriangle ▸ Set.mem_iUnion.mpr ⟨a, hx⟩

/-- Membership of `x ∈ (Δ.subTriangle t vi vj h).closedSimplex` inside
`SimplexSpline.triDomain F`. -/
theorem subTriangle_mem_triDomain (t : ι) {vi vj : EuclideanSpace ℝ (Fin 2)}
    (h : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t)) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (Δ.subTriangle t vi vj h).closedSimplex) : x ∈ SimplexSpline.triDomain F :=
  Set.mem_iUnion.mpr ⟨t, Δ.subTriangle_closedSimplex_subset t h hx⟩

/-- The space $\mathbb{S}_3^1(\Delta_{\mathrm{PS}})$ of $C^1$ piecewise cubic splines over the
Powell--Sabin refinement `Δ`: functions on $\Omega = \mathrm{triDomain}(F)$ that are $C^1$ on
$\Omega$ and restrict to cubic polynomials in $\mathbb{P}_3$ on each subtriangle of
$\Delta_{\mathrm{PS}}$. -/
@[expose] def C1SplineSpace : Submodule ℝ (SimplexSpline.triDomain F → ℝ) where
  carrier := {S | ContDiffOn ℝ 1 (extendDomain S) (SimplexSpline.triDomain F) ∧
    ∀ a : ι × SubTriIdx, ∃ P : SimplexSpline.polyFun2 3,
      ∀ x (hx : x ∈ (Δ.psTriangle a).closedSimplex),
        S ⟨x, psTriangle_mem_triDomain Δ a hx⟩ = P.1 x}
  zero_mem' := ⟨by rw [extendDomain_zero]; exact contDiffOn_const,
    fun _ ↦ ⟨0, fun _ _ ↦ rfl⟩⟩
  add_mem' {S₁ S₂} h₁ h₂ :=
    ⟨by rw [extendDomain_add]; exact h₁.1.add h₂.1,
     fun a ↦ let ⟨P₁, hP₁⟩ := h₁.2 a; let ⟨P₂, hP₂⟩ := h₂.2 a
       ⟨P₁ + P₂, fun x hx ↦ by simp [hP₁ x hx, hP₂ x hx]⟩⟩
  smul_mem' c {S} hS :=
    ⟨by rw [extendDomain_smul]; exact contDiffOn_const.smul hS.1,
     fun a ↦ let ⟨P, hP⟩ := hS.2 a
       ⟨c • P, fun x hx ↦ by simp [hP x hx]⟩⟩

/-- Characterization of membership in `C1SplineSpace Δ`. -/
theorem mem_c1SplineSpace_iff {S : SimplexSpline.triDomain F → ℝ} :
    S ∈ C1SplineSpace Δ ↔
      ContDiffOn ℝ 1 (extendDomain S) (SimplexSpline.triDomain F) ∧
      ∀ a : ι × SubTriIdx, ∃ P : SimplexSpline.polyFun2 3,
        ∀ x (hx : x ∈ (Δ.psTriangle a).closedSimplex),
          S ⟨x, psTriangle_mem_triDomain Δ a hx⟩ = P.1 x :=
  Iff.rfl

/-- Every `S ∈ C1SplineSpace Δ` is $C^1$ on `SimplexSpline.triDomain F`. -/
theorem contDiffOn_c1Spline (S : C1SplineSpace Δ) :
    ContDiffOn ℝ 1 (extendDomain S.1) (SimplexSpline.triDomain F) :=
  S.2.1

/-- Every `S ∈ C1SplineSpace Δ` is continuous on `SimplexSpline.triDomain F`. -/
theorem continuousOn_c1Spline (S : C1SplineSpace Δ) :
    ContinuousOn (extendDomain S.1) (SimplexSpline.triDomain F) :=
  S.2.1.continuousOn

private lemma openSimplex_nonempty (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    T.openSimplex.Nonempty := by
  refine ⟨∑ m : Fin 3, (1 / 3 : ℝ) • T.points m, ?_⟩
  rw [mem_openSimplex_iff_triBary, triBary_sum_smul T (by simp)]
  intro m; norm_num

/-- The unique cubic polynomial $S|_{t_{i,j,k}} \in \mathbb{P}_3$ representing `S : C1SplineSpace Δ`
on the Powell--Sabin subtriangle `Δ.psTriangle a`. -/
noncomputable def piecePoly (S : C1SplineSpace Δ) (a : ι × SubTriIdx) :
    SimplexSpline.polyFun2 3 :=
  Classical.choose (S.2.2 a)

/-- `piecePoly Δ S a` agrees with `S` on `(Δ.psTriangle a).closedSimplex`. -/
theorem piecePoly_apply (S : C1SplineSpace Δ) (a : ι × SubTriIdx)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (Δ.psTriangle a).closedSimplex) :
    (piecePoly Δ S a).1 x = S.1 ⟨x, psTriangle_mem_triDomain Δ a hx⟩ :=
  (Classical.choose_spec (S.2.2 a) x hx).symm

/-- Uniqueness of `piecePoly Δ S a` from pointwise equality on `(Δ.psTriangle a).closedSimplex`. -/
theorem eq_piecePoly_of_eq_on_closedSimplex (S : C1SplineSpace Δ) (a : ι × SubTriIdx)
    {P : SimplexSpline.polyFun2 3}
    (hP : ∀ x (hx : x ∈ (Δ.psTriangle a).closedSimplex),
      S.1 ⟨x, psTriangle_mem_triDomain Δ a hx⟩ = P.1 x) :
    piecePoly Δ S a = P := by
  have hdiff : ((SimplexSpline.polyEval2Equiv 3).symm (piecePoly Δ S a - P)).1 = 0 := by
    refine SimplexSpline.polyEval2_eq_zero_of_eq_zero_on_nonempty_open
      (Δ.psTriangle a).isOpen_openSimplex (openSimplex_nonempty _) fun x hx ↦ ?_
    have hcl := (Δ.psTriangle a).openSimplex_subset_closedSimplex hx
    have hev : SimplexSpline.polyEval2
        ((SimplexSpline.polyEval2Equiv 3).symm (piecePoly Δ S a - P)).1 x =
        (piecePoly Δ S a - P).1 x :=
      congrFun (SimplexSpline.polyEval2Equiv_apply 3
        ((SimplexSpline.polyEval2Equiv 3).symm (piecePoly Δ S a - P))) x |>.trans
        (congrFun (congrArg Subtype.val
          ((SimplexSpline.polyEval2Equiv 3).apply_symm_apply (piecePoly Δ S a - P))) x)
    rw [hev]
    change (piecePoly Δ S a).1 x - P.1 x = 0
    rw [piecePoly_apply Δ S a hcl, hP x hcl, sub_self]
  have hsub : piecePoly Δ S a - P = 0 :=
    (SimplexSpline.polyEval2Equiv 3).symm.injective (by
      apply Subtype.ext
      rw [hdiff]
      simp)
  exact sub_eq_zero.mp hsub

@[simp]
theorem piecePoly_zero (a : ι × SubTriIdx) :
    piecePoly Δ (0 : C1SplineSpace Δ) a = 0 :=
  eq_piecePoly_of_eq_on_closedSimplex Δ 0 a fun _ _ ↦ rfl

@[simp]
theorem piecePoly_add (S₁ S₂ : C1SplineSpace Δ) (a : ι × SubTriIdx) :
    piecePoly Δ (S₁ + S₂) a = piecePoly Δ S₁ a + piecePoly Δ S₂ a :=
  eq_piecePoly_of_eq_on_closedSimplex Δ (S₁ + S₂) a fun x hx ↦ by
    simp [piecePoly_apply Δ S₁ a hx, piecePoly_apply Δ S₂ a hx]

@[simp]
theorem piecePoly_smul (c : ℝ) (S : C1SplineSpace Δ) (a : ι × SubTriIdx) :
    piecePoly Δ (c • S) a = c • piecePoly Δ S a :=
  eq_piecePoly_of_eq_on_closedSimplex Δ (c • S) a fun x hx ↦ by
    simp [piecePoly_apply Δ S a hx]

theorem piecePoly_sub (S₁ S₂ : C1SplineSpace Δ) (a : ι × SubTriIdx) :
    piecePoly Δ (S₁ - S₂) a = piecePoly Δ S₁ a - piecePoly Δ S₂ a := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ S₂, piecePoly_add, piecePoly_smul, neg_one_smul,
    ← sub_eq_add_neg]

/-- The cubic polynomial restriction $S|_{t_{i,j,k}}$ on the oriented subtriangle
`Δ.subTriangle t vi vj h = [v_i, v_{ij}, v_{ijk}]`. -/
noncomputable def subTriPoly (S : C1SplineSpace Δ) (t : ι)
    (vi vj : EuclideanSpace ℝ (Fin 2)) (h : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t)) :
    SimplexSpline.polyFun2 3 :=
  piecePoly Δ S (t, Classical.choose (PowellSabinRefinement.existsUnique_subTriIdx_eq t h))

/-- `subTriPoly Δ S t vi vj h` coincides with `piecePoly Δ S (t, p)` whenever `p` indexes
`(vi, vj)` in triangle `t`. -/
theorem subTriPoly_eq_piecePoly (S : C1SplineSpace Δ) (t : ι)
    {vi vj : EuclideanSpace ℝ (Fin 2)} (h : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t))
    {p : SubTriIdx} (hp1 : (F t).points p.1.1 = vi) (hp2 : (F t).points p.1.2 = vj) :
    subTriPoly Δ S t vi vj h = piecePoly Δ S (t, p) := by
  have hun := (PowellSabinRefinement.existsUnique_subTriIdx_eq t h).unique
    (Classical.choose_spec (PowellSabinRefinement.existsUnique_subTriIdx_eq t h)).1 ⟨hp1, hp2⟩
  rw [subTriPoly, hun]

/-- `subTriPoly Δ S t vi vj h` agrees with `S` on `(Δ.subTriangle t vi vj h).closedSimplex`. -/
theorem subTriPoly_apply (S : C1SplineSpace Δ) (t : ι)
    {vi vj : EuclideanSpace ℝ (Fin 2)} (h : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (Δ.subTriangle t vi vj h).closedSimplex) :
    (subTriPoly Δ S t vi vj h).1 x = S.1 ⟨x, subTriangle_mem_triDomain Δ t h hx⟩ := by
  obtain ⟨p, ⟨hp1, hp2⟩, _⟩ := PowellSabinRefinement.existsUnique_subTriIdx_eq t h
  have hsub := Δ.subTriangle_eq_psTriangle t h hp1 hp2
  rw [subTriPoly_eq_piecePoly Δ S t h hp1 hp2, piecePoly_apply Δ S (t, p) (hsub ▸ hx)]

@[simp]
theorem subTriPoly_zero (t : ι) {vi vj : EuclideanSpace ℝ (Fin 2)}
    (h : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t)) :
    subTriPoly Δ (0 : C1SplineSpace Δ) t vi vj h = 0 := by
  simp [subTriPoly]

@[simp]
theorem subTriPoly_add (S₁ S₂ : C1SplineSpace Δ) (t : ι) {vi vj : EuclideanSpace ℝ (Fin 2)}
    (h : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t)) :
    subTriPoly Δ (S₁ + S₂) t vi vj h = subTriPoly Δ S₁ t vi vj h + subTriPoly Δ S₂ t vi vj h := by
  simp [subTriPoly]

@[simp]
theorem subTriPoly_smul (c : ℝ) (S : C1SplineSpace Δ) (t : ι) {vi vj : EuclideanSpace ℝ (Fin 2)}
    (h : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t)) :
    subTriPoly Δ (c • S) t vi vj h = c • subTriPoly Δ S t vi vj h := by
  simp [subTriPoly]

theorem subTriPoly_sub (S₁ S₂ : C1SplineSpace Δ) (t : ι) {vi vj : EuclideanSpace ℝ (Fin 2)}
    (h : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t)) :
    subTriPoly Δ (S₁ - S₂) t vi vj h = subTriPoly Δ S₁ t vi vj h - subTriPoly Δ S₂ t vi vj h := by
  simp [subTriPoly, piecePoly_sub]

/-- Any `S : C1SplineSpace Δ` is $C^1$ smooth across the shared interior edge
`[v_{ij}, v_{ijk}]` between `Δ.subTriangle t vi vj h` and `Δ.subTriangle t vj vi h'`. -/
theorem isSmoothAcrossEdge_swap (S : C1SplineSpace Δ) (t : ι)
    {vi vj : EuclideanSpace ℝ (Fin 2)} (h : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t))
    (h' : s(vj, vi) ∈ SimplexSpline.triEdgeSet (F t)) :
    IsSmoothAcrossEdge 1 (Δ.subTriangle t vi vj h) (Δ.subTriangle t vj vi h')
      (extendDomain S.1) := by
  rw [isSmoothAcrossEdge_iff]
  refine S.2.1.mono (interior_subset.trans (Set.union_subset ?_ ?_))
  · intro x hx; exact subTriangle_mem_triDomain Δ t h hx
  · intro x hx; exact subTriangle_mem_triDomain Δ t h' hx

/-- Any `S : C1SplineSpace Δ` is $C^1$ smooth across the shared radial edge
`[v_i, v_{ijk}]` between `Δ.subTriangle t vi vj hij` and `Δ.subTriangle t vi vk hik`. -/
theorem isSmoothAcrossEdge_adjacent (S : C1SplineSpace Δ) (t : ι)
    {vi vj vk : EuclideanSpace ℝ (Fin 2)}
    (hij : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t))
    (hik : s(vi, vk) ∈ SimplexSpline.triEdgeSet (F t)) :
    IsSmoothAcrossEdge 1 (Δ.subTriangle t vi vj hij) (Δ.subTriangle t vi vk hik)
      (extendDomain S.1) := by
  rw [isSmoothAcrossEdge_iff]
  refine S.2.1.mono (interior_subset.trans (Set.union_subset ?_ ?_))
  · intro x hx; exact subTriangle_mem_triDomain Δ t hij hx
  · intro x hx; exact subTriangle_mem_triDomain Δ t hik hx

/-- Any `S : C1SplineSpace Δ` is $C^1$ smooth across the shared macro-edge segment
`[v_i, v_{ij}]` between `Δ.subTriangle t vi vj ht` and `Δ.subTriangle t' vi vj ht'` (`t ≠ t'`). -/
theorem isSmoothAcrossEdge_other (S : C1SplineSpace Δ) {t t' : ι}
    {vi vj : EuclideanSpace ℝ (Fin 2)}
    (ht : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t))
    (ht' : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t')) :
    IsSmoothAcrossEdge 1 (Δ.subTriangle t vi vj ht) (Δ.subTriangle t' vi vj ht')
      (extendDomain S.1) := by
  rw [isSmoothAcrossEdge_iff]
  refine S.2.1.mono (interior_subset.trans (Set.union_subset ?_ ?_))
  · intro x hx; exact subTriangle_mem_triDomain Δ t ht hx
  · intro x hx; exact subTriangle_mem_triDomain Δ t' ht' hx

/-- Blossom $C^1$ matching across `[v_{ij}, v_{ijk}]` for any `S : C1SplineSpace Δ`. -/
theorem subTriPoly_blossom_eq_swap (S : C1SplineSpace Δ) (t : ι)
    {vi vj : EuclideanSpace ℝ (Fin 2)} (h : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t))
    (h' : s(vj, vi) ∈ SimplexSpline.triEdgeSet (F t))
    {a₁ a₂ : EuclideanSpace ℝ (Fin 2)}
    (ha₁ : a₁ ∈ affineSpan ℝ
      ({Δ.edgeSplit s(vi, vj), Δ.triSplit t} : Set (EuclideanSpace ℝ (Fin 2))))
    (ha₂ : a₂ ∈ affineSpan ℝ
      ({Δ.edgeSplit s(vi, vj), Δ.triSplit t} : Set (EuclideanSpace ℝ (Fin 2))))
    (a₃ : EuclideanSpace ℝ (Fin 2)) :
    cubicBlossom (subTriPoly Δ S t vi vj h) a₁ a₂ a₃ =
      cubicBlossom (subTriPoly Δ S t vj vi h') a₁ a₂ a₃ := by
  have he₁ : s(Δ.edgeSplit s(vi, vj), Δ.triSplit t) ∈
      SimplexSpline.triEdgeSet (Δ.subTriangle t vi vj h) := by
    rw [SimplexSpline.mem_triEdgeSet_iff]; right; left; simp
  have he₂ : s(Δ.edgeSplit s(vi, vj), Δ.triSplit t) ∈
      SimplexSpline.triEdgeSet (Δ.subTriangle t vj vi h') := by
    rw [SimplexSpline.mem_triEdgeSet_iff]; right; left; simp [Sym2.eq_swap]
  exact (isSmoothAcrossEdge_one_iff_cubicBlossom_line he₁ he₂
    (Δ.subTriangle_closedSimplex_inter_swap t h h')
    (fun x hx ↦ (extendDomain_apply_mem S.1 _).trans (subTriPoly_apply Δ S t h hx).symm)
    (fun x hx ↦ (extendDomain_apply_mem S.1 _).trans (subTriPoly_apply Δ S t h' hx).symm)).mp
    (isSmoothAcrossEdge_swap Δ S t h h') a₁ ha₁ a₂ ha₂ a₃

/-- Blossom $C^1$ matching across `[v_i, v_{ijk}]` for any `S : C1SplineSpace Δ`. -/
theorem subTriPoly_blossom_eq_adjacent (S : C1SplineSpace Δ) (t : ι)
    {vi vj vk : EuclideanSpace ℝ (Fin 2)}
    (hV : SimplexSpline.triVertexSet (F t) = {vi, vj, vk})
    (hij : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t))
    (hik : s(vi, vk) ∈ SimplexSpline.triEdgeSet (F t))
    {a₁ a₂ : EuclideanSpace ℝ (Fin 2)}
    (ha₁ : a₁ ∈ affineSpan ℝ ({vi, Δ.triSplit t} : Set (EuclideanSpace ℝ (Fin 2))))
    (ha₂ : a₂ ∈ affineSpan ℝ ({vi, Δ.triSplit t} : Set (EuclideanSpace ℝ (Fin 2))))
    (a₃ : EuclideanSpace ℝ (Fin 2)) :
    cubicBlossom (subTriPoly Δ S t vi vj hij) a₁ a₂ a₃ =
      cubicBlossom (subTriPoly Δ S t vi vk hik) a₁ a₂ a₃ := by
  have he₁ : s(vi, Δ.triSplit t) ∈
      SimplexSpline.triEdgeSet (Δ.subTriangle t vi vj hij) := by
    rw [SimplexSpline.mem_triEdgeSet_iff]; right; right; simp [Sym2.eq_swap]
  have he₂ : s(vi, Δ.triSplit t) ∈
      SimplexSpline.triEdgeSet (Δ.subTriangle t vi vk hik) := by
    rw [SimplexSpline.mem_triEdgeSet_iff]; right; right; simp [Sym2.eq_swap]
  exact (isSmoothAcrossEdge_one_iff_cubicBlossom_line he₁ he₂
    (Δ.subTriangle_closedSimplex_inter_adjacent t hV hij hik)
    (fun x hx ↦ (extendDomain_apply_mem S.1 _).trans (subTriPoly_apply Δ S t hij hx).symm)
    (fun x hx ↦ (extendDomain_apply_mem S.1 _).trans (subTriPoly_apply Δ S t hik hx).symm)).mp
    (isSmoothAcrossEdge_adjacent Δ S t hij hik) a₁ ha₁ a₂ ha₂ a₃

/-- Blossom $C^1$ matching across `[v_i, v_{ij}]` between adjacent macro-triangles `t ≠ t'`. -/
theorem subTriPoly_blossom_eq_other (S : C1SplineSpace Δ) {t t' : ι} (hne : t ≠ t')
    {vi vj : EuclideanSpace ℝ (Fin 2)}
    (ht : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t))
    (ht' : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t'))
    {a₁ a₂ : EuclideanSpace ℝ (Fin 2)}
    (ha₁ : a₁ ∈ affineSpan ℝ
      ({vi, Δ.edgeSplit s(vi, vj)} : Set (EuclideanSpace ℝ (Fin 2))))
    (ha₂ : a₂ ∈ affineSpan ℝ
      ({vi, Δ.edgeSplit s(vi, vj)} : Set (EuclideanSpace ℝ (Fin 2))))
    (a₃ : EuclideanSpace ℝ (Fin 2)) :
    cubicBlossom (subTriPoly Δ S t vi vj ht) a₁ a₂ a₃ =
      cubicBlossom (subTriPoly Δ S t' vi vj ht') a₁ a₂ a₃ := by
  have he₁ : s(vi, Δ.edgeSplit s(vi, vj)) ∈
      SimplexSpline.triEdgeSet (Δ.subTriangle t vi vj ht) := by
    rw [SimplexSpline.mem_triEdgeSet_iff]; left; simp
  have he₂ : s(vi, Δ.edgeSplit s(vi, vj)) ∈
      SimplexSpline.triEdgeSet (Δ.subTriangle t' vi vj ht') := by
    rw [SimplexSpline.mem_triEdgeSet_iff]; left; simp
  exact (isSmoothAcrossEdge_one_iff_cubicBlossom_line he₁ he₂
    (Δ.subTriangle_closedSimplex_inter_other hne ht ht')
    (fun x hx ↦ (extendDomain_apply_mem S.1 _).trans (subTriPoly_apply Δ S t ht hx).symm)
    (fun x hx ↦ (extendDomain_apply_mem S.1 _).trans (subTriPoly_apply Δ S t' ht' hx).symm)).mp
    (isSmoothAcrossEdge_other Δ S ht ht') a₁ ha₁ a₂ ha₂ a₃

private lemma point0_mem_closedSimplex (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    T.points 0 ∈ T.closedSimplex := by
  rw [mem_closedSimplex_iff_triBary]
  intro m; rw [triBary_points]; split_ifs <;> norm_num

/-- Across a subtriangle vertex `v`, the blossom value $\mathcal{B}[S|_{t_{i,j,k}}](v, v, z)$ is
independent of which subtriangle `(t, p)` with `(F t).points p.1.1 = v` is chosen. -/
theorem piecePoly_blossom_vertex_eq (S : C1SplineSpace Δ) {a₁ a₂ : ι × SubTriIdx}
    {v : EuclideanSpace ℝ (Fin 2)}
    (hv₁ : (F a₁.1).points a₁.2.1.1 = v) (hv₂ : (F a₂.1).points a₂.2.1.1 = v)
    (z : EuclideanSpace ℝ (Fin 2)) :
    cubicBlossom (piecePoly Δ S a₁) v v z = cubicBlossom (piecePoly Δ S a₂) v v z := by
  have hmem₁ : v ∈ (Δ.psTriangle a₁).closedSimplex := by
    have hvpt : (Δ.psTriangle a₁).points 0 = v := by simp [Δ.psTriangle_points, hv₁]
    exact hvpt ▸ point0_mem_closedSimplex (Δ.psTriangle a₁)
  have hmem₂ : v ∈ (Δ.psTriangle a₂).closedSimplex := by
    have hvpt : (Δ.psTriangle a₂).points 0 = v := by simp [Δ.psTriangle_points, hv₂]
    exact hvpt ▸ point0_mem_closedSimplex (Δ.psTriangle a₂)
  have hd_dom : HasFDerivWithinAt (extendDomain S.1)
      (fderivWithin ℝ (extendDomain S.1) (SimplexSpline.triDomain F) v)
      (SimplexSpline.triDomain F) v :=
    ((S.2.1.differentiableOn one_ne_zero) v (psTriangle_mem_triDomain Δ a₁ hmem₁)).hasFDerivWithinAt
  have hd₁ : HasFDerivWithinAt (extendDomain S.1)
      (fderiv ℝ (piecePoly Δ S a₁).1 v) (Δ.psTriangle a₁).closedSimplex v := by
    have hp := ((SimplexSpline.contDiff_of_mem_polyFun2 (piecePoly Δ S a₁).2).differentiable
      (by simp) v).hasFDerivAt.hasFDerivWithinAt (s := (Δ.psTriangle a₁).closedSimplex)
    refine hp.congr (fun x hx ↦ ?_) ?_
    · exact (extendDomain_apply_mem S.1 (psTriangle_mem_triDomain Δ a₁ hx)).trans
        (piecePoly_apply Δ S a₁ hx).symm
    · exact (extendDomain_apply_mem S.1 (psTriangle_mem_triDomain Δ a₁ hmem₁)).trans
        (piecePoly_apply Δ S a₁ hmem₁).symm
  have hd₂ : HasFDerivWithinAt (extendDomain S.1)
      (fderiv ℝ (piecePoly Δ S a₂).1 v) (Δ.psTriangle a₂).closedSimplex v := by
    have hp := ((SimplexSpline.contDiff_of_mem_polyFun2 (piecePoly Δ S a₂).2).differentiable
      (by simp) v).hasFDerivAt.hasFDerivWithinAt (s := (Δ.psTriangle a₂).closedSimplex)
    refine hp.congr (fun x hx ↦ ?_) ?_
    · exact (extendDomain_apply_mem S.1 (psTriangle_mem_triDomain Δ a₂ hx)).trans
        (piecePoly_apply Δ S a₂ hx).symm
    · exact (extendDomain_apply_mem S.1 (psTriangle_mem_triDomain Δ a₂ hmem₂)).trans
        (piecePoly_apply Δ S a₂ hmem₂).symm
  have hud₁ : UniqueDiffOn ℝ (Δ.psTriangle a₁).closedSimplex := by
    have h := uniqueDiffOn_iUnion_closedSimplex (fun _ : Unit ↦ Δ.psTriangle a₁)
    rwa [Set.iUnion_const] at h
  have hud₂ : UniqueDiffOn ℝ (Δ.psTriangle a₂).closedSimplex := by
    have h := uniqueDiffOn_iUnion_closedSimplex (fun _ : Unit ↦ Δ.psTriangle a₂)
    rwa [Set.iUnion_const] at h
  have hfd₁ : fderiv ℝ (piecePoly Δ S a₁).1 v =
      fderivWithin ℝ (extendDomain S.1) (SimplexSpline.triDomain F) v :=
    (hd₁.fderivWithin (hud₁ v hmem₁)).symm.trans
      ((hd_dom.mono fun x hx ↦ psTriangle_mem_triDomain Δ a₁ hx).fderivWithin (hud₁ v hmem₁))
  have hfd₂ : fderiv ℝ (piecePoly Δ S a₂).1 v =
      fderivWithin ℝ (extendDomain S.1) (SimplexSpline.triDomain F) v :=
    (hd₂.fderivWithin (hud₂ v hmem₂)).symm.trans
      ((hd_dom.mono fun x hx ↦ psTriangle_mem_triDomain Δ a₂ hx).fderivWithin (hud₂ v hmem₂))
  have hval : (piecePoly Δ S a₁).1 v = (piecePoly Δ S a₂).1 v :=
    (piecePoly_apply Δ S a₁ hmem₁).trans (piecePoly_apply Δ S a₂ hmem₂).symm
  rw [cubicBlossom_two_same_eq_fderiv, cubicBlossom_two_same_eq_fderiv, hval, hfd₁, hfd₂]

end C1Space

/-! ### 2. Vertex Enclosing Triangles $q_i^v$ -/

section VertexTriangles

variable {ι : Type*} [Fintype ι]
variable {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}

/-- A choice of vertex triangles $q_i^v = [q_{i,1}^v, q_{i,2}^v, q_{i,3}^v] \subset \mathbb{R}^2$
for each vertex $v_i \in V$: $q_i^v$ contains $v_i$, $\frac{2}{3} v_i + \frac{1}{3} v_{ijk}$
for every incident triangle $t_{ijk} \in T$, and $\frac{2}{3} v_i + \frac{1}{3} v_{ij}$ for
every incident edge $e_{ij} \in E$. -/
structure VertexTriangles (Δ : PowellSabinRefinement F) where
  /-- The triangle $q_i^v$ associated with each vertex $v_i \in V$. -/
  tri : SimplexSpline.triVertices F → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))
  /-- Each vertex $v_i$ lies in $q_i^v$. -/
  mem_self : ∀ v : SimplexSpline.triVertices F, v.1 ∈ (tri v).closedSimplex
  /-- For every triangle $t_{ijk}$ with vertex $v_i$, $\frac{2}{3} v_i + \frac{1}{3} v_{ijk}$
  lies in $q_i^v$. -/
  mem_triSplit : ∀ (v : SimplexSpline.triVertices F) (t : ι),
    v.1 ∈ SimplexSpline.triVertexSet (F t) →
      (2 / 3 : ℝ) • v.1 + (1 / 3 : ℝ) • Δ.triSplit t ∈ (tri v).closedSimplex
  /-- For every edge $e_{ij}$ with endpoint $v_i$, $\frac{2}{3} v_i + \frac{1}{3} v_{ij}$
  lies in $q_i^v$. -/
  mem_edgeSplit : ∀ (v : SimplexSpline.triVertices F) (e : Sym2 (EuclideanSpace ℝ (Fin 2))),
    e ∈ SimplexSpline.triEdges F → v.1 ∈ e →
      (2 / 3 : ℝ) • v.1 + (1 / 3 : ℝ) • Δ.edgeSplit e ∈ (tri v).closedSimplex

private noncomputable def v2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then a else b)

private noncomputable def enclosingPts (v : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => v + v2 (-R) (-R)
  | 1 => v + v2 (3 * R) (-R)
  | 2 => v + v2 (-R) (3 * R)

private noncomputable def enclosingTriangle (v : EuclideanSpace ℝ (Fin 2)) (R : ℝ) (hR : 0 < R) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) where
  points := enclosingPts v R
  independent := by
    rw [affineIndependent_iff_of_fintype]
    intro w hwsum hw
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hwsum
      (0 : EuclideanSpace ℝ (Fin 2))] at hw
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hw
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hw
    rw [Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three] at h0 h1
    rw [Fin.sum_univ_three] at hwsum
    simp only [Fin.isValue, vsub_eq_sub, sub_zero, enclosingPts, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, v2, ↓reduceIte, one_ne_zero, PiLp.zero_apply] at h0 h1
    have hw1 : w 1 = 0 := by
      have : 4 * R * w 1 = 0 := by linear_combination h0 - (v 0 - R) * hwsum
      exact (mul_eq_zero.mp this).resolve_left (by linarith)
    have hw2 : w 2 = 0 := by
      have : 4 * R * w 2 = 0 := by linear_combination h1 - (v 1 - R) * hwsum
      exact (mul_eq_zero.mp this).resolve_left (by linarith)
    have hw0 : w 0 = 0 := by linarith
    intro i; fin_cases i <;> assumption

private noncomputable def enclosingWeights (dx dy R : ℝ) : Fin 3 → ℝ
  | 0 => (2 * R - dx - dy) / (4 * R)
  | 1 => (dx + R) / (4 * R)
  | 2 => (dy + R) / (4 * R)

private lemma mem_enclosingTriangle_closedSimplex {v p : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hR : 0 < R) (hbound : |p 0 - v 0| + |p 1 - v 1| ≤ R) :
    p ∈ (enclosingTriangle v R hR).closedSimplex := by
  rw [(enclosingTriangle v R hR).mem_closedSimplex_iff]
  have habs0 := abs_le.mp ((le_add_of_nonneg_right (abs_nonneg _)).trans hbound)
  have habs1 := abs_le.mp ((le_add_of_nonneg_left (abs_nonneg _)).trans hbound)
  have h4R : (4 * R : ℝ) ≠ 0 := by linarith
  refine ⟨enclosingWeights (p 0 - v 0) (p 1 - v 1) R, fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> simp only [enclosingWeights] <;>
      exact div_nonneg (by linarith [habs0.1, habs0.2, habs1.1, habs1.2]) (by linarith)
  · rw [Fin.sum_univ_three]
    simp only [enclosingWeights]
    field_simp [h4R]; ring
  · rw [Fin.sum_univ_three]
    ext j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      simp only [enclosingTriangle, enclosingWeights, enclosingPts, Fin.isValue, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, v2, ↓reduceIte, one_ne_zero] <;>
      (field_simp [h4R]; ring)

/-- Every Powell--Sabin refinement admits a valid family of vertex triangles `VertexTriangles Δ`. -/
theorem nonempty_vertexTriangles (Δ : PowellSabinRefinement F) :
    Nonempty (VertexTriangles Δ) := by
  classical
  let fT (v : SimplexSpline.triVertices F) (t : ι) : ℝ :=
    |((2 / 3 : ℝ) • v.1 + (1 / 3 : ℝ) • Δ.triSplit t) 0 - v.1 0| +
      |((2 / 3 : ℝ) • v.1 + (1 / 3 : ℝ) • Δ.triSplit t) 1 - v.1 1|
  let fE (v : SimplexSpline.triVertices F) (e : Sym2 (EuclideanSpace ℝ (Fin 2))) : ℝ :=
    |((2 / 3 : ℝ) • v.1 + (1 / 3 : ℝ) • Δ.edgeSplit e) 0 - v.1 0| +
      |((2 / 3 : ℝ) • v.1 + (1 / 3 : ℝ) • Δ.edgeSplit e) 1 - v.1 1|
  let rad (v : SimplexSpline.triVertices F) : ℝ :=
    1 + (∑ t : ι, fT v t) + ∑ e ∈ SimplexSpline.triEdges F, fE v e
  have hrad : ∀ v : SimplexSpline.triVertices F, 0 < rad v := fun v ↦ by
    have h1 : 0 ≤ ∑ t : ι, fT v t :=
      Finset.sum_nonneg fun t _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
    have h2 : 0 ≤ ∑ e ∈ SimplexSpline.triEdges F, fE v e :=
      Finset.sum_nonneg fun e _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
    change 0 < 1 + (∑ t : ι, fT v t) + ∑ e ∈ SimplexSpline.triEdges F, fE v e
    linarith
  refine ⟨{
    tri := fun v ↦ enclosingTriangle v.1 (rad v) (hrad v)
    mem_self := fun v ↦ mem_enclosingTriangle_closedSimplex (hrad v) (by
      simp only [sub_self, abs_zero, add_zero]; exact (hrad v).le)
    mem_triSplit := fun v t _ ↦ mem_enclosingTriangle_closedSimplex (hrad v) (by
      have hterm : fT v t ≤ ∑ s : ι, fT v s :=
        Finset.single_le_sum (f := fT v) (fun s _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
          (Finset.mem_univ t)
      have h2 : 0 ≤ ∑ e ∈ SimplexSpline.triEdges F, fE v e :=
        Finset.sum_nonneg fun e _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
      change fT v t ≤ 1 + (∑ s : ι, fT v s) + ∑ e ∈ SimplexSpline.triEdges F, fE v e
      linarith)
    mem_edgeSplit := fun v e he _ ↦ mem_enclosingTriangle_closedSimplex (hrad v) (by
      have hterm : fE v e ≤ ∑ e' ∈ SimplexSpline.triEdges F, fE v e' :=
        Finset.single_le_sum (f := fE v) (fun e' _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) he
      have h1 : 0 ≤ ∑ s : ι, fT v s :=
        Finset.sum_nonneg fun s _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
      change fE v e ≤ 1 + (∑ s : ι, fT v s) + ∑ e' ∈ SimplexSpline.triEdges F, fE v e'
      linarith)
  }⟩

end VertexTriangles

/-! ### 3. Dual Functionals $\mathcal{S}^* = \{\beta_{i,r}^v, \beta_{i,j,k}^t, \beta_{i,j}^e\}$ -/

section DualFunctionals

variable {ι : Type*} [Fintype ι]
variable {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
variable (Δ : PowellSabinRefinement F)

/-- Every vertex $v \in V$ belongs to `SimplexSpline.triVertexSet (F t)` for some triangle `t`. -/
theorem exists_incident_tri (v : SimplexSpline.triVertices F) :
    ∃ t : ι, v.1 ∈ SimplexSpline.triVertexSet (F t) :=
  (SimplexSpline.mem_triVertices_iff F).mp v.2

private lemma mem_triVertices_of_mem_edge_of_mem_triEdges
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∈ SimplexSpline.triEdges F)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ e) :
    v ∈ SimplexSpline.triVertices F := by
  obtain ⟨t, ht⟩ := (SimplexSpline.mem_triEdges_iff F).mp he
  refine (SimplexSpline.mem_triVertices_iff F).mpr ⟨t, ?_⟩
  induction e using Sym2.ind with
  | _ u w =>
    have hsub := SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet (F t) ht
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    exacts [hsub.1, hsub.2.1]

/-- For a boundary edge $e_{i,j} = [v_i, v_{ij}] \in E_{\mathrm{PS}}^b$, extract the unique
macro-vertex endpoint $v_i \in V$. -/
noncomputable def psBoundaryEdgeVertex (e' : Δ.psBoundaryEdges) : SimplexSpline.triVertices F :=
  ⟨Classical.choose ((Δ.mem_psBoundaryEdges_iff).mp e'.2).choose_spec.2,
    mem_triVertices_of_mem_edge_of_mem_triEdges
      (boundaryEdges_subset_triEdges F ((Δ.mem_psBoundaryEdges_iff).mp e'.2).choose_spec.1)
      (Classical.choose_spec ((Δ.mem_psBoundaryEdges_iff).mp e'.2).choose_spec.2).1⟩

/-- For a boundary edge $e_{i,j} = [v_i, v_{ij}] \in E_{\mathrm{PS}}^b$, extract the edge split
point $v_{ij}$. -/
noncomputable def psBoundaryEdgeSplit (e' : Δ.psBoundaryEdges) : EuclideanSpace ℝ (Fin 2) :=
  Δ.edgeSplit (Classical.choose ((Δ.mem_psBoundaryEdges_iff).mp e'.2))

/-- Every boundary edge $e' \in E_{\mathrm{PS}}^b$ equals
`s((psBoundaryEdgeVertex Δ e').1, psBoundaryEdgeSplit Δ e')`. -/
theorem psBoundaryEdge_eq_mk (e' : Δ.psBoundaryEdges) :
    e'.1 = s((psBoundaryEdgeVertex Δ e').1, psBoundaryEdgeSplit Δ e') :=
  (Classical.choose_spec ((Δ.mem_psBoundaryEdges_iff).mp e'.2).choose_spec.2).2

/-- Uniqueness of the macro-vertex and edge-split representation of `e' ∈ Δ.psBoundaryEdges`. -/
theorem psBoundaryEdge_unique {e' : Δ.psBoundaryEdges} {e : Sym2 (EuclideanSpace ℝ (Fin 2))}
    {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ SimplexSpline.triVertices F) (heq : e'.1 = s(v, Δ.edgeSplit e)) :
    (psBoundaryEdgeVertex Δ e').1 = v ∧ psBoundaryEdgeSplit Δ e' = Δ.edgeSplit e := by
  have he₀ : Classical.choose ((Δ.mem_psBoundaryEdges_iff).mp e'.2) ∈ SimplexSpline.triEdges F :=
    boundaryEdges_subset_triEdges F
      ((Δ.mem_psBoundaryEdges_iff).mp e'.2).choose_spec.1
  have h1 := (psBoundaryEdge_eq_mk Δ e').symm.trans heq
  rw [Sym2.eq_iff] at h1
  rcases h1 with ⟨hv', hm'⟩ | ⟨_, hm'⟩
  · exact ⟨hv', hm'⟩
  · change Δ.edgeSplit (Classical.choose ((Δ.mem_psBoundaryEdges_iff).mp e'.2)) = v at hm'
    exact absurd (hm' ▸ hv) (Δ.edgeSplit_notMem_triVertices he₀)

/-- Indexing type for the dual basis $\mathcal{S}^*$ of $\mathbb{S}_3^1(\Delta_{\mathrm{PS}})$:
vertex functionals $(v_i, r)$, subtriangle functionals $t_{i,j,k} \in T_{\mathrm{PS}}$, and
boundary-edge functionals $e_{i,j} \in E_{\mathrm{PS}}^b$. -/
inductive DualIdx (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (Δ : PowellSabinRefinement F)
  | vertex (v : SimplexSpline.triVertices F) (r : Fin 3)
  | subTri (a : ι × SubTriIdx)
  | bdryEdge (e : Δ.psBoundaryEdges)

/-- Equivalence between `DualIdx F Δ` and
`(triVertices F × Fin 3) ⊕ (ι × SubTriIdx) ⊕ psBoundaryEdges`. -/
def dualIdxEquiv :
    DualIdx F Δ ≃
      (SimplexSpline.triVertices F × Fin 3) ⊕ (ι × SubTriIdx) ⊕ Δ.psBoundaryEdges where
  toFun
    | .vertex v r => Sum.inl (v, r)
    | .subTri a => Sum.inr (Sum.inl a)
    | .bdryEdge e => Sum.inr (Sum.inr e)
  invFun
    | Sum.inl (v, r) => .vertex v r
    | Sum.inr (Sum.inl a) => .subTri a
    | Sum.inr (Sum.inr e) => .bdryEdge e
  left_inv d := by cases d <;> rfl
  right_inv x := by rcases x with ⟨_, _⟩ | a | e <;> rfl

noncomputable instance instFintypeDualIdx : Fintype (DualIdx F Δ) :=
  Fintype.ofEquiv _ (dualIdxEquiv Δ).symm

/-- Cardinality of `DualIdx F Δ` equals $3|V| + 4|E|$. -/
theorem card_dualIdx :
    Fintype.card (DualIdx F Δ) =
      3 * (SimplexSpline.triVertices F).card + 4 * (SimplexSpline.triEdges F).card := by
  rw [Fintype.card_congr (dualIdxEquiv Δ), Fintype.card_sum, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_coe, Fintype.card_coe, mul_comm _ 3, ← add_assoc,
    ← Δ.ps_dim_identity]

private lemma fin3_ne_add_one (j : Fin 3) : j ≠ j + 1 := by
  fin_cases j <;> decide

/-- The vertex dual functional $\beta_{i,r}^v(S) = \mathcal{B}[S|_{t_{i,j,k}}](v_i, v_i,
v_i + 3(q_{i,r}^v - v_i))$ (`\eqref{eq:beta_v}`). -/
noncomputable def betaVertex (q : VertexTriangles Δ)
    (v : SimplexSpline.triVertices F) (r : Fin 3) : C1SplineSpace Δ →ₗ[ℝ] ℝ where
  toFun S :=
    let t := Classical.choose (exists_incident_tri v)
    let j := Classical.choose ((SimplexSpline.mem_triVertexSet_iff_exists (F t)).mp
      (Classical.choose_spec (exists_incident_tri v)))
    let p : SubTriIdx := ⟨(j, j + 1), fin3_ne_add_one j⟩
    cubicBlossom (piecePoly Δ S (t, p)) v.1 v.1 (v.1 + (3 : ℝ) • ((q.tri v).points r - v.1))
  map_add' S₁ S₂ := by simp
  map_smul' c S := by simp

/-- Evaluating `betaVertex` using ANY subtriangle `(t, p)` whose first vertex is `v.1`. -/
theorem betaVertex_eq_of_subTri (q : VertexTriangles Δ)
    (v : SimplexSpline.triVertices F) (r : Fin 3) (S : C1SplineSpace Δ)
    {t : ι} {p : SubTriIdx} (hp : (F t).points p.1.1 = v.1) :
    betaVertex Δ q v r S =
      cubicBlossom (piecePoly Δ S (t, p)) v.1 v.1 (v.1 + (3 : ℝ) • ((q.tri v).points r - v.1)) := by
  let t₀ := Classical.choose (exists_incident_tri v)
  let ht₀ := Classical.choose_spec (exists_incident_tri v)
  let j₀ := Classical.choose ((SimplexSpline.mem_triVertexSet_iff_exists (F t₀)).mp ht₀)
  let hj₀ : (F t₀).points j₀ = v.1 :=
    Classical.choose_spec ((SimplexSpline.mem_triVertexSet_iff_exists (F t₀)).mp ht₀)
  let p₀ : SubTriIdx := ⟨(j₀, j₀ + 1), fin3_ne_add_one j₀⟩
  exact piecePoly_blossom_vertex_eq Δ S (a₁ := (t₀, p₀)) (a₂ := (t, p)) hj₀ hp _

/-- Evaluating `betaVertex` using `subTriPoly Δ S t v.1 vj h`. -/
theorem betaVertex_eq_subTriPoly (q : VertexTriangles Δ)
    (v : SimplexSpline.triVertices F) (r : Fin 3) (S : C1SplineSpace Δ)
    {t : ι} {vj : EuclideanSpace ℝ (Fin 2)}
    (h : s(v.1, vj) ∈ SimplexSpline.triEdgeSet (F t)) :
    betaVertex Δ q v r S =
      cubicBlossom (subTriPoly Δ S t v.1 vj h) v.1 v.1
        (v.1 + (3 : ℝ) • ((q.tri v).points r - v.1)) := by
  obtain ⟨p, ⟨hp1, hp2⟩, _⟩ := PowellSabinRefinement.existsUnique_subTriIdx_eq t h
  rw [subTriPoly_eq_piecePoly Δ S t h hp1 hp2, betaVertex_eq_of_subTri Δ q v r S hp1]

/-- The subtriangle dual functional $\beta_{i,j,k}^t(S) = \mathcal{B}[S|_{t_{i,j,k}}](v_i, v_j,
v_{ijk})$ (`\eqref{eq:beta_t}`). -/
noncomputable def betaSubTri (a : ι × SubTriIdx) : C1SplineSpace Δ →ₗ[ℝ] ℝ where
  toFun S :=
    cubicBlossom (piecePoly Δ S a)
      ((F a.1).points a.2.1.1) ((F a.1).points a.2.1.2) (Δ.triSplit a.1)
  map_add' S₁ S₂ := by simp
  map_smul' c S := by simp

/-- Evaluating `betaSubTri` in terms of `subTriPoly Δ S t vi vj h`. -/
theorem betaSubTri_eq_subTriPoly (S : C1SplineSpace Δ) (t : ι)
    {vi vj : EuclideanSpace ℝ (Fin 2)} (h : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t))
    {p : SubTriIdx} (hp1 : (F t).points p.1.1 = vi) (hp2 : (F t).points p.1.2 = vj) :
    betaSubTri Δ (t, p) S =
      cubicBlossom (subTriPoly Δ S t vi vj h) vi vj (Δ.triSplit t) := by
  rw [betaSubTri, LinearMap.coe_mk, AddHom.coe_mk,
    subTriPoly_eq_piecePoly Δ S t h hp1 hp2, hp1, hp2]

private lemma exists_other_endpoint {e : Sym2 (EuclideanSpace ℝ (Fin 2))}
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ e) : ∃ w, e = s(v, w) := by
  induction e using Sym2.ind with
  | _ u₁ u₂ =>
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    exacts [⟨u₂, rfl⟩, ⟨u₁, Sym2.eq_swap⟩]

/-- The boundary-edge dual functional $\beta_{i,j}^e(S) = \mathcal{B}[S|_{e_{i,j}}](v_i, v_j,
v_{ij})$ (`\eqref{eq:beta_e}`). -/
noncomputable def betaBdryEdge (e' : Δ.psBoundaryEdges) : C1SplineSpace Δ →ₗ[ℝ] ℝ where
  toFun S :=
    let hex := (Δ.mem_psBoundaryEdges_iff).mp e'.2
    let e := Classical.choose hex
    let he : e ∈ boundaryEdges F := (Classical.choose_spec hex).1
    let t := Classical.choose (Finset.card_eq_one.mp
      ((mem_boundaryEdges_iff_card_attachedTriangles Δ.conformal
        (boundaryEdges_subset_triEdges F he)).mp he))
    let v := (psBoundaryEdgeVertex Δ e').1
    let hv : v ∈ e := (Classical.choose_spec (Classical.choose_spec hex).2).1
    let w := Classical.choose (exists_other_endpoint hv)
    let hte : s(v, w) ∈ SimplexSpline.triEdgeSet (F t) := by
      have ht := Classical.choose_spec (Finset.card_eq_one.mp
        ((mem_boundaryEdges_iff_card_attachedTriangles Δ.conformal
          (boundaryEdges_subset_triEdges F he)).mp he))
      have hmem : e ∈ SimplexSpline.triEdgeSet (F t) :=
        mem_attachedTriangles_iff.mp (ht ▸ Finset.mem_singleton_self _)
      exact (Classical.choose_spec (exists_other_endpoint hv)) ▸ hmem
    cubicBlossom (subTriPoly Δ S t v w hte) v w (Δ.edgeSplit s(v, w))
  map_add' S₁ S₂ := by simp
  map_smul' c S := by simp

/-- Evaluating `betaBdryEdge Δ e' S` on the unique triangle `t` containing boundary edge
`s(vi, vj)`. -/
theorem betaBdryEdge_eq_subTriPoly (S : C1SplineSpace Δ) (e' : Δ.psBoundaryEdges)
    {t : ι} {vi vj : EuclideanSpace ℝ (Fin 2)}
    (ht : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t))
    (heq : e'.1 = s(vi, Δ.edgeSplit s(vi, vj))) :
    betaBdryEdge Δ e' S =
      cubicBlossom (subTriPoly Δ S t vi vj ht) vi vj (Δ.edgeSplit s(vi, vj)) := by
  let hex := (Δ.mem_psBoundaryEdges_iff).mp e'.2
  let e₀ := Classical.choose hex
  have he₀ : e₀ ∈ boundaryEdges F := (Classical.choose_spec hex).1
  have he₀_tri := boundaryEdges_subset_triEdges F he₀
  have hvi_mem : vi ∈ SimplexSpline.triVertices F := by
    refine (SimplexSpline.mem_triVertices_iff F).mpr ⟨t, ?_⟩
    exact (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet (F t) ht).1
  obtain ⟨hv_eq, hm_eq⟩ := psBoundaryEdge_unique Δ hvi_mem heq
  let t₀ := Classical.choose (Finset.card_eq_one.mp
    ((mem_boundaryEdges_iff_card_attachedTriangles Δ.conformal he₀_tri).mp he₀))
  have ht₀_spec := Classical.choose_spec (Finset.card_eq_one.mp
    ((mem_boundaryEdges_iff_card_attachedTriangles Δ.conformal he₀_tri).mp he₀))
  have hv₀ : (psBoundaryEdgeVertex Δ e').1 ∈ e₀ :=
    (Classical.choose_spec (Classical.choose_spec hex).2).1
  let w₀ := Classical.choose (exists_other_endpoint hv₀)
  have hw₀_spec : e₀ = s((psBoundaryEdgeVertex Δ e').1, w₀) :=
    Classical.choose_spec (exists_other_endpoint hv₀)
  have he_eq : e₀ = s(vi, vj) :=
    Δ.edgeSplit_injOn_triEdges he₀_tri ((SimplexSpline.mem_triEdges_iff F).mpr ⟨t, ht⟩) hm_eq
  have ht_eq : t = t₀ := by
    have hmem : t ∈ attachedTriangles F e₀ := mem_attachedTriangles_iff.mpr (he_eq.symm ▸ ht)
    rw [ht₀_spec, Finset.mem_singleton] at hmem
    exact hmem
  have hw_eq : w₀ = vj := by
    have hpair : s(vi, w₀) = s(vi, vj) := by
      have h1 : s((psBoundaryEdgeVertex Δ e').1, w₀) = s(vi, vj) := hw₀_spec.symm.trans he_eq
      rwa [hv_eq] at h1
    rw [Sym2.eq_iff] at hpair
    rcases hpair with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact absurd h1
        (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet (F t) ht).2.2.1
  change cubicBlossom (subTriPoly Δ S t₀ (psBoundaryEdgeVertex Δ e').1 w₀ _)
    (psBoundaryEdgeVertex Δ e').1 w₀ (Δ.edgeSplit s((psBoundaryEdgeVertex Δ e').1, w₀)) = _
  subst ht_eq
  simp_rw [hv_eq, hw_eq]

/-- Unified family of dual functionals $\mathcal{S}^*$ indexed by `DualIdx F Δ`. -/
@[expose] noncomputable def dualFunctional (q : VertexTriangles Δ) (d : DualIdx F Δ) :
    C1SplineSpace Δ →ₗ[ℝ] ℝ :=
  match d with
  | .vertex v r => betaVertex Δ q v r
  | .subTri a => betaSubTri Δ a
  | .bdryEdge e => betaBdryEdge Δ e

@[simp]
theorem dualFunctional_vertex (q : VertexTriangles Δ)
    (v : SimplexSpline.triVertices F) (r : Fin 3) :
    dualFunctional Δ q (.vertex v r) = betaVertex Δ q v r := rfl

@[simp]
theorem dualFunctional_subTri (q : VertexTriangles Δ) (a : ι × SubTriIdx) :
    dualFunctional Δ q (.subTri a) = betaSubTri Δ a := rfl

@[simp]
theorem dualFunctional_bdryEdge (q : VertexTriangles Δ) (e : Δ.psBoundaryEdges) :
    dualFunctional Δ q (.bdryEdge e) = betaBdryEdge Δ e := rfl

end DualFunctionals

end Papers.arxiv_2411_05170
