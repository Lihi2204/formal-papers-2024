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

public import Papers.arxiv_2411_05170.ReducedSpace

/-!
# Reduced Dual Functionals, Biorthogonality, and Basis Theorem

This module formalizes Section 5.2 (`lines 709--807`) of Grošelj & Speleers (`arXiv:2411.05170v1`):
- the reduced dual functionals $\beta_{i,r}^v, \beta_{ijk}^t, \beta_{ij,k}^e, \beta_{ij}^e$
  (`redBetaVertex`, `redBetaSymTri`, `redBetaNonSymEdge`, `redBetaBdryEdge`,
  `reducedDualFunctional`);
- their radial and bisector invariance relations (`redBetaSymTri_eq_radial`, `redBetaSymTri_perm`,
  `redBetaNonSymEdge_symm`, `redBetaBdryEdge_symm`);
- Lemmas 17--20 (`lem_biorthogonality_v`, `lem_biorthogonality_t`, `lem_biorthogonality_e`,
  `lem_biorthogonality_be`);
- Theorem 21 (`reducedSplineEquivDual`, `reducedBasisModuleBasis`, `th_red_basis`,
  `th_red_basis_unique`) and the dimension formula `finrank_reducedSplineSpace`
  $= 3|V| + |T_{\mathrm{S}}| + 3|T \setminus T_{\mathrm{S}}| + |E^b|$.

## Main declarations (`namespace Papers.arxiv_2411_05170`)

- **Reduced dual functionals & invariance (Section 5.2)**: `redBetaVertex`, `redBetaSymTri`,
  `redBetaNonSymEdge`, `redBetaBdryEdge`, `reducedDualFunctional`, `redBetaSymTri_eq_radial`,
  `redBetaSymTri_perm`, `redBetaNonSymEdge_symm`, `redBetaBdryEdge_symm`.
- **Biorthogonality (Lemmas 17--20)**: `lem_biorthogonality_v`, `lem_biorthogonality_t`,
  `lem_biorthogonality_e`, `lem_biorthogonality_be`, `reducedDualFunctional_reducedBasis`.
- **Basis theorem & dimension (Theorem 21)**: `reducedSplineEquivDual`,
  `reducedBasisModuleBasis`, `th_red_basis`, `th_red_basis_unique`, `finrank_reducedSplineSpace`.

## Source correspondence

- `ps3_symmetries.tex` (`arXiv:2411.05170v1`), Section 5.2
  (`lines 709--807`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_05170

private lemma psPt0_def' {ι : Type*} (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (a : ι × SubTriIdx) : psPt0 F a = (F a.1).points a.2.1.1 := rfl
private lemma psPt1_def' {ι : Type*} (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (a : ι × SubTriIdx) : psPt1 F a = (F a.1).points a.2.1.2 := rfl
private lemma psEdge_def' {ι : Type*} (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (a : ι × SubTriIdx) : psEdge F a = s(psPt0 F a, psPt1 F a) := rfl
private lemma psMid_def' {ι : Type*} [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (Δ : PowellSabinRefinement F) (a : ι × SubTriIdx) :
    psMid Δ a = Δ.edgeSplit (psEdge F a) := rfl

private lemma fin3_mem_perm' {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (m : Fin 3) : m = i ∨ m = j ∨ m = k := by
  revert hij hik hjk; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> decide

private lemma triVertexSet_eq_triple' {ι : Type*}
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (t : ι) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    SimplexSpline.triVertexSet (F t) = {(F t).points i, (F t).points j, (F t).points k} := by
  ext x; simp only [SimplexSpline.mem_triVertexSet_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl)
    · rcases fin3_mem_perm' hij hik hjk 0 with h | h | h <;> simp [h]
    · rcases fin3_mem_perm' hij hik hjk 1 with h | h | h <;> simp [h]
    · rcases fin3_mem_perm' hij hik hjk 2 with h | h | h <;> simp [h]
  · rintro (rfl | rfl | rfl) <;>
      exact (SimplexSpline.mem_triVertexSet_iff (F t)).mp
        (SimplexSpline.point_mem_triVertexSet (F t) _)

section ReducedDuals

variable {ι : Type*} [Fintype ι]
variable {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
variable (Δ : PowellSabinRefinement F)

private lemma exists_third_fin3' {i j : Fin 3} (hij : i ≠ j) :
    ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
  fin_cases i <;> fin_cases j <;> simp at hij
  exacts [⟨2, by decide, by decide⟩, ⟨1, by decide, by decide⟩, ⟨2, by decide, by decide⟩,
    ⟨0, by decide, by decide⟩, ⟨1, by decide, by decide⟩, ⟨0, by decide, by decide⟩]

private lemma exists_other_of_not_bdry (Δ : PowellSabinRefinement F) {t : ι} {i j : Fin 3}
    (hij : i ≠ j) (hnbd : s((F t).points i, (F t).points j) ∉ boundaryEdges F) :
    ∃ t' i' j' k', t ≠ t' ∧ i' ≠ j' ∧ i' ≠ k' ∧ j' ≠ k' ∧
      s((F t').points i', (F t').points j') = s((F t).points i, (F t).points j) := by
  have hint : s((F t).points i, (F t).points j) ∈ interiorEdges F :=
    mem_interiorEdges_iff.mpr
      ⟨(SimplexSpline.mem_triEdges_iff F).mpr
        ⟨t, SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij⟩, hnbd⟩
  obtain ⟨t', ⟨hne, ht'⟩, _⟩ := existsUnique_other_attachedTriangle_of_mem_interiorEdges
    Δ.conformal hint (mem_attachedTriangles_iff.mpr
      (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij))
  obtain ⟨i', j', k', hij', hik', hjk', hi', hj'⟩ := exists_perm_of_mem_triEdgeSet (F t') ht'
  exact ⟨t', i', j', k', hne.symm, hij', hik', hjk', by rw [hi', hj']⟩

private lemma nuWeight_swap_pts (t : ι) (a b c : EuclideanSpace ℝ (Fin 2)) :
    nuWeight Δ t b a c = nuWeight Δ t a b c := by
  classical
  simp only [nuWeight_def, Sym2.eq_swap]
  by_cases h : ∃ t' : ι, t' ≠ t ∧ s(a, b) ∈ SimplexSpline.triEdgeSet (F t')
  · simp only [dite_eq_left h]
  · simp only [dite_eq_right h]

/-- Reduced vertex dual functional $\beta_{i,r}^v$ (Section 5.2, line 713). -/
@[expose] noncomputable def redBetaVertex (q : VertexTriangles Δ)
    (v : SimplexSpline.triVertices F) (r : Fin 3) : C1SplineSpace Δ →ₗ[ℝ] ℝ :=
  betaVertex Δ q v r

/-- Definitional unfolding of `redBetaVertex`. -/
theorem redBetaVertex_def (q : VertexTriangles Δ)
    (v : SimplexSpline.triVertices F) (r : Fin 3) :
    redBetaVertex Δ q v r = betaVertex Δ q v r := rfl

/-- Reduced symmetric-triangle dual functional
$\beta_{ijk}^t(S) = \mathcal{B}[S|_{t_{0,1,2}}](v_0, v_1, v_2)$ (Section 5.2, line 714). -/
@[expose] noncomputable def redBetaSymTri (t : SymTriIdx Δ) : C1SplineSpace Δ →ₗ[ℝ] ℝ where
  toFun S := cubicBlossom
    (subTriPoly Δ S t.1 ((F t.1).points 0) ((F t.1).points 1)
      (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t.1) (by decide)))
    ((F t.1).points 0) ((F t.1).points 1) ((F t.1).points 2)
  map_add' S₁ S₂ := by simp
  map_smul' c S := by simp

/-- Definitional evaluation of `redBetaSymTri`. -/
theorem redBetaSymTri_def (t : SymTriIdx Δ) (S : C1SplineSpace Δ) :
    redBetaSymTri Δ t S = cubicBlossom
      (subTriPoly Δ S t.1 ((F t.1).points 0) ((F t.1).points 1)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t.1) (by decide)))
      ((F t.1).points 0) ((F t.1).points 1) ((F t.1).points 2) := rfl

private lemma redBetaSymTri_eq_radial_of_c2 {S : C1SplineSpace Δ} (t : SymTriIdx Δ)
    (hc2 : ContDiffOn ℝ 2 (extendDomain S.1) (F t.1).closedSimplex)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (1 - nuWeight Δ t.1 ((F t.1).points i) ((F t.1).points j) ((F t.1).points k)) *
      betaSubTri Δ (t.1, ⟨(i, j), hij⟩) S +
    nuWeight Δ t.1 ((F t.1).points i) ((F t.1).points j) ((F t.1).points k) *
      edgeNeighborBeta Δ t.1 ⟨(i, j), hij⟩ S = redBetaSymTri Δ t S := by
  have hcol_perm : ∀ {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
      (1 - nuWeight Δ t.1 ((F t.1).points a) ((F t.1).points b) ((F t.1).points c)) *
        betaSubTri Δ (t.1, ⟨(a, b), hab⟩) S +
      nuWeight Δ t.1 ((F t.1).points a) ((F t.1).points b) ((F t.1).points c) *
        edgeNeighborBeta Δ t.1 ⟨(a, b), hab⟩ S =
      cubicBlossom (subTriPoly Δ S t.1 ((F t.1).points a) ((F t.1).points b)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t.1) hab))
        ((F t.1).points a) ((F t.1).points b) ((F t.1).points c) := fun hab hac hbc ↦
    (cubicBlossom_subTriPoly_eq_nu_beta Δ S hab
      (((Δ.mem_symTriangles_iff).mp t.2) hab hac hbc)).symm
  have hsmooth_swap : ∀ {a b : Fin 3} (hab : a ≠ b),
      IsSmoothAcrossEdge 2
        (Δ.subTriangle t.1 ((F t.1).points a) ((F t.1).points b)
          (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t.1) hab))
        (Δ.subTriangle t.1 ((F t.1).points b) ((F t.1).points a)
          (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t.1) hab.symm))
        (extendDomain S.1) := fun hab ↦ by
    rw [isSmoothAcrossEdge_iff]
    exact hc2.mono (interior_subset.trans (Set.union_subset
      (Δ.subTriangle_closedSimplex_subset t.1 _) (Δ.subTriangle_closedSimplex_subset t.1 _)))
  have hsmooth_adj : ∀ {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c),
      IsSmoothAcrossEdge 2
        (Δ.subTriangle t.1 ((F t.1).points a) ((F t.1).points b)
          (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t.1) hab))
        (Δ.subTriangle t.1 ((F t.1).points a) ((F t.1).points c)
          (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t.1) hac))
        (extendDomain S.1) := fun hab hac ↦ by
    rw [isSmoothAcrossEdge_iff]
    exact hc2.mono (interior_subset.trans (Set.union_subset
      (Δ.subTriangle_closedSimplex_subset t.1 _) (Δ.subTriangle_closedSimplex_subset t.1 _)))
  have heq_swap : ∀ {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
      cubicBlossom (subTriPoly Δ S t.1 ((F t.1).points a) ((F t.1).points b)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t.1) hab))
        ((F t.1).points a) ((F t.1).points b) ((F t.1).points c) =
      cubicBlossom (subTriPoly Δ S t.1 ((F t.1).points b) ((F t.1).points a)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t.1) hab.symm))
        ((F t.1).points b) ((F t.1).points a) ((F t.1).points c) := fun {a b c} hab hac hbc ↦ by
    have hbis_eval := (pro_c2_smoothness_et_boundary Δ S
      (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t.1) hab)
      (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t.1) hab.symm)).mp (hsmooth_swap hab)
    have hcol_c := ((Δ.mem_symTriangles_iff).mp t.2) hab hac hbc
    have hcol_c' : Collinear ℝ ({(F t.1).points c, Δ.triSplit t.1,
        Δ.edgeSplit s((F t.1).points b, (F t.1).points a)} :
          Set (EuclideanSpace ℝ (Fin 2))) := Sym2.eq_swap ▸ hcol_c
    have hnu : nuWeight Δ t.1 ((F t.1).points b) ((F t.1).points a) ((F t.1).points c) =
        nuWeight Δ t.1 ((F t.1).points a) ((F t.1).points b) ((F t.1).points c) :=
      nuWeight_swap_pts Δ t.1 _ _ _
    by_cases hbd : s((F t.1).points a, (F t.1).points b) ∈ boundaryEdges F
    · have hbd' : s((F t.1).points b, (F t.1).points a) ∈ boundaryEdges F := Sym2.eq_swap ▸ hbd
      have h1 := lem_c2_smooth_vt_bloss_v_boundary Δ S hbd
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t.1) hab) hcol_c
      have h2 := lem_c2_smooth_vt_bloss_v_boundary Δ S hbd'
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t.1) hab.symm) hcol_c'
      rw [h1, h2, hnu, hbis_eval.1]
      congr 2; simpa [Sym2.eq_swap] using hbis_eval.2
    · obtain ⟨t', i', j', _, hne, hij', _, _, he_eq⟩ := exists_other_of_not_bdry Δ hab hbd
      have ht'1 : s((F t.1).points a, (F t.1).points b) ∈ SimplexSpline.triEdgeSet (F t') :=
        he_eq ▸ SimplexSpline.edge_mem_triEdgeSet_of_ne (F t') hij'
      have ht'2 : s((F t.1).points b, (F t.1).points a) ∈ SimplexSpline.triEdgeSet (F t') :=
        Sym2.eq_swap ▸ ht'1
      have hbis_int := (pro_c2_smoothness_et_interior Δ S hne
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t.1) hab)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t.1) hab.symm) ht'1 ht'2).mp
        (hsmooth_swap hab)
      have h1 := lem_c2_smooth_vt_bloss_v_interior Δ S hne
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t.1) hab) ht'1 hcol_c
      have h2 := lem_c2_smooth_vt_bloss_v_interior Δ S hne
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t.1) hab.symm) ht'2 hcol_c'
      rw [h1, h2, hnu, hbis_int.1, hbis_int.2]
  have heq_adj : ∀ {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
      cubicBlossom (subTriPoly Δ S t.1 ((F t.1).points a) ((F t.1).points b)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t.1) hab))
        ((F t.1).points a) ((F t.1).points b) ((F t.1).points c) =
      cubicBlossom (subTriPoly Δ S t.1 ((F t.1).points a) ((F t.1).points c)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t.1) hac))
        ((F t.1).points a) ((F t.1).points c) ((F t.1).points b) := fun {a b c} hab hac hbc ↦ by
    have hcol_c := ((Δ.mem_symTriangles_iff).mp t.2) hab hac hbc
    have hcol_b : Collinear ℝ ({(F t.1).points b, Δ.triSplit t.1,
        Δ.edgeSplit s((F t.1).points c, (F t.1).points a)} :
          Set (EuclideanSpace ℝ (Fin 2))) :=
      Sym2.eq_swap ▸ ((Δ.mem_symTriangles_iff).mp t.2) hac hab hbc.symm
    exact ((pro_c2_smoothness_vt Δ S (triVertexSet_eq_triple' t.1 hab hac hbc)
      (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t.1) hab)
      (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t.1) hac)
      (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t.1) hbc)
      (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t.1) hbc.symm)
      hcol_c hcol_b).mp (hsmooth_adj hab hac)).1
  have h01 : ∀ {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
      cubicBlossom (subTriPoly Δ S t.1 ((F t.1).points 0) ((F t.1).points 1)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t.1) (by decide)))
        ((F t.1).points 0) ((F t.1).points 1) ((F t.1).points 2) =
      cubicBlossom (subTriPoly Δ S t.1 ((F t.1).points a) ((F t.1).points b)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t.1) hab))
        ((F t.1).points a) ((F t.1).points b) ((F t.1).points c) := fun {a b c} hab hac hbc ↦ by
    have h012 := heq_adj (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
    have h021 := heq_swap (by decide : (0 : Fin 3) ≠ 2)
      (by decide : (0 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 1)
    have h201 := heq_adj (by decide : (2 : Fin 3) ≠ 0)
      (by decide : (2 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 1)
    have h102 := heq_swap (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
    have h120 := heq_adj (by decide : (1 : Fin 3) ≠ 0)
      (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2)
    revert hab hac hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> intro hab hac hbc <;>
      first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc |
        exact rfl | exact h012 | exact h102 | exact h102.trans h120 |
        exact h012.trans h021 | exact (h012.trans h021).trans h201
  rw [hcol_perm hij hik hjk]
  exact (h01 hij hik hjk).symm

/-- Radial expansion of `redBetaSymTri Δ t S` along an arbitrary permutation `(i, j, k)` of
`Fin 3` for any spline $S \in \mathbb{S}_3^{\mathrm{R}}(\Delta_{\mathrm{PS}})$ (Section 5.2,
lines 718--725). -/
theorem redBetaSymTri_eq_radial {q : VertexTriangles Δ} {S : C1SplineSpace Δ}
    (hS : S ∈ ReducedSplineSpace Δ q) (t : SymTriIdx Δ)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (1 - nuWeight Δ t.1 ((F t.1).points i) ((F t.1).points j) ((F t.1).points k)) *
      betaSubTri Δ (t.1, ⟨(i, j), hij⟩) S +
    nuWeight Δ t.1 ((F t.1).points i) ((F t.1).points j) ((F t.1).points k) *
      edgeNeighborBeta Δ t.1 ⟨(i, j), hij⟩ S = redBetaSymTri Δ t S :=
  redBetaSymTri_eq_radial_of_c2 Δ t ((reducedSpline_c2_smoothness Δ q hS t.1).1 t.2) hij hik hjk

/-- Permutation invariance of `redBetaSymTri Δ t S` for $S \in \mathbb{S}_3^{\mathrm{R}}$:
for every permutation `(i, j, k)` of `Fin 3`, $\mathcal{B}[S|_{t_{i,j,k}}](v_i, v_j, v_k) =
\beta_{ijk}^t(S)$. -/
theorem redBetaSymTri_perm {q : VertexTriangles Δ} {S : C1SplineSpace Δ}
    (hS : S ∈ ReducedSplineSpace Δ q) (t : SymTriIdx Δ)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    cubicBlossom (subTriPoly Δ S t.1 ((F t.1).points i) ((F t.1).points j)
      (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t.1) hij))
      ((F t.1).points i) ((F t.1).points j) ((F t.1).points k) = redBetaSymTri Δ t S := by
  have hcol := ((Δ.mem_symTriangles_iff).mp t.2) hij hik hjk
  rw [cubicBlossom_subTriPoly_eq_nu_beta Δ S hij hcol]
  exact redBetaSymTri_eq_radial Δ hS t hij hik hjk

/-- Reduced non-symmetric-edge dual functional $\beta_{ij,k}^e(S) =
\mathcal{B}[S|_{t_{i,j,k}}](v_i, v_j, v_{ijk})$ (Section 5.2, line 715). -/
@[expose] noncomputable def redBetaNonSymEdge (x : NonSymEdgeIdx Δ) :
    C1SplineSpace Δ →ₗ[ℝ] ℝ :=
  betaSubTri Δ (x.1.1, Classical.choose (exists_otherIdx_of_edge x.1.1 x.2.2))

/-- Definitional unfolding of `redBetaNonSymEdge`. -/
theorem redBetaNonSymEdge_def (x : NonSymEdgeIdx Δ) :
    redBetaNonSymEdge Δ x =
      betaSubTri Δ (x.1.1, Classical.choose (exists_otherIdx_of_edge x.1.1 x.2.2)) := rfl

/-- Symmetry of `redBetaNonSymEdge Δ x S` for
$S \in \mathbb{S}_3^{\mathrm{R}}(\Delta_{\mathrm{PS}})$ (Section 5.2, line 728):
$\beta_{ij,k}^e(S) = \beta_{i,j,k}^t(S) = \beta_{j,i,k}^t(S)$. -/
theorem redBetaNonSymEdge_symm {q : VertexTriangles Δ} {S : C1SplineSpace Δ}
    (hS : S ∈ ReducedSplineSpace Δ q) (x : NonSymEdgeIdx Δ)
    {i j : Fin 3} (hij : i ≠ j)
    (he : s((F x.1.1).points i, (F x.1.1).points j) = x.1.2.1) :
    redBetaNonSymEdge Δ x S = betaSubTri Δ (x.1.1, ⟨(i, j), hij⟩) S ∧
      betaSubTri Δ (x.1.1, ⟨(i, j), hij⟩) S =
        betaSubTri Δ (x.1.1, ⟨(j, i), hij.symm⟩) S := by
  classical
  have hc2_et : IsSmoothAcrossEdge 2
      (Δ.subTriangle x.1.1 ((F x.1.1).points i) ((F x.1.1).points j)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F x.1.1) hij))
      (Δ.subTriangle x.1.1 ((F x.1.1).points j) ((F x.1.1).points i)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F x.1.1) hij.symm))
      (extendDomain S.1) := (reducedSpline_c2_smoothness Δ q hS x.1.1).2.1 ⟨(i, j), hij⟩
  have hsymm : betaSubTri Δ (x.1.1, ⟨(i, j), hij⟩) S =
      betaSubTri Δ (x.1.1, ⟨(j, i), hij.symm⟩) S := by
    have h1 := SimplexSpline.edge_mem_triEdgeSet_of_ne (F x.1.1) hij
    have h2 := SimplexSpline.edge_mem_triEdgeSet_of_ne (F x.1.1) hij.symm
    rw [betaSubTri_eq_subTriPoly Δ S x.1.1 h1 rfl rfl,
      betaSubTri_eq_subTriPoly Δ S x.1.1 h2 rfl rfl]
    exact ((pro_c2_smoothness_et_boundary Δ S h1 h2).mp hc2_et).1
  refine ⟨?_, hsymm⟩
  dsimp only [redBetaNonSymEdge]
  set p := Classical.choose (exists_otherIdx_of_edge x.1.1 x.2.2)
  have hp : s((F x.1.1).points p.1.1, (F x.1.1).points p.1.2) =
      s((F x.1.1).points i, (F x.1.1).points j) :=
    (Classical.choose_spec (exists_otherIdx_of_edge x.1.1 x.2.2)).trans he.symm
  rw [Sym2.eq_iff] at hp
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hp_eq : p = ⟨(i, j), hij⟩ := Subtype.ext (Prod.ext
      ((F x.1.1).independent.injective h1) ((F x.1.1).independent.injective h2))
    rw [hp_eq]
  · have hp_eq : p = ⟨(j, i), hij.symm⟩ := Subtype.ext (Prod.ext
      ((F x.1.1).independent.injective h1) ((F x.1.1).independent.injective h2))
    rw [hp_eq, ← hsymm]

/-- Reduced boundary-edge dual functional $\beta_{ij}^e(S) =
\mathcal{B}[S|_{e_{i,j}}](v_i, v_j, v_{ij})$ (Section 5.2, line 716). -/
@[expose] noncomputable def redBetaBdryEdge (e : MacroBdryEdgeIdx F) :
    C1SplineSpace Δ →ₗ[ℝ] ℝ := by
  classical
  let hex := existsUnique_boundaryTri_of_mem Δ e.2
  let t := Classical.choose hex
  have ht : e.1 ∈ SimplexSpline.triEdgeSet (F t) := (Classical.choose_spec hex).1
  let p := Classical.choose (exists_otherIdx_of_edge t ht)
  have hp_bd : psEdge F (t, p) ∈ boundaryEdges F := by
    change s((F t).points p.1.1, (F t).points p.1.2) ∈ boundaryEdges F
    rw [Classical.choose_spec (exists_otherIdx_of_edge t ht)]
    exact e.2
  exact betaBdryEdge Δ (mkPsBoundaryEdge Δ t p hp_bd)

/-- Definitional unfolding of `redBetaBdryEdge`. -/
theorem redBetaBdryEdge_def (e : MacroBdryEdgeIdx F) :
    redBetaBdryEdge Δ e = by
      classical
      let hex := existsUnique_boundaryTri_of_mem Δ e.2
      let t := Classical.choose hex
      have ht : e.1 ∈ SimplexSpline.triEdgeSet (F t) := (Classical.choose_spec hex).1
      let p := Classical.choose (exists_otherIdx_of_edge t ht)
      have hp_bd : psEdge F (t, p) ∈ boundaryEdges F := by
        change s((F t).points p.1.1, (F t).points p.1.2) ∈ boundaryEdges F
        rw [Classical.choose_spec (exists_otherIdx_of_edge t ht)]
        exact e.2
      exact betaBdryEdge Δ (mkPsBoundaryEdge Δ t p hp_bd) := rfl

/-- Symmetry of `redBetaBdryEdge Δ e S` for $S \in \mathbb{S}_3^{\mathrm{R}}(\Delta_{\mathrm{PS}})$
(Section 5.2, line 729): $\beta_{ij}^e(S) = \beta_{i,j}^e(S) = \beta_{j,i}^e(S)$. -/
theorem redBetaBdryEdge_symm {q : VertexTriangles Δ} {S : C1SplineSpace Δ}
    (hS : S ∈ ReducedSplineSpace Δ q) (e : MacroBdryEdgeIdx F)
    {t : ι} {i j : Fin 3} (hij : i ≠ j)
    (he_eq : s((F t).points i, (F t).points j) = e.1) :
    let hbd1 : psEdge F (t, ⟨(i, j), hij⟩) ∈ boundaryEdges F := by
      change s((F t).points i, (F t).points j) ∈ boundaryEdges F
      rw [he_eq]; exact e.2
    let hbd2 : psEdge F (t, ⟨(j, i), hij.symm⟩) ∈ boundaryEdges F := by
      change s((F t).points j, (F t).points i) ∈ boundaryEdges F
      rw [Sym2.eq_swap, he_eq]; exact e.2
    redBetaBdryEdge Δ e S = betaBdryEdge Δ (mkPsBoundaryEdge Δ t ⟨(i, j), hij⟩ hbd1) S ∧
      betaBdryEdge Δ (mkPsBoundaryEdge Δ t ⟨(i, j), hij⟩ hbd1) S =
        betaBdryEdge Δ (mkPsBoundaryEdge Δ t ⟨(j, i), hij.symm⟩ hbd2) S := by
  classical
  dsimp only
  have hc2_et : IsSmoothAcrossEdge 2
      (Δ.subTriangle t ((F t).points i) ((F t).points j)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij))
      (Δ.subTriangle t ((F t).points j) ((F t).points i)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij.symm))
      (extendDomain S.1) := (reducedSpline_c2_smoothness Δ q hS t).2.1 ⟨(i, j), hij⟩
  have hbd1 : psEdge F (t, ⟨(i, j), hij⟩) ∈ boundaryEdges F := by
    rw [psEdge_def', psPt0_def', psPt1_def', he_eq]; exact e.2
  have hbd2 : psEdge F (t, ⟨(j, i), hij.symm⟩) ∈ boundaryEdges F := by
    rw [psEdge_def', psPt0_def', psPt1_def', Sym2.eq_swap, he_eq]; exact e.2
  have hsymm : betaBdryEdge Δ (mkPsBoundaryEdge Δ t ⟨(i, j), hij⟩ hbd1) S =
      betaBdryEdge Δ (mkPsBoundaryEdge Δ t ⟨(j, i), hij.symm⟩ hbd2) S :=
    ((pro_c2_smoothness_et_boundary_beta Δ S (t := t) (p₁ := ⟨(i, j), hij⟩)
      (p₂ := ⟨(j, i), hij.symm⟩) rfl rfl rfl).mp hc2_et).2
  refine ⟨?_, hsymm⟩
  dsimp only [redBetaBdryEdge]
  set hex := existsUnique_boundaryTri_of_mem Δ e.2
  set t₀ := Classical.choose hex
  have ht₀_spec := Classical.choose_spec hex
  have ht_eq : t₀ = t := (ht₀_spec.2 t
    (he_eq.symm ▸ SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij)).symm
  set p := Classical.choose (exists_otherIdx_of_edge t₀ ht₀_spec.1)
  have hp_eq : s((F t₀).points p.1.1, (F t₀).points p.1.2) =
      s((F t₀).points i, (F t₀).points j) := by
    rw [Classical.choose_spec (exists_otherIdx_of_edge t₀ ht₀_spec.1), ← he_eq, ht_eq]
  rw [Sym2.eq_iff] at hp_eq
  rcases hp_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hp' : p = ⟨(i, j), hij⟩ := Subtype.ext (Prod.ext
      ((F t₀).independent.injective h1) ((F t₀).independent.injective h2))
    have hp_bd : psEdge F (t₀, p) ∈ boundaryEdges F := by
      rw [psEdge_def', psPt0_def', psPt1_def', hp', ht_eq]; exact hbd1
    have hmeq : mkPsBoundaryEdge Δ t₀ p hp_bd =
        mkPsBoundaryEdge Δ t ⟨(i, j), hij⟩ hbd1 := by
      apply Subtype.ext
      rw [mkPsBoundaryEdge_coe, mkPsBoundaryEdge_coe, psMid_def', psMid_def',
        psPt0_def', psPt0_def', psEdge_def', psEdge_def', psPt0_def', psPt1_def',
        psPt0_def', psPt1_def', hp', ht_eq]
    rw [hmeq]
  · have hp' : p = ⟨(j, i), hij.symm⟩ := Subtype.ext (Prod.ext
      ((F t₀).independent.injective h1) ((F t₀).independent.injective h2))
    have hp_bd : psEdge F (t₀, p) ∈ boundaryEdges F := by
      rw [psEdge_def', psPt0_def', psPt1_def', hp', ht_eq]; exact hbd2
    have hmeq : mkPsBoundaryEdge Δ t₀ p hp_bd =
        mkPsBoundaryEdge Δ t ⟨(j, i), hij.symm⟩ hbd2 := by
      apply Subtype.ext
      rw [mkPsBoundaryEdge_coe, mkPsBoundaryEdge_coe, psMid_def', psMid_def',
        psPt0_def', psPt0_def', psEdge_def', psEdge_def', psPt0_def', psPt1_def',
        psPt0_def', psPt1_def', hp', ht_eq]
    exact congrArg (fun x ↦ betaBdryEdge Δ x S) hmeq |>.trans hsymm.symm

/-- Unified reduced dual functional family $\mathcal{S}_{\mathrm{R}}^*$ indexed by
`ReducedDualIdx F Δ`. -/
@[expose] noncomputable def reducedDualFunctional (q : VertexTriangles Δ) (d : ReducedDualIdx F Δ) :
    C1SplineSpace Δ →ₗ[ℝ] ℝ :=
  match d with
  | .vertex v r => redBetaVertex Δ q v r
  | .symTri t => redBetaSymTri Δ t
  | .nonSymEdge x => redBetaNonSymEdge Δ x
  | .bdryEdge e => redBetaBdryEdge Δ e

@[simp]
theorem reducedDualFunctional_vertex (q : VertexTriangles Δ)
    (v : SimplexSpline.triVertices F) (r : Fin 3) :
    reducedDualFunctional Δ q (.vertex v r) = redBetaVertex Δ q v r := rfl

@[simp]
theorem reducedDualFunctional_symTri (q : VertexTriangles Δ) (t : SymTriIdx Δ) :
    reducedDualFunctional Δ q (.symTri t) = redBetaSymTri Δ t := rfl

@[simp]
theorem reducedDualFunctional_nonSymEdge (q : VertexTriangles Δ) (x : NonSymEdgeIdx Δ) :
    reducedDualFunctional Δ q (.nonSymEdge x) = redBetaNonSymEdge Δ x := rfl

@[simp]
theorem reducedDualFunctional_bdryEdge (q : VertexTriangles Δ) (e : MacroBdryEdgeIdx F) :
    reducedDualFunctional Δ q (.bdryEdge e) = redBetaBdryEdge Δ e := rfl

lemma reducedBasis_mem (q : VertexTriangles Δ) (d : ReducedDualIdx F Δ) :
    reducedBasis Δ q d ∈ ReducedSplineSpace Δ q :=
  Submodule.subset_span ⟨d, rfl⟩

/-! ### 1. Biorthogonality (Lemmas 17--20) -/

/-- **Lemma 17**:
$\beta_{i,r}^v(B) = 1$ if $B = B_{i,r}^v$ and $0$ otherwise. -/
theorem lem_biorthogonality_v (q : VertexTriangles Δ)
    (v : SimplexSpline.triVertices F) (r : Fin 3) (d : ReducedDualIdx F Δ)
    [Decidable (d = .vertex v r)] :
    redBetaVertex Δ q v r (reducedBasis Δ q d) =
      if d = .vertex v r then 1 else 0 := by
  classical
  dsimp only [redBetaVertex]
  cases d with
  | vertex v' r' =>
    rw [reducedBasis_vertex, reducedBasisVertex_def, betaVertex_c1BasisVertex]
    by_cases h : v' = v ∧ r' = r
    · rcases h with ⟨rfl, rfl⟩
      rw [ite_eq_left (rfl : (ReducedDualIdx.vertex v' r' : ReducedDualIdx F Δ) = .vertex v' r'),
        ite_eq_left (⟨rfl, rfl⟩ : v' = v' ∧ r' = r')]
    · have hne : (ReducedDualIdx.vertex v' r' : ReducedDualIdx F Δ) ≠ .vertex v r := by
        intro heq; cases heq; exact h ⟨rfl, rfl⟩
      have hne' : ¬ (v = v' ∧ r = r') := fun ⟨hv, hr⟩ ↦ h ⟨hv.symm, hr.symm⟩
      rw [ite_eq_right hne, ite_eq_right hne']
  | symTri t =>
    have hne : (ReducedDualIdx.symTri t : ReducedDualIdx F Δ) ≠ .vertex v r := by simp
    rw [ite_eq_right hne, reducedBasis_symTri, reducedBasisSymTri_def, ssBasisSymTri_def]
    have hzero_edge : ∀ p : SubTriIdx,
        betaVertex Δ q v r (ssBasisEdge Δ q t.1 p) = 0 := fun p ↦ by
      rcases p with ⟨⟨i, j⟩, hij⟩
      obtain ⟨k, hik, hjk⟩ := exists_third_fin3' hij
      by_cases hbd : s((F t.1).points i, (F t.1).points j) ∈ boundaryEdges F
      · rw [ssBasisEdge_eq_boundary Δ q hij hik hjk hbd, ssBasisEdgeBoundaryInner_def]; simp
      · obtain ⟨t', i', j', k', hne', hij', hik', hjk', he_eq⟩ :=
          exists_other_of_not_bdry Δ hij hbd
        rw [ssBasisEdge_eq_interior Δ q hne' hij hik hjk hij' hik' hjk' he_eq,
          ssBasisEdgeInterior_def]; simp
    simp only [map_add, hzero_edge]; ring
  | nonSymEdge x =>
    have hne : (ReducedDualIdx.nonSymEdge x : ReducedDualIdx F Δ) ≠ .vertex v r := by simp
    rw [ite_eq_right hne]
    rcases x with ⟨⟨s, ⟨e, he_tri⟩⟩, ⟨hs_ns, hs_edge⟩⟩
    induction e using Sym2.ind with
    | _ u w =>
      obtain ⟨i, j, k, hij, hik, hjk, hi, hj⟩ := exists_perm_of_mem_triEdgeSet (F s) hs_edge
      have hred_eq : reducedBasis Δ q (.nonSymEdge ⟨(s, ⟨s(u, w), he_tri⟩), ⟨hs_ns, hs_edge⟩⟩) =
          ssBasisEdge Δ q s ⟨(i, j), hij⟩ := by
        rw [reducedBasis_nonSymEdge]
        exact reducedBasisNonSymEdge_eq Δ q ⟨(s, ⟨s(u, w), he_tri⟩), ⟨hs_ns, hs_edge⟩⟩
          hij (by rw [hi, hj])
      rw [hred_eq]
      by_cases hbd : s(u, w) ∈ boundaryEdges F
      · have he_ij : s((F s).points i, (F s).points j) ∈ boundaryEdges F := by
          rw [hi, hj]; exact hbd
        rw [ssBasisEdge_eq_boundary Δ q hij hik hjk he_ij, ssBasisEdgeBoundaryInner_def]; simp
      · obtain ⟨s', i', j', k', hne', hij', hik', hjk', he_eq⟩ :=
          exists_other_of_not_bdry Δ hij (by rw [hi, hj]; exact hbd)
        rw [ssBasisEdge_eq_interior Δ q hne' hij hik hjk hij' hik' hjk' he_eq,
          ssBasisEdgeInterior_def]; simp
  | bdryEdge e =>
    have hne : (ReducedDualIdx.bdryEdge e : ReducedDualIdx F Δ) ≠ .vertex v r := by simp
    rw [ite_eq_right hne]
    rcases e with ⟨e, he_bd⟩
    induction e using Sym2.ind with
    | _ u w =>
      obtain ⟨s, hs_edge, _⟩ :=
        existsUnique_attachedTriangle_of_mem_boundaryEdges Δ.conformal he_bd
      obtain ⟨i, j, k, hij, hik, hjk, hi, hj⟩ :=
        exists_perm_of_mem_triEdgeSet (F s) (mem_attachedTriangles_iff.mp (hs_edge ▸
          Finset.mem_singleton_self s))
      have hred_eq : reducedBasis Δ q (.bdryEdge ⟨s(u, w), he_bd⟩) =
          ssBasisEdgeBoundary Δ q s i j k hij (by rw [hi, hj]; exact he_bd) := by
        rw [reducedBasis_bdryEdge]
        exact reducedBasisBdryEdge_eq Δ q ⟨s(u, w), he_bd⟩ hij hik hjk (by rw [hi, hj])
      rw [hred_eq, ssBasisEdgeBoundary_def]; simp

private lemma edgeNeighborBeta_c1BasisVertex_zero (q : VertexTriangles Δ)
    (v : SimplexSpline.triVertices F) (r : Fin 3) (t : ι) (p : SubTriIdx) :
    edgeNeighborBeta Δ t p (c1BasisVertex Δ q v r) = 0 := by
  classical
  by_cases hex : ∃ u : ι, u ≠ t ∧ psEdge F (t, p) ∈ SimplexSpline.triEdgeSet (F u)
  · rcases hex with ⟨u, hu_ne, hu_mem⟩
    obtain ⟨q₁, ⟨hq1, hq2⟩, _⟩ :=
      PowellSabinRefinement.existsUnique_subTriIdx_eq (F := F) u hu_mem
    rw [edgeNeighborBeta_eq_interior Δ hu_ne.symm p q₁ hq1 hq2, betaSubTri_c1BasisVertex]
  · have hbd : psEdge F (t, p) ∈ boundaryEdges F := by
      rw [mem_boundaryEdges_iff_card_attachedTriangles Δ.conformal
        ((SimplexSpline.mem_triEdges_iff F).mpr ⟨t, psEdge_mem_triEdgeSet' t p⟩)]
      refine Finset.card_eq_one.mpr ⟨t, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨mem_attachedTriangles_iff.mpr (psEdge_mem_triEdgeSet' t p),
          fun u hu ↦ by by_contra hut; exact hex ⟨u, hut, mem_attachedTriangles_iff.mp hu⟩⟩⟩
    rw [edgeNeighborBeta_eq_boundary Δ p hbd (mkPsBoundaryEdge Δ t p hbd) rfl,
      betaBdryEdge_c1BasisVertex]

private lemma betaSubTri_ssBasisEdge_eq [DecidableEq ι] (q : VertexTriangles Δ)
    {t : ι} {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (s : ι) (p : SubTriIdx) :
    betaSubTri Δ (s, p) (ssBasisEdge Δ q t ⟨(i, j), hij⟩) =
      if s = t ∧ (p.1 = (i, j) ∨ p.1 = (j, i)) then
        1 - if h : ∃ t' : ι, t' ≠ t ∧
            s((F t).points i, (F t).points j) ∈ SimplexSpline.triEdgeSet (F t') then
          omegaWeightInterior Δ t (Classical.choose h) s((F t).points i, (F t).points j) k
            (otherIdx (Classical.choose (PowellSabinRefinement.existsUnique_subTriIdx_eq
              (F := F) (Classical.choose h) (Classical.choose_spec h).2).exists))
        else omegaWeightBoundary Δ t k
      else if h : ∃ t' : ι, t' ≠ t ∧
          s((F t).points i, (F t).points j) ∈ SimplexSpline.triEdgeSet (F t') then
        let t' := Classical.choose h
        let p' := Classical.choose (PowellSabinRefinement.existsUnique_subTriIdx_eq
          (F := F) t' (Classical.choose_spec h).2).exists
        if s = t' ∧ (p.1 = p'.1 ∨ p.1 = (p'.1.2, p'.1.1)) then
          omegaWeightInterior Δ t' t s((F t).points i, (F t).points j) (otherIdx p') k
        else 0
      else 0 := by
  classical
  by_cases hbd : s((F t).points i, (F t).points j) ∈ boundaryEdges F
  · have hnot : ¬ ∃ t' : ι, t' ≠ t ∧
        s((F t).points i, (F t).points j) ∈ SimplexSpline.triEdgeSet (F t') := by
      rintro ⟨t', hne, ht'⟩
      have hcard1 := (mem_boundaryEdges_iff_card_attachedTriangles Δ.conformal
        (boundaryEdges_subset_triEdges F hbd)).mp hbd
      have hsub : ({t, t'} : Finset ι) ⊆ attachedTriangles F s((F t).points i, (F t).points j) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hzt | hzt'
        · rw [hzt]
          exact mem_attachedTriangles_iff.mpr (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij)
        · rw [hzt']; exact mem_attachedTriangles_iff.mpr ht'
      have := Finset.card_le_card hsub; rw [Finset.card_pair hne.symm, hcard1] at this; omega
    rw [ssBasisEdge_eq_boundary Δ q hij hik hjk hbd,
      betaSubTri_ssBasisEdgeBoundaryInner Δ q t hij hik hjk s p, dite_eq_right hnot,
      dite_eq_right hnot]
  · obtain ⟨t', i', j', k', hne, hij', hik', hjk', he_eq⟩ := exists_other_of_not_bdry Δ hij hbd
    have ht' : s((F t).points i, (F t).points j) ∈ SimplexSpline.triEdgeSet (F t') :=
      he_eq ▸ SimplexSpline.edge_mem_triEdgeSet_of_ne (F t') hij'
    have hex : ∃ u : ι, u ≠ t ∧
        s((F t).points i, (F t).points j) ∈ SimplexSpline.triEdgeSet (F u) := ⟨t', hne.symm, ht'⟩
    have hs_eq : Classical.choose hex = t' := by
      by_contra hne_u
      have hcard := card_attachedTriangles_le_two Δ.conformal s((F t).points i, (F t).points j)
      have hsub : ({t, t', Classical.choose hex} : Finset ι) ⊆
          attachedTriangles F s((F t).points i, (F t).points j) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hzt | hzt' | hzu
        · rw [hzt]
          exact mem_attachedTriangles_iff.mpr (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij)
        · rw [hzt']; exact mem_attachedTriangles_iff.mpr ht'
        · rw [hzu]; exact mem_attachedTriangles_iff.mpr (Classical.choose_spec hex).2
      have hcard3 : ({t, t', Classical.choose hex} : Finset ι).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hne_u)]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne, (Classical.choose_spec hex).1.symm⟩
      have := Finset.card_le_card hsub; omega
    set u := Classical.choose hex
    have hp_spec := Classical.choose_spec (PowellSabinRefinement.existsUnique_subTriIdx_eq
      (F := F) u (Classical.choose_spec hex).2).exists
    set q₀ := Classical.choose (PowellSabinRefinement.existsUnique_subTriIdx_eq
      (F := F) u (Classical.choose_spec hex).2).exists
    have hq₀_pair : (q₀.1 = (i', j') ∨ q₀.1 = (j', i')) ∧ otherIdx q₀ = k' := by
      have hp_spec' : (F t').points q₀.1.1 = (F t).points i ∧
          (F t').points q₀.1.2 = (F t).points j := hs_eq ▸ hp_spec
      have he2 : s((F t').points q₀.1.1, (F t').points q₀.1.2) =
          s((F t').points i', (F t').points j') := by
        rw [hp_spec'.1, hp_spec'.2]; exact he_eq.symm
      rw [Sym2.eq_iff] at he2
      rcases he2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have hq : q₀ = ⟨(i', j'), hij'⟩ :=
          Subtype.ext (Prod.ext ((F t').independent.injective e1) ((F t').independent.injective e2))
        exact ⟨Or.inl (congrArg Subtype.val hq),
          hq ▸ (otherIdx_eq_iff ⟨(i', j'), hij'⟩).mpr ⟨hik'.symm, hjk'.symm⟩⟩
      · have hq : q₀ = ⟨(j', i'), hij'.symm⟩ :=
          Subtype.ext (Prod.ext ((F t').independent.injective e1) ((F t').independent.injective e2))
        exact ⟨Or.inr (congrArg Subtype.val hq),
          hq ▸ (otherIdx_eq_iff ⟨(j', i'), hij'.symm⟩).mpr ⟨hjk'.symm, hik'.symm⟩⟩
    have hpair_eq : (p.1 = q₀.1 ∨ p.1 = (q₀.1.2, q₀.1.1)) ↔
        (p.1 = (i', j') ∨ p.1 = (j', i')) := by
      rcases hq₀_pair.1 with h | h
      · rw [h]
      · rw [h]; tauto
    rw [ssBasisEdge_eq_interior Δ q hne hij hik hjk hij' hik' hjk' he_eq,
      betaSubTri_ssBasisEdgeInterior Δ q hne hij hik hjk hij' hik' hjk' he_eq s p,
      dite_eq_left hex, dite_eq_left hex]
    change (if s = t ∧ (p.1 = (i, j) ∨ p.1 = (j, i)) then
        1 - omegaWeightInterior Δ t t' s((F t).points i, (F t).points j) k k'
      else if s = t' ∧ (p.1 = (i', j') ∨ p.1 = (j', i')) then
        omegaWeightInterior Δ t' t s((F t).points i, (F t).points j) k' k
      else 0) =
      if s = t ∧ (p.1 = (i, j) ∨ p.1 = (j, i)) then
        1 - omegaWeightInterior Δ t u s((F t).points i, (F t).points j) k (otherIdx q₀)
      else if s = u ∧ (p.1 = q₀.1 ∨ p.1 = (q₀.1.2, q₀.1.1)) then
        omegaWeightInterior Δ u t s((F t).points i, (F t).points j) (otherIdx q₀) k
      else 0
    rw [hs_eq, hq₀_pair.2]
    congr 2; ext1; exact and_congr_right fun _ ↦ hpair_eq.symm

private lemma redBetaSymTri_eq_nu_eval (S : C1SplineSpace Δ) (t : SymTriIdx Δ) :
    redBetaSymTri Δ t S =
      (1 - nuWeight Δ t.1 ((F t.1).points 0) ((F t.1).points 1) ((F t.1).points 2)) *
        betaSubTri Δ (t.1, ⟨(0, 1), by decide⟩) S +
      nuWeight Δ t.1 ((F t.1).points 0) ((F t.1).points 1) ((F t.1).points 2) *
        edgeNeighborBeta Δ t.1 ⟨(0, 1), by decide⟩ S := by
  have hcol := ((Δ.mem_symTriangles_iff).mp t.2)
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
  exact cubicBlossom_subTriPoly_eq_nu_beta Δ S (by decide : (0 : Fin 3) ≠ 1) hcol

private lemma edgeNeighborBeta_ssBasisEdge_of_ne_edge (q : VertexTriangles Δ)
    {t s : ι} {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {p : SubTriIdx}
    (hne_e : s((F s).points p.1.1, (F s).points p.1.2) ≠ s((F t).points i, (F t).points j)) :
    edgeNeighborBeta Δ s p (ssBasisEdge Δ q t ⟨(i, j), hij⟩) = 0 := by
  classical
  by_cases hex : ∃ u : ι, u ≠ s ∧ psEdge F (s, p) ∈ SimplexSpline.triEdgeSet (F u)
  · rcases hex with ⟨u, hus, hu_mem⟩
    obtain ⟨q₁, ⟨hq₁_1, hq₁_2⟩, _⟩ :=
      PowellSabinRefinement.existsUnique_subTriIdx_eq (F := F) u hu_mem
    rw [edgeNeighborBeta_eq_of_other Δ _ hus p q₁ hq₁_1 hq₁_2,
      betaSubTri_ssBasisEdge_eq Δ q hij hik hjk u q₁]
    have hu_edge : s((F u).points q₁.1.1, (F u).points q₁.1.2) ≠
        s((F t).points i, (F t).points j) := by
      rw [hq₁_1, hq₁_2]; exact hne_e
    have hnot1 : ¬ (u = t ∧ (q₁.1 = (i, j) ∨ q₁.1 = (j, i))) := by
      rintro ⟨rfl, hq⟩
      apply hu_edge
      rcases hq with h | h <;> simp [h, Sym2.eq_swap]
    rw [ite_eq_right hnot1]
    by_cases hex2 : ∃ t' : ι, t' ≠ t ∧
        s((F t).points i, (F t).points j) ∈ SimplexSpline.triEdgeSet (F t')
    · rw [dite_eq_left hex2]
      dsimp only
      set t' := Classical.choose hex2
      set p' := Classical.choose (PowellSabinRefinement.existsUnique_subTriIdx_eq
        (F := F) t' (Classical.choose_spec hex2).2).exists
      have hp'_spec := Classical.choose_spec (PowellSabinRefinement.existsUnique_subTriIdx_eq
        (F := F) t' (Classical.choose_spec hex2).2).exists
      have hnot2 : ¬ (u = t' ∧ (q₁.1 = p'.1 ∨ q₁.1 = (p'.1.2, p'.1.1))) := by
        rintro ⟨rfl, hq⟩
        have he_p' : s((F t').points p'.1.1, (F t').points p'.1.2) =
            s((F t).points i, (F t).points j) := by
          rw [hp'_spec.1, hp'_spec.2]
        apply hu_edge
        rcases hq with h | h
        · rwa [h]
        · rw [h, Sym2.eq_swap]; exact he_p'
      exact ite_eq_right hnot2
    · exact dite_eq_right hex2
  · have hbd : psEdge F (s, p) ∈ boundaryEdges F := by
      rw [mem_boundaryEdges_iff_card_attachedTriangles Δ.conformal
        ((SimplexSpline.mem_triEdges_iff F).mpr ⟨s, psEdge_mem_triEdgeSet' s p⟩)]
      refine Finset.card_eq_one.mpr ⟨s, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨mem_attachedTriangles_iff.mpr (psEdge_mem_triEdgeSet' s p),
          fun u hu ↦ by by_contra hus; exact hex ⟨u, hus, mem_attachedTriangles_iff.mp hu⟩⟩⟩
    let e' : Δ.psBoundaryEdges := mkPsBoundaryEdge Δ s p hbd
    rw [edgeNeighborBeta_eq_boundary Δ p hbd e' rfl]
    by_cases hbd_t : s((F t).points i, (F t).points j) ∈ boundaryEdges F
    · rw [ssBasisEdge_eq_boundary Δ q hij hik hjk hbd_t,
        betaBdryEdge_ssBasisEdgeBoundaryInner]
    · obtain ⟨t', i', j', k', hne', hij', hik', hjk', he_eq⟩ :=
        exists_other_of_not_bdry Δ hij hbd_t
      rw [ssBasisEdge_eq_interior Δ q hne' hij hik hjk hij' hik' hjk' he_eq,
        betaBdryEdge_ssBasisEdgeInterior]

private lemma betaSubTri_ssBasisEdge_of_ne_edge' (q : VertexTriangles Δ)
    {t s : ι} {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {p : SubTriIdx}
    (hne_e : s((F s).points p.1.1, (F s).points p.1.2) ≠ s((F t).points i, (F t).points j)) :
    betaSubTri Δ (s, p) (ssBasisEdge Δ q t ⟨(i, j), hij⟩) = 0 := by
  classical
  rw [betaSubTri_ssBasisEdge_eq Δ q hij hik hjk s p]
  have hnot1 : ¬ (s = t ∧ (p.1 = (i, j) ∨ p.1 = (j, i))) := by
    rintro ⟨rfl, hp⟩
    apply hne_e
    rcases hp with h | h <;> simp [h, Sym2.eq_swap]
  rw [ite_eq_right hnot1]
  by_cases hex2 : ∃ t' : ι, t' ≠ t ∧
      s((F t).points i, (F t).points j) ∈ SimplexSpline.triEdgeSet (F t')
  · rw [dite_eq_left hex2]
    dsimp only
    set t' := Classical.choose hex2
    set p' := Classical.choose (PowellSabinRefinement.existsUnique_subTriIdx_eq
      (F := F) t' (Classical.choose_spec hex2).2).exists
    have hp'_spec := Classical.choose_spec (PowellSabinRefinement.existsUnique_subTriIdx_eq
      (F := F) t' (Classical.choose_spec hex2).2).exists
    have hnot2 : ¬ (s = t' ∧ (p.1 = p'.1 ∨ p.1 = (p'.1.2, p'.1.1))) := by
      rintro ⟨rfl, hq⟩
      have he_p' : s((F t').points p'.1.1, (F t').points p'.1.2) =
          s((F t).points i, (F t).points j) := by
        rw [hp'_spec.1, hp'_spec.2]
      apply hne_e
      rcases hq with h | h
      · rwa [h]
      · rw [h, Sym2.eq_swap]; exact he_p'
    exact ite_eq_right hnot2
  · exact dite_eq_right hex2

private lemma redBetaSymTri_ssBasisEdge_other (q : VertexTriangles Δ) (t : SymTriIdx Δ)
    {s : ι} (hne : s ≠ t.1) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    redBetaSymTri Δ t (ssBasisEdge Δ q s ⟨(i, j), hij⟩) = 0 := by
  classical
  rw [redBetaSymTri_eq_nu_eval Δ _ t]
  by_cases he : s((F t.1).points 0, (F t.1).points 1) = s((F s).points i, (F s).points j)
  · rw [ssBasisEdge_eq_interior Δ q hne hij hik hjk
        (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
        (by decide : (1 : Fin 3) ≠ 2) he,
      betaSubTri_ssBasisEdgeInterior Δ q hne hij hik hjk
        (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
        (by decide : (1 : Fin 3) ≠ 2) he t.1 ⟨(0, 1), by decide⟩,
      edgeNeighborBeta_ssBasisEdgeInterior Δ q hne hij hik hjk
        (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
        (by decide : (1 : Fin 3) ≠ 2) he t.1 ⟨(0, 1), by decide⟩]
    simp only [hne.symm, false_and, ↓reduceIte, true_and, true_or]
    have hrel := lem_relations_omega_nu Δ hne.symm
      (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
      hij hik hjk he.symm t.2
    rw [← he]
    linarith [hrel]
  · rw [betaSubTri_ssBasisEdge_of_ne_edge' Δ q hij hik hjk he,
      edgeNeighborBeta_ssBasisEdge_of_ne_edge Δ q hij hik hjk he]
    ring

/-- **Lemma 18**:
$\beta_{ijk}^t(B) = 1$ if $B = B_{ijk}^t$ and $0$ otherwise. -/
theorem lem_biorthogonality_t (q : VertexTriangles Δ)
    (t : SymTriIdx Δ) (d : ReducedDualIdx F Δ) [Decidable (d = .symTri t)] :
    redBetaSymTri Δ t (reducedBasis Δ q d) =
      if d = .symTri t then 1 else 0 := by
  classical
  cases d with
  | vertex v r =>
    have hne : (ReducedDualIdx.vertex v r : ReducedDualIdx F Δ) ≠ .symTri t := by simp
    rw [ite_eq_right hne, redBetaSymTri_eq_nu_eval Δ _ t, reducedBasis_vertex,
      reducedBasisVertex_def]
    simp [edgeNeighborBeta_c1BasisVertex_zero]
  | symTri s =>
    by_cases hst : s = t
    · subst hst
      rw [ite_eq_left (rfl : (ReducedDualIdx.symTri s : ReducedDualIdx F Δ) = .symTri s),
        reducedBasis_symTri, reducedBasisSymTri_def, ssBasisSymTri_def]
      simp only [map_add]
      have h01 : redBetaSymTri Δ s (ssBasisEdge Δ q s.1 ⟨(0, 1), by decide⟩) = 1 :=
        blossom_ssBasisEdge_own_same Δ q s.2 (by decide : (0 : Fin 3) ≠ 1)
          (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
      have h12 : redBetaSymTri Δ s (ssBasisEdge Δ q s.1 ⟨(1, 2), by decide⟩) = 0 := by
        have hne_e : s((F s.1).points 0, (F s.1).points 1) ≠
            s((F s.1).points 1, (F s.1).points 2) := by
          intro heq; rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd ((F s.1).independent.injective h1) (by decide)
          · exact absurd ((F s.1).independent.injective h1) (by decide)
        rw [redBetaSymTri_eq_nu_eval Δ _ s,
          betaSubTri_ssBasisEdge_of_ne_edge' Δ q (by decide : (1 : Fin 3) ≠ 2)
            (by decide : (1 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 0) hne_e,
          edgeNeighborBeta_ssBasisEdge_of_ne_edge Δ q (by decide : (1 : Fin 3) ≠ 2)
            (by decide : (1 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 0) hne_e]
        ring
      have h20 : redBetaSymTri Δ s (ssBasisEdge Δ q s.1 ⟨(2, 0), by decide⟩) = 0 := by
        have hne_e : s((F s.1).points 0, (F s.1).points 1) ≠
            s((F s.1).points 2, (F s.1).points 0) := by
          intro heq; rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd ((F s.1).independent.injective h1) (by decide)
          · exact absurd ((F s.1).independent.injective h2) (by decide)
        rw [redBetaSymTri_eq_nu_eval Δ _ s,
          betaSubTri_ssBasisEdge_of_ne_edge' Δ q (by decide : (2 : Fin 3) ≠ 0)
            (by decide : (2 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 1) hne_e,
          edgeNeighborBeta_ssBasisEdge_of_ne_edge Δ q (by decide : (2 : Fin 3) ≠ 0)
            (by decide : (2 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 1) hne_e]
        ring
      rw [h01, h12, h20]; ring
    · have hne : (ReducedDualIdx.symTri s : ReducedDualIdx F Δ) ≠ .symTri t := fun h ↦ by
        cases h; exact hst rfl
      rw [ite_eq_right hne, reducedBasis_symTri, reducedBasisSymTri_def, ssBasisSymTri_def]
      have hne_idx : s.1 ≠ t.1 := fun h ↦ hst (Subtype.ext h)
      simp only [map_add]
      rw [redBetaSymTri_ssBasisEdge_other Δ q t hne_idx
          (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
          (by decide : (1 : Fin 3) ≠ 2),
        redBetaSymTri_ssBasisEdge_other Δ q t hne_idx
          (by decide : (1 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 0)
          (by decide : (2 : Fin 3) ≠ 0),
        redBetaSymTri_ssBasisEdge_other Δ q t hne_idx
          (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)
          (by decide : (0 : Fin 3) ≠ 1)]
      ring
  | nonSymEdge x =>
    have hne : (ReducedDualIdx.nonSymEdge x : ReducedDualIdx F Δ) ≠ .symTri t := by simp
    rw [ite_eq_right hne]
    rcases x with ⟨⟨s, ⟨e, he_tri⟩⟩, ⟨hs_ns, hs_edge⟩⟩
    induction e using Sym2.ind with
    | _ u w =>
      obtain ⟨i, j, k, hij, hik, hjk, hi, hj⟩ := exists_perm_of_mem_triEdgeSet (F s) hs_edge
      have hred_eq : reducedBasis Δ q (.nonSymEdge ⟨(s, ⟨s(u, w), he_tri⟩), ⟨hs_ns, hs_edge⟩⟩) =
          ssBasisEdge Δ q s ⟨(i, j), hij⟩ := by
        rw [reducedBasis_nonSymEdge]
        exact reducedBasisNonSymEdge_eq Δ q ⟨(s, ⟨s(u, w), he_tri⟩), ⟨hs_ns, hs_edge⟩⟩
          hij (by rw [hi, hj])
      have hne_st : s ≠ t.1 := fun h ↦ hs_ns (h ▸ t.2)
      rw [hred_eq]
      exact redBetaSymTri_ssBasisEdge_other Δ q t hne_st hij hik hjk
  | bdryEdge e =>
    have hne : (ReducedDualIdx.bdryEdge e : ReducedDualIdx F Δ) ≠ .symTri t := by simp
    rw [ite_eq_right hne, redBetaSymTri_eq_nu_eval Δ _ t]
    rcases e with ⟨e, he_bd⟩
    induction e using Sym2.ind with
    | _ u w =>
      obtain ⟨s, hs_edge, _⟩ :=
        existsUnique_attachedTriangle_of_mem_boundaryEdges Δ.conformal he_bd
      obtain ⟨i, j, k, hij, hik, hjk, hi, hj⟩ :=
        exists_perm_of_mem_triEdgeSet (F s) (mem_attachedTriangles_iff.mp (hs_edge ▸
          Finset.mem_singleton_self s))
      have hred_eq : reducedBasis Δ q (.bdryEdge ⟨s(u, w), he_bd⟩) =
          ssBasisEdgeBoundary Δ q s i j k hij (by rw [hi, hj]; exact he_bd) := by
        rw [reducedBasis_bdryEdge]
        exact reducedBasisBdryEdge_eq Δ q ⟨s(u, w), he_bd⟩ hij hik hjk (by rw [hi, hj])
      rw [hred_eq,
        betaSubTri_ssBasisEdgeBoundary Δ q s hij hik hjk (by rw [hi, hj]; exact he_bd) t.1
          ⟨(0, 1), by decide⟩,
        edgeNeighborBeta_ssBasisEdgeBoundary Δ q s hij hik hjk (by rw [hi, hj]; exact he_bd) t.1
          ⟨(0, 1), by decide⟩]
      by_cases hts : t.1 = s
      · subst hts
        by_cases hij01 : (0 = i ∧ 1 = j) ∨ (0 = j ∧ 1 = i)
        · have hk_eq : k = 2 := by
            rcases hij01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ((otherIdx_eq_iff ⟨(0, 1), by decide⟩).mpr ⟨hik.symm, hjk.symm⟩).symm.trans
                (by decide)
            · exact ((otherIdx_eq_iff ⟨(1, 0), by decide⟩).mpr ⟨hik.symm, hjk.symm⟩).symm.trans
                (by decide)
          subst hk_eq
          have hpair : ((0 : Fin 3), (1 : Fin 3)) = (i, j) ∨
              ((0 : Fin 3), (1 : Fin 3)) = (j, i) := by
            rcases hij01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [Or.inl rfl, Or.inr rfl]
          have he_01 : s((F t.1).points 0, (F t.1).points 1) ∈ boundaryEdges F := by
            rcases hij01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [hi, hj]; exact he_bd
            · rw [Sym2.eq_swap, hi, hj]; exact he_bd
          change ((1 - nuWeight Δ t.1 ((F t.1).points 0) ((F t.1).points 1) ((F t.1).points 2)) *
              if t.1 = t.1 ∧ ((0, 1) = (i, j) ∨ (0, 1) = (j, i)) then
                omegaWeightBoundary Δ t.1 2
              else 0) +
            nuWeight Δ t.1 ((F t.1).points 0) ((F t.1).points 1) ((F t.1).points 2) *
              (if t.1 = t.1 ∧ ((0, 1) = (i, j) ∨ (0, 1) = (j, i)) then 1 else 0) = 0
          simp only [true_and, hpair, ↓reduceIte]
          have hrel := lem_relations_omega_nu_boundary Δ (by decide : (0 : Fin 3) ≠ 1)
            (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2) he_01 t.2
          linarith [hrel]
        · have hnpair : ¬ (((0 : Fin 3), (1 : Fin 3)) = (i, j) ∨
              ((0 : Fin 3), (1 : Fin 3)) = (j, i)) := by
            rintro (h | h) <;> cases h <;> exact hij01 (by tauto)
          change ((1 - nuWeight Δ t.1 ((F t.1).points 0) ((F t.1).points 1) ((F t.1).points 2)) *
              if t.1 = t.1 ∧ ((0, 1) = (i, j) ∨ (0, 1) = (j, i)) then
                omegaWeightBoundary Δ t.1 k
              else 0) +
            nuWeight Δ t.1 ((F t.1).points 0) ((F t.1).points 1) ((F t.1).points 2) *
              (if t.1 = t.1 ∧ ((0, 1) = (i, j) ∨ (0, 1) = (j, i)) then 1 else 0) = 0
          have hcond_false : ¬ (t.1 = t.1 ∧ ((0, 1) = (i, j) ∨ (0, 1) = (j, i))) :=
            fun h ↦ hnpair h.2
          rw [ite_eq_right hcond_false, ite_eq_right hcond_false]
          ring
      · change ((1 - nuWeight Δ t.1 ((F t.1).points 0) ((F t.1).points 1) ((F t.1).points 2)) *
            if t.1 = s ∧ ((0, 1) = (i, j) ∨ (0, 1) = (j, i)) then
              omegaWeightBoundary Δ s k
            else 0) +
          nuWeight Δ t.1 ((F t.1).points 0) ((F t.1).points 1) ((F t.1).points 2) *
            (if t.1 = s ∧ ((0, 1) = (i, j) ∨ (0, 1) = (j, i)) then 1 else 0) = 0
        have hcond_false : ¬ (t.1 = s ∧ ((0, 1) = (i, j) ∨ (0, 1) = (j, i))) := fun h ↦ hts h.1
        rw [ite_eq_right hcond_false, ite_eq_right hcond_false]
        ring

/-- **Lemma 19**:
$\beta_{ij,k}^e(B) = 1$ if $B = B_{ij,k}^e$ and $0$ otherwise. -/
theorem lem_biorthogonality_e (q : VertexTriangles Δ)
    (x : NonSymEdgeIdx Δ) (d : ReducedDualIdx F Δ) [Decidable (d = .nonSymEdge x)] :
    redBetaNonSymEdge Δ x (reducedBasis Δ q d) =
      if d = .nonSymEdge x then 1 else 0 := by
  classical
  have hredB_mem : reducedBasis Δ q d ∈ ReducedSplineSpace Δ q := reducedBasis_mem Δ q d
  rcases x with ⟨⟨t, ⟨e, he_tri⟩⟩, ⟨ht_ns, ht_edge⟩⟩
  induction e using Sym2.ind with
  | _ u w =>
    obtain ⟨i, j, k, hij, hik, hjk, hi, hj⟩ := exists_perm_of_mem_triEdgeSet (F t) ht_edge
    have he_ij : s((F t).points i, (F t).points j) = s(u, w) := by rw [hi, hj]
    have hsymm := (redBetaNonSymEdge_symm Δ hredB_mem
      ⟨(t, ⟨s(u, w), he_tri⟩), ⟨ht_ns, ht_edge⟩⟩ hij he_ij).1
    rw [hsymm]
    have hss_edge_eval : ∀ {s : ι} {i' j' k' : Fin 3} (hij' : i' ≠ j') (hik' : i' ≠ k')
        (hjk' : j' ≠ k'),
        betaSubTri Δ (t, ⟨(i, j), hij⟩) (ssBasisEdge Δ q s ⟨(i', j'), hij'⟩) =
          if s = t ∧ ((i = i' ∧ j = j') ∨ (i = j' ∧ j = i')) then 1 else 0 := by
      intro s i' j' k' hij' hik' hjk'
      by_cases hcond : s = t ∧ ((i = i' ∧ j = j') ∨ (i = j' ∧ j = i'))
      · rcases hcond with ⟨rfl, hij_eq⟩
        rw [ite_eq_left ⟨rfl, hij_eq⟩]
        have hk_eq : k' = k := by
          rcases hij_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ((otherIdx_eq_iff ⟨(i, j), hij⟩).mpr ⟨hik'.symm, hjk'.symm⟩).symm.trans
              ((otherIdx_eq_iff ⟨(i, j), hij⟩).mpr ⟨hik.symm, hjk.symm⟩)
          · exact ((otherIdx_eq_iff ⟨(i, j), hij⟩).mpr ⟨hjk'.symm, hik'.symm⟩).symm.trans
              ((otherIdx_eq_iff ⟨(i, j), hij⟩).mpr ⟨hik.symm, hjk.symm⟩)
        subst hk_eq
        rw [betaSubTri_ssBasisEdge_eq Δ q hij' hik' hjk' s ⟨(i, j), hij⟩]
        have hpair : (i, j) = (i', j') ∨ (i, j) = (j', i') := by
          rcases hij_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [Or.inl rfl, Or.inr rfl]
        rw [ite_eq_left ⟨rfl, hpair⟩]
        split_ifs
        · simp [omegaWeightInterior_eq_zero_of_notMem Δ ht_ns]
        · simp [omegaWeightBoundary_eq_zero_of_notMem Δ ht_ns]
      · rw [ite_eq_right hcond]
        by_cases hne_edge :
            s((F t).points i, (F t).points j) ≠ s((F s).points i', (F s).points j')
        · exact betaSubTri_ssBasisEdge_of_ne_edge' Δ q hij' hik' hjk' hne_edge
        · push Not at hne_edge
          have hst : s ≠ t := by
            rintro rfl; apply hcond; refine ⟨rfl, ?_⟩
            rw [Sym2.eq_iff] at hne_edge
            rcases hne_edge with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · left; exact ⟨(F s).independent.injective e1, (F s).independent.injective e2⟩
            · right; exact ⟨(F s).independent.injective e1, (F s).independent.injective e2⟩
          rw [ssBasisEdge_eq_interior Δ q hst hij' hik' hjk' hij hik hjk hne_edge,
            betaSubTri_ssBasisEdgeInterior Δ q hst hij' hik' hjk' hij hik hjk hne_edge t
              ⟨(i, j), hij⟩]
          simp [hst.symm, omegaWeightInterior_eq_zero_of_notMem Δ ht_ns]
    cases d with
    | vertex v r =>
      have hne : (ReducedDualIdx.vertex v r : ReducedDualIdx F Δ) ≠
          .nonSymEdge ⟨(t, ⟨s(u, w), he_tri⟩), ⟨ht_ns, ht_edge⟩⟩ := by simp
      rw [ite_eq_right hne, reducedBasis_vertex, reducedBasisVertex_def]; simp
    | symTri s =>
      have hne : (ReducedDualIdx.symTri s : ReducedDualIdx F Δ) ≠
          .nonSymEdge ⟨(t, ⟨s(u, w), he_tri⟩), ⟨ht_ns, ht_edge⟩⟩ := by simp
      rw [ite_eq_right hne, reducedBasis_symTri, reducedBasisSymTri_def, ssBasisSymTri_def]
      have hst : s.1 ≠ t := fun h ↦ ht_ns (h ▸ s.2)
      simp only [map_add]
      rw [hss_edge_eval (by decide : (0 : Fin 3) ≠ 1)
          (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2),
        hss_edge_eval (by decide : (1 : Fin 3) ≠ 2)
          (by decide : (1 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 0),
        hss_edge_eval (by decide : (2 : Fin 3) ≠ 0)
          (by decide : (2 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 1)]
      simp [hst]
    | nonSymEdge y =>
      rcases y with ⟨⟨s, ⟨e', he'_tri⟩⟩, ⟨hs_ns, hs_edge⟩⟩
      induction e' using Sym2.ind with
      | _ u' w' =>
        obtain ⟨i', j', k', hij', hik', hjk', hi', hj'⟩ :=
          exists_perm_of_mem_triEdgeSet (F s) hs_edge
        have he'_ij : s((F s).points i', (F s).points j') = s(u', w') := by rw [hi', hj']
        have hred_eq : reducedBasis Δ q
              (.nonSymEdge ⟨(s, ⟨s(u', w'), he'_tri⟩), ⟨hs_ns, hs_edge⟩⟩) =
            ssBasisEdge Δ q s ⟨(i', j'), hij'⟩ := by
          rw [reducedBasis_nonSymEdge]
          exact reducedBasisNonSymEdge_eq Δ q ⟨(s, ⟨s(u', w'), he'_tri⟩), ⟨hs_ns, hs_edge⟩⟩
            hij' he'_ij
        rw [hred_eq, hss_edge_eval hij' hik' hjk']
        have hiff : (ReducedDualIdx.nonSymEdge ⟨(s, ⟨s(u', w'), he'_tri⟩), ⟨hs_ns, hs_edge⟩⟩ :
              ReducedDualIdx F Δ) =
            .nonSymEdge ⟨(t, ⟨s(u, w), he_tri⟩), ⟨ht_ns, ht_edge⟩⟩ ↔
            (s = t ∧ ((i = i' ∧ j = j') ∨ (i = j' ∧ j = i'))) := by
          constructor
          · intro heq
            have heq' : (⟨(s, ⟨s(u', w'), he'_tri⟩), ⟨hs_ns, hs_edge⟩⟩ : NonSymEdgeIdx Δ) =
                ⟨(t, ⟨s(u, w), he_tri⟩), ⟨ht_ns, ht_edge⟩⟩ :=
              ReducedDualIdx.nonSymEdge.inj heq
            have hst : s = t := congrArg (fun z ↦ z.1.1) heq'
            subst hst
            have hse : s(u', w') = s(u, w) := congrArg (fun z ↦ z.1.2.1) heq'
            have he_eq : s((F s).points i', (F s).points j') =
                s((F s).points i, (F s).points j) := he'_ij.trans (hse.trans he_ij.symm)
            rw [Sym2.eq_iff] at he_eq
            refine ⟨rfl, ?_⟩
            rcases he_eq with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · left; exact ⟨((F s).independent.injective e1).symm,
                ((F s).independent.injective e2).symm⟩
            · right; exact ⟨((F s).independent.injective e2).symm,
                ((F s).independent.injective e1).symm⟩
          · rintro ⟨rfl, hpair⟩
            have he_eq : s(u', w') = s(u, w) := by
              rw [← he'_ij, ← he_ij]
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [rfl, Sym2.eq_swap]
            congr 1; apply Subtype.ext; exact Prod.ext rfl (Subtype.ext he_eq)
        by_cases hcond : s = t ∧ ((i = i' ∧ j = j') ∨ (i = j' ∧ j = i'))
        · rw [ite_eq_left hcond, ite_eq_left (hiff.mpr hcond)]
        · rw [ite_eq_right hcond, ite_eq_right (mt hiff.mp hcond)]
    | bdryEdge b =>
      have hne : (ReducedDualIdx.bdryEdge b : ReducedDualIdx F Δ) ≠
          .nonSymEdge ⟨(t, ⟨s(u, w), he_tri⟩), ⟨ht_ns, ht_edge⟩⟩ := by simp
      rw [ite_eq_right hne]
      rcases b with ⟨b, hb_bd⟩
      induction b using Sym2.ind with
      | _ u' w' =>
        obtain ⟨s, hs_edge, _⟩ :=
          existsUnique_attachedTriangle_of_mem_boundaryEdges Δ.conformal hb_bd
        obtain ⟨i', j', k', hij', hik', hjk', hi', hj'⟩ :=
          exists_perm_of_mem_triEdgeSet (F s) (mem_attachedTriangles_iff.mp (hs_edge ▸
            Finset.mem_singleton_self s))
        have hred_eq : reducedBasis Δ q (.bdryEdge ⟨s(u', w'), hb_bd⟩) =
            ssBasisEdgeBoundary Δ q s i' j' k' hij' (by rw [hi', hj']; exact hb_bd) := by
          rw [reducedBasis_bdryEdge]
          exact reducedBasisBdryEdge_eq Δ q ⟨s(u', w'), hb_bd⟩ hij' hik' hjk' (by rw [hi', hj'])
        rw [hred_eq, betaSubTri_ssBasisEdgeBoundary Δ q s hij' hik' hjk'
          (by rw [hi', hj']; exact hb_bd) t ⟨(i, j), hij⟩]
        by_cases hst : t = s
        · subst hst; simp [omegaWeightBoundary_eq_zero_of_notMem Δ ht_ns k']
        · simp [hst]

private lemma betaBdryEdge_ssBasisEdge_zero (q : VertexTriangles Δ)
    (e' : Δ.psBoundaryEdges) (s : ι) (p : SubTriIdx) :
    betaBdryEdge Δ e' (ssBasisEdge Δ q s p) = 0 := by
  classical
  rcases p with ⟨⟨i, j⟩, hij⟩
  obtain ⟨k, hik, hjk⟩ := exists_third_fin3' hij
  by_cases hbd : s((F s).points i, (F s).points j) ∈ boundaryEdges F
  · rw [ssBasisEdge_eq_boundary Δ q hij hik hjk hbd, betaBdryEdge_ssBasisEdgeBoundaryInner]
  · obtain ⟨s', i', j', k', hne, hij', hik', hjk', he_eq⟩ := exists_other_of_not_bdry Δ hij hbd
    rw [ssBasisEdge_eq_interior Δ q hne hij hik hjk hij' hik' hjk' he_eq,
      betaBdryEdge_ssBasisEdgeInterior]

/-- **Lemma 20**:
$\beta_{ij}^e(B) = 1$ if $B = B_{ij}^e$ and $0$ otherwise. -/
theorem lem_biorthogonality_be (q : VertexTriangles Δ)
    (e : MacroBdryEdgeIdx F) (d : ReducedDualIdx F Δ) [Decidable (d = .bdryEdge e)] :
    redBetaBdryEdge Δ e (reducedBasis Δ q d) =
      if d = .bdryEdge e then 1 else 0 := by
  classical
  have hredB_mem : reducedBasis Δ q d ∈ ReducedSplineSpace Δ q := reducedBasis_mem Δ q d
  rcases e with ⟨e, he_bd⟩
  induction e using Sym2.ind with
  | _ u w =>
    obtain ⟨t, ht_edge, _⟩ := existsUnique_attachedTriangle_of_mem_boundaryEdges Δ.conformal he_bd
    obtain ⟨i, j, k, hij, hik, hjk, hi, hj⟩ :=
      exists_perm_of_mem_triEdgeSet (F t) (mem_attachedTriangles_iff.mp (ht_edge ▸
        Finset.mem_singleton_self t))
    have he_ij : s((F t).points i, (F t).points j) = s(u, w) := by rw [hi, hj]
    have hsymm := (redBetaBdryEdge_symm Δ hredB_mem ⟨s(u, w), he_bd⟩ hij he_ij).1
    rw [hsymm]
    cases d with
    | vertex v r =>
      have hne : (ReducedDualIdx.vertex v r : ReducedDualIdx F Δ) ≠
          .bdryEdge ⟨s(u, w), he_bd⟩ := by simp
      rw [ite_eq_right hne, reducedBasis_vertex, reducedBasisVertex_def]; simp
    | symTri s =>
      have hne : (ReducedDualIdx.symTri s : ReducedDualIdx F Δ) ≠
          .bdryEdge ⟨s(u, w), he_bd⟩ := by simp
      rw [ite_eq_right hne, reducedBasis_symTri, reducedBasisSymTri_def, ssBasisSymTri_def]
      simp only [map_add, betaBdryEdge_ssBasisEdge_zero]
      ring
    | nonSymEdge x =>
      have hne : (ReducedDualIdx.nonSymEdge x : ReducedDualIdx F Δ) ≠
          .bdryEdge ⟨s(u, w), he_bd⟩ := by simp
      rw [ite_eq_right hne]
      rcases x with ⟨⟨s, ⟨e', he'_tri⟩⟩, ⟨hs_ns, hs_edge⟩⟩
      induction e' using Sym2.ind with
      | _ u' w' =>
        obtain ⟨i', j', k', hij', hik', hjk', hi', hj'⟩ :=
          exists_perm_of_mem_triEdgeSet (F s) hs_edge
        have hred_eq : reducedBasis Δ q
              (.nonSymEdge ⟨(s, ⟨s(u', w'), he'_tri⟩), ⟨hs_ns, hs_edge⟩⟩) =
            ssBasisEdge Δ q s ⟨(i', j'), hij'⟩ := by
          rw [reducedBasis_nonSymEdge]
          exact reducedBasisNonSymEdge_eq Δ q ⟨(s, ⟨s(u', w'), he'_tri⟩), ⟨hs_ns, hs_edge⟩⟩
            hij' (by rw [hi', hj'])
        rw [hred_eq, betaBdryEdge_ssBasisEdge_zero]
    | bdryEdge b =>
      rcases b with ⟨b, hb_bd⟩
      induction b using Sym2.ind with
      | _ u' w' =>
        obtain ⟨s, hs_edge, _⟩ :=
          existsUnique_attachedTriangle_of_mem_boundaryEdges Δ.conformal hb_bd
        obtain ⟨i', j', k', hij', hik', hjk', hi', hj'⟩ :=
          exists_perm_of_mem_triEdgeSet (F s) (mem_attachedTriangles_iff.mp (hs_edge ▸
            Finset.mem_singleton_self s))
        have hred_eq : reducedBasis Δ q (.bdryEdge ⟨s(u', w'), hb_bd⟩) =
            ssBasisEdgeBoundary Δ q s i' j' k' hij' (by rw [hi', hj']; exact hb_bd) := by
          rw [reducedBasis_bdryEdge]
          exact reducedBasisBdryEdge_eq Δ q ⟨s(u', w'), hb_bd⟩ hij' hik' hjk' (by rw [hi', hj'])
        rw [hred_eq, betaBdryEdge_ssBasisEdgeBoundary Δ q s hij' (by rw [hi', hj']; exact hb_bd)]
        by_cases hbe : s(u', w') = s(u, w)
        · have hts : s = t := by
            have hmem := hs_edge ▸ Finset.mem_singleton_self s
            rw [hbe, ht_edge, Finset.mem_singleton] at hmem
            exact hmem
          subst hts
          have hbd' : (ReducedDualIdx.bdryEdge ⟨s(u', w'), hb_bd⟩ : ReducedDualIdx F Δ) =
              .bdryEdge ⟨s(u, w), he_bd⟩ := by
            congr 1; exact Subtype.ext hbe
          have he_eq : s((F s).points i, (F s).points j) =
              s((F s).points i', (F s).points j') := by
            rw [hi, hj, hi', hj', hbe]
          have hcond : (mkPsBoundaryEdge Δ s ⟨(i, j), hij⟩ (by
                rw [psEdge_def', psPt0_def', psPt1_def', hi, hj]; exact he_bd) :
                Sym2 (EuclideanSpace ℝ (Fin 2))) =
              s((F s).points i', Δ.edgeSplit s((F s).points i', (F s).points j')) ∨
            (mkPsBoundaryEdge Δ s ⟨(i, j), hij⟩ (by
                rw [psEdge_def', psPt0_def', psPt1_def', hi, hj]; exact he_bd) :
                Sym2 (EuclideanSpace ℝ (Fin 2))) =
              s((F s).points j', Δ.edgeSplit s((F s).points i', (F s).points j')) := by
            rw [mkPsBoundaryEdge_coe, psMid_def', psPt0_def', psEdge_def', psPt0_def',
              psPt1_def', he_eq]
            rw [Sym2.eq_iff] at he_eq
            rcases he_eq with ⟨e1, _⟩ | ⟨e1, _⟩
            · left; rw [e1]
            · right; rw [e1]
          rw [ite_eq_left hbd', ite_eq_left hcond]
        · have hne : (ReducedDualIdx.bdryEdge ⟨s(u', w'), hb_bd⟩ : ReducedDualIdx F Δ) ≠
              .bdryEdge ⟨s(u, w), he_bd⟩ := fun h ↦
            hbe (congrArg Subtype.val (ReducedDualIdx.bdryEdge.inj h))
          have hnot : ¬ ((mkPsBoundaryEdge Δ t ⟨(i, j), hij⟩ (by
                rw [psEdge_def', psPt0_def', psPt1_def', hi, hj]; exact he_bd) :
                Sym2 (EuclideanSpace ℝ (Fin 2))) =
              s((F s).points i', Δ.edgeSplit s((F s).points i', (F s).points j')) ∨
            (mkPsBoundaryEdge Δ t ⟨(i, j), hij⟩ (by
                rw [psEdge_def', psPt0_def', psPt1_def', hi, hj]; exact he_bd) :
                Sym2 (EuclideanSpace ℝ (Fin 2))) =
              s((F s).points j', Δ.edgeSplit s((F s).points i', (F s).points j'))) := by
            have he_tri : s(u, w) ∈ SimplexSpline.triEdges F :=
              boundaryEdges_subset_triEdges F he_bd
            have hb_tri : s(u', w') ∈ SimplexSpline.triEdges F :=
              boundaryEdges_subset_triEdges F hb_bd
            have hne_m := Δ.edgeSplit_notMem_triVertices hb_tri
            rw [mkPsBoundaryEdge_coe, psMid_def', psPt0_def', psEdge_def', psPt0_def',
              psPt1_def', hi, hj, hi', hj']
            rintro (h | h) <;> rw [Sym2.eq_iff] at h
            · rcases h with ⟨_, hm⟩ | ⟨hv, _⟩
              · exact hbe (Δ.edgeSplit_injOn_triEdges he_tri hb_tri hm).symm
              · exact hne_m (hv ▸ hi ▸ SimplexSpline.point_mem_triVertices F t i)
            · rcases h with ⟨_, hm⟩ | ⟨hv, _⟩
              · exact hbe (Δ.edgeSplit_injOn_triEdges he_tri hb_tri hm).symm
              · exact hne_m (hv ▸ hi ▸ SimplexSpline.point_mem_triVertices F t i)
          rw [ite_eq_right hne, ite_eq_right hnot]

/-- Unified biorthogonality Kronecker-delta identity for `reducedDualFunctional` and
`reducedBasis`. -/
@[simp]
theorem reducedDualFunctional_reducedBasis (q : VertexTriangles Δ)
    (d idx : ReducedDualIdx F Δ) [Decidable (d = idx)] :
    reducedDualFunctional Δ q idx (reducedBasis Δ q d) = if d = idx then 1 else 0 := by
  classical
  cases idx with
  | vertex v r =>
    exact (lem_biorthogonality_v Δ q v r d).trans (by split_ifs <;> rfl)
  | symTri t =>
    exact (lem_biorthogonality_t Δ q t d).trans (by split_ifs <;> rfl)
  | nonSymEdge x =>
    exact (lem_biorthogonality_e Δ q x d).trans (by split_ifs <;> rfl)
  | bdryEdge e =>
    exact (lem_biorthogonality_be Δ q e d).trans (by split_ifs <;> rfl)

/-! ### 2. Basis Isomorphism, Theorem 21, and Dimension Formula -/

/-- Canonical linear isomorphism $\mathbb{S}_3^{\mathrm{R}}(\Delta_{\mathrm{PS}})
\simeq_{\mathbb{R}} (\mathcal{S}_{\mathrm{R}}^* \to \mathbb{R})$ induced by
`reducedDualFunctional Δ q` and `reducedBasis Δ q`. -/
@[expose] noncomputable def reducedSplineEquivDual (q : VertexTriangles Δ) :
    ReducedSplineSpace Δ q ≃ₗ[ℝ] (ReducedDualIdx F Δ → ℝ) where
  toFun S d := reducedDualFunctional Δ q d S.1
  map_add' S₁ S₂ := by ext d; simp
  map_smul' c S := by ext d; simp
  invFun c := ∑ d : ReducedDualIdx F Δ, c d • ⟨reducedBasis Δ q d, reducedBasis_mem Δ q d⟩
  left_inv S := by
    classical
    rcases S with ⟨S, hS⟩
    dsimp only
    induction hS using Submodule.span_induction with
    | mem B hB =>
      obtain ⟨d, rfl⟩ := hB
      simp only [reducedDualFunctional_reducedBasis, ite_smul, one_smul, zero_smul]
      refine (Fintype.sum_eq_single d fun b hb ↦ by rw [ite_eq_right hb.symm]).trans ?_
      rw [ite_eq_left rfl]
    | zero =>
      change ∑ d : ReducedDualIdx F Δ, (reducedDualFunctional Δ q d 0) •
        (⟨reducedBasis Δ q d, reducedBasis_mem Δ q d⟩ : ReducedSplineSpace Δ q) = 0
      simp
    | add S₁ S₂ _ _ ih₁ ih₂ =>
      simp only [map_add, add_smul, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) ih₁ ih₂
    | smul c S₁ _ ih₁ =>
      simp only [map_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum]
      exact congrArg (c • ·) ih₁
  right_inv c := by
    classical
    ext idx
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul, smul_eq_mul,
      reducedDualFunctional_reducedBasis, mul_ite, mul_one, mul_zero]
    refine (Fintype.sum_eq_single idx fun b hb ↦ by rw [ite_eq_right hb]).trans ?_
    rw [ite_eq_left rfl]

@[simp]
theorem reducedSplineEquivDual_apply (q : VertexTriangles Δ) (S : ReducedSplineSpace Δ q)
    (d : ReducedDualIdx F Δ) :
    reducedSplineEquivDual Δ q S d = reducedDualFunctional Δ q d S.1 := rfl

@[simp]
theorem reducedSplineEquivDual_symm_apply (q : VertexTriangles Δ)
    (c : ReducedDualIdx F Δ → ℝ) :
    ((reducedSplineEquivDual Δ q).symm c : C1SplineSpace Δ) =
      ∑ d : ReducedDualIdx F Δ, c d • reducedBasis Δ q d := by
  change (∑ d : ReducedDualIdx F Δ, c d •
    (⟨reducedBasis Δ q d, reducedBasis_mem Δ q d⟩ : ReducedSplineSpace Δ q) :
      ReducedSplineSpace Δ q).1 = _
  simp

/-- Bundled `Module.Basis` for $\mathbb{S}_3^{\mathrm{R}}(\Delta_{\mathrm{PS}})$ formed by
$\mathcal{S}_{\mathrm{R}}$. -/
@[expose] noncomputable def reducedBasisModuleBasis (q : VertexTriangles Δ) :
    Module.Basis (ReducedDualIdx F Δ) ℝ (ReducedSplineSpace Δ q) :=
  .ofEquivFun (reducedSplineEquivDual Δ q)

@[simp]
theorem reducedBasisModuleBasis_apply (q : VertexTriangles Δ) (d : ReducedDualIdx F Δ) :
    (reducedBasisModuleBasis Δ q d : C1SplineSpace Δ) = reducedBasis Δ q d := by
  classical
  have h : reducedSplineEquivDual Δ q (reducedBasisModuleBasis Δ q d) = Pi.single d (1 : ℝ) := by
    ext idx
    have hr := Module.Basis.ofEquivFun_repr_apply (reducedSplineEquivDual Δ q)
      (reducedBasisModuleBasis Δ q d) idx
    have hr' : ((Module.Basis.ofEquivFun (reducedSplineEquivDual Δ q)).repr
        (reducedBasisModuleBasis Δ q d)) idx = (if d = idx then (1 : ℝ) else 0) := by
      change ((reducedBasisModuleBasis Δ q).repr (reducedBasisModuleBasis Δ q d)) idx = _
      rw [Module.Basis.repr_self, Finsupp.single_apply]
    have hp : (Pi.single d (1 : ℝ) : ReducedDualIdx F Δ → ℝ) idx =
        (if idx = d then (1 : ℝ) else 0) := by
      rw [Pi.single_apply]
    rw [reducedSplineEquivDual_apply] at hr ⊢
    rw [← hr, hr', hp]
    by_cases h1 : d = idx
    · rw [ite_eq_left h1, ite_eq_left h1.symm]
    · rw [ite_eq_right h1, ite_eq_right (Ne.symm h1)]
  have h2 := congrArg (fun x ↦ ((reducedSplineEquivDual Δ q).symm x : C1SplineSpace Δ)) h
  simp only [LinearEquiv.symm_apply_apply, reducedSplineEquivDual_symm_apply, Pi.single_apply,
    ite_smul, one_smul, zero_smul] at h2
  exact h2.trans ((Fintype.sum_eq_single d fun b hb ↦ by rw [ite_eq_right hb]).trans
    (ite_eq_left rfl))

@[simp]
theorem reducedBasisModuleBasis_repr (q : VertexTriangles Δ) (S : ReducedSplineSpace Δ q)
    (d : ReducedDualIdx F Δ) :
    (reducedBasisModuleBasis Δ q).repr S d = reducedDualFunctional Δ q d S.1 :=
  Module.Basis.ofEquivFun_repr_apply (reducedSplineEquivDual Δ q) S d

private lemma sum_reducedDualIdx {M : Type*} [AddCommMonoid M]
    (g : ReducedDualIdx F Δ → M) :
    ∑ d : ReducedDualIdx F Δ, g d =
      (∑ v : SimplexSpline.triVertices F, ∑ r : Fin 3, g (.vertex v r)) +
        (∑ t : SymTriIdx Δ, g (.symTri t)) +
        (∑ x : NonSymEdgeIdx Δ, g (.nonSymEdge x)) +
        (∑ e : MacroBdryEdgeIdx F, g (.bdryEdge e)) := by
  let f : (SimplexSpline.triVertices F × Fin 3) ⊕ SymTriIdx Δ ⊕ NonSymEdgeIdx Δ ⊕
      MacroBdryEdgeIdx F → ReducedDualIdx F Δ :=
    Sum.elim (fun p ↦ .vertex p.1 p.2) (Sum.elim .symTri (Sum.elim .nonSymEdge .bdryEdge))
  rw [← Fintype.sum_bijective f
    ⟨by rintro (⟨_, _⟩ | t | x | e) (⟨_, _⟩ | t' | x' | e') h <;> cases h <;> rfl,
     by rintro (⟨v, r⟩ | t | x | e)
        exacts [⟨Sum.inl (v, r), rfl⟩, ⟨Sum.inr (Sum.inl t), rfl⟩,
          ⟨Sum.inr (Sum.inr (Sum.inl x)), rfl⟩, ⟨Sum.inr (Sum.inr (Sum.inr e)), rfl⟩]⟩
    _ g (fun _ ↦ rfl),
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [f, add_assoc]

/-- **Theorem 21**: $\mathcal{S}_{\mathrm{R}}$ is a basis of
$\mathbb{S}_3^{\mathrm{R}}(\Delta_{\mathrm{PS}})$, and every
$S \in \mathbb{S}_3^{\mathrm{R}}(\Delta_{\mathrm{PS}})$ expands as
$S = \sum_{v_i, r} \beta_{i,r}^v(S) B_{i,r}^v + \sum_{t \in T_{\mathrm{S}}} \beta_{ijk}^t(S)
B_{ijk}^t + \sum_{e_{ij}, t \in T_{ij}^e \setminus T_{\mathrm{S}}} \beta_{ij,k}^e(S) B_{ij,k}^e +
\sum_{e_{ij} \in E^b} \beta_{ij}^e(S) B_{ij}^e$. -/
theorem th_red_basis (q : VertexTriangles Δ) {S : C1SplineSpace Δ}
    (hS : S ∈ ReducedSplineSpace Δ q) :
    S = (∑ v : SimplexSpline.triVertices F, ∑ r : Fin 3,
          redBetaVertex Δ q v r S • reducedBasisVertex Δ q v r) +
        (∑ t : SymTriIdx Δ, redBetaSymTri Δ t S • reducedBasisSymTri Δ q t) +
        (∑ x : NonSymEdgeIdx Δ, redBetaNonSymEdge Δ x S • reducedBasisNonSymEdge Δ q x) +
        (∑ e : MacroBdryEdgeIdx F, redBetaBdryEdge Δ e S • reducedBasisBdryEdge Δ q e) := by
  have hrepr := (reducedBasisModuleBasis Δ q).sum_repr ⟨S, hS⟩
  have hval := congrArg (fun x : ReducedSplineSpace Δ q ↦ (x : C1SplineSpace Δ)) hrepr
  simp only [reducedBasisModuleBasis_repr, sum_reducedDualIdx, Submodule.coe_add,
    Submodule.coe_sum, Submodule.coe_smul_of_tower, reducedBasisModuleBasis_apply,
    reducedBasis_vertex, reducedBasis_symTri, reducedBasis_nonSymEdge, reducedBasis_bdryEdge,
    reducedDualFunctional_vertex, reducedDualFunctional_symTri, reducedDualFunctional_nonSymEdge,
    reducedDualFunctional_bdryEdge] at hval
  exact hval.symm

/-- Uniqueness of the expansion coefficients in Theorem 21. -/
theorem th_red_basis_unique (q : VertexTriangles Δ) (S : C1SplineSpace Δ)
    (cV : SimplexSpline.triVertices F → Fin 3 → ℝ)
    (cT : SymTriIdx Δ → ℝ) (cE : NonSymEdgeIdx Δ → ℝ) (cB : MacroBdryEdgeIdx F → ℝ)
    (hS : S = (∑ v : SimplexSpline.triVertices F, ∑ r : Fin 3,
          cV v r • reducedBasisVertex Δ q v r) +
        (∑ t : SymTriIdx Δ, cT t • reducedBasisSymTri Δ q t) +
        (∑ x : NonSymEdgeIdx Δ, cE x • reducedBasisNonSymEdge Δ q x) +
        (∑ e : MacroBdryEdgeIdx F, cB e • reducedBasisBdryEdge Δ q e)) :
    (∀ v r, cV v r = redBetaVertex Δ q v r S) ∧
      (∀ t, cT t = redBetaSymTri Δ t S) ∧
      (∀ x, cE x = redBetaNonSymEdge Δ x S) ∧
      (∀ e, cB e = redBetaBdryEdge Δ e S) := by
  classical
  have h_sum_v : ∀ (d : ReducedDualIdx F Δ),
      reducedDualFunctional Δ q d S = match d with
        | .vertex v r => cV v r
        | .symTri t => cT t
        | .nonSymEdge x => cE x
        | .bdryEdge e => cB e := by
    intro d
    rw [hS]
    simp only [map_add, map_sum, map_smul, smul_eq_mul]
    have hV : ∀ v r, reducedDualFunctional Δ q d (reducedBasisVertex Δ q v r) =
        reducedDualFunctional Δ q d (reducedBasis Δ q (.vertex v r)) := fun _ _ ↦ rfl
    have hT : ∀ t, reducedDualFunctional Δ q d (reducedBasisSymTri Δ q t) =
        reducedDualFunctional Δ q d (reducedBasis Δ q (.symTri t)) := fun _ ↦ rfl
    have hE : ∀ x, reducedDualFunctional Δ q d (reducedBasisNonSymEdge Δ q x) =
        reducedDualFunctional Δ q d (reducedBasis Δ q (.nonSymEdge x)) := fun _ ↦ rfl
    have hB : ∀ e, reducedDualFunctional Δ q d (reducedBasisBdryEdge Δ q e) =
        reducedDualFunctional Δ q d (reducedBasis Δ q (.bdryEdge e)) := fun _ ↦ rfl
    simp only [hV, hT, hE, hB, reducedDualFunctional_reducedBasis, mul_ite, mul_one, mul_zero]
    cases d with
    | vertex v₀ r₀ =>
      have hne_t : ∀ t : SymTriIdx Δ,
          (ReducedDualIdx.symTri t : ReducedDualIdx F Δ) ≠ .vertex v₀ r₀ := by simp
      have hne_e : ∀ x : NonSymEdgeIdx Δ,
          (ReducedDualIdx.nonSymEdge x : ReducedDualIdx F Δ) ≠ .vertex v₀ r₀ := by simp
      have hne_b : ∀ e : MacroBdryEdgeIdx F,
          (ReducedDualIdx.bdryEdge e : ReducedDualIdx F Δ) ≠ .vertex v₀ r₀ := by simp
      simp only [hne_t, hne_e, hne_b, ↓reduceIte, Finset.sum_const_zero, add_zero]
      refine (Fintype.sum_eq_single v₀ fun v hv ↦ Finset.sum_eq_zero fun r _ ↦
        ite_eq_right fun heq ↦ hv (ReducedDualIdx.vertex.inj heq).1).trans ?_
      refine (Fintype.sum_eq_single r₀ fun r hr ↦
        ite_eq_right fun heq ↦ hr (ReducedDualIdx.vertex.inj heq).2).trans ?_
      exact ite_eq_left rfl
    | symTri t₀ =>
      have hne_v : ∀ (v : SimplexSpline.triVertices F) (r : Fin 3),
          (ReducedDualIdx.vertex v r : ReducedDualIdx F Δ) ≠ .symTri t₀ := by simp
      have hne_e : ∀ x : NonSymEdgeIdx Δ,
          (ReducedDualIdx.nonSymEdge x : ReducedDualIdx F Δ) ≠ .symTri t₀ := by simp
      have hne_b : ∀ e : MacroBdryEdgeIdx F,
          (ReducedDualIdx.bdryEdge e : ReducedDualIdx F Δ) ≠ .symTri t₀ := by simp
      simp only [hne_v, hne_e, hne_b, ↓reduceIte, Finset.sum_const_zero, zero_add, add_zero]
      refine (Fintype.sum_eq_single t₀ fun t ht ↦
        ite_eq_right fun heq ↦ ht (ReducedDualIdx.symTri.inj heq)).trans ?_
      exact ite_eq_left rfl
    | nonSymEdge x₀ =>
      have hne_v : ∀ (v : SimplexSpline.triVertices F) (r : Fin 3),
          (ReducedDualIdx.vertex v r : ReducedDualIdx F Δ) ≠ .nonSymEdge x₀ := by simp
      have hne_t : ∀ t : SymTriIdx Δ,
          (ReducedDualIdx.symTri t : ReducedDualIdx F Δ) ≠ .nonSymEdge x₀ := by simp
      have hne_b : ∀ e : MacroBdryEdgeIdx F,
          (ReducedDualIdx.bdryEdge e : ReducedDualIdx F Δ) ≠ .nonSymEdge x₀ := by simp
      simp only [hne_v, hne_t, hne_b, ↓reduceIte, Finset.sum_const_zero, zero_add, add_zero]
      refine (Fintype.sum_eq_single x₀ fun x hx ↦
        ite_eq_right fun heq ↦ hx (ReducedDualIdx.nonSymEdge.inj heq)).trans ?_
      exact ite_eq_left rfl
    | bdryEdge e₀ =>
      have hne_v : ∀ (v : SimplexSpline.triVertices F) (r : Fin 3),
          (ReducedDualIdx.vertex v r : ReducedDualIdx F Δ) ≠ .bdryEdge e₀ := by simp
      have hne_t : ∀ t : SymTriIdx Δ,
          (ReducedDualIdx.symTri t : ReducedDualIdx F Δ) ≠ .bdryEdge e₀ := by simp
      have hne_e : ∀ x : NonSymEdgeIdx Δ,
          (ReducedDualIdx.nonSymEdge x : ReducedDualIdx F Δ) ≠ .bdryEdge e₀ := by simp
      simp only [hne_v, hne_t, hne_e, ↓reduceIte, Finset.sum_const_zero, zero_add]
      refine (Fintype.sum_eq_single e₀ fun e he ↦
        ite_eq_right fun heq ↦ he (ReducedDualIdx.bdryEdge.inj heq)).trans ?_
      exact ite_eq_left rfl
  exact ⟨fun v r ↦ (h_sum_v (.vertex v r)).symm,
    fun t ↦ (h_sum_v (.symTri t)).symm,
    fun x ↦ (h_sum_v (.nonSymEdge x)).symm,
    fun e ↦ (h_sum_v (.bdryEdge e)).symm⟩

/-- Dimension formula for the reduced spline space:
$\dim_{\mathbb{R}} \mathbb{S}_3^{\mathrm{R}}(\Delta_{\mathrm{PS}}) =
3|V| + |T_{\mathrm{S}}| + 3|T \setminus T_{\mathrm{S}}| + |E^b|$. -/
theorem finrank_reducedSplineSpace [DecidableEq ι] (q : VertexTriangles Δ) :
    Module.finrank ℝ (ReducedSplineSpace Δ q) =
      3 * (SimplexSpline.triVertices F).card + Δ.symTriangles.card +
        3 * (Finset.univ \ Δ.symTriangles).card + (boundaryEdges F).card := by
  rw [(reducedSplineEquivDual Δ q).finrank_eq, Module.finrank_pi_fintype ℝ]
  simp [card_reducedDualIdx]

end ReducedDuals

end Papers.arxiv_2411_05170
