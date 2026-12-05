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

public import Papers.arxiv_2411_05170.C1Basis
public import Papers.arxiv_2411_05170.SuperSmoothness

/-!
# Super-Smooth B-Spline Basis Functions on Symmetrically Refined Triangles

This module formalizes Section 4 (`\label{sec:ss_basis}`, lines 482--670) of Grošelj and Speleers
(`arXiv:2411.05170v1`): the $C^2$ super-smoothness properties of the vertex B-splines $B_{i,r}^v$
(Proposition 8), the interior-edge weights $\omega_{ij,k}$ and recombined edge B-splines
$B_{ij,k}^e$ (Lemma 9, Proposition 10), the boundary-edge weights and recombined edge B-splines
$B_{ij,k}^e, B_{ij}^e$ (Lemma 11, Proposition 12), and the symmetric-triangle B-splines
$B_{ijk}^t$ (Propositions 13 and 14).

## Main declarations (`namespace Papers.arxiv_2411_05170`)

- **Vertex B-splines (Section 4.1)**: `pro_c2_smoothness_bv_nonsym`,
  `pro_c2_smoothness_bv_sym`, `pro_c2_smoothness_bv` (Proposition 8).
- **Interior edge B-splines (Section 4.2)**: `omegaWeightInterior`, `omegaPointInterior`,
  `omegaWeightInterior_nonneg`, `omegaWeightInterior_le_one`, `omegaPointInterior_spec`,
  `lem_relations_omega_nu` (Lemma 9), `ssBasisEdgeInterior`, `pro_c2_smoothness_be`
  (Proposition 10), `blossom_inter_be_t1`, `blossom_inter_be_t2`.
- **Boundary edge B-splines (Section 4.3)**: `omegaWeightBoundary`, `omegaPointBoundary`,
  `omegaWeightBoundary_nonneg`, `omegaWeightBoundary_le_one`, `omegaPointBoundary_spec`,
  `lem_relations_omega_nu_boundary` (Lemma 11), `ssBasisEdgeBoundaryInner`, `ssBasisEdge`,
  `ssBasisEdgeBoundary`, `pro_c2_smoothness_bbe` (Proposition 12), `blossom_bound_be_t1`,
  `blossom_bound_be_t2`.
- **Triangle B-splines (Section 4.4)**: `ssBasisSymTri`, `pro_c2_smoothness_t_bt`
  (Proposition 13), `pro_c2_smoothness_nt_bt` (Proposition 14).

## Source correspondence

- `ps3_symmetries.tex` (`arXiv:2411.05170v1`), Section 4
  (`\label{sec:ss_basis}`, lines 482--670).

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2411_05170

private lemma fin3_mem_perm {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (m : Fin 3) : m = i ∨ m = j ∨ m = k := by
  revert hij hik hjk; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> decide

private lemma psPt0_def {ι : Type*} (F : ι → Affine.Triangle ℝ E2) (a : ι × SubTriIdx) :
    psPt0 F a = (F a.1).points a.2.1.1 := rfl
private lemma psPt1_def {ι : Type*} (F : ι → Affine.Triangle ℝ E2) (a : ι × SubTriIdx) :
    psPt1 F a = (F a.1).points a.2.1.2 := rfl
private lemma psEdge_def {ι : Type*} (F : ι → Affine.Triangle ℝ E2) (a : ι × SubTriIdx) :
    psEdge F a = s(psPt0 F a, psPt1 F a) := rfl
private lemma subTriSwap_def (p : SubTriIdx) : subTriSwap p = ⟨(p.1.2, p.1.1), p.2.symm⟩ := rfl

private lemma sum_fin3_perm {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ m : Fin 3, f m = f i + f j + f k := by
  have hk : Finset.erase (Finset.erase Finset.univ i) j = {k} := by
    ext m; simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_singleton, and_true]
    revert hij hik hjk; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> decide
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    hk, Finset.sum_singleton, add_assoc]

section SuperSmoothInfrastructure

variable {ι : Type*} [Fintype ι]
variable {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
variable (Δ : PowellSabinRefinement F)

omit [Fintype ι] in
/-- Macro-edge `psEdge F (t, p)` lies in `SimplexSpline.triEdgeSet (F t)`. -/
theorem psEdge_mem_triEdgeSet' (t : ι) (p : SubTriIdx) :
    psEdge F (t, p) ∈ SimplexSpline.triEdgeSet (F t) :=
  SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p.2

private lemma psEdge_mem_triEdges' (t : ι) (p : SubTriIdx) :
    psEdge F (t, p) ∈ SimplexSpline.triEdges F :=
  (SimplexSpline.mem_triEdges_iff F).mpr ⟨t, psEdge_mem_triEdgeSet' t p⟩

omit [Fintype ι] in
private lemma psEdge_swap (t : ι) (p : SubTriIdx) :
    psEdge F (t, subTriSwap p) = psEdge F (t, p) := Sym2.eq_swap

private lemma psMid_swap (t : ι) (p : SubTriIdx) :
    psMid Δ (t, subTriSwap p) = psMid Δ (t, p) := congrArg Δ.edgeSplit (psEdge_swap t p)

omit [Fintype ι] in
/-- Extract a `SubTriIdx` on `F t` matching oriented edge `s(vi, vj)`. -/
private lemma subTriIdx_of_edge {t : ι} {vi vj : E2}
    (h : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t)) :
    ∃ p : SubTriIdx, (F t).points p.1.1 = vi ∧ (F t).points p.1.2 = vj := by
  obtain ⟨p, hp, _⟩ := PowellSabinRefinement.existsUnique_subTriIdx_eq (F := F) t h
  exact ⟨p, hp⟩

/-- Neighboring dual functional across macro-edge `(t, p)`: `betaSubTri Δ (t', q₁)` if
`psEdge F (t, p)` is an interior edge shared with `t' ≠ t`, and `betaBdryEdge Δ e'` if
`psEdge F (t, p)` is a boundary edge. -/
noncomputable def edgeNeighborBeta (t : ι) (p : SubTriIdx) : C1SplineSpace Δ →ₗ[ℝ] ℝ := by
  classical
  exact if h : ∃ t' : ι, t' ≠ t ∧ psEdge F (t, p) ∈ SimplexSpline.triEdgeSet (F t') then
    let t' := Classical.choose h
    let ht' := (Classical.choose_spec h).2
    let q₁ := Classical.choose (subTriIdx_of_edge ht')
    betaSubTri Δ (t', q₁)
  else
    let he : s(psPt0 F (t, p), psMid Δ (t, p)) ∈ Δ.psBoundaryEdges := by
      rw [Δ.mem_psBoundaryEdges_iff]
      refine ⟨psEdge F (t, p), ?_, psPt0 F (t, p), Sym2.mem_mk_left _ _, rfl⟩
      rw [mem_boundaryEdges_iff_card_attachedTriangles Δ.conformal (psEdge_mem_triEdges' t p)]
      refine Finset.card_eq_one.mpr ⟨t, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨mem_attachedTriangles_iff.mpr (psEdge_mem_triEdgeSet' t p), fun s hs ↦ ?_⟩⟩
      by_contra hne
      exact h ⟨s, hne, mem_attachedTriangles_iff.mp hs⟩
    betaBdryEdge Δ ⟨s(psPt0 F (t, p), psMid Δ (t, p)), he⟩

/-- On an interior edge shared by `t ≠ t'`, `edgeNeighborBeta Δ t p` equals
`betaSubTri Δ (t', q₁)`. -/
theorem edgeNeighborBeta_eq_interior {t t' : ι} (hne : t ≠ t') (p q₁ : SubTriIdx)
    (hq₁_1 : (F t').points q₁.1.1 = psPt0 F (t, p))
    (hq₁_2 : (F t').points q₁.1.2 = psPt1 F (t, p)) :
    edgeNeighborBeta Δ t p = betaSubTri Δ (t', q₁) := by
  classical
  have ht' : psEdge F (t, p) ∈ SimplexSpline.triEdgeSet (F t') := by
    have h1 := psEdge_mem_triEdgeSet' (F := F) t' q₁
    rw [psEdge_def, psPt0_def, psPt1_def] at h1 ⊢
    rwa [hq₁_1, hq₁_2] at h1
  have hex : ∃ s : ι, s ≠ t ∧ psEdge F (t, p) ∈ SimplexSpline.triEdgeSet (F s) :=
    ⟨t', hne.symm, ht'⟩
  dsimp only [edgeNeighborBeta]
  rw [dite_eq_left hex]
  set s := Classical.choose hex
  obtain ⟨hs_ne, hs_mem⟩ := Classical.choose_spec hex
  have hst' : s = t' := by
    by_contra hst'_ne
    have hcard := card_attachedTriangles_le_two Δ.conformal (psEdge F (t, p))
    have hsub : ({t, t', s} : Finset ι) ⊆ attachedTriangles F (psEdge F (t, p)) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz | hz
      · rw [hz]; exact mem_attachedTriangles_iff.mpr (psEdge_mem_triEdgeSet' t p)
      · rw [hz]; exact mem_attachedTriangles_iff.mpr ht'
      · rw [hz]; exact mem_attachedTriangles_iff.mpr hs_mem
    have hcard3 : ({t, t', s} : Finset ι).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hst'_ne)]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne, hs_ne.symm⟩
    have := Finset.card_le_card hsub; omega
  set q₀ := Classical.choose (subTriIdx_of_edge hs_mem)
  obtain ⟨hq₀_1, hq₀_2⟩ := Classical.choose_spec (subTriIdx_of_edge hs_mem)
  subst hst'
  have hqq : q₀ = q₁ := by
    ext1; exact Prod.ext ((F s).independent.injective (hq₀_1.trans hq₁_1.symm))
      ((F s).independent.injective (hq₀_2.trans hq₁_2.symm))
  rw [hqq]

/-- On a boundary edge `e'`, `edgeNeighborBeta Δ t p` equals `betaBdryEdge Δ e'`. -/
theorem edgeNeighborBeta_eq_boundary {t : ι} (p : SubTriIdx)
    (he : psEdge F (t, p) ∈ boundaryEdges F) (e' : Δ.psBoundaryEdges)
    (he' : e'.1 = s(psPt0 F (t, p), psMid Δ (t, p))) :
    edgeNeighborBeta Δ t p = betaBdryEdge Δ e' := by
  classical
  have hnot : ¬ ∃ s : ι, s ≠ t ∧ psEdge F (t, p) ∈ SimplexSpline.triEdgeSet (F s) := by
    rintro ⟨s, hs_ne, hs_mem⟩
    have hcard1 := (mem_boundaryEdges_iff_card_attachedTriangles Δ.conformal
      (boundaryEdges_subset_triEdges F he)).mp he
    have hsub : ({t, s} : Finset ι) ⊆ attachedTriangles F (psEdge F (t, p)) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz
      · rw [hz]; exact mem_attachedTriangles_iff.mpr (psEdge_mem_triEdgeSet' t p)
      · rw [hz]; exact mem_attachedTriangles_iff.mpr hs_mem
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hs_ne.symm, hcard1] at this; omega
  dsimp only [edgeNeighborBeta]
  rw [dite_eq_right hnot]
  congr 1; exact Subtype.ext he'.symm

/-- Unified expansion of $\mathcal{B}[S|_{t_{i,j,k}}](v_i, v_j, v_k)$ from Lemma 5 in terms of
`betaSubTri` and `edgeNeighborBeta` whenever $v_k, v_{ijk}, v_{ij}$ are collinear. -/
theorem cubicBlossom_subTriPoly_eq_nu_beta (S : C1SplineSpace Δ) {t : ι} {i j k : Fin 3}
    (hij : i ≠ j)
    (hcol : Collinear ℝ ({(F t).points k, Δ.triSplit t,
      Δ.edgeSplit s((F t).points i, (F t).points j)} : Set E2)) :
    cubicBlossom (subTriPoly Δ S t ((F t).points i) ((F t).points j)
      (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij))
      ((F t).points i) ((F t).points j) ((F t).points k) =
    (1 - nuWeight Δ t ((F t).points i) ((F t).points j) ((F t).points k)) *
      betaSubTri Δ (t, ⟨(i, j), hij⟩) S +
    nuWeight Δ t ((F t).points i) ((F t).points j) ((F t).points k) *
      edgeNeighborBeta Δ t ⟨(i, j), hij⟩ S := by
  let p : SubTriIdx := ⟨(i, j), hij⟩
  by_cases hbd : psEdge F (t, p) ∈ boundaryEdges F
  · have he'_mem : s(psPt0 F (t, p), psMid Δ (t, p)) ∈ Δ.psBoundaryEdges :=
      (Δ.mem_psBoundaryEdges_iff).mpr ⟨psEdge F (t, p), hbd, psPt0 F (t, p),
        Sym2.mem_mk_left _ _, rfl⟩
    let e' : Δ.psBoundaryEdges := ⟨s(psPt0 F (t, p), psMid Δ (t, p)), he'_mem⟩
    rw [lem_c2_smooth_vt_bloss_v_boundary Δ S hbd (psEdge_mem_triEdgeSet' t p) hcol,
      ← betaSubTri_eq_subTriPoly Δ S t (psEdge_mem_triEdgeSet' t p) (p := p) rfl rfl,
      ← betaBdryEdge_eq_subTriPoly Δ S e' (psEdge_mem_triEdgeSet' t p) rfl,
      edgeNeighborBeta_eq_boundary Δ p hbd e' rfl]
  · have hint : psEdge F (t, p) ∈ interiorEdges F :=
      mem_interiorEdges_iff.mpr ⟨psEdge_mem_triEdges' t p, hbd⟩
    obtain ⟨t', ⟨hne, ht'⟩, _⟩ := existsUnique_other_attachedTriangle_of_mem_interiorEdges
      Δ.conformal hint (mem_attachedTriangles_iff.mpr (psEdge_mem_triEdgeSet' t p))
    obtain ⟨q₁, hq₁_1, hq₁_2⟩ := subTriIdx_of_edge ht'
    rw [lem_c2_smooth_vt_bloss_v_interior Δ S hne.symm (psEdge_mem_triEdgeSet' t p) ht' hcol,
      ← betaSubTri_eq_subTriPoly Δ S t (psEdge_mem_triEdgeSet' t p) (p := p) rfl rfl,
      ← betaSubTri_eq_subTriPoly Δ S t' ht' hq₁_1 hq₁_2,
      edgeNeighborBeta_eq_interior Δ hne.symm p q₁ hq₁_1 hq₁_2]

/-- Bisector $C^2$ smoothness criterion for `S : C1SplineSpace Δ` from `betaSubTri` and
`edgeNeighborBeta`. -/
theorem bisector_c2_of_beta (S : C1SplineSpace Δ) (t : ι) (p : SubTriIdx)
    (h1 : betaSubTri Δ (t, p) S = betaSubTri Δ (t, subTriSwap p) S)
    (h2 : edgeNeighborBeta Δ t p S = edgeNeighborBeta Δ t (subTriSwap p) S) :
    IsSmoothAcrossEdge 2
      (Δ.subTriangle t (psPt0 F (t, p)) (psPt1 F (t, p)) (psEdge_mem_triEdgeSet' t p))
      (Δ.subTriangle t (psPt1 F (t, p)) (psPt0 F (t, p)) (psEdge_mem_triEdgeSet' t (subTriSwap p)))
      (extendDomain S.1) := by
  by_cases hbd : psEdge F (t, p) ∈ boundaryEdges F
  · have hbd_sw : psEdge F (t, subTriSwap p) ∈ boundaryEdges F := (psEdge_swap t p).symm ▸ hbd
    have he₁_mem : s(psPt0 F (t, p), psMid Δ (t, p)) ∈ Δ.psBoundaryEdges :=
      (Δ.mem_psBoundaryEdges_iff).mpr ⟨psEdge F (t, p), hbd, psPt0 F (t, p),
        Sym2.mem_mk_left _ _, rfl⟩
    have he₂_mem : s(psPt0 F (t, subTriSwap p), psMid Δ (t, subTriSwap p)) ∈ Δ.psBoundaryEdges :=
      (Δ.mem_psBoundaryEdges_iff).mpr ⟨psEdge F (t, subTriSwap p), hbd_sw,
        psPt0 F (t, subTriSwap p), Sym2.mem_mk_left _ _, rfl⟩
    let e₁ : Δ.psBoundaryEdges := ⟨s(psPt0 F (t, p), psMid Δ (t, p)), he₁_mem⟩
    let e₂ : Δ.psBoundaryEdges :=
      ⟨s(psPt0 F (t, subTriSwap p), psMid Δ (t, subTriSwap p)), he₂_mem⟩
    rw [edgeNeighborBeta_eq_boundary Δ p hbd e₁ rfl,
      edgeNeighborBeta_eq_boundary Δ (subTriSwap p) hbd_sw e₂ rfl] at h2
    exact (pro_c2_smoothness_et_boundary_beta Δ S (p₂ := subTriSwap p) rfl
      (e₁ := e₁) (e₂ := e₂) rfl rfl).mpr ⟨h1, h2⟩
  · have hint : psEdge F (t, p) ∈ interiorEdges F :=
      mem_interiorEdges_iff.mpr ⟨psEdge_mem_triEdges' t p, hbd⟩
    obtain ⟨t', ⟨hne, ht'⟩, _⟩ := existsUnique_other_attachedTriangle_of_mem_interiorEdges
      Δ.conformal hint (mem_attachedTriangles_iff.mpr (psEdge_mem_triEdgeSet' t p))
    obtain ⟨q₁, hq₁_1, hq₁_2⟩ := subTriIdx_of_edge ht'
    obtain ⟨q₂, hq₂_1, hq₂_2⟩ := subTriIdx_of_edge ((psEdge_swap t p).symm ▸ ht')
    rw [edgeNeighborBeta_eq_interior Δ hne.symm p q₁ hq₁_1 hq₁_2,
      edgeNeighborBeta_eq_interior Δ hne.symm (subTriSwap p) q₂ hq₂_1 hq₂_2] at h2
    exact (pro_c2_smoothness_et_interior_beta Δ S hne.symm (p₂ := subTriSwap p) rfl
      hq₁_1 hq₁_2 hq₂_1 hq₂_2).mpr ⟨h1, h2⟩

/-- Radial $C^2$ smoothness criterion on a symmetrically refined macro-triangle `t`. -/
theorem radial_c2_of_beta (S : C1SplineSpace Δ) {t : ι}
    (hsym : Δ.IsSymmetricallyRefined t) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hrad : (1 - nuWeight Δ t ((F t).points i) ((F t).points j) ((F t).points k)) *
        betaSubTri Δ (t, ⟨(i, j), hij⟩) S +
      nuWeight Δ t ((F t).points i) ((F t).points j) ((F t).points k) *
        edgeNeighborBeta Δ t ⟨(i, j), hij⟩ S =
      (1 - nuWeight Δ t ((F t).points i) ((F t).points k) ((F t).points j)) *
        betaSubTri Δ (t, ⟨(i, k), hik⟩) S +
      nuWeight Δ t ((F t).points i) ((F t).points k) ((F t).points j) *
        edgeNeighborBeta Δ t ⟨(i, k), hik⟩ S)
    (hopp : betaSubTri Δ (t, ⟨(j, k), hjk⟩) S = betaSubTri Δ (t, ⟨(k, j), hjk.symm⟩) S) :
    IsSmoothAcrossEdge 2
      (Δ.subTriangle t ((F t).points i) ((F t).points j)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij))
      (Δ.subTriangle t ((F t).points i) ((F t).points k)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hik))
      (extendDomain S.1) := by
  have hV : SimplexSpline.triVertexSet (F t) =
      {(F t).points i, (F t).points j, (F t).points k} := by
    ext x; rw [SimplexSpline.mem_triVertexSet_iff_exists]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨m, hm⟩ ↦ ?_, by rintro (rfl | rfl | rfl); exacts [⟨i, rfl⟩, ⟨j, rfl⟩, ⟨k, rfl⟩]⟩
    revert hij hik hjk; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp_all
  have hcol_k := hsym hij hik hjk
  have hcol_j : Collinear ℝ ({(F t).points j, Δ.triSplit t,
      Δ.edgeSplit s((F t).points k, (F t).points i)} : Set E2) :=
    Sym2.eq_swap ▸ hsym hik hij hjk.symm
  rw [pro_c2_smoothness_vt Δ S hV _ _
      (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hjk)
      (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hjk.symm) hcol_k hcol_j,
    cubicBlossom_subTriPoly_eq_nu_beta Δ S hij hcol_k,
    cubicBlossom_subTriPoly_eq_nu_beta Δ S hik (by simpa [Sym2.eq_swap] using hcol_j),
    ← betaSubTri_eq_subTriPoly Δ S t _ (p := ⟨(j, k), hjk⟩) rfl rfl,
    ← betaSubTri_eq_subTriPoly Δ S t _ (p := ⟨(k, j), hjk.symm⟩) rfl rfl]
  exact ⟨hrad, hopp⟩

/-- Full $C^2$ smoothness of `extendDomain S.1` on `(F t).closedSimplex` when `t` is
symmetrically refined and `S` satisfies the bisector and radial dual-functional conditions. -/
theorem contDiffOn_closedSimplex_of_beta (S : C1SplineSpace Δ) {t : ι}
    (hsym : Δ.IsSymmetricallyRefined t)
    (hbisec : ∀ p : SubTriIdx,
      betaSubTri Δ (t, p) S = betaSubTri Δ (t, subTriSwap p) S ∧
      edgeNeighborBeta Δ t p S = edgeNeighborBeta Δ t (subTriSwap p) S)
    (hrad : ∀ {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k), j ≠ k →
      (1 - nuWeight Δ t ((F t).points i) ((F t).points j) ((F t).points k)) *
        betaSubTri Δ (t, ⟨(i, j), hij⟩) S +
      nuWeight Δ t ((F t).points i) ((F t).points j) ((F t).points k) *
        edgeNeighborBeta Δ t ⟨(i, j), hij⟩ S =
      (1 - nuWeight Δ t ((F t).points i) ((F t).points k) ((F t).points j)) *
        betaSubTri Δ (t, ⟨(i, k), hik⟩) S +
      nuWeight Δ t ((F t).points i) ((F t).points k) ((F t).points j) *
        edgeNeighborBeta Δ t ⟨(i, k), hik⟩ S) :
    ContDiffOn ℝ 2 (extendDomain S.1) (F t).closedSimplex :=
  contDiffOn_closedSimplex_of_c2_subEdges Δ S t
    (bisector_c2_of_beta Δ S t ⟨(0, 1), by decide⟩ (hbisec _).1 (hbisec _).2)
    (bisector_c2_of_beta Δ S t ⟨(1, 2), by decide⟩ (hbisec _).1 (hbisec _).2)
    (bisector_c2_of_beta Δ S t ⟨(2, 0), by decide⟩ (hbisec _).1 (hbisec _).2)
    (radial_c2_of_beta Δ S hsym (by decide) (by decide) (by decide)
      (hrad (by decide) (by decide) (by decide)) (hbisec ⟨(1, 2), by decide⟩).1)
    (radial_c2_of_beta Δ S hsym (by decide) (by decide) (by decide)
      (hrad (by decide) (by decide) (by decide)) (hbisec ⟨(2, 0), by decide⟩).1)
    (radial_c2_of_beta Δ S hsym (by decide) (by decide) (by decide)
      (hrad (by decide) (by decide) (by decide)) (hbisec ⟨(0, 1), by decide⟩).1)

end SuperSmoothInfrastructure

/-! ### 1. Basis Functions Associated with Vertices (Section 4.1) -/

section VertexBasisC2

variable {ι : Type*} [Fintype ι]
variable {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
variable (Δ : PowellSabinRefinement F)

private lemma edgeNeighborBeta_c1BasisVertex (q : VertexTriangles Δ)
    (v : SimplexSpline.triVertices F) (r : Fin 3) (t : ι) (p : SubTriIdx) :
    edgeNeighborBeta Δ t p (c1BasisVertex Δ q v r) = 0 := by
  classical
  dsimp only [edgeNeighborBeta]
  split_ifs <;> simp

/-- **Proposition 8 (bisector & split-point part)**:
for any $v_i \in V$, $r \in \{1,2,3\}$, and macro-triangle $t_{ijk} \in T$, the vertex B-spline
$B_{i,r}^v$ is $C^2$ smooth across $[v_{ij}, v_{ijk}]$, $[v_{jk}, v_{ijk}]$, $[v_{ki}, v_{ijk}]$
and twice Fréchet differentiable at $v_{ijk}$. -/
theorem pro_c2_smoothness_bv_nonsym (q : VertexTriangles Δ)
    (v : SimplexSpline.triVertices F) (r : Fin 3) (t : ι) :
    (∀ p : SubTriIdx, IsSmoothAcrossEdge 2
      (Δ.subTriangle t (psPt0 F (t, p)) (psPt1 F (t, p)) (psEdge_mem_triEdgeSet' t p))
      (Δ.subTriangle t (psPt1 F (t, p)) (psPt0 F (t, p)) (psEdge_mem_triEdgeSet' t (subTriSwap p)))
      (extendDomain (c1BasisVertex Δ q v r).1)) ∧
    DifferentiableAt ℝ (fderiv ℝ (extendDomain (c1BasisVertex Δ q v r).1)) (Δ.triSplit t) := by
  have hb : ∀ p : SubTriIdx, IsSmoothAcrossEdge 2
      (Δ.subTriangle t (psPt0 F (t, p)) (psPt1 F (t, p)) (psEdge_mem_triEdgeSet' t p))
      (Δ.subTriangle t (psPt1 F (t, p)) (psPt0 F (t, p)) (psEdge_mem_triEdgeSet' t (subTriSwap p)))
      (extendDomain (c1BasisVertex Δ q v r).1) := fun p ↦
    bisector_c2_of_beta Δ (c1BasisVertex Δ q v r) t p (by simp)
      (by simp [edgeNeighborBeta_c1BasisVertex])
  exact ⟨hb, (rem_c2_smoothness_et Δ (c1BasisVertex Δ q v r) t
    (hb ⟨(0, 1), by decide⟩) (hb ⟨(1, 2), by decide⟩) (hb ⟨(2, 0), by decide⟩)).2⟩

/-- **Proposition 8 (symmetric-triangle part)**:
if $t_{ijk} \in T_{\mathrm{S}}$, the restriction of $B_{i,r}^v$ to $t_{ijk}$ is $C^2$ smooth. -/
theorem pro_c2_smoothness_bv_sym (q : VertexTriangles Δ)
    (v : SimplexSpline.triVertices F) (r : Fin 3) {t : ι} (ht : t ∈ Δ.symTriangles) :
    ContDiffOn ℝ 2 (extendDomain (c1BasisVertex Δ q v r).1) (F t).closedSimplex :=
  contDiffOn_closedSimplex_of_beta Δ (c1BasisVertex Δ q v r)
    ((Δ.mem_symTriangles_iff).mp ht)
    (fun _ ↦ ⟨by simp, by simp [edgeNeighborBeta_c1BasisVertex]⟩)
    (fun _ _ _ ↦ by simp [edgeNeighborBeta_c1BasisVertex])

/-- **Proposition 8**: combined $C^2$ smoothness statement for
$B_{i,r}^v$ on symmetrically and non-symmetrically refined macro-triangles. -/
theorem pro_c2_smoothness_bv (q : VertexTriangles Δ)
    (v : SimplexSpline.triVertices F) (r : Fin 3) (t : ι) :
    (t ∈ Δ.symTriangles →
      ContDiffOn ℝ 2 (extendDomain (c1BasisVertex Δ q v r).1) (F t).closedSimplex) ∧
    ((∀ p : SubTriIdx, IsSmoothAcrossEdge 2
      (Δ.subTriangle t (psPt0 F (t, p)) (psPt1 F (t, p)) (psEdge_mem_triEdgeSet' t p))
      (Δ.subTriangle t (psPt1 F (t, p)) (psPt0 F (t, p)) (psEdge_mem_triEdgeSet' t (subTriSwap p)))
      (extendDomain (c1BasisVertex Δ q v r).1)) ∧
     DifferentiableAt ℝ (fderiv ℝ (extendDomain (c1BasisVertex Δ q v r).1)) (Δ.triSplit t)) :=
  ⟨pro_c2_smoothness_bv_sym Δ q v r, pro_c2_smoothness_bv_nonsym Δ q v r t⟩

end VertexBasisC2

/-! ### 2. Basis Functions Associated with Interior Edges (Section 4.2) -/

section InteriorEdgeBasisC2

variable {ι : Type*} [Fintype ι]
variable {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
variable (Δ : PowellSabinRefinement F)

/-- Auxiliary point $w_{ij,k}$ (`\eqref{eq:w_points}`, line 520): equals $v_k$ when
$t \in T_{\mathrm{S}}$ and $v_{ijk}$ otherwise. -/
@[expose] noncomputable def omegaPointInterior (t : ι) (vk : E2) : E2 := by
  classical exact if t ∈ Δ.symTriangles then vk else Δ.triSplit t

/-- Definitional unfolding of `omegaPointInterior`. -/
theorem omegaPointInterior_def (t : ι) (vk : E2) :
    omegaPointInterior Δ t vk = by
      classical exact if t ∈ Δ.symTriangles then vk else Δ.triSplit t := rfl

/-- Convex weight $\omega_{ij,k} \in [0, 1]$ (`\eqref{eq:w_points}`) expressing $v_{ijk}$ as
$(1 - \omega_{ij,k}) w_{ij,k} + \omega_{ij,k} w_{ij,k'}$ along an interior edge $e_{ij}$ shared
by `t` (opposite index `k`) and `t'` (opposite index `k'`). -/
@[expose] noncomputable def omegaWeightInterior (t t' : ι) (e : Sym2 E2) (k k' : Fin 3) : ℝ := by
  classical
  let lam := Δ.triSplitBary t k
  let lam' := Δ.triSplitBary t' k'
  let mu := Δ.triSplitEdgeRatio t t' e
  exact if t ∈ Δ.symTriangles then
    if t' ∈ Δ.symTriangles then
      ((1 - lam) * mu * lam') / (lam * (1 - mu) + lam' * mu)
    else
      (mu * (1 - lam)) / (lam + mu * (1 - lam))
  else
    0

theorem omegaWeightInterior_eq_zero_of_notMem {t : ι} (ht : t ∉ Δ.symTriangles)
    (t' : ι) (e : Sym2 E2) (k k' : Fin 3) :
    omegaWeightInterior Δ t t' e k k' = 0 := by
  classical simp [omegaWeightInterior, ht]

theorem omegaWeightInterior_nonneg {t t' : ι} (hne : t ≠ t') {e : Sym2 E2}
    (ht : e ∈ SimplexSpline.triEdgeSet (F t)) (ht' : e ∈ SimplexSpline.triEdgeSet (F t'))
    (k k' : Fin 3) :
    0 ≤ omegaWeightInterior Δ t t' e k k' := by
  classical
  dsimp only [omegaWeightInterior]
  have hk := Δ.triSplitBary_pos t k
  have hk' := Δ.triSplitBary_pos t' k'
  have hk1 : 0 < 1 - Δ.triSplitBary t k := by
    have hs := Δ.sum_triSplitBary t
    have hsum := sum_fin3_perm (Δ.triSplitBary t)
      (by fin_cases k <;> decide : k ≠ k + 1)
      (by fin_cases k <;> decide : k ≠ k + 2)
      (by fin_cases k <;> decide : k + 1 ≠ k + 2)
    have h1 := Δ.triSplitBary_pos t (k + 1)
    have h2 := Δ.triSplitBary_pos t (k + 2)
    linarith
  have hm0 := Δ.triSplitEdgeRatio_pos hne ht ht'
  have hm1 : 0 < 1 - Δ.triSplitEdgeRatio t t' e :=
    sub_pos.mpr (Δ.triSplitEdgeRatio_lt_one hne ht ht')
  split_ifs
  · exact div_nonneg (by positivity) (by positivity)
  · exact div_nonneg (by positivity) (by positivity)
  · exact le_rfl

theorem omegaWeightInterior_le_one {t t' : ι} (hne : t ≠ t') {e : Sym2 E2}
    (ht : e ∈ SimplexSpline.triEdgeSet (F t)) (ht' : e ∈ SimplexSpline.triEdgeSet (F t'))
    (k k' : Fin 3) :
    omegaWeightInterior Δ t t' e k k' ≤ 1 := by
  classical
  dsimp only [omegaWeightInterior]
  have hk := Δ.triSplitBary_pos t k
  have hk' := Δ.triSplitBary_pos t' k'
  have hk1 : 0 < 1 - Δ.triSplitBary t k := by
    have hs := Δ.sum_triSplitBary t
    have hsum := sum_fin3_perm (Δ.triSplitBary t)
      (by fin_cases k <;> decide : k ≠ k + 1)
      (by fin_cases k <;> decide : k ≠ k + 2)
      (by fin_cases k <;> decide : k + 1 ≠ k + 2)
    linarith [Δ.triSplitBary_pos t (k + 1), Δ.triSplitBary_pos t (k + 2)]
  have hm0 := Δ.triSplitEdgeRatio_pos hne ht ht'
  have hm1 : 0 < 1 - Δ.triSplitEdgeRatio t t' e :=
    sub_pos.mpr (Δ.triSplitEdgeRatio_lt_one hne ht ht')
  split_ifs
  · rw [div_le_one (by positivity)]
    calc (1 - Δ.triSplitBary t k) * Δ.triSplitEdgeRatio t t' e * Δ.triSplitBary t' k'
        ≤ 1 * Δ.triSplitEdgeRatio t t' e * Δ.triSplitBary t' k' := by gcongr; linarith
      _ ≤ Δ.triSplitBary t k * (1 - Δ.triSplitEdgeRatio t t' e) +
            Δ.triSplitBary t' k' * Δ.triSplitEdgeRatio t t' e := by
          linarith [mul_nonneg hk.le hm1.le]
  · rw [div_le_one (by positivity)]
    linarith
  · exact zero_le_one

private lemma triSplit_eq_bary_edgeSplit_of_sym {t : ι} (hsym : Δ.IsSymmetricallyRefined t)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Δ.triSplit t =
      (1 - Δ.triSplitBary t k) • Δ.edgeSplit s((F t).points i, (F t).points j) +
      Δ.triSplitBary t k • (F t).points k := by
  have he := SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij
  have he_tri : s((F t).points i, (F t).points j) ∈ SimplexSpline.triEdges F :=
    (SimplexSpline.mem_triEdges_iff F).mpr ⟨t, he⟩
  have hlam := Δ.edgeSplitRatio_eq_of_isSymmetricallyRefined hsym hij hik hjk
  have hγsum : Δ.triSplitBary t i + Δ.triSplitBary t j = 1 - Δ.triSplitBary t k := by
    have hs := Δ.sum_triSplitBary t
    rw [sum_fin3_perm (Δ.triSplitBary t) hij hik hjk] at hs; linarith
  have hγij_ne : Δ.triSplitBary t i + Δ.triSplitBary t j ≠ 0 :=
    (add_pos (Δ.triSplitBary_pos t i) (Δ.triSplitBary_pos t j)).ne'
  have hsplit_eq : Δ.triSplit t = Δ.triSplitBary t i • (F t).points i +
      Δ.triSplitBary t j • (F t).points j + Δ.triSplitBary t k • (F t).points k := by
    rw [← Δ.sum_triSplitBary_smul t, sum_fin3_perm _ hij hik hjk]
  rw [Δ.edgeSplit_eq_smul_add_smul he_tri, hlam, hsplit_eq, ← hγsum, smul_add, smul_smul, smul_smul]
  have c1 : (Δ.triSplitBary t i + Δ.triSplitBary t j) *
      (1 - Δ.triSplitBary t j / (Δ.triSplitBary t i + Δ.triSplitBary t j)) =
      Δ.triSplitBary t i := by field_simp [hγij_ne]; ring
  have c2 : (Δ.triSplitBary t i + Δ.triSplitBary t j) *
      (Δ.triSplitBary t j / (Δ.triSplitBary t i + Δ.triSplitBary t j)) =
      Δ.triSplitBary t j := mul_div_cancel₀ _ hγij_ne
  rw [c1, c2]

/-- **Equation `(eq:w_points)`**:
$v_{ijk} = (1 - \omega_{ij,k}) w_{ij,k} + \omega_{ij,k} w_{ij,k'}$. -/
theorem omegaPointInterior_spec {t t' : ι} (hne : t ≠ t') {i j k i' j' k' : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hij' : i' ≠ j') (hik' : i' ≠ k') (hjk' : j' ≠ k')
    (he_eq : s((F t').points i', (F t').points j') = s((F t).points i, (F t).points j)) :
    Δ.triSplit t =
      (1 - omegaWeightInterior Δ t t' s((F t).points i, (F t).points j) k k') •
        omegaPointInterior Δ t ((F t).points k) +
      omegaWeightInterior Δ t t' s((F t).points i, (F t).points j) k k' •
        omegaPointInterior Δ t' ((F t').points k') := by
  classical
  let e := s((F t).points i, (F t).points j)
  have ht : e ∈ SimplexSpline.triEdgeSet (F t) :=
    SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij
  have ht' : e ∈ SimplexSpline.triEdgeSet (F t') := by
    dsimp only [e]; exact he_eq ▸ SimplexSpline.edge_mem_triEdgeSet_of_ne (F t') hij'
  dsimp only [omegaWeightInterior, omegaPointInterior]
  by_cases hts : t ∈ Δ.symTriangles
  · rw [ite_eq_left hts, ite_eq_left hts]
    have hsplit_t := triSplit_eq_bary_edgeSplit_of_sym Δ
      ((Δ.mem_symTriangles_iff).mp hts) hij hik hjk
    rw [Δ.edgeSplit_eq_triSplit_smul_add_smul hne ht ht'] at hsplit_t
    set lk := Δ.triSplitBary t k
    set lk' := Δ.triSplitBary t' k'
    set mu := Δ.triSplitEdgeRatio t t' e
    have hlk := Δ.triSplitBary_pos t k
    have hlk' := Δ.triSplitBary_pos t' k'
    have hlk1 : 0 < 1 - lk := by
      have hs := Δ.sum_triSplitBary t
      rw [sum_fin3_perm (Δ.triSplitBary t) hij hik hjk] at hs
      linarith [Δ.triSplitBary_pos t i, Δ.triSplitBary_pos t j]
    have hmu0 := Δ.triSplitEdgeRatio_pos hne ht ht'
    have hmu1 : 0 < 1 - mu := sub_pos.mpr (Δ.triSplitEdgeRatio_lt_one hne ht ht')
    by_cases ht's : t' ∈ Δ.symTriangles
    · rw [ite_eq_left ht's, ite_eq_left ht's]
      have hsplit_t' := triSplit_eq_bary_edgeSplit_of_sym Δ
        ((Δ.mem_symTriangles_iff).mp ht's) hij' hik' hjk'
      rw [he_eq, Δ.edgeSplit_eq_triSplit_smul_add_smul hne ht ht'] at hsplit_t'
      set D := lk * (1 - mu) + lk' * mu
      have hD : D ≠ 0 := by dsimp only [D]; positivity
      have hlk_vec : lk • (F t).points k =
          (1 - (1 - lk) * (1 - mu)) • Δ.triSplit t - ((1 - lk) * mu) • Δ.triSplit t' := by
        calc lk • (F t).points k
            = ((1 - lk) • ((1 - mu) • Δ.triSplit t + mu • Δ.triSplit t') +
                lk • (F t).points k) -
              ((1 - lk) * (1 - mu)) • Δ.triSplit t - ((1 - lk) * mu) • Δ.triSplit t' := by
                module
          _ = Δ.triSplit t - ((1 - lk) * (1 - mu)) • Δ.triSplit t -
                ((1 - lk) * mu) • Δ.triSplit t' := by rw [← hsplit_t]
          _ = (1 - (1 - lk) * (1 - mu)) • Δ.triSplit t - ((1 - lk) * mu) • Δ.triSplit t' := by
                module
      have hlk'_vec : lk' • (F t').points k' =
          (1 - (1 - lk') * mu) • Δ.triSplit t' - ((1 - lk') * (1 - mu)) • Δ.triSplit t := by
        calc lk' • (F t').points k'
            = ((1 - lk') • ((1 - mu) • Δ.triSplit t + mu • Δ.triSplit t') +
                lk' • (F t').points k') -
              ((1 - lk') * (1 - mu)) • Δ.triSplit t - ((1 - lk') * mu) • Δ.triSplit t' := by
                module
          _ = Δ.triSplit t' - ((1 - lk') * (1 - mu)) • Δ.triSplit t -
                ((1 - lk') * mu) • Δ.triSplit t' := by rw [← hsplit_t']
          _ = (1 - (1 - lk') * mu) • Δ.triSplit t' - ((1 - lk') * (1 - mu)) • Δ.triSplit t := by
                module
      have c1 : D * (1 - (1 - lk) * mu * lk' / D) = (1 - (1 - lk') * mu) * lk := by
        calc D * (1 - (1 - lk) * mu * lk' / D)
            = D - D * (((1 - lk) * mu * lk') / D) := by ring
          _ = (lk * (1 - mu) + lk' * mu) - (1 - lk) * mu * lk' := by
              rw [mul_div_cancel₀ _ hD]
          _ = (1 - (1 - lk') * mu) * lk := by ring
      have c2 : D * ((1 - lk) * mu * lk' / D) = ((1 - lk) * mu) * lk' :=
        mul_div_cancel₀ _ hD
      apply smul_right_injective _ hD
      dsimp only
      rw [smul_add, smul_smul, smul_smul, c1, c2, mul_smul, mul_smul, hlk_vec, hlk'_vec]
      have hsc : (1 - (1 - lk') * mu) * (1 - (1 - lk) * (1 - mu)) -
          ((1 - lk) * mu) * ((1 - lk') * (1 - mu)) = D := by dsimp only [D]; ring
      calc D • Δ.triSplit t
          = ((1 - (1 - lk') * mu) * (1 - (1 - lk) * (1 - mu)) -
              ((1 - lk) * mu) * ((1 - lk') * (1 - mu))) • Δ.triSplit t := by rw [hsc]
        _ = (1 - (1 - lk') * mu) • ((1 - (1 - lk) * (1 - mu)) • Δ.triSplit t -
              ((1 - lk) * mu) • Δ.triSplit t') +
            ((1 - lk) * mu) • ((1 - (1 - lk') * mu) • Δ.triSplit t' -
              ((1 - lk') * (1 - mu)) • Δ.triSplit t) := by module
    · rw [ite_eq_right ht's, ite_eq_right ht's]
      have hden : lk + mu * (1 - lk) ≠ 0 := by positivity
      have h1 : (lk + mu * (1 - lk)) • Δ.triSplit t =
          lk • (F t).points k + (mu * (1 - lk)) • Δ.triSplit t' := by
        calc (lk + mu * (1 - lk)) • Δ.triSplit t
            = Δ.triSplit t - ((1 - lk) * (1 - mu)) • Δ.triSplit t := by module
          _ = ((1 - lk) • ((1 - mu) • Δ.triSplit t + mu • Δ.triSplit t') +
                lk • (F t).points k) - ((1 - lk) * (1 - mu)) • Δ.triSplit t := by
              rw [← hsplit_t]
          _ = lk • (F t).points k + (mu * (1 - lk)) • Δ.triSplit t' := by module
      have hdiv : (lk + mu * (1 - lk)) * ((mu * (1 - lk)) / (lk + mu * (1 - lk))) =
          mu * (1 - lk) := mul_div_cancel₀ _ hden
      have hdiv1 : (lk + mu * (1 - lk)) * (1 - (mu * (1 - lk)) / (lk + mu * (1 - lk))) = lk := by
        calc (lk + mu * (1 - lk)) * (1 - (mu * (1 - lk)) / (lk + mu * (1 - lk)))
            = (lk + mu * (1 - lk)) -
                (lk + mu * (1 - lk)) * ((mu * (1 - lk)) / (lk + mu * (1 - lk))) := by ring
          _ = lk := by rw [hdiv]; ring
      apply smul_right_injective _ hden
      dsimp only
      rw [smul_add, smul_smul, smul_smul, hdiv1, hdiv, h1]
  · rw [ite_eq_right hts, ite_eq_right hts]; module

/-- **Lemma 9**: when $v_k, v_{ijk}, v_{ij}$ are collinear and
$w_{ij,k} = v_k$ (i.e. $t \in T_{\mathrm{S}}$), the weights $\nu_{ij,k}$ and
$\omega_{ij,k}, \omega_{ij,k'}$ satisfy $(1 - \nu_{ij,k})(1 - \omega_{ij,k}) +
\nu_{ij,k}\omega_{ij,k'} = 1$. -/
theorem lem_relations_omega_nu {t t' : ι} (hne : t ≠ t') {i j k i' j' k' : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hij' : i' ≠ j') (hik' : i' ≠ k') (hjk' : j' ≠ k')
    (he_eq : s((F t').points i', (F t').points j') = s((F t).points i, (F t).points j))
    (hts : t ∈ Δ.symTriangles) :
    (1 - nuWeight Δ t ((F t).points i) ((F t).points j) ((F t).points k)) *
      (1 - omegaWeightInterior Δ t t' s((F t).points i, (F t).points j) k k') +
    nuWeight Δ t ((F t).points i) ((F t).points j) ((F t).points k) *
      omegaWeightInterior Δ t' t s((F t).points i, (F t).points j) k' k = 1 := by
  classical
  let vi := (F t).points i
  let vj := (F t).points j
  let vk := (F t).points k
  let vk' := (F t').points k'
  let e := s(vi, vj)
  have ht : e ∈ SimplexSpline.triEdgeSet (F t) :=
    SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij
  have ht' : e ∈ SimplexSpline.triEdgeSet (F t') :=
    show s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t') from
      he_eq ▸ SimplexSpline.edge_mem_triEdgeSet_of_ne (F t') hij'
  have hcol : Collinear ℝ ({vk, Δ.triSplit t, Δ.edgeSplit e} : Set E2) :=
    ((Δ.mem_symTriangles_iff).mp hts) hij hik hjk
  have hnu := nuWeight_spec_interior Δ hne ht ht' hcol
  have hw1 := omegaPointInterior_spec Δ hne hij hik hjk hij' hik' hjk' he_eq
  have hw2 := omegaPointInterior_spec Δ hne.symm hij' hik' hjk' hij hik hjk he_eq.symm
  simp only [he_eq] at hw2
  simp only [omegaPointInterior, ite_eq_left hts] at hw1 hw2
  set nu := nuWeight Δ t vi vj vk
  set om := omegaWeightInterior Δ t t' e k k'
  set om' := omegaWeightInterior Δ t' t e k' k
  by_cases ht's : t' ∈ Δ.symTriangles
  · simp only [ite_eq_left ht's] at hw1 hw2
    have hvk_eq : vk = ((1 - nu) * (1 - om) + nu * om') • vk +
        ((1 - nu) * om + nu * (1 - om')) • vk' := by
      calc vk = (1 - nu) • Δ.triSplit t + nu • Δ.triSplit t' := hnu
        _ = (1 - nu) • ((1 - om) • vk + om • vk') + nu • ((1 - om') • vk' + om' • vk) := by
            rw [← hw1, ← hw2]
        _ = ((1 - nu) * (1 - om) + nu * om') • vk +
              ((1 - nu) * om + nu * (1 - om')) • vk' := by module
    have hsum1 : ((1 - nu) * (1 - om) + nu * om') + ((1 - nu) * om + nu * (1 - om')) = 1 := by
      ring
    have hdiff : (((1 - nu) * (1 - om) + nu * om') - 1) • (vk - vk') = 0 := by
      have hc2 : (1 - nu) * om + nu * (1 - om') = 1 - ((1 - nu) * (1 - om) + nu * om') := by
        linarith
      calc (((1 - nu) * (1 - om) + nu * om') - 1) • (vk - vk')
          = ((1 - nu) * (1 - om) + nu * om') • vk +
              (1 - ((1 - nu) * (1 - om) + nu * om')) • vk' - vk := by module
        _ = ((1 - nu) * (1 - om) + nu * om') • vk +
              ((1 - nu) * om + nu * (1 - om')) • vk' - vk := by rw [hc2]
        _ = vk - vk := by rw [← hvk_eq]
        _ = 0 := sub_self vk
    have hvk_ne : vk ≠ vk' := by
      intro heq
      have hmem : vk ∈ (F t).closedSimplex ∩ (F t').closedSimplex :=
        ⟨(F t).point_mem_closedSimplex k, heq ▸ (F t').point_mem_closedSimplex k'⟩
      rw [closedSimplex_inter_eq_segment_of_mem_triEdgeSet Δ.conformal hne ht ht'] at hmem
      have htb := triBary_segment_eq_zero (F t)
        (by rw [triBary_points (F t) i k]; simp [hik])
        (by rw [triBary_points (F t) j k]; simp [hjk]) hmem
      rw [triBary_points (F t) k k] at htb; simp at htb
    have hzero := (smul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hvk_ne)
    linarith
  · simp only [ite_eq_right ht's] at hw1 hw2
    have hvk_eq : vk = ((1 - nu) * (1 - om)) • vk + ((1 - nu) * om + nu) • Δ.triSplit t' := by
      calc vk = (1 - nu) • Δ.triSplit t + nu • Δ.triSplit t' := hnu
        _ = (1 - nu) • ((1 - om) • vk + om • Δ.triSplit t') + nu • Δ.triSplit t' := by
            rw [← hw1]
        _ = ((1 - nu) * (1 - om)) • vk + ((1 - nu) * om + nu) • Δ.triSplit t' := by module
    have hdiff : (((1 - nu) * (1 - om)) - 1) • (vk - Δ.triSplit t') = 0 := by
      have hc2 : (1 - nu) * om + nu = 1 - (1 - nu) * (1 - om) := by ring
      calc (((1 - nu) * (1 - om)) - 1) • (vk - Δ.triSplit t')
          = ((1 - nu) * (1 - om)) • vk + (1 - (1 - nu) * (1 - om)) • Δ.triSplit t' - vk := by
              module
        _ = ((1 - nu) * (1 - om)) • vk + ((1 - nu) * om + nu) • Δ.triSplit t' - vk := by
              rw [hc2]
        _ = vk - vk := by rw [← hvk_eq]
        _ = 0 := sub_self vk
    have hvk_ne : vk ≠ Δ.triSplit t' :=
      Δ.vertex_ne_triSplit (SimplexSpline.point_mem_triVertices F t k) t'
    have hzero := (smul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hvk_ne)
    have hom'0 : om' = 0 := omegaWeightInterior_eq_zero_of_notMem Δ ht's t e k' k
    rw [hom'0]; linarith

/-- Interior-edge super-smooth B-spline $B_{ij,k}^e$ (`\eqref{eq:basis_e_interior_t1}`) for an
interior edge `s(vi, vj)` shared by `t` (opposite index `k`) and `t'` (opposite index `k'`). -/
@[expose] noncomputable def ssBasisEdgeInterior (q : VertexTriangles Δ) (t t' : ι)
    (i j k i' j' k' : Fin 3) (hij : i ≠ j) (hij' : i' ≠ j') : C1SplineSpace Δ :=
  let e := s((F t).points i, (F t).points j)
  let om := omegaWeightInterior Δ t t' e k k'
  let om' := omegaWeightInterior Δ t' t e k' k
  (1 - om) • (c1BasisSubTri Δ q (t, ⟨(i, j), hij⟩) + c1BasisSubTri Δ q (t, ⟨(j, i), hij.symm⟩)) +
    om' • (c1BasisSubTri Δ q (t', ⟨(i', j'), hij'⟩) +
      c1BasisSubTri Δ q (t', ⟨(j', i'), hij'.symm⟩))

theorem ssBasisEdgeInterior_def (q : VertexTriangles Δ) (t t' : ι)
    (i j k i' j' k' : Fin 3) (hij : i ≠ j) (hij' : i' ≠ j') :
    ssBasisEdgeInterior Δ q t t' i j k i' j' k' hij hij' =
      (1 - omegaWeightInterior Δ t t' s((F t).points i, (F t).points j) k k') •
        (c1BasisSubTri Δ q (t, ⟨(i, j), hij⟩) + c1BasisSubTri Δ q (t, ⟨(j, i), hij.symm⟩)) +
      omegaWeightInterior Δ t' t s((F t).points i, (F t).points j) k' k •
        (c1BasisSubTri Δ q (t', ⟨(i', j'), hij'⟩) +
          c1BasisSubTri Δ q (t', ⟨(j', i'), hij'.symm⟩)) := rfl

/-- Evaluation of `betaSubTri Δ (s, p)` on `ssBasisEdgeInterior`. -/
theorem betaSubTri_ssBasisEdgeInterior [DecidableEq ι] (q : VertexTriangles Δ)
    {t t' : ι} (hne : t ≠ t')
    {i j k i' j' k' : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hij' : i' ≠ j') (hik' : i' ≠ k') (hjk' : j' ≠ k')
    (he_eq : s((F t').points i', (F t').points j') = s((F t).points i, (F t).points j))
    (s : ι) (p : SubTriIdx) :
    betaSubTri Δ (s, p) (ssBasisEdgeInterior Δ q t t' i j k i' j' k' hij hij') =
      if s = t ∧ (p.1 = (i, j) ∨ p.1 = (j, i)) then
        1 - omegaWeightInterior Δ t t' s((F t).points i, (F t).points j) k k'
      else if s = t' ∧ (p.1 = (i', j') ∨ p.1 = (j', i')) then
        omegaWeightInterior Δ t' t s((F t).points i, (F t).points j) k' k
      else 0 := by
  rcases p with ⟨⟨p1, p2⟩, hp_ne⟩
  dsimp only [ssBasisEdgeInterior]
  simp only [map_add, map_smul, betaSubTri_c1BasisSubTri, Subtype.ext_iff, Prod.mk.injEq]
  by_cases hst : s = t
  · subst hst
    simp only [true_and, hne, false_and, ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
    rcases fin3_mem_perm hij hik hjk p1 with rfl | rfl | rfl <;>
      rcases fin3_mem_perm hij hik hjk p2 with rfl | rfl | rfl <;>
      simp [hij, hij.symm, hik.symm, hjk.symm]
  · simp only [hst, false_and, ↓reduceIte, smul_eq_mul, mul_zero, zero_add]
    by_cases hst' : s = t'
    · subst hst'
      simp only [true_and]
      rcases fin3_mem_perm hij' hik' hjk' p1 with rfl | rfl | rfl <;>
        rcases fin3_mem_perm hij' hik' hjk' p2 with rfl | rfl | rfl <;>
        simp [hij', hij'.symm, hik'.symm, hjk'.symm]
    · simp [hst']

/-- Evaluation of `betaBdryEdge Δ e` on `ssBasisEdgeInterior` (always `0`). -/
theorem betaBdryEdge_ssBasisEdgeInterior (q : VertexTriangles Δ) (t t' : ι)
    (i j k i' j' k' : Fin 3) (hij : i ≠ j) (hij' : i' ≠ j') (e : Δ.psBoundaryEdges) :
    betaBdryEdge Δ e (ssBasisEdgeInterior Δ q t t' i j k i' j' k' hij hij') = 0 := by
  dsimp only [ssBasisEdgeInterior]; simp

/-- Unfolding `edgeNeighborBeta` when `psEdge F (s, p)` is shared with another triangle `s' ≠ s`.
-/
theorem edgeNeighborBeta_eq_of_other (S : C1SplineSpace Δ) {s s' : ι} (hs' : s' ≠ s)
    (p q₁ : SubTriIdx)
    (hq₁_1 : (F s').points q₁.1.1 = psPt0 F (s, p))
    (hq₁_2 : (F s').points q₁.1.2 = psPt1 F (s, p)) :
    edgeNeighborBeta Δ s p S = betaSubTri Δ (s', q₁) S := by
  classical
  have hs'_mem : psEdge F (s, p) ∈ SimplexSpline.triEdgeSet (F s') := by
    rw [psEdge_def, ← hq₁_1, ← hq₁_2]
    exact SimplexSpline.edge_mem_triEdgeSet_of_ne (F s') q₁.2
  have hex : ∃ u : ι, u ≠ s ∧ psEdge F (s, p) ∈ SimplexSpline.triEdgeSet (F u) := ⟨s', hs', hs'_mem⟩
  dsimp only [edgeNeighborBeta]
  rw [dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  have hqspec := Classical.choose_spec (subTriIdx_of_edge hspec.2)
  have hu_eq : Classical.choose hex = s' := by
    by_contra hu_ne
    have hcard := card_attachedTriangles_le_two Δ.conformal (psEdge F (s, p))
    have hsub : ({s, s', Classical.choose hex} : Finset ι) ⊆
        attachedTriangles F (psEdge F (s, p)) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz | hz
      · rw [hz]; exact mem_attachedTriangles_iff.mpr (psEdge_mem_triEdgeSet' s p)
      · rw [hz]; exact mem_attachedTriangles_iff.mpr hs'_mem
      · rw [hz]; exact mem_attachedTriangles_iff.mpr hspec.2
    have hcard3 : ({s, s', Classical.choose hex} : Finset ι).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hu_ne)]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hs'.symm, hspec.1.symm⟩
    have := Finset.card_le_card hsub; omega
  have hq_eq : Classical.choose (subTriIdx_of_edge hspec.2) = q₁ := by
    apply Subtype.ext
    apply Prod.ext
    · exact (F s').independent.injective ((congrArg (fun u ↦ (F u).points _) hu_eq).symm.trans
        (hqspec.1.trans hq₁_1.symm))
    · exact (F s').independent.injective ((congrArg (fun u ↦ (F u).points _) hu_eq).symm.trans
        (hqspec.2.trans hq₁_2.symm))
  exact congrArg (fun x : ι × SubTriIdx ↦ betaSubTri Δ x S) (Prod.ext hu_eq hq_eq)

/-- Evaluation of `edgeNeighborBeta Δ s p` on `ssBasisEdgeInterior`. -/
theorem edgeNeighborBeta_ssBasisEdgeInterior [DecidableEq ι] (q : VertexTriangles Δ)
    {t t' : ι} (hne : t ≠ t')
    {i j k i' j' k' : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hij' : i' ≠ j') (hik' : i' ≠ k') (hjk' : j' ≠ k')
    (he_eq : s((F t').points i', (F t').points j') = s((F t).points i, (F t).points j))
    (s : ι) (p : SubTriIdx) :
    edgeNeighborBeta Δ s p (ssBasisEdgeInterior Δ q t t' i j k i' j' k' hij hij') =
      if s = t ∧ (p.1 = (i, j) ∨ p.1 = (j, i)) then
        omegaWeightInterior Δ t' t s((F t).points i, (F t).points j) k' k
      else if s = t' ∧ (p.1 = (i', j') ∨ p.1 = (j', i')) then
        1 - omegaWeightInterior Δ t t' s((F t).points i, (F t).points j) k k'
      else 0 := by
  by_cases hex : ∃ u : ι, u ≠ s ∧ psEdge F (s, p) ∈ SimplexSpline.triEdgeSet (F u)
  · rcases hex with ⟨u, hus, hu_mem⟩
    obtain ⟨q₁, hq₁_1, hq₁_2⟩ := subTriIdx_of_edge hu_mem
    rw [edgeNeighborBeta_eq_of_other Δ _ hus p q₁ hq₁_1 hq₁_2,
      betaSubTri_ssBasisEdgeInterior Δ q hne hij hik hjk hij' hik' hjk' he_eq u q₁]
    have hps_eq : psEdge F (u, q₁) = psEdge F (s, p) := by
      rw [psEdge_def, psPt0_def, psPt1_def, hq₁_1, hq₁_2]
    have huniq_edge : ∀ {a b : ι}, a ≠ s → psEdge F (s, p) ∈ SimplexSpline.triEdgeSet (F a) →
        b ≠ s → psEdge F (s, p) ∈ SimplexSpline.triEdgeSet (F b) → a = b := by
      intro a b has ha hbs hb
      by_contra hab
      have hcard := card_attachedTriangles_le_two Δ.conformal (psEdge F (s, p))
      have hsub : ({s, a, b} : Finset ι) ⊆ attachedTriangles F (psEdge F (s, p)) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz | hz
        · rw [hz]; exact mem_attachedTriangles_iff.mpr (psEdge_mem_triEdgeSet' s p)
        · rw [hz]; exact mem_attachedTriangles_iff.mpr ha
        · rw [hz]; exact mem_attachedTriangles_iff.mpr hb
      have hcard3 : ({s, a, b} : Finset ι).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hab]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨has.symm, hbs.symm⟩
      have := Finset.card_le_card hsub; omega
    by_cases hst : s = t
    · simp only [hst, true_and]
      by_cases hp : p.1 = (i, j) ∨ p.1 = (j, i)
      · have hpe : psEdge F (s, p) = s((F t).points i, (F t).points j) := by
          rw [psEdge_def, psPt0_def, psPt1_def]
          rcases hp with h | h <;> simp [hst, h, Sym2.eq_swap]
        have ht'_mem : psEdge F (s, p) ∈ SimplexSpline.triEdgeSet (F t') :=
          hpe ▸ he_eq ▸ SimplexSpline.edge_mem_triEdgeSet_of_ne (F t') hij'
        have hu_eq : u = t' := huniq_edge hus hu_mem (hst ▸ hne.symm) ht'_mem
        have hq₁_pair : q₁.1 = (i', j') ∨ q₁.1 = (j', i') := by
          have he2 : s((F t').points q₁.1.1, (F t').points q₁.1.2) =
              s((F t').points i', (F t').points j') := by
            have h1 := hps_eq.trans (hpe.trans he_eq.symm)
            rw [hu_eq, psEdge_def, psPt0_def, psPt1_def] at h1
            exact h1
          rw [Sym2.eq_iff] at he2
          rcases he2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · left; exact Prod.ext ((F t').independent.injective e1)
              ((F t').independent.injective e2)
          · right; exact Prod.ext ((F t').independent.injective e1)
              ((F t').independent.injective e2)
        simp [hp, hu_eq, hq₁_pair, hne.symm]
      · have hu_ne_t : u ≠ t := hst ▸ hus
        have hq₁_not_t' : ¬ (u = t' ∧ (q₁.1 = (i', j') ∨ q₁.1 = (j', i'))) := by
          rintro ⟨hu_t', hq⟩
          have he2 : psEdge F (s, p) = s((F t).points i, (F t).points j) := by
            rw [← hps_eq, ← he_eq, psEdge_def, psPt0_def, psPt1_def]
            rcases hq with h | h <;> simp [hu_t', h, Sym2.eq_swap]
          rw [psEdge_def, psPt0_def, psPt1_def] at he2
          rw [hst, Sym2.eq_iff] at he2
          rcases he2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · exact hp (Or.inl (Prod.ext ((F t).independent.injective e1)
              ((F t).independent.injective e2)))
          · exact hp (Or.inr (Prod.ext ((F t).independent.injective e1)
              ((F t).independent.injective e2)))
        simp [hne, hp, hu_ne_t, hq₁_not_t']
    · simp only [hst, false_and, ↓reduceIte]
      by_cases hst' : s = t'
      · simp only [hst', true_and]
        by_cases hp : p.1 = (i', j') ∨ p.1 = (j', i')
        · have hpe : psEdge F (s, p) = s((F t').points i', (F t').points j') := by
            rw [psEdge_def, psPt0_def, psPt1_def]
            rcases hp with h | h <;> simp [hst', h, Sym2.eq_swap]
          have ht_mem : psEdge F (s, p) ∈ SimplexSpline.triEdgeSet (F t) :=
            hpe ▸ he_eq.symm ▸ SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij
          have hu_eq : u = t := huniq_edge hus hu_mem (hst' ▸ hne) ht_mem
          have hq₁_pair : q₁.1 = (i, j) ∨ q₁.1 = (j, i) := by
            have he2 : s((F t).points q₁.1.1, (F t).points q₁.1.2) =
                s((F t).points i, (F t).points j) := by
              have h1 := hps_eq.trans (hpe.trans he_eq)
              rw [hu_eq, psEdge_def, psPt0_def, psPt1_def] at h1
              exact h1
            rw [Sym2.eq_iff] at he2
            rcases he2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · left; exact Prod.ext ((F t).independent.injective e1)
                ((F t).independent.injective e2)
            · right; exact Prod.ext ((F t).independent.injective e1)
                ((F t).independent.injective e2)
          simp [hp, hu_eq, hq₁_pair]
        · have hu_ne_t' : u ≠ t' := hst' ▸ hus
          have hq₁_not_t : ¬ (u = t ∧ (q₁.1 = (i, j) ∨ q₁.1 = (j, i))) := by
            rintro ⟨hu_t, hq⟩
            have he2 : psEdge F (s, p) = s((F t').points i', (F t').points j') := by
              rw [← hps_eq, he_eq, psEdge_def, psPt0_def, psPt1_def]
              rcases hq with h | h <;> simp [hu_t, h, Sym2.eq_swap]
            rw [psEdge_def, psPt0_def, psPt1_def] at he2
            rw [hst', Sym2.eq_iff] at he2
            rcases he2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · exact hp (Or.inl (Prod.ext ((F t').independent.injective e1)
                ((F t').independent.injective e2)))
            · exact hp (Or.inr (Prod.ext ((F t').independent.injective e1)
                ((F t').independent.injective e2)))
          simp [hp, hu_ne_t', hq₁_not_t]
      · have hu_not_t : ¬ (u = t ∧ (q₁.1 = (i, j) ∨ q₁.1 = (j, i))) := by
          rintro ⟨hu_t, hq⟩
          have he2 : psEdge F (s, p) = s((F t).points i, (F t).points j) := by
            rw [← hps_eq, psEdge_def, psPt0_def, psPt1_def]
            rcases hq with h | h <;> simp [hu_t, h, Sym2.eq_swap]
          have ht'_mem : psEdge F (s, p) ∈ SimplexSpline.triEdgeSet (F t') :=
            he2 ▸ he_eq ▸ SimplexSpline.edge_mem_triEdgeSet_of_ne (F t') hij'
          exact hne (hu_t.symm.trans (huniq_edge hus hu_mem (Ne.symm hst') ht'_mem))
        have hu_not_t' : ¬ (u = t' ∧ (q₁.1 = (i', j') ∨ q₁.1 = (j', i'))) := by
          rintro ⟨hu_t', hq⟩
          have he2 : psEdge F (s, p) = s((F t').points i', (F t').points j') := by
            rw [← hps_eq, psEdge_def, psPt0_def, psPt1_def]
            rcases hq with h | h <;> simp [hu_t', h, Sym2.eq_swap]
          have ht_mem : psEdge F (s, p) ∈ SimplexSpline.triEdgeSet (F t) :=
            he2 ▸ he_eq.symm ▸ SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij
          exact hne.symm (hu_t'.symm.trans (huniq_edge hus hu_mem (Ne.symm hst) ht_mem))
        simp [hst', hu_not_t, hu_not_t']
  · dsimp only [edgeNeighborBeta]
    rw [dite_eq_right hex, betaBdryEdge_ssBasisEdgeInterior]
    split_ifs with h1 h2
    · exfalso; rcases h1 with ⟨rfl, hp⟩
      have hpe : psEdge F (s, p) = s((F s).points i, (F s).points j) := by
        rw [psEdge_def, psPt0_def, psPt1_def]
        rcases hp with h | h <;> simp [h, Sym2.eq_swap]
      exact hex ⟨t', hne.symm, hpe ▸ he_eq ▸ SimplexSpline.edge_mem_triEdgeSet_of_ne (F t') hij'⟩
    · exfalso; rcases h2 with ⟨rfl, hp⟩
      have hpe : psEdge F (s, p) = s((F s).points i', (F s).points j') := by
        rw [psEdge_def, psPt0_def, psPt1_def]
        rcases hp with h | h <;> simp [h, Sym2.eq_swap]
      exact hex ⟨t, hne, hpe ▸ he_eq.symm ▸ SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij⟩
    · rfl

/-- Nonnegativity of `ssBasisEdgeInterior` on $\Omega$. -/
theorem ssBasisEdgeInterior_nonneg (q : VertexTriangles Δ) {t t' : ι} (hne : t ≠ t')
    {i j k i' j' k' : Fin 3} (hij : i ≠ j) (hij' : i' ≠ j')
    (he_eq : s((F t').points i', (F t').points j') = s((F t).points i, (F t).points j))
    (x : SimplexSpline.triDomain F) :
    0 ≤ (ssBasisEdgeInterior Δ q t t' i j k i' j' k' hij hij').1 x := by
  have ht : s((F t).points i, (F t).points j) ∈ SimplexSpline.triEdgeSet (F t) :=
    SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij
  have ht' : s((F t).points i, (F t).points j) ∈ SimplexSpline.triEdgeSet (F t') :=
    he_eq ▸ SimplexSpline.edge_mem_triEdgeSet_of_ne (F t') hij'
  have h1 := sub_nonneg.mpr (omegaWeightInterior_le_one Δ hne ht ht' k k')
  have h2 := omegaWeightInterior_nonneg Δ hne.symm ht' ht k' k
  dsimp only [ssBasisEdgeInterior, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  exact add_nonneg
    (mul_nonneg h1 (add_nonneg (c1BasisSubTri_nonneg Δ q _ x) (c1BasisSubTri_nonneg Δ q _ x)))
    (mul_nonneg h2 (add_nonneg (c1BasisSubTri_nonneg Δ q _ x) (c1BasisSubTri_nonneg Δ q _ x)))

/-- Local support of `ssBasisEdgeInterior`: vanishes on every macro-triangle $s \notin \{t, t'\}$.
-/
theorem ssBasisEdgeInterior_eq_zero_of_notMem (q : VertexTriangles Δ) {t t' : ι} (hne : t ≠ t')
    {i j k i' j' k' : Fin 3} (hij : i ≠ j) (hij' : i' ≠ j')
    (he_eq : s((F t').points i', (F t').points j') = s((F t).points i, (F t).points j))
    {s : ι} (hst : s ≠ t) (hst' : s ≠ t')
    {x : E2} (hx : x ∈ (F s).closedSimplex) :
    (ssBasisEdgeInterior Δ q t t' i j k i' j' k' hij hij').1
      ⟨x, Set.mem_iUnion.mpr ⟨s, hx⟩⟩ = 0 := by
  classical
  have ht : s((F t).points i, (F t).points j) ∈ SimplexSpline.triEdgeSet (F t) :=
    SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij
  have ht' : s((F t).points i, (F t).points j) ∈ SimplexSpline.triEdgeSet (F t') :=
    he_eq ▸ SimplexSpline.edge_mem_triEdgeSet_of_ne (F t') hij'
  have hnot_s : s((F t).points i, (F t).points j) ∉ SimplexSpline.triEdgeSet (F s) := by
    intro hs_mem
    have hcard := card_attachedTriangles_le_two Δ.conformal s((F t).points i, (F t).points j)
    have hsub : ({t, t', s} : Finset ι) ⊆
        attachedTriangles F s((F t).points i, (F t).points j) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz | hz
      · rw [hz]; exact mem_attachedTriangles_iff.mpr ht
      · rw [hz]; exact mem_attachedTriangles_iff.mpr ht'
      · rw [hz]; exact mem_attachedTriangles_iff.mpr hs_mem
    have hcard3 : ({t, t', s} : Finset ι).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hst'.symm]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne, hst.symm⟩
    have := Finset.card_le_card hsub; omega
  have hnot_s' : s((F t').points i', (F t').points j') ∉ SimplexSpline.triEdgeSet (F s) :=
    he_eq ▸ hnot_s
  dsimp only [ssBasisEdgeInterior, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [c1BasisSubTri_eq_zero_of_notMem Δ q (t, ⟨(i, j), hij⟩) hnot_s hx,
    c1BasisSubTri_eq_zero_of_notMem Δ q (t, ⟨(j, i), hij.symm⟩) (Sym2.eq_swap ▸ hnot_s) hx,
    c1BasisSubTri_eq_zero_of_notMem Δ q (t', ⟨(i', j'), hij'⟩) hnot_s' hx,
    c1BasisSubTri_eq_zero_of_notMem Δ q (t', ⟨(j', i'), hij'.symm⟩) (Sym2.eq_swap ▸ hnot_s') hx]
  ring

/-- **Proposition 10**: for an interior edge $e_{ij}$ shared by
$t = t_{ijk}$ and $t' = t_{ijk'}$, both $B_{ij,k}^e$ and $B_{ij,k'}^e$ restricted to $t_{ijk}$ are
$C^2$ smooth across $[v_{ij}, v_{ijk}]$, $[v_{jk}, v_{ijk}]$, $[v_{ki}, v_{ijk}]$ and at $v_{ijk}$;
moreover, if $t_{ijk} \in T_{\mathrm{S}}$, then $B_{ij,k'}^e$ restricted to $t_{ijk}$ is $C^2$
smooth. -/
theorem pro_c2_smoothness_be (q : VertexTriangles Δ) {t t' : ι} (hne : t ≠ t')
    {i j k i' j' k' : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hij' : i' ≠ j') (hik' : i' ≠ k') (hjk' : j' ≠ k')
    (he_eq : s((F t').points i', (F t').points j') = s((F t).points i, (F t).points j)) :
    let B1 := ssBasisEdgeInterior Δ q t t' i j k i' j' k' hij hij'
    let B2 := ssBasisEdgeInterior Δ q t' t i' j' k' i j k hij' hij
    ((∀ p : SubTriIdx, IsSmoothAcrossEdge 2
      (Δ.subTriangle t (psPt0 F (t, p)) (psPt1 F (t, p)) (psEdge_mem_triEdgeSet' t p))
      (Δ.subTriangle t (psPt1 F (t, p)) (psPt0 F (t, p)) (psEdge_mem_triEdgeSet' t (subTriSwap p)))
      (extendDomain B1.1)) ∧
     DifferentiableAt ℝ (fderiv ℝ (extendDomain B1.1)) (Δ.triSplit t)) ∧
    ((∀ p : SubTriIdx, IsSmoothAcrossEdge 2
      (Δ.subTriangle t (psPt0 F (t, p)) (psPt1 F (t, p)) (psEdge_mem_triEdgeSet' t p))
      (Δ.subTriangle t (psPt1 F (t, p)) (psPt0 F (t, p)) (psEdge_mem_triEdgeSet' t (subTriSwap p)))
      (extendDomain B2.1)) ∧
     DifferentiableAt ℝ (fderiv ℝ (extendDomain B2.1)) (Δ.triSplit t)) ∧
    (t ∈ Δ.symTriangles → ContDiffOn ℝ 2 (extendDomain B2.1) (F t).closedSimplex) := by
  classical
  dsimp only
  let B1 := ssBasisEdgeInterior Δ q t t' i j k i' j' k' hij hij'
  let B2 := ssBasisEdgeInterior Δ q t' t i' j' k' i j k hij' hij
  have hbisec1 : ∀ p : SubTriIdx,
      betaSubTri Δ (t, p) B1 = betaSubTri Δ (t, subTriSwap p) B1 ∧
      edgeNeighborBeta Δ t p B1 = edgeNeighborBeta Δ t (subTriSwap p) B1 := fun p ↦ by
    rw [betaSubTri_ssBasisEdgeInterior Δ q hne hij hik hjk hij' hik' hjk' he_eq t p,
      betaSubTri_ssBasisEdgeInterior Δ q hne hij hik hjk hij' hik' hjk' he_eq t (subTriSwap p),
      edgeNeighborBeta_ssBasisEdgeInterior Δ q hne hij hik hjk hij' hik' hjk' he_eq t p,
      edgeNeighborBeta_ssBasisEdgeInterior Δ q hne hij hik hjk hij' hik' hjk' he_eq t
        (subTriSwap p)]
    by_cases hp : p.1 = (i, j) ∨ p.1 = (j, i)
    · have hp' : (subTriSwap p).1 = (i, j) ∨ (subTriSwap p).1 = (j, i) := by
        rw [subTriSwap_def]; rcases hp with h | h <;> simp [h]
      simp [hp, hp']
    · have hp' : ¬ ((subTriSwap p).1 = (i, j) ∨ (subTriSwap p).1 = (j, i)) := by
        rintro (h | h) <;> apply hp <;> [right; left] <;>
          exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      simp [hp, hp', hne]
  have hbisec2 : ∀ p : SubTriIdx,
      betaSubTri Δ (t, p) B2 = betaSubTri Δ (t, subTriSwap p) B2 ∧
      edgeNeighborBeta Δ t p B2 = edgeNeighborBeta Δ t (subTriSwap p) B2 := fun p ↦ by
    rw [betaSubTri_ssBasisEdgeInterior Δ q hne.symm hij' hik' hjk' hij hik hjk he_eq.symm t p,
      betaSubTri_ssBasisEdgeInterior Δ q hne.symm hij' hik' hjk' hij hik hjk he_eq.symm t
        (subTriSwap p),
      edgeNeighborBeta_ssBasisEdgeInterior Δ q hne.symm hij' hik' hjk' hij hik hjk he_eq.symm t p,
      edgeNeighborBeta_ssBasisEdgeInterior Δ q hne.symm hij' hik' hjk' hij hik hjk he_eq.symm t
        (subTriSwap p)]
    by_cases hp : p.1 = (i, j) ∨ p.1 = (j, i)
    · have hp' : (subTriSwap p).1 = (i, j) ∨ (subTriSwap p).1 = (j, i) := by
        rw [subTriSwap_def]; rcases hp with h | h <;> simp [h]
      simp [hp, hp', hne]
    · have hp' : ¬ ((subTriSwap p).1 = (i, j) ∨ (subTriSwap p).1 = (j, i)) := by
        rintro (h | h) <;> apply hp <;> [right; left] <;>
          exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      simp [hp, hp', hne]
  have hb1 : ∀ p : SubTriIdx, IsSmoothAcrossEdge 2
      (Δ.subTriangle t (psPt0 F (t, p)) (psPt1 F (t, p)) (psEdge_mem_triEdgeSet' t p))
      (Δ.subTriangle t (psPt1 F (t, p)) (psPt0 F (t, p)) (psEdge_mem_triEdgeSet' t (subTriSwap p)))
      (extendDomain B1.1) := fun p ↦
    bisector_c2_of_beta Δ B1 t p (hbisec1 p).1 (hbisec1 p).2
  have hb2 : ∀ p : SubTriIdx, IsSmoothAcrossEdge 2
      (Δ.subTriangle t (psPt0 F (t, p)) (psPt1 F (t, p)) (psEdge_mem_triEdgeSet' t p))
      (Δ.subTriangle t (psPt1 F (t, p)) (psPt0 F (t, p)) (psEdge_mem_triEdgeSet' t (subTriSwap p)))
      (extendDomain B2.1) := fun p ↦
    bisector_c2_of_beta Δ B2 t p (hbisec2 p).1 (hbisec2 p).2
  refine ⟨⟨hb1, (rem_c2_smoothness_et Δ B1 t
      (hb1 ⟨(0, 1), by decide⟩) (hb1 ⟨(1, 2), by decide⟩) (hb1 ⟨(2, 0), by decide⟩)).2⟩,
    ⟨hb2, (rem_c2_smoothness_et Δ B2 t
      (hb2 ⟨(0, 1), by decide⟩) (hb2 ⟨(1, 2), by decide⟩) (hb2 ⟨(2, 0), by decide⟩)).2⟩,
    fun hts ↦ ?_⟩
  refine contDiffOn_closedSimplex_of_beta Δ B2 ((Δ.mem_symTriangles_iff).mp hts) hbisec2 ?_
  intro a b c hab hac hbc
  have hrel := lem_relations_omega_nu Δ hne hij hik hjk hij' hik' hjk' he_eq hts
  have hswap_nu : nuWeight Δ t ((F t).points j) ((F t).points i) ((F t).points k) =
      nuWeight Δ t ((F t).points i) ((F t).points j) ((F t).points k) := by
    simp [nuWeight_def, Sym2.eq_swap]
  rw [betaSubTri_ssBasisEdgeInterior Δ q hne.symm hij' hik' hjk' hij hik hjk he_eq.symm t
      ⟨(a, b), hab⟩,
    edgeNeighborBeta_ssBasisEdgeInterior Δ q hne.symm hij' hik' hjk' hij hik hjk he_eq.symm t
      ⟨(a, b), hab⟩,
    betaSubTri_ssBasisEdgeInterior Δ q hne.symm hij' hik' hjk' hij hik hjk he_eq.symm t
      ⟨(a, c), hac⟩,
    edgeNeighborBeta_ssBasisEdgeInterior Δ q hne.symm hij' hik' hjk' hij hik hjk he_eq.symm t
      ⟨(a, c), hac⟩]
  simp only [hne, false_and, ↓reduceIte, true_and, Prod.mk.injEq, he_eq]
  rcases fin3_mem_perm hij hik hjk a with rfl | rfl | rfl <;>
    rcases fin3_mem_perm hij hik hjk b with rfl | rfl | rfl <;>
    rcases fin3_mem_perm hij hik hjk c with rfl | rfl | rfl <;>
    simp only [hij, hij.symm, hik.symm, hjk.symm, ne_eq, not_true_eq_false,
      true_and, false_and, and_false, or_false, false_or, ↓reduceIte,
      mul_zero, add_zero] at hab hac hbc ⊢
  · linarith
  · linarith
  · rw [hswap_nu]; linarith
  · rw [hswap_nu]; linarith

/-- **Equation `(eq:blossom_inter_be_t1)`**: when $t_{ijk} \in T_{\mathrm{S}}$,
$\mathcal{B}[B_{ij,k}^e|_{t_{i,j,k}}](v_i, v_j, v_k) = 1$. -/
theorem blossom_inter_be_t1 (q : VertexTriangles Δ) {t t' : ι} (hne : t ≠ t')
    {i j k i' j' k' : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hij' : i' ≠ j') (hik' : i' ≠ k') (hjk' : j' ≠ k')
    (he_eq : s((F t').points i', (F t').points j') = s((F t).points i, (F t).points j))
    (hts : t ∈ Δ.symTriangles) :
    cubicBlossom (subTriPoly Δ (ssBasisEdgeInterior Δ q t t' i j k i' j' k' hij hij') t
      ((F t).points i) ((F t).points j)
      (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij))
      ((F t).points i) ((F t).points j) ((F t).points k) = 1 := by
  classical
  have ht := SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij
  have ht' : s((F t).points i, (F t).points j) ∈ SimplexSpline.triEdgeSet (F t') :=
    he_eq ▸ SimplexSpline.edge_mem_triEdgeSet_of_ne (F t') hij'
  have hcol := ((Δ.mem_symTriangles_iff).mp hts) hij hik hjk
  obtain ⟨q₁, hq₁_1, hq₁_2⟩ := subTriIdx_of_edge ht'
  have hq₁_pair : q₁.1 = (i', j') ∨ q₁.1 = (j', i') := by
    have he2 : s((F t').points q₁.1.1, (F t').points q₁.1.2) =
        s((F t').points i', (F t').points j') := by
      rw [hq₁_1, hq₁_2]; exact he_eq.symm
    rw [Sym2.eq_iff] at he2
    rcases he2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · left; exact Prod.ext ((F t').independent.injective e1) ((F t').independent.injective e2)
    · right; exact Prod.ext ((F t').independent.injective e1) ((F t').independent.injective e2)
  rw [lem_c2_smooth_vt_bloss_v_interior Δ _ hne ht ht' hcol,
    ← betaSubTri_eq_subTriPoly Δ _ t ht (p := ⟨(i, j), hij⟩) rfl rfl,
    ← betaSubTri_eq_subTriPoly Δ _ t' ht' (p := q₁) hq₁_1 hq₁_2,
    betaSubTri_ssBasisEdgeInterior Δ q hne hij hik hjk hij' hik' hjk' he_eq t ⟨(i, j), hij⟩,
    betaSubTri_ssBasisEdgeInterior Δ q hne hij hik hjk hij' hik' hjk' he_eq t' q₁]
  simp only [true_and, hne.symm, false_and, ↓reduceIte, hq₁_pair]
  exact lem_relations_omega_nu Δ hne hij hik hjk hij' hik' hjk' he_eq hts

/-- **Equation `(eq:blossom_inter_be_t2)`**:
$\mathcal{B}[B_{ij,k}^e|_{t_{i,k,j}}](v_i, v_j, v_k) = 0$. -/
theorem blossom_inter_be_t2 (q : VertexTriangles Δ) {t t' : ι} (hne : t ≠ t')
    {i j k i' j' k' : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hij' : i' ≠ j') (hik' : i' ≠ k') (hjk' : j' ≠ k')
    (he_eq : s((F t').points i', (F t').points j') = s((F t).points i, (F t).points j))
    (hts : t ∈ Δ.symTriangles) :
    cubicBlossom (subTriPoly Δ (ssBasisEdgeInterior Δ q t t' i j k i' j' k' hij hij') t
      ((F t).points i) ((F t).points k)
      (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hik))
      ((F t).points i) ((F t).points j) ((F t).points k) = 0 := by
  classical
  have hcol_j : Collinear ℝ ({(F t).points j, Δ.triSplit t,
      Δ.edgeSplit s((F t).points i, (F t).points k)} : Set E2) :=
    Sym2.eq_swap ▸ ((Δ.mem_symTriangles_iff).mp hts) hik.symm hjk.symm hij
  rw [cubicBlossom_comm23,
    cubicBlossom_subTriPoly_eq_nu_beta Δ _ hik hcol_j,
    betaSubTri_ssBasisEdgeInterior Δ q hne hij hik hjk hij' hik' hjk' he_eq t ⟨(i, k), hik⟩,
    edgeNeighborBeta_ssBasisEdgeInterior Δ q hne hij hik hjk hij' hik' hjk' he_eq t ⟨(i, k), hik⟩]
  simp [hne, hik.symm, hjk.symm]

/-- Symmetry of `ssBasisEdgeInterior` under swapping the edge endpoints `(i, j) ↔ (j, i)`. -/
theorem ssBasisEdgeInterior_swap (q : VertexTriangles Δ) (t t' : ι)
    (i j k i' j' k' : Fin 3) (hij : i ≠ j) (hij' : i' ≠ j') :
    ssBasisEdgeInterior Δ q t t' j i k i' j' k' hij.symm hij' =
      ssBasisEdgeInterior Δ q t t' i j k i' j' k' hij hij' := by
  dsimp only [ssBasisEdgeInterior]
  simp only [Sym2.eq_swap, add_comm]

end InteriorEdgeBasisC2

end Papers.arxiv_2411_05170
