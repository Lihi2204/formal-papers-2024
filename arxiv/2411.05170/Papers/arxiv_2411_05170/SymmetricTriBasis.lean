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

public import Papers.arxiv_2411_05170.SuperSmoothBasis

/-!
# Boundary-Edge and Symmetric-Triangle Super-Smooth B-Splines

This module formalizes Sections 4.3 and 4.4 (`lines 575--670`) of Grošelj and Speleers
(`arXiv:2411.05170v1`): the boundary-edge weights $\omega_{ij,k}$ and recombined boundary-edge
B-splines $B_{ij,k}^e, B_{ij}^e$ (Lemma 11, Proposition 12, `\eqref{eq:blossom_bound_be}`), the
unified edge B-splines $B_{ij,k}^e$, and the symmetric-triangle B-splines $B_{ijk}^t$
(Propositions 13 and 14).

## Main declarations (`namespace Papers.arxiv_2411_05170`)

- **Boundary-edge weights & basis functions (Section 4.3)**: `omegaPointBoundary`,
  `omegaWeightBoundary`, `omegaWeightBoundary_nonneg`, `omegaWeightBoundary_le_one`,
  `omegaPointBoundary_spec`, `lem_relations_omega_nu_boundary` (Lemma 11),
  `ssBasisEdgeBoundaryInner`, `ssBasisEdgeBoundary`, `pro_c2_smoothness_bbe` (Proposition 12),
  `blossom_bound_be_t1`, `blossom_bound_be_t2`.
- **Unified edge B-splines**: `ssBasisEdge`, `ssBasisEdge_eq_interior`,
  `ssBasisEdge_eq_boundary`, `ssBasisEdge_swap`, `ssBasisEdge_nonneg`,
  `ssBasisEdge_eq_zero_of_notMem`, `blossom_ssBasisEdge_own_same`,
  `blossom_ssBasisEdge_own_other`, `blossom_ssBasisEdge_adj`.
- **Symmetric-triangle B-splines (Section 4.4)**: `ssBasisSymTri`, `ssBasisSymTri_perm`,
  `ssBasisSymTri_nonneg`, `ssBasisSymTri_eq_zero_of_notMem`, `pro_c2_smoothness_t_bt`
  (Proposition 13), `pro_c2_smoothness_nt_bt` (Proposition 14).

## Source correspondence

- `ps3_symmetries.tex` (`arXiv:2411.05170v1`), Sections 4.3--4.4
  (`lines 575--670`).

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
private lemma psMid_def {ι : Type*} [Fintype ι] {F : ι → Affine.Triangle ℝ E2}
    (Δ : PowellSabinRefinement F) (a : ι × SubTriIdx) :
    psMid Δ a = Δ.edgeSplit (psEdge F a) := rfl
private lemma subTriSwap_def (p : SubTriIdx) : subTriSwap p = ⟨(p.1.2, p.1.1), p.2.symm⟩ := rfl

private lemma sum_fin3_perm {M : Type*} [AddCommMonoid M] (f : Fin 3 → M)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ m : Fin 3, f m = f i + f j + f k := by
  have hk : Finset.erase (Finset.erase Finset.univ i) j = {k} := by
    ext m; simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_singleton, and_true]
    revert hij hik hjk; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> decide
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    hk, Finset.sum_singleton, add_assoc]

private lemma triSplit_eq_bary_edgeSplit_of_sym
    {ι : Type*} [Fintype ι] {F : ι → Affine.Triangle ℝ E2}
    (Δ : PowellSabinRefinement F) {t : ι} (hsym : Δ.IsSymmetricallyRefined t)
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
      Δ.triSplitBary t j := by field_simp [hγij_ne]
  rw [c1, c2]

private lemma notMem_triEdgeSet_of_boundary {ι : Type*} [Fintype ι]
    {F : ι → Affine.Triangle ℝ E2} (Δ : PowellSabinRefinement F) {t s : ι} (hst : s ≠ t)
    {e : Sym2 E2} (ht : e ∈ SimplexSpline.triEdgeSet (F t)) (he : e ∈ boundaryEdges F) :
    e ∉ SimplexSpline.triEdgeSet (F s) := by
  classical
  intro hs_mem
  have hcard1 := (mem_boundaryEdges_iff_card_attachedTriangles Δ.conformal
    (boundaryEdges_subset_triEdges F he)).mp he
  have hsub : ({t, s} : Finset ι) ⊆ attachedTriangles F e := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> exact mem_attachedTriangles_iff.mpr (by assumption)
  have := Finset.card_le_card hsub
  rw [Finset.card_pair hst.symm, hcard1] at this; omega

private lemma psEdge_boundary_of_not_other {ι : Type*} [Fintype ι]
    {F : ι → Affine.Triangle ℝ E2} (Δ : PowellSabinRefinement F) {s : ι} {p : SubTriIdx}
    (hex : ¬ ∃ u : ι, u ≠ s ∧ psEdge F (s, p) ∈ SimplexSpline.triEdgeSet (F u)) :
    psEdge F (s, p) ∈ boundaryEdges F := by
  classical
  rw [mem_boundaryEdges_iff_card_attachedTriangles Δ.conformal
    ((SimplexSpline.mem_triEdges_iff F).mpr
      ⟨s, SimplexSpline.edge_mem_triEdgeSet_of_ne (F s) p.2⟩)]
  refine Finset.card_eq_one.mpr ⟨s, Finset.eq_singleton_iff_unique_mem.mpr
    ⟨mem_attachedTriangles_iff.mpr (SimplexSpline.edge_mem_triEdgeSet_of_ne (F s) p.2),
      fun u hu ↦ by by_contra hus; exact hex ⟨u, hus, mem_attachedTriangles_iff.mp hu⟩⟩⟩

private lemma psEdge_notMem_triEdges_other_imp {ι : Type*} [Fintype ι]
    {F : ι → Affine.Triangle ℝ E2} (Δ : PowellSabinRefinement F) {s t : ι} (hst : s ≠ t)
    {i j : Fin 3} (hij : i ≠ j) {p : SubTriIdx}
    (he : s((F t).points i, (F t).points j) ∈ boundaryEdges F)
    (heq : s(psPt0 F (s, p), psMid Δ (s, p)) =
      s((F t).points i, Δ.edgeSplit s((F t).points i, (F t).points j)) ∨
      s(psPt0 F (s, p), psMid Δ (s, p)) =
      s((F t).points j, Δ.edgeSplit s((F t).points i, (F t).points j))) : False := by
  have he_tri : s((F t).points i, (F t).points j) ∈ SimplexSpline.triEdges F :=
    (SimplexSpline.mem_triEdges_iff F).mpr ⟨t, SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij⟩
  have hp_tri : psEdge F (s, p) ∈ SimplexSpline.triEdges F :=
    (SimplexSpline.mem_triEdges_iff F).mpr
      ⟨s, SimplexSpline.edge_mem_triEdgeSet_of_ne (F s) p.2⟩
  have hne_m := Δ.edgeSplit_notMem_triVertices he_tri
  rw [psMid_def, psPt0_def] at heq
  rcases heq with h | h <;> rw [Sym2.eq_iff] at h
  · rcases h with ⟨_, hm⟩ | ⟨hv, _⟩
    · have hpe := Δ.edgeSplit_injOn_triEdges hp_tri he_tri hm
      exact notMem_triEdgeSet_of_boundary Δ hst (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij)
        he (hpe ▸ SimplexSpline.edge_mem_triEdgeSet_of_ne (F s) p.2)
    · exact hne_m (hv ▸ SimplexSpline.point_mem_triVertices F s p.1.1)
  · rcases h with ⟨_, hm⟩ | ⟨hv, _⟩
    · have hpe := Δ.edgeSplit_injOn_triEdges hp_tri he_tri hm
      exact notMem_triEdgeSet_of_boundary Δ hst (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij)
        he (hpe ▸ SimplexSpline.edge_mem_triEdgeSet_of_ne (F s) p.2)
    · exact hne_m (hv ▸ SimplexSpline.point_mem_triVertices F s p.1.1)

/-! ### 1. Basis Functions Associated with Boundary Edges (Section 4.3) -/

section BoundaryEdgeBasisC2

variable {ι : Type*} [Fintype ι]
variable {F : ι → Affine.Triangle ℝ E2}
variable (Δ : PowellSabinRefinement F)

/-- The extension point $w_{ij,k}$ (`\eqref{eq:w_point_boundary}`) for a boundary edge $e_{ij}$
of triangle $t = t_{ijk}$ (opposite vertex index `k`): $w_{ij,k} = v_k$ if $t \in T_{\mathrm{S}}$,
and $w_{ij,k} = v_{ijk}$ otherwise. -/
@[expose] noncomputable def omegaPointBoundary (t : ι) (k : Fin 3) : E2 :=
  by classical exact if t ∈ Δ.symTriangles then (F t).points k else Δ.triSplit t

/-- Definitional unfolding of `omegaPointBoundary`. -/
theorem omegaPointBoundary_def (t : ι) (k : Fin 3) :
    omegaPointBoundary Δ t k = by
      classical exact if t ∈ Δ.symTriangles then (F t).points k else Δ.triSplit t := rfl

/-- The convex weight $\omega_{ij,k} \in [0, 1]$ (`\eqref{eq:w_point_boundary}`) for a boundary
edge $e_{ij}$ of triangle $t = t_{ijk}$ (opposite vertex index `k`). -/
@[expose] noncomputable def omegaWeightBoundary (t : ι) (k : Fin 3) : ℝ :=
  by classical exact if t ∈ Δ.symTriangles then 1 - Δ.triSplitBary t k else 0

/-- When $t \notin T_{\mathrm{S}}$, $\omega_{ij,k} = 0$. -/
theorem omegaWeightBoundary_eq_zero_of_notMem {t : ι} (ht : t ∉ Δ.symTriangles) (k : Fin 3) :
    omegaWeightBoundary Δ t k = 0 := by
  classical simp [omegaWeightBoundary, ht]

/-- Nonnegativity of the boundary weight $\omega_{ij,k}$. -/
theorem omegaWeightBoundary_nonneg (t : ι) (k : Fin 3) :
    0 ≤ omegaWeightBoundary Δ t k := by
  classical
  dsimp only [omegaWeightBoundary]
  split_ifs
  · have hs := Δ.sum_triSplitBary t
    have hsum := sum_fin3_perm (Δ.triSplitBary t)
      (by fin_cases k <;> decide : k ≠ k + 1)
      (by fin_cases k <;> decide : k ≠ k + 2)
      (by fin_cases k <;> decide : k + 1 ≠ k + 2)
    linarith [Δ.triSplitBary_pos t (k + 1), Δ.triSplitBary_pos t (k + 2)]
  · exact le_rfl

/-- Upper bound $\omega_{ij,k} \le 1$. -/
theorem omegaWeightBoundary_le_one (t : ι) (k : Fin 3) :
    omegaWeightBoundary Δ t k ≤ 1 := by
  classical
  dsimp only [omegaWeightBoundary]
  split_ifs
  · linarith [Δ.triSplitBary_pos t k]
  · exact zero_le_one

/-- **Equation `(eq:w_point_boundary)`**:
$v_{ijk} = (1 - \omega_{ij,k}) w_{ij,k} + \omega_{ij,k} v_{ij}$. -/
theorem omegaPointBoundary_spec {t : ι} {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Δ.triSplit t =
      (1 - omegaWeightBoundary Δ t k) • omegaPointBoundary Δ t k +
        omegaWeightBoundary Δ t k • Δ.edgeSplit s((F t).points i, (F t).points j) := by
  classical
  dsimp only [omegaWeightBoundary, omegaPointBoundary]
  by_cases hts : t ∈ Δ.symTriangles
  · rw [ite_eq_left hts, ite_eq_left hts, sub_sub_cancel, add_comm]
    exact triSplit_eq_bary_edgeSplit_of_sym Δ ((Δ.mem_symTriangles_iff).mp hts) hij hik hjk
  · rw [ite_eq_right hts, ite_eq_right hts]; module

/-- **Lemma 11**: for a boundary edge $e_{ij} \in E^b$,
when $v_k, v_{ijk}, v_{ij}$ are collinear and $w_{ij,k} = v_k$ (i.e. $t \in T_{\mathrm{S}}$),
$(1 - \nu_{ij,k})(1 - \omega_{ij,k}) = 1$. -/
theorem lem_relations_omega_nu_boundary {t : ι} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (he : s((F t).points i, (F t).points j) ∈ boundaryEdges F)
    (hts : t ∈ Δ.symTriangles) :
    (1 - nuWeight Δ t ((F t).points i) ((F t).points j) ((F t).points k)) *
      (1 - omegaWeightBoundary Δ t k) = 1 := by
  classical
  let vi := (F t).points i
  let vj := (F t).points j
  let vk := (F t).points k
  let e := s(vi, vj)
  have ht : e ∈ SimplexSpline.triEdgeSet (F t) :=
    SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij
  have hcol : Collinear ℝ ({vk, Δ.triSplit t, Δ.edgeSplit e} : Set E2) :=
    ((Δ.mem_symTriangles_iff).mp hts) hij hik hjk
  have hnu := nuWeight_spec_boundary Δ he ht hcol
  have hw := omegaPointBoundary_spec Δ (t := t) hij hik hjk
  simp only [omegaPointBoundary, ite_eq_left hts] at hw
  set nu := nuWeight Δ t vi vj vk
  set om := omegaWeightBoundary Δ t k
  have hvk_eq : vk = ((1 - nu) * (1 - om)) • vk + ((1 - nu) * om + nu) • Δ.edgeSplit e := by
    calc vk = (1 - nu) • Δ.triSplit t + nu • Δ.edgeSplit e := hnu
      _ = (1 - nu) • ((1 - om) • vk + om • Δ.edgeSplit e) + nu • Δ.edgeSplit e := by rw [← hw]
      _ = ((1 - nu) * (1 - om)) • vk + ((1 - nu) * om + nu) • Δ.edgeSplit e := by module
  have hdiff : (((1 - nu) * (1 - om)) - 1) • (vk - Δ.edgeSplit e) = 0 := by
    have hc2 : (1 - nu) * om + nu = 1 - (1 - nu) * (1 - om) := by ring
    calc (((1 - nu) * (1 - om)) - 1) • (vk - Δ.edgeSplit e)
        = ((1 - nu) * (1 - om)) • vk + (1 - (1 - nu) * (1 - om)) • Δ.edgeSplit e - vk := by
            module
      _ = ((1 - nu) * (1 - om)) • vk + ((1 - nu) * om + nu) • Δ.edgeSplit e - vk := by rw [hc2]
      _ = vk - vk := by rw [← hvk_eq]
      _ = 0 := sub_self vk
  have hvk_ne : vk ≠ Δ.edgeSplit e := by
    intro heq
    have hmem : vk ∈ segment ℝ vi vj := by
      rw [heq]
      exact openSegment_subset_segment ℝ vi vj
        (Δ.edgeSplit_mem_openSegment ((SimplexSpline.mem_triEdges_iff F).mpr ⟨t, ht⟩))
    have htb := triBary_segment_eq_zero (F t)
      (by rw [triBary_points (F t) i k]; simp [hik])
      (by rw [triBary_points (F t) j k]; simp [hjk]) hmem
    rw [triBary_points (F t) k k] at htb; simp at htb
  have hzero := (smul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hvk_ne)
  linarith

/-- Helper constructing the Powell--Sabin boundary-edge element in `Δ.psBoundaryEdges` for
`(t, p)` when `psEdge F (t, p) ∈ boundaryEdges F`. -/
@[expose] noncomputable def mkPsBoundaryEdge (t : ι) (p : SubTriIdx)
    (he : psEdge F (t, p) ∈ boundaryEdges F) : Δ.psBoundaryEdges :=
  ⟨s(psPt0 F (t, p), psMid Δ (t, p)),
    (Δ.mem_psBoundaryEdges_iff).mpr ⟨psEdge F (t, p), he, psPt0 F (t, p),
      Sym2.mem_mk_left _ _, rfl⟩⟩

private lemma mkPsBoundaryEdge_val (t : ι) {i j : Fin 3} (hij : i ≠ j)
    (he : psEdge F (t, ⟨(i, j), hij⟩) ∈ boundaryEdges F) :
    (mkPsBoundaryEdge Δ t ⟨(i, j), hij⟩ he).1 =
      s((F t).points i, Δ.edgeSplit s((F t).points i, (F t).points j)) := rfl

theorem mkPsBoundaryEdge_coe (t : ι) (p : SubTriIdx)
    (he : psEdge F (t, p) ∈ boundaryEdges F) :
    (mkPsBoundaryEdge Δ t p he : Sym2 E2) = s(psPt0 F (t, p), psMid Δ (t, p)) := rfl

/-- Boundary-edge super-smooth B-spline $B_{ij,k}^e$ (`\eqref{eq:basis_e_boundary_t}`) for a
boundary edge $e_{ij}$ of triangle $t = t_{ijk}$ (opposite index `k`). -/
@[expose] noncomputable def ssBasisEdgeBoundaryInner (q : VertexTriangles Δ) (t : ι)
    (i j k : Fin 3) (hij : i ≠ j) : C1SplineSpace Δ :=
  let om := omegaWeightBoundary Δ t k
  (1 - om) • (c1BasisSubTri Δ q (t, ⟨(i, j), hij⟩) + c1BasisSubTri Δ q (t, ⟨(j, i), hij.symm⟩))

theorem ssBasisEdgeBoundaryInner_def (q : VertexTriangles Δ) (t : ι)
    (i j k : Fin 3) (hij : i ≠ j) :
    ssBasisEdgeBoundaryInner Δ q t i j k hij =
      (1 - omegaWeightBoundary Δ t k) •
        (c1BasisSubTri Δ q (t, ⟨(i, j), hij⟩) +
          c1BasisSubTri Δ q (t, ⟨(j, i), hij.symm⟩)) := rfl

/-- Boundary-edge super-smooth B-spline $B_{ij}^e$ (`\eqref{eq:basis_e_boundary_e}`) for a
boundary edge $e_{ij}$ of triangle $t = t_{ijk}$ (opposite index `k`). -/
@[expose] noncomputable def ssBasisEdgeBoundary (q : VertexTriangles Δ) (t : ι)
    (i j k : Fin 3) (hij : i ≠ j)
    (he : s((F t).points i, (F t).points j) ∈ boundaryEdges F) : C1SplineSpace Δ :=
  let om := omegaWeightBoundary Δ t k
  let e₁ := mkPsBoundaryEdge Δ t ⟨(i, j), hij⟩ he
  let e₂ := mkPsBoundaryEdge Δ t ⟨(j, i), hij.symm⟩ (by
    rwa [psEdge_def, psPt0_def, psPt1_def, Sym2.eq_swap])
  (c1BasisBdryEdge Δ q e₁ + c1BasisBdryEdge Δ q e₂) +
    om • (c1BasisSubTri Δ q (t, ⟨(i, j), hij⟩) + c1BasisSubTri Δ q (t, ⟨(j, i), hij.symm⟩))

theorem ssBasisEdgeBoundary_def (q : VertexTriangles Δ) (t : ι)
    (i j k : Fin 3) (hij : i ≠ j)
    (he : s((F t).points i, (F t).points j) ∈ boundaryEdges F) :
    ssBasisEdgeBoundary Δ q t i j k hij he =
      (c1BasisBdryEdge Δ q (mkPsBoundaryEdge Δ t ⟨(i, j), hij⟩ he) +
        c1BasisBdryEdge Δ q (mkPsBoundaryEdge Δ t ⟨(j, i), hij.symm⟩
          (by rwa [psEdge_def, psPt0_def, psPt1_def, Sym2.eq_swap]))) +
      omegaWeightBoundary Δ t k •
        (c1BasisSubTri Δ q (t, ⟨(i, j), hij⟩) +
          c1BasisSubTri Δ q (t, ⟨(j, i), hij.symm⟩)) := rfl

/-- Evaluation of `betaSubTri Δ (s, p)` on `ssBasisEdgeBoundaryInner`. -/
theorem betaSubTri_ssBasisEdgeBoundaryInner [DecidableEq ι] (q : VertexTriangles Δ)
    (t : ι) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (s : ι) (p : SubTriIdx) :
    betaSubTri Δ (s, p) (ssBasisEdgeBoundaryInner Δ q t i j k hij) =
      if s = t ∧ (p.1 = (i, j) ∨ p.1 = (j, i)) then
        1 - omegaWeightBoundary Δ t k
      else 0 := by
  rcases p with ⟨⟨p1, p2⟩, hp_ne⟩
  dsimp only [ssBasisEdgeBoundaryInner]
  simp only [map_add, map_smul, betaSubTri_c1BasisSubTri, Subtype.ext_iff, Prod.mk.injEq]
  by_cases hst : s = t
  · subst hst
    simp only [true_and, smul_eq_mul]
    rcases fin3_mem_perm hij hik hjk p1 with rfl | rfl | rfl <;>
      rcases fin3_mem_perm hij hik hjk p2 with rfl | rfl | rfl <;>
      simp [hij, hij.symm, hik.symm, hjk.symm]
  · simp [hst]

/-- Evaluation of `betaBdryEdge Δ e` on `ssBasisEdgeBoundaryInner` (always `0`). -/
theorem betaBdryEdge_ssBasisEdgeBoundaryInner (q : VertexTriangles Δ) (t : ι)
    (i j k : Fin 3) (hij : i ≠ j) (e : Δ.psBoundaryEdges) :
    betaBdryEdge Δ e (ssBasisEdgeBoundaryInner Δ q t i j k hij) = 0 := by
  dsimp only [ssBasisEdgeBoundaryInner]; simp

/-- Evaluation of `edgeNeighborBeta Δ s p` on `ssBasisEdgeBoundaryInner` (always `0`). -/
theorem edgeNeighborBeta_ssBasisEdgeBoundaryInner (q : VertexTriangles Δ)
    (t : ι) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (he : s((F t).points i, (F t).points j) ∈ boundaryEdges F)
    (s : ι) (p : SubTriIdx) :
    edgeNeighborBeta Δ s p (ssBasisEdgeBoundaryInner Δ q t i j k hij) = 0 := by
  classical
  by_cases hex : ∃ u : ι, u ≠ s ∧ psEdge F (s, p) ∈ SimplexSpline.triEdgeSet (F u)
  · rcases hex with ⟨u, hus, hu_mem⟩
    obtain ⟨q₁, ⟨hq₁_1, hq₁_2⟩, _⟩ :=
      PowellSabinRefinement.existsUnique_subTriIdx_eq (F := F) u hu_mem
    rw [edgeNeighborBeta_eq_of_other Δ _ hus p q₁ hq₁_1 hq₁_2,
      betaSubTri_ssBasisEdgeBoundaryInner Δ q t hij hik hjk u q₁]
    split_ifs with h1
    · exfalso
      rcases h1 with ⟨rfl, hq⟩
      have hpe : psEdge F (s, p) = s((F u).points i, (F u).points j) := by
        have hp_u : s((F u).points q₁.1.1, (F u).points q₁.1.2) =
            s((F u).points i, (F u).points j) := by
          rcases hq with h | h <;> simp [h, Sym2.eq_swap]
        rw [psEdge_def, ← hq₁_1, ← hq₁_2, hp_u]
      have hsp_mem : psEdge F (s, p) ∈ SimplexSpline.triEdgeSet (F s) := psEdge_mem_triEdgeSet' s p
      exact notMem_triEdgeSet_of_boundary Δ hus.symm
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F u) hij) he (hpe ▸ hsp_mem)
    · rfl
  · have hbd := psEdge_boundary_of_not_other Δ hex
    let e' : Δ.psBoundaryEdges := mkPsBoundaryEdge Δ s p hbd
    rw [edgeNeighborBeta_eq_boundary Δ p hbd e' rfl,
      betaBdryEdge_ssBasisEdgeBoundaryInner]

/-- Evaluation of `betaSubTri Δ (s, p)` on `ssBasisEdgeBoundary`. -/
theorem betaSubTri_ssBasisEdgeBoundary [DecidableEq ι] (q : VertexTriangles Δ)
    (t : ι) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (he : s((F t).points i, (F t).points j) ∈ boundaryEdges F)
    (s : ι) (p : SubTriIdx) :
    betaSubTri Δ (s, p) (ssBasisEdgeBoundary Δ q t i j k hij he) =
      if s = t ∧ (p.1 = (i, j) ∨ p.1 = (j, i)) then
        omegaWeightBoundary Δ t k
      else 0 := by
  rcases p with ⟨⟨p1, p2⟩, hp_ne⟩
  dsimp only [ssBasisEdgeBoundary]
  simp only [map_add, map_smul, betaSubTri_c1BasisBdryEdge, betaSubTri_c1BasisSubTri,
    Subtype.ext_iff, Prod.mk.injEq]
  by_cases hst : s = t
  · subst hst
    simp only [true_and, smul_eq_mul, zero_add]
    rcases fin3_mem_perm hij hik hjk p1 with rfl | rfl | rfl <;>
      rcases fin3_mem_perm hij hik hjk p2 with rfl | rfl | rfl <;>
      simp [hij, hij.symm, hik.symm, hjk.symm]
  · simp [hst]

/-- Evaluation of `betaBdryEdge Δ e'` on `ssBasisEdgeBoundary`. -/
theorem betaBdryEdge_ssBasisEdgeBoundary (q : VertexTriangles Δ)
    (t : ι) {i j k : Fin 3} (hij : i ≠ j)
    (he : s((F t).points i, (F t).points j) ∈ boundaryEdges F)
    (e' : Δ.psBoundaryEdges) :
    betaBdryEdge Δ e' (ssBasisEdgeBoundary Δ q t i j k hij he) =
      if e'.1 = s((F t).points i, Δ.edgeSplit s((F t).points i, (F t).points j)) ∨
         e'.1 = s((F t).points j, Δ.edgeSplit s((F t).points i, (F t).points j)) then
        1
      else 0 := by
  dsimp only [ssBasisEdgeBoundary]
  simp only [map_add, map_smul, betaBdryEdge_c1BasisBdryEdge, betaBdryEdge_c1BasisSubTri,
    Subtype.ext_iff, mkPsBoundaryEdge_val, smul_eq_mul, mul_zero, add_zero]
  by_cases h1 : e'.1 = s((F t).points i, Δ.edgeSplit s((F t).points i, (F t).points j))
  · have h2 : e'.1 ≠ s((F t).points j, Δ.edgeSplit s((F t).points j, (F t).points i)) := by
      intro heq
      rw [h1, Sym2.eq_iff] at heq
      rcases heq with ⟨hij', _⟩ | ⟨_, hmi⟩
      · exact hij ((F t).independent.injective hij')
      · have hne_m := Δ.edgeSplit_notMem_triVertices
          ((SimplexSpline.mem_triEdges_iff F).mpr
            ⟨t, SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij⟩)
        exact hne_m (hmi.symm ▸ SimplexSpline.point_mem_triVertices F t j)
    rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (Or.inl h1), add_zero]
  · by_cases h2 : e'.1 = s((F t).points j, Δ.edgeSplit s((F t).points i, (F t).points j))
    · have h2' : e'.1 = s((F t).points j, Δ.edgeSplit s((F t).points j, (F t).points i)) := by
        simpa [Sym2.eq_swap] using h2
      rw [ite_eq_right h1, ite_eq_left h2', ite_eq_left (Or.inr h2), zero_add]
    · have h2' : e'.1 ≠ s((F t).points j, Δ.edgeSplit s((F t).points j, (F t).points i)) := by
        simpa [Sym2.eq_swap] using h2
      rw [ite_eq_right h1, ite_eq_right h2', ite_eq_right (not_or.mpr ⟨h1, h2⟩), add_zero]

/-- Evaluation of `edgeNeighborBeta Δ s p` on `ssBasisEdgeBoundary`. -/
theorem edgeNeighborBeta_ssBasisEdgeBoundary [DecidableEq ι] (q : VertexTriangles Δ)
    (t : ι) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (he : s((F t).points i, (F t).points j) ∈ boundaryEdges F)
    (s : ι) (p : SubTriIdx) :
    edgeNeighborBeta Δ s p (ssBasisEdgeBoundary Δ q t i j k hij he) =
      if s = t ∧ (p.1 = (i, j) ∨ p.1 = (j, i)) then 1 else 0 := by
  by_cases hex : ∃ u : ι, u ≠ s ∧ psEdge F (s, p) ∈ SimplexSpline.triEdgeSet (F u)
  · rcases hex with ⟨u, hus, hu_mem⟩
    obtain ⟨q₁, ⟨hq₁_1, hq₁_2⟩, _⟩ :=
      PowellSabinRefinement.existsUnique_subTriIdx_eq (F := F) u hu_mem
    rw [edgeNeighborBeta_eq_of_other Δ _ hus p q₁ hq₁_1 hq₁_2,
      betaSubTri_ssBasisEdgeBoundary Δ q t hij hik hjk he u q₁]
    have hnot1 : ¬ (u = t ∧ (q₁.1 = (i, j) ∨ q₁.1 = (j, i))) := by
      rintro ⟨rfl, hq⟩
      have hpe : psEdge F (s, p) = s((F u).points i, (F u).points j) := by
        have hq_u : s((F u).points q₁.1.1, (F u).points q₁.1.2) =
            s((F u).points i, (F u).points j) := by
          rcases hq with h | h <;> simp [h, Sym2.eq_swap]
        rw [psEdge_def, ← hq₁_1, ← hq₁_2, hq_u]
      exact notMem_triEdgeSet_of_boundary Δ hus.symm
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F u) hij) he
        (hpe ▸ psEdge_mem_triEdgeSet' s p)
    have hnot2 : ¬ (s = t ∧ (p.1 = (i, j) ∨ p.1 = (j, i))) := by
      rintro ⟨rfl, hp⟩
      have hpe : psEdge F (s, p) = s((F s).points i, (F s).points j) := by
        rw [psEdge_def, psPt0_def, psPt1_def]
        rcases hp with h | h <;> simp [h, Sym2.eq_swap]
      exact notMem_triEdgeSet_of_boundary Δ hus
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F s) hij) he (hpe ▸ hu_mem)
    rw [ite_eq_right hnot1, ite_eq_right hnot2]
  · have hbd := psEdge_boundary_of_not_other Δ hex
    let e' : Δ.psBoundaryEdges := mkPsBoundaryEdge Δ s p hbd
    rw [edgeNeighborBeta_eq_boundary Δ p hbd e' rfl,
      betaBdryEdge_ssBasisEdgeBoundary Δ q t hij he]
    dsimp only [e', mkPsBoundaryEdge]
    by_cases hst : s = t
    · subst hst
      by_cases hp : p.1 = (i, j) ∨ p.1 = (j, i)
      · have hcond : s(psPt0 F (s, p), psMid Δ (s, p)) =
            s((F s).points i, Δ.edgeSplit s((F s).points i, (F s).points j)) ∨
          s(psPt0 F (s, p), psMid Δ (s, p)) =
            s((F s).points j, Δ.edgeSplit s((F s).points i, (F s).points j)) := by
          rcases p with ⟨⟨p1, p2⟩, _⟩
          simp only at hp
          rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · left; rw [psMid_def, psEdge_def, psPt0_def, psPt1_def]
          · right
            rw [psMid_def, psEdge_def, psPt0_def, psPt1_def,
              show s((F s).points j, (F s).points i) = s((F s).points i, (F s).points j) from
                Sym2.eq_swap]
        simp only [hp, true_and, hcond, ↓reduceIte]
      · have hnot : ¬ (s(psPt0 F (s, p), psMid Δ (s, p)) =
            s((F s).points i, Δ.edgeSplit s((F s).points i, (F s).points j)) ∨
          s(psPt0 F (s, p), psMid Δ (s, p)) =
            s((F s).points j, Δ.edgeSplit s((F s).points i, (F s).points j))) := by
          have he_tri : s((F s).points i, (F s).points j) ∈ SimplexSpline.triEdges F :=
            (SimplexSpline.mem_triEdges_iff F).mpr
              ⟨s, SimplexSpline.edge_mem_triEdgeSet_of_ne (F s) hij⟩
          have hp_tri : psEdge F (s, p) ∈ SimplexSpline.triEdges F :=
            (SimplexSpline.mem_triEdges_iff F).mpr ⟨s, psEdge_mem_triEdgeSet' s p⟩
          have hne_m := Δ.edgeSplit_notMem_triVertices he_tri
          have hpe_ne : psEdge F (s, p) ≠ s((F s).points i, (F s).points j) := by
            intro hpe
            rw [psEdge_def, psPt0_def, psPt1_def, Sym2.eq_iff] at hpe
            rcases hpe with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · exact hp (Or.inl (Prod.ext ((F s).independent.injective e1)
                ((F s).independent.injective e2)))
            · exact hp (Or.inr (Prod.ext ((F s).independent.injective e1)
                ((F s).independent.injective e2)))
          rw [psMid_def, psPt0_def]
          rintro (h | h) <;> rw [Sym2.eq_iff] at h
          · rcases h with ⟨_, hm⟩ | ⟨hv, _⟩
            · exact hpe_ne (Δ.edgeSplit_injOn_triEdges hp_tri he_tri hm)
            · exact hne_m (hv ▸ SimplexSpline.point_mem_triVertices F s p.1.1)
          · rcases h with ⟨_, hm⟩ | ⟨hv, _⟩
            · exact hpe_ne (Δ.edgeSplit_injOn_triEdges hp_tri he_tri hm)
            · exact hne_m (hv ▸ SimplexSpline.point_mem_triVertices F s p.1.1)
        simp only [hp, true_and, hnot, ↓reduceIte]
    · have hnot : ¬ (s(psPt0 F (s, p), psMid Δ (s, p)) =
          s((F t).points i, Δ.edgeSplit s((F t).points i, (F t).points j)) ∨
        s(psPt0 F (s, p), psMid Δ (s, p)) =
          s((F t).points j, Δ.edgeSplit s((F t).points i, (F t).points j))) :=
        fun h ↦ psEdge_notMem_triEdges_other_imp Δ hst hij he h
      simp only [hst, false_and, hnot, ↓reduceIte]

/-- Nonnegativity of `ssBasisEdgeBoundaryInner` on $\Omega$. -/
theorem ssBasisEdgeBoundaryInner_nonneg (q : VertexTriangles Δ) (t : ι)
    (i j k : Fin 3) (hij : i ≠ j) (x : SimplexSpline.triDomain F) :
    0 ≤ (ssBasisEdgeBoundaryInner Δ q t i j k hij).1 x := by
  have h1 := sub_nonneg.mpr (omegaWeightBoundary_le_one Δ t k)
  dsimp only [ssBasisEdgeBoundaryInner, Submodule.coe_smul, Submodule.coe_add, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul]
  exact mul_nonneg h1
    (add_nonneg (c1BasisSubTri_nonneg Δ q _ x) (c1BasisSubTri_nonneg Δ q _ x))

/-- Nonnegativity of `ssBasisEdgeBoundary` on $\Omega$. -/
theorem ssBasisEdgeBoundary_nonneg (q : VertexTriangles Δ) (t : ι)
    (i j k : Fin 3) (hij : i ≠ j)
    (he : s((F t).points i, (F t).points j) ∈ boundaryEdges F)
    (x : SimplexSpline.triDomain F) :
    0 ≤ (ssBasisEdgeBoundary Δ q t i j k hij he).1 x := by
  have h0 := omegaWeightBoundary_nonneg Δ t k
  dsimp only [ssBasisEdgeBoundary, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  exact add_nonneg
    (add_nonneg (c1BasisBdryEdge_nonneg Δ q _ x) (c1BasisBdryEdge_nonneg Δ q _ x))
    (mul_nonneg h0 (add_nonneg (c1BasisSubTri_nonneg Δ q _ x) (c1BasisSubTri_nonneg Δ q _ x)))

/-- Local support of `ssBasisEdgeBoundaryInner`: vanishes on every macro-triangle $s \ne t$. -/
theorem ssBasisEdgeBoundaryInner_eq_zero_of_notMem (q : VertexTriangles Δ) {t : ι}
    (i j k : Fin 3) (hij : i ≠ j)
    (he : s((F t).points i, (F t).points j) ∈ boundaryEdges F)
    {s : ι} (hst : s ≠ t) {x : E2} (hx : x ∈ (F s).closedSimplex) :
    (ssBasisEdgeBoundaryInner Δ q t i j k hij).1 ⟨x, Set.mem_iUnion.mpr ⟨s, hx⟩⟩ = 0 := by
  have hnot := notMem_triEdgeSet_of_boundary Δ hst
    (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij) he
  dsimp only [ssBasisEdgeBoundaryInner, Submodule.coe_smul, Submodule.coe_add, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul]
  rw [c1BasisSubTri_eq_zero_of_notMem Δ q (t, ⟨(i, j), hij⟩) hnot hx,
    c1BasisSubTri_eq_zero_of_notMem Δ q (t, ⟨(j, i), hij.symm⟩) (Sym2.eq_swap ▸ hnot) hx]
  ring

/-- Local support of `ssBasisEdgeBoundary`: vanishes on every macro-triangle $s \ne t$. -/
theorem ssBasisEdgeBoundary_eq_zero_of_notMem (q : VertexTriangles Δ) {t : ι}
    (i j k : Fin 3) (hij : i ≠ j)
    (he : s((F t).points i, (F t).points j) ∈ boundaryEdges F)
    {s : ι} (hst : s ≠ t) {x : E2} (hx : x ∈ (F s).closedSimplex) :
    (ssBasisEdgeBoundary Δ q t i j k hij he).1 ⟨x, Set.mem_iUnion.mpr ⟨s, hx⟩⟩ = 0 := by
  have hnot := notMem_triEdgeSet_of_boundary Δ hst
    (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij) he
  have hb_ne : ∀ (a : Fin 3) (p' : SubTriIdx),
      a = i ∨ a = j →
      s((F t).points a, Δ.edgeSplit s((F t).points i, (F t).points j)) ≠
        s((F s).points p'.1.1,
          Δ.edgeSplit s((F s).points p'.1.1, (F s).points p'.1.2)) := by
    intro a p' _ heq_s
    have he_tri : s((F t).points i, (F t).points j) ∈ SimplexSpline.triEdges F :=
      (SimplexSpline.mem_triEdges_iff F).mpr
        ⟨t, SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij⟩
    have hp_tri : s((F s).points p'.1.1, (F s).points p'.1.2) ∈ SimplexSpline.triEdges F :=
      (SimplexSpline.mem_triEdges_iff F).mpr
        ⟨s, SimplexSpline.edge_mem_triEdgeSet_of_ne (F s) p'.2⟩
    have hne_m := Δ.edgeSplit_notMem_triVertices he_tri
    rw [Sym2.eq_iff] at heq_s
    rcases heq_s with ⟨_, hm⟩ | ⟨_, hm⟩
    · exact hnot ((Δ.edgeSplit_injOn_triEdges he_tri hp_tri hm) ▸
        SimplexSpline.edge_mem_triEdgeSet_of_ne (F s) p'.2)
    · exact hne_m (hm ▸ SimplexSpline.point_mem_triVertices F s p'.1.1)
  dsimp only [ssBasisEdgeBoundary, Submodule.coe_add, Submodule.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [c1BasisBdryEdge_eq_zero_of_notMem Δ q _ (fun p' ↦ by
      rw [mkPsBoundaryEdge_val]; exact hb_ne i p' (Or.inl rfl)) hx,
    c1BasisBdryEdge_eq_zero_of_notMem Δ q _ (fun p' ↦ by
      rw [mkPsBoundaryEdge_val,
        show s((F t).points j, (F t).points i) = s((F t).points i, (F t).points j) from
          Sym2.eq_swap]
      exact hb_ne j p' (Or.inr rfl)) hx,
    c1BasisSubTri_eq_zero_of_notMem Δ q (t, ⟨(i, j), hij⟩) hnot hx,
    c1BasisSubTri_eq_zero_of_notMem Δ q (t, ⟨(j, i), hij.symm⟩) (Sym2.eq_swap ▸ hnot) hx]
  ring

/-- **Proposition 12**: for a boundary edge $e_{ij} \in E^b$ of
$t = t_{ijk}$, both $B_{ij,k}^e$ and $B_{ij}^e$ restricted to $t_{ijk}$ are $C^2$ smooth across
$[v_{ij}, v_{ijk}]$, $[v_{jk}, v_{ijk}]$, $[v_{ki}, v_{ijk}]$ and at $v_{ijk}$; moreover, if
$t_{ijk} \in T_{\mathrm{S}}$, then $B_{ij}^e$ restricted to $t_{ijk}$ is $C^2$ smooth. -/
theorem pro_c2_smoothness_bbe (q : VertexTriangles Δ) {t : ι}
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (he : s((F t).points i, (F t).points j) ∈ boundaryEdges F) :
    let B1 := ssBasisEdgeBoundaryInner Δ q t i j k hij
    let B2 := ssBasisEdgeBoundary Δ q t i j k hij he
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
  let B1 := ssBasisEdgeBoundaryInner Δ q t i j k hij
  let B2 := ssBasisEdgeBoundary Δ q t i j k hij he
  have hbisec1 : ∀ p : SubTriIdx,
      betaSubTri Δ (t, p) B1 = betaSubTri Δ (t, subTriSwap p) B1 ∧
      edgeNeighborBeta Δ t p B1 = edgeNeighborBeta Δ t (subTriSwap p) B1 := fun p ↦ by
    rw [betaSubTri_ssBasisEdgeBoundaryInner Δ q t hij hik hjk t p,
      betaSubTri_ssBasisEdgeBoundaryInner Δ q t hij hik hjk t (subTriSwap p),
      edgeNeighborBeta_ssBasisEdgeBoundaryInner Δ q t hij hik hjk he t p,
      edgeNeighborBeta_ssBasisEdgeBoundaryInner Δ q t hij hik hjk he t (subTriSwap p)]
    by_cases hp : p.1 = (i, j) ∨ p.1 = (j, i)
    · have hp' : (subTriSwap p).1 = (i, j) ∨ (subTriSwap p).1 = (j, i) := by
        rw [subTriSwap_def]; rcases hp with h | h <;> simp [h]
      simp [hp, hp']
    · have hp' : ¬ ((subTriSwap p).1 = (i, j) ∨ (subTriSwap p).1 = (j, i)) := by
        rintro (h | h) <;> apply hp <;> [right; left] <;>
          exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      simp [hp, hp']
  have hbisec2 : ∀ p : SubTriIdx,
      betaSubTri Δ (t, p) B2 = betaSubTri Δ (t, subTriSwap p) B2 ∧
      edgeNeighborBeta Δ t p B2 = edgeNeighborBeta Δ t (subTriSwap p) B2 := fun p ↦ by
    rw [betaSubTri_ssBasisEdgeBoundary Δ q t hij hik hjk he t p,
      betaSubTri_ssBasisEdgeBoundary Δ q t hij hik hjk he t (subTriSwap p),
      edgeNeighborBeta_ssBasisEdgeBoundary Δ q t hij hik hjk he t p,
      edgeNeighborBeta_ssBasisEdgeBoundary Δ q t hij hik hjk he t (subTriSwap p)]
    by_cases hp : p.1 = (i, j) ∨ p.1 = (j, i)
    · have hp' : (subTriSwap p).1 = (i, j) ∨ (subTriSwap p).1 = (j, i) := by
        rw [subTriSwap_def]; rcases hp with h | h <;> simp [h]
      simp [hp, hp']
    · have hp' : ¬ ((subTriSwap p).1 = (i, j) ∨ (subTriSwap p).1 = (j, i)) := by
        rintro (h | h) <;> apply hp <;> [right; left] <;>
          exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      simp [hp, hp']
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
  have hrel := lem_relations_omega_nu_boundary Δ hij hik hjk he hts
  have hswap_nu : nuWeight Δ t ((F t).points j) ((F t).points i) ((F t).points k) =
      nuWeight Δ t ((F t).points i) ((F t).points j) ((F t).points k) := by
    simp [nuWeight_def, Sym2.eq_swap]
  have hrel0 : (1 - nuWeight Δ t ((F t).points i) ((F t).points j) ((F t).points k)) *
      omegaWeightBoundary Δ t k +
      nuWeight Δ t ((F t).points i) ((F t).points j) ((F t).points k) = 0 := by
    have hlin : (1 - nuWeight Δ t ((F t).points i) ((F t).points j) ((F t).points k)) *
        omegaWeightBoundary Δ t k +
        nuWeight Δ t ((F t).points i) ((F t).points j) ((F t).points k) =
        1 - (1 - nuWeight Δ t ((F t).points i) ((F t).points j) ((F t).points k)) *
          (1 - omegaWeightBoundary Δ t k) := by ring
    linarith
  have hrel0_swap : (1 - nuWeight Δ t ((F t).points j) ((F t).points i) ((F t).points k)) *
      omegaWeightBoundary Δ t k +
      nuWeight Δ t ((F t).points j) ((F t).points i) ((F t).points k) = 0 := by
    rwa [hswap_nu]
  rw [betaSubTri_ssBasisEdgeBoundary Δ q t hij hik hjk he t ⟨(a, b), hab⟩,
    edgeNeighborBeta_ssBasisEdgeBoundary Δ q t hij hik hjk he t ⟨(a, b), hab⟩,
    betaSubTri_ssBasisEdgeBoundary Δ q t hij hik hjk he t ⟨(a, c), hac⟩,
    edgeNeighborBeta_ssBasisEdgeBoundary Δ q t hij hik hjk he t ⟨(a, c), hac⟩]
  simp only [true_and, Prod.mk.injEq]
  rcases fin3_mem_perm hij hik hjk a with rfl | rfl | rfl <;>
    rcases fin3_mem_perm hij hik hjk b with rfl | rfl | rfl <;>
    rcases fin3_mem_perm hij hik hjk c with rfl | rfl | rfl <;>
    simp only [hij, hij.symm, hik.symm, hjk.symm, ne_eq, not_true_eq_false,
      and_true, and_false, or_false, false_or, ↓reduceIte, mul_one, mul_zero,
      add_zero] at hab hac hbc ⊢
  · exact hrel0
  · exact hrel0.symm
  · exact hrel0_swap
  · exact hrel0_swap.symm

/-- **Equation `(eq:blossom_bound_be_t1)`**: when $e_{ij} \in E^b$ and $t_{ijk} \in T_{\mathrm{S}}$,
$\mathcal{B}[B_{ij,k}^e|_{t_{i,j,k}}](v_i, v_j, v_k) = 1$. -/
theorem blossom_bound_be_t1 (q : VertexTriangles Δ) {t : ι}
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (he : s((F t).points i, (F t).points j) ∈ boundaryEdges F)
    (hts : t ∈ Δ.symTriangles) :
    cubicBlossom (subTriPoly Δ (ssBasisEdgeBoundaryInner Δ q t i j k hij) t
      ((F t).points i) ((F t).points j)
      (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij))
      ((F t).points i) ((F t).points j) ((F t).points k) = 1 := by
  classical
  have hcol := ((Δ.mem_symTriangles_iff).mp hts) hij hik hjk
  rw [cubicBlossom_subTriPoly_eq_nu_beta Δ _ hij hcol,
    betaSubTri_ssBasisEdgeBoundaryInner Δ q t hij hik hjk t ⟨(i, j), hij⟩,
    edgeNeighborBeta_ssBasisEdgeBoundaryInner Δ q t hij hik hjk he t ⟨(i, j), hij⟩]
  simp only [true_and, mul_zero, add_zero]
  exact lem_relations_omega_nu_boundary Δ hij hik hjk he hts

/-- **Equation `(eq:blossom_bound_be_t2)`**: when $e_{ij} \in E^b$ and $t_{ijk} \in T_{\mathrm{S}}$,
$\mathcal{B}[B_{ij,k}^e|_{t_{i,k,j}}](v_i, v_j, v_k) = 0$. -/
theorem blossom_bound_be_t2 (q : VertexTriangles Δ) {t : ι}
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (he : s((F t).points i, (F t).points j) ∈ boundaryEdges F)
    (hts : t ∈ Δ.symTriangles) :
    cubicBlossom (subTriPoly Δ (ssBasisEdgeBoundaryInner Δ q t i j k hij) t
      ((F t).points i) ((F t).points k)
      (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hik))
      ((F t).points i) ((F t).points j) ((F t).points k) = 0 := by
  classical
  have hcol_j : Collinear ℝ ({(F t).points j, Δ.triSplit t,
      Δ.edgeSplit s((F t).points i, (F t).points k)} : Set E2) :=
    Sym2.eq_swap ▸ ((Δ.mem_symTriangles_iff).mp hts) hik.symm hjk.symm hij
  rw [cubicBlossom_comm23,
    cubicBlossom_subTriPoly_eq_nu_beta Δ _ hik hcol_j,
    betaSubTri_ssBasisEdgeBoundaryInner Δ q t hij hik hjk t ⟨(i, k), hik⟩,
    edgeNeighborBeta_ssBasisEdgeBoundaryInner Δ q t hij hik hjk he t ⟨(i, k), hik⟩]
  simp [hik.symm, hjk.symm]

end BoundaryEdgeBasisC2

/-! ### 2. Unified Edge B-Splines and Symmetric-Triangle B-Splines (Section 4.4) -/

section SymmetricTriangleBasisC2

variable {ι : Type*} [Fintype ι]
variable {F : ι → Affine.Triangle ℝ E2}
variable (Δ : PowellSabinRefinement F)

private lemma exists_third_fin3 {i j : Fin 3} (hij : i ≠ j) :
    ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
  fin_cases i <;> fin_cases j <;> simp at hij
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩

/-- Canonical unified edge super-smooth B-spline $B_{ij,k}^e$ associated with a macro-triangle
`t` and edge `(i, j)` (opposite vertex `k = otherIdx ⟨(i, j), hij⟩`): equals
`ssBasisEdgeInterior` if edge $e_{ij}$ is interior (shared with a unique `t' ≠ t`) and
`ssBasisEdgeBoundaryInner` if $e_{ij} \in E^b$. -/
@[expose] noncomputable def ssBasisEdge (q : VertexTriangles Δ) (t : ι) (p : SubTriIdx) :
    C1SplineSpace Δ := by
  classical
  let k := otherIdx p
  exact if h : ∃ t' : ι, t' ≠ t ∧ psEdge F (t, p) ∈ SimplexSpline.triEdgeSet (F t') then
    let t' := Classical.choose h
    let ht' : s((F t).points p.1.1, (F t).points p.1.2) ∈ SimplexSpline.triEdgeSet (F t') :=
      (Classical.choose_spec h).2
    let p' := Classical.choose
      (PowellSabinRefinement.existsUnique_subTriIdx_eq (F := F) t' ht').exists
    let k' := otherIdx p'
    ssBasisEdgeInterior Δ q t t' p.1.1 p.1.2 k p'.1.1 p'.1.2 k' p.2 p'.2
  else
    ssBasisEdgeBoundaryInner Δ q t p.1.1 p.1.2 k p.2

private lemma existsUnique_other_of_edge (Δ : PowellSabinRefinement F) {t s : ι} (hne : s ≠ t)
    {i j : Fin 3} (hij : i ≠ j)
    (hs_mem : s((F t).points i, (F t).points j) ∈ SimplexSpline.triEdgeSet (F s))
    {hex : ∃ u : ι, u ≠ t ∧ s((F t).points i, (F t).points j) ∈ SimplexSpline.triEdgeSet (F u)} :
    Classical.choose hex = s := by
  classical
  by_contra hne_u
  have hspec := Classical.choose_spec hex
  have hcard := card_attachedTriangles_le_two Δ.conformal s((F t).points i, (F t).points j)
  have hsub : ({t, s, Classical.choose hex} : Finset ι) ⊆
      attachedTriangles F s((F t).points i, (F t).points j) := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz | hz
    · rw [hz]
      exact mem_attachedTriangles_iff.mpr (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij)
    · rw [hz]
      exact mem_attachedTriangles_iff.mpr hs_mem
    · rw [hz]
      exact mem_attachedTriangles_iff.mpr hspec.2
  have hcard3 : ({t, s, Classical.choose hex} : Finset ι).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hne_u)]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne.symm, hspec.1.symm⟩
  have := Finset.card_le_card hsub; omega

private lemma ssBasisEdgeInterior_congr_idx (q : VertexTriangles Δ) {t t' u : ι} (ht' : u = t')
    {i j k i₁ j₁ k₁ i₂ j₂ k₂ : Fin 3} (hi : i₁ = i₂) (hj : j₁ = j₂) (hk : k₁ = k₂)
    (hij : i ≠ j) (hij₁ : i₁ ≠ j₁) (hij₂ : i₂ ≠ j₂) :
    ssBasisEdgeInterior Δ q t u i j k i₁ j₁ k₁ hij hij₁ =
      ssBasisEdgeInterior Δ q t t' i j k i₂ j₂ k₂ hij hij₂ := by
  subst ht' hi hj hk; rfl

private lemma ssBasisEdgeInterior_swap23 (q : VertexTriangles Δ) (t t' : ι)
    (i j k i' j' k' : Fin 3) (hij : i ≠ j) (hij' : i' ≠ j') :
    ssBasisEdgeInterior Δ q t t' i j k j' i' k' hij hij'.symm =
      ssBasisEdgeInterior Δ q t t' i j k i' j' k' hij hij' := by
  rw [ssBasisEdgeInterior_def, ssBasisEdgeInterior_def]
  simp only [add_comm]

/-- Unfolding `ssBasisEdge` on an interior edge shared with `t' ≠ t`. -/
theorem ssBasisEdge_eq_interior (q : VertexTriangles Δ) {t t' : ι} (hne : t ≠ t')
    {i j k i' j' k' : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hij' : i' ≠ j') (hik' : i' ≠ k') (hjk' : j' ≠ k')
    (he_eq : s((F t').points i', (F t').points j') = s((F t).points i, (F t).points j)) :
    ssBasisEdge Δ q t ⟨(i, j), hij⟩ =
      ssBasisEdgeInterior Δ q t t' i j k i' j' k' hij hij' := by
  classical
  have ht' : psEdge F (t, ⟨(i, j), hij⟩) ∈ SimplexSpline.triEdgeSet (F t') := by
    rw [psEdge_def, psPt0_def, psPt1_def, ← he_eq]
    exact SimplexSpline.edge_mem_triEdgeSet_of_ne (F t') hij'
  have hex : ∃ s : ι, s ≠ t ∧ psEdge F (t, ⟨(i, j), hij⟩) ∈ SimplexSpline.triEdgeSet (F s) :=
    ⟨t', hne.symm, ht'⟩
  dsimp only [ssBasisEdge]
  rw [dite_eq_left hex]
  have hst' : Classical.choose hex = t' := existsUnique_other_of_edge Δ hne.symm hij
    (by rw [psEdge_def, psPt0_def, psPt1_def] at ht'; exact ht')
  have hk_eq : otherIdx ⟨(i, j), hij⟩ = k :=
    (otherIdx_eq_iff ⟨(i, j), hij⟩).mpr ⟨hik.symm, hjk.symm⟩
  set u := Classical.choose hex
  have hu_mem : s((F t).points i, (F t).points j) ∈ SimplexSpline.triEdgeSet (F u) :=
    (Classical.choose_spec hex).2
  set p' := Classical.choose
    (PowellSabinRefinement.existsUnique_subTriIdx_eq (F := F) u hu_mem).exists
  have hp'_spec : (F u).points p'.1.1 = (F t).points i ∧
      (F u).points p'.1.2 = (F t).points j := Classical.choose_spec
    (PowellSabinRefinement.existsUnique_subTriIdx_eq (F := F) u hu_mem).exists
  have hp'_eq : (p'.1 = (i', j') ∧ otherIdx p' = k') ∨
      (p'.1 = (j', i') ∧ otherIdx p' = k') := by
    have hp'_spec' : (F t').points p'.1.1 = (F t).points i ∧
        (F t').points p'.1.2 = (F t).points j := hst' ▸ hp'_spec
    have he2 : s((F t').points p'.1.1, (F t').points p'.1.2) =
        s((F t').points i', (F t').points j') := by
      rw [hp'_spec'.1, hp'_spec'.2]; exact he_eq.symm
    rw [Sym2.eq_iff] at he2
    rcases he2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have hp'1 : p' = ⟨(i', j'), hij'⟩ :=
        Subtype.ext (Prod.ext ((F t').independent.injective e1) ((F t').independent.injective e2))
      left; exact ⟨congrArg Subtype.val hp'1,
        hp'1 ▸ (otherIdx_eq_iff ⟨(i', j'), hij'⟩).mpr ⟨hik'.symm, hjk'.symm⟩⟩
    · have hp'1 : p' = ⟨(j', i'), hij'.symm⟩ :=
        Subtype.ext (Prod.ext ((F t').independent.injective e1) ((F t').independent.injective e2))
      right; exact ⟨congrArg Subtype.val hp'1,
        hp'1 ▸ (otherIdx_eq_iff ⟨(j', i'), hij'.symm⟩).mpr ⟨hjk'.symm, hik'.symm⟩⟩
  rw [hk_eq]
  rcases hp'_eq with ⟨hp'1, hk'1⟩ | ⟨hp'1, hk'1⟩
  · exact ssBasisEdgeInterior_congr_idx Δ q hst'
      (congrArg Prod.fst hp'1) (congrArg Prod.snd hp'1) hk'1 hij p'.2 hij'
  · exact (ssBasisEdgeInterior_congr_idx Δ q hst'
      (congrArg Prod.fst hp'1) (congrArg Prod.snd hp'1) hk'1 hij p'.2 hij'.symm).trans
      (ssBasisEdgeInterior_swap23 Δ q t t' i j k i' j' k' hij hij')

/-- Unfolding `ssBasisEdge` on a boundary edge `e_{ij} \in E^b`. -/
theorem ssBasisEdge_eq_boundary (q : VertexTriangles Δ) {t : ι}
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (he : s((F t).points i, (F t).points j) ∈ boundaryEdges F) :
    ssBasisEdge Δ q t ⟨(i, j), hij⟩ = ssBasisEdgeBoundaryInner Δ q t i j k hij := by
  classical
  have hnot : ¬ ∃ s : ι, s ≠ t ∧
      psEdge F (t, ⟨(i, j), hij⟩) ∈ SimplexSpline.triEdgeSet (F s) := by
    rintro ⟨s, hs_ne, hs_mem⟩
    rw [psEdge_def, psPt0_def, psPt1_def] at hs_mem
    exact notMem_triEdgeSet_of_boundary Δ hs_ne
      (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij) he hs_mem
  dsimp only [ssBasisEdge]
  rw [dite_eq_right hnot,
    (otherIdx_eq_iff ⟨(i, j), hij⟩).mpr ⟨hik.symm, hjk.symm⟩]

private lemma exists_other_of_notMem_boundary (Δ : PowellSabinRefinement F) {t : ι} {i j : Fin 3}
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

/-- Symmetry of `ssBasisEdge` under swapping the edge endpoints `(i, j) ↔ (j, i)`. -/
theorem ssBasisEdge_swap (q : VertexTriangles Δ) (t : ι) (p : SubTriIdx) :
    ssBasisEdge Δ q t (subTriSwap p) = ssBasisEdge Δ q t p := by
  rcases p with ⟨⟨i, j⟩, hij⟩
  obtain ⟨k, hik, hjk⟩ := exists_third_fin3 hij
  by_cases hbd : s((F t).points i, (F t).points j) ∈ boundaryEdges F
  · have hbd' : s((F t).points j, (F t).points i) ∈ boundaryEdges F := Sym2.eq_swap ▸ hbd
    rw [show subTriSwap ⟨(i, j), hij⟩ = ⟨(j, i), hij.symm⟩ from rfl,
      ssBasisEdge_eq_boundary Δ q hij.symm hjk hik hbd',
      ssBasisEdge_eq_boundary Δ q hij hik hjk hbd]
    dsimp only [ssBasisEdgeBoundaryInner]; rw [add_comm]
  · obtain ⟨t', i', j', k', hne, hij', hik', hjk', he_eq⟩ :=
      exists_other_of_notMem_boundary Δ hij hbd
    rw [show subTriSwap ⟨(i, j), hij⟩ = ⟨(j, i), hij.symm⟩ from rfl,
      ssBasisEdge_eq_interior Δ q hne hij.symm hjk hik hij' hik' hjk'
        (he_eq.trans Sym2.eq_swap),
      ssBasisEdge_eq_interior Δ q hne hij hik hjk hij' hik' hjk' he_eq]
    exact ssBasisEdgeInterior_swap Δ q t t' i j k i' j' k' hij hij'

/-- Nonnegativity of `ssBasisEdge` on $\Omega$. -/
theorem ssBasisEdge_nonneg (q : VertexTriangles Δ) (t : ι) (p : SubTriIdx)
    (x : SimplexSpline.triDomain F) : 0 ≤ (ssBasisEdge Δ q t p).1 x := by
  rcases p with ⟨⟨i, j⟩, hij⟩
  obtain ⟨k, hik, hjk⟩ := exists_third_fin3 hij
  by_cases hbd : s((F t).points i, (F t).points j) ∈ boundaryEdges F
  · rw [ssBasisEdge_eq_boundary Δ q hij hik hjk hbd]
    exact ssBasisEdgeBoundaryInner_nonneg Δ q t i j k hij x
  · obtain ⟨t', i', j', k', hne, hij', hik', hjk', he_eq⟩ :=
      exists_other_of_notMem_boundary Δ hij hbd
    rw [ssBasisEdge_eq_interior Δ q hne hij hik hjk hij' hik' hjk' he_eq]
    exact ssBasisEdgeInterior_nonneg Δ q hne hij hij' he_eq x

/-- Local support of `ssBasisEdge`: vanishes on any macro-triangle $s$ not containing edge `e_{ij}`.
-/
theorem ssBasisEdge_eq_zero_of_notMem (q : VertexTriangles Δ) (t : ι) (p : SubTriIdx)
    {s : ι} (hs : s((F t).points p.1.1, (F t).points p.1.2) ∉ SimplexSpline.triEdgeSet (F s))
    {x : E2} (hx : x ∈ (F s).closedSimplex) :
    (ssBasisEdge Δ q t p).1 ⟨x, Set.mem_iUnion.mpr ⟨s, hx⟩⟩ = 0 := by
  rcases p with ⟨⟨i, j⟩, hij⟩
  have hst : s ≠ t := fun h ↦ hs (h ▸ SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij)
  obtain ⟨k, hik, hjk⟩ := exists_third_fin3 hij
  by_cases hbd : s((F t).points i, (F t).points j) ∈ boundaryEdges F
  · rw [ssBasisEdge_eq_boundary Δ q hij hik hjk hbd]
    exact ssBasisEdgeBoundaryInner_eq_zero_of_notMem Δ q i j k hij hbd hst hx
  · obtain ⟨t', i', j', k', hne, hij', hik', hjk', he_eq⟩ :=
      exists_other_of_notMem_boundary Δ hij hbd
    have hst' : s ≠ t' :=
      fun h ↦ hs (h ▸ he_eq ▸ SimplexSpline.edge_mem_triEdgeSet_of_ne (F t') hij')
    rw [ssBasisEdge_eq_interior Δ q hne hij hik hjk hij' hik' hjk' he_eq]
    exact ssBasisEdgeInterior_eq_zero_of_notMem Δ q hne hij hij' he_eq hst hst' hx

/-- **Symmetric-triangle B-spline $B_{ijk}^t$ (`\eqref{eq:basis_t}`)**: for $t = t_{ijk}$,
$B_{ijk}^t = B_{ij,k}^e + B_{jk,i}^e + B_{ki,j}^e$. -/
@[expose] noncomputable def ssBasisSymTri (q : VertexTriangles Δ) (t : ι) : C1SplineSpace Δ :=
  ssBasisEdge Δ q t ⟨(0, 1), by decide⟩ +
    ssBasisEdge Δ q t ⟨(1, 2), by decide⟩ +
    ssBasisEdge Δ q t ⟨(2, 0), by decide⟩

theorem ssBasisSymTri_def (q : VertexTriangles Δ) (t : ι) :
    ssBasisSymTri Δ q t =
      ssBasisEdge Δ q t ⟨(0, 1), by decide⟩ +
        ssBasisEdge Δ q t ⟨(1, 2), by decide⟩ +
        ssBasisEdge Δ q t ⟨(2, 0), by decide⟩ := rfl

/-- Permutation invariance of `ssBasisSymTri`: for any permutation `(i, j, k)` of `Fin 3`,
`ssBasisSymTri Δ q t = ssBasisEdge Δ q t ⟨(i, j), hij⟩ + ssBasisEdge Δ q t ⟨(j, k), hjk⟩ +
ssBasisEdge Δ q t ⟨(k, i), hik.symm⟩`. -/
theorem ssBasisSymTri_perm (q : VertexTriangles Δ) (t : ι) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ssBasisSymTri Δ q t =
      ssBasisEdge Δ q t ⟨(i, j), hij⟩ +
        ssBasisEdge Δ q t ⟨(j, k), hjk⟩ +
        ssBasisEdge Δ q t ⟨(k, i), hik.symm⟩ := by
  have h01 : ssBasisEdge Δ q t ⟨(1, 0), by decide⟩ = ssBasisEdge Δ q t ⟨(0, 1), by decide⟩ :=
    ssBasisEdge_swap Δ q t ⟨(0, 1), by decide⟩
  have h12 : ssBasisEdge Δ q t ⟨(2, 1), by decide⟩ = ssBasisEdge Δ q t ⟨(1, 2), by decide⟩ :=
    ssBasisEdge_swap Δ q t ⟨(1, 2), by decide⟩
  have h20 : ssBasisEdge Δ q t ⟨(0, 2), by decide⟩ = ssBasisEdge Δ q t ⟨(2, 0), by decide⟩ :=
    ssBasisEdge_swap Δ q t ⟨(2, 0), by decide⟩
  dsimp only [ssBasisSymTri]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk
  · change _ = ssBasisEdge Δ q t ⟨(0, 1), _⟩ +
      ssBasisEdge Δ q t ⟨(1, 2), _⟩ + ssBasisEdge Δ q t ⟨(2, 0), _⟩
    ac_rfl
  · change _ = ssBasisEdge Δ q t ⟨(0, 2), _⟩ +
      ssBasisEdge Δ q t ⟨(2, 1), _⟩ + ssBasisEdge Δ q t ⟨(1, 0), _⟩
    rw [h20, h12, h01]; ac_rfl
  · change _ = ssBasisEdge Δ q t ⟨(1, 0), _⟩ +
      ssBasisEdge Δ q t ⟨(0, 2), _⟩ + ssBasisEdge Δ q t ⟨(2, 1), _⟩
    rw [h12, h01, h20]; ac_rfl
  · change _ = ssBasisEdge Δ q t ⟨(1, 2), _⟩ +
      ssBasisEdge Δ q t ⟨(2, 0), _⟩ + ssBasisEdge Δ q t ⟨(0, 1), _⟩
    ac_rfl
  · change _ = ssBasisEdge Δ q t ⟨(2, 0), _⟩ +
      ssBasisEdge Δ q t ⟨(0, 1), _⟩ + ssBasisEdge Δ q t ⟨(1, 2), _⟩
    ac_rfl
  · change _ = ssBasisEdge Δ q t ⟨(2, 1), _⟩ +
      ssBasisEdge Δ q t ⟨(1, 0), _⟩ + ssBasisEdge Δ q t ⟨(0, 2), _⟩
    rw [h01, h12, h20]; ac_rfl

/-- Nonnegativity of `ssBasisSymTri` on $\Omega$. -/
theorem ssBasisSymTri_nonneg (q : VertexTriangles Δ) (t : ι) (x : SimplexSpline.triDomain F) :
    0 ≤ (ssBasisSymTri Δ q t).1 x := by
  dsimp only [ssBasisSymTri, Submodule.coe_add, Pi.add_apply]
  exact add_nonneg (add_nonneg (ssBasisEdge_nonneg Δ q t _ x) (ssBasisEdge_nonneg Δ q t _ x))
    (ssBasisEdge_nonneg Δ q t _ x)

/-- Local support of `ssBasisSymTri`: vanishes on every macro-triangle `s` that shares no edge
with `t`. -/
theorem ssBasisSymTri_eq_zero_of_notMem (q : VertexTriangles Δ) {t s : ι}
    (hs : ∀ p : SubTriIdx,
      s((F t).points p.1.1, (F t).points p.1.2) ∉ SimplexSpline.triEdgeSet (F s))
    {x : E2} (hx : x ∈ (F s).closedSimplex) :
    (ssBasisSymTri Δ q t).1 ⟨x, Set.mem_iUnion.mpr ⟨s, hx⟩⟩ = 0 := by
  dsimp only [ssBasisSymTri, Submodule.coe_add, Pi.add_apply]
  rw [ssBasisEdge_eq_zero_of_notMem Δ q t ⟨(0, 1), by decide⟩ (hs _) hx,
    ssBasisEdge_eq_zero_of_notMem Δ q t ⟨(1, 2), by decide⟩ (hs _) hx,
    ssBasisEdge_eq_zero_of_notMem Δ q t ⟨(2, 0), by decide⟩ (hs _) hx]
  ring

private lemma betaSubTri_ssBasisEdge_own [DecidableEq ι] (q : VertexTriangles Δ)
    (t : ι) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (p : SubTriIdx) :
    betaSubTri Δ (t, p) (ssBasisEdge Δ q t ⟨(i, j), hij⟩) =
      if p.1 = (i, j) ∨ p.1 = (j, i) then
        1 - if h : ∃ t' : ι, t' ≠ t ∧
            s((F t).points i, (F t).points j) ∈ SimplexSpline.triEdgeSet (F t') then
          omegaWeightInterior Δ t (Classical.choose h) s((F t).points i, (F t).points j) k
            (otherIdx (Classical.choose (PowellSabinRefinement.existsUnique_subTriIdx_eq
              (F := F) (Classical.choose h) (Classical.choose_spec h).2).exists))
        else omegaWeightBoundary Δ t k
      else 0 := by
  by_cases hbd : s((F t).points i, (F t).points j) ∈ boundaryEdges F
  · have hnot : ¬ ∃ t' : ι, t' ≠ t ∧
        s((F t).points i, (F t).points j) ∈ SimplexSpline.triEdgeSet (F t') := by
      rintro ⟨t', hne, ht'⟩
      exact notMem_triEdgeSet_of_boundary Δ hne
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij) hbd ht'
    rw [ssBasisEdge_eq_boundary Δ q hij hik hjk hbd,
      betaSubTri_ssBasisEdgeBoundaryInner Δ q t hij hik hjk t p, dite_eq_right hnot]
    simp
  · obtain ⟨t', i', j', k', hne, hij', hik', hjk', he_eq⟩ :=
      exists_other_of_notMem_boundary Δ hij hbd
    have ht' : s((F t).points i, (F t).points j) ∈ SimplexSpline.triEdgeSet (F t') :=
      he_eq ▸ SimplexSpline.edge_mem_triEdgeSet_of_ne (F t') hij'
    have hex : ∃ s : ι, s ≠ t ∧
        s((F t).points i, (F t).points j) ∈ SimplexSpline.triEdgeSet (F s) := ⟨t', hne.symm, ht'⟩
    have hs_eq : Classical.choose hex = t' :=
      existsUnique_other_of_edge Δ hne.symm hij ht'
    set u := Classical.choose hex
    have hp_spec := Classical.choose_spec (PowellSabinRefinement.existsUnique_subTriIdx_eq
      (F := F) u (Classical.choose_spec hex).2).exists
    set q₀ := Classical.choose (PowellSabinRefinement.existsUnique_subTriIdx_eq
      (F := F) u (Classical.choose_spec hex).2).exists
    have hk'_eq : otherIdx q₀ = k' := by
      have hp_spec' : (F t').points q₀.1.1 = (F t).points i ∧
          (F t').points q₀.1.2 = (F t).points j := hs_eq ▸ hp_spec
      have he2 : s((F t').points q₀.1.1, (F t').points q₀.1.2) =
          s((F t').points i', (F t').points j') := by
        rw [hp_spec'.1, hp_spec'.2]; exact he_eq.symm
      rw [Sym2.eq_iff] at he2
      rcases he2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have hq0 : q₀ = ⟨(i', j'), hij'⟩ :=
          Subtype.ext (Prod.ext ((F t').independent.injective e1) ((F t').independent.injective e2))
        rw [hq0]; exact (otherIdx_eq_iff ⟨(i', j'), hij'⟩).mpr ⟨hik'.symm, hjk'.symm⟩
      · have hq0 : q₀ = ⟨(j', i'), hij'.symm⟩ :=
          Subtype.ext (Prod.ext ((F t').independent.injective e1) ((F t').independent.injective e2))
        rw [hq0]; exact (otherIdx_eq_iff ⟨(j', i'), hij'.symm⟩).mpr ⟨hjk'.symm, hik'.symm⟩
    rw [ssBasisEdge_eq_interior Δ q hne hij hik hjk hij' hik' hjk' he_eq,
      betaSubTri_ssBasisEdgeInterior Δ q hne hij hik hjk hij' hik' hjk' he_eq t p,
      dite_eq_left hex]
    change (if t = t ∧ (p.1 = (i, j) ∨ p.1 = (j, i)) then
        1 - omegaWeightInterior Δ t t' s((F t).points i, (F t).points j) k k'
      else if t = t' ∧ (p.1 = (i', j') ∨ p.1 = (j', i')) then
        omegaWeightInterior Δ t' t s((F t).points i, (F t).points j) k' k
      else 0) = if p.1 = (i, j) ∨ p.1 = (j, i) then
        1 - omegaWeightInterior Δ t u s((F t).points i, (F t).points j) k (otherIdx q₀) else 0
    simp only [true_and, hne, false_and, ↓reduceIte, hs_eq, hk'_eq]

private lemma edgeNeighborBeta_ssBasisEdge_own [DecidableEq ι] (q : VertexTriangles Δ)
    (t : ι) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (p : SubTriIdx) :
    edgeNeighborBeta Δ t p (ssBasisEdge Δ q t ⟨(i, j), hij⟩) =
      if p.1 = (i, j) ∨ p.1 = (j, i) then
        if h : ∃ t' : ι, t' ≠ t ∧
            s((F t).points i, (F t).points j) ∈ SimplexSpline.triEdgeSet (F t') then
          omegaWeightInterior Δ (Classical.choose h) t s((F t).points i, (F t).points j)
            (otherIdx (Classical.choose (PowellSabinRefinement.existsUnique_subTriIdx_eq
              (F := F) (Classical.choose h) (Classical.choose_spec h).2).exists)) k
        else 0
      else 0 := by
  by_cases hbd : s((F t).points i, (F t).points j) ∈ boundaryEdges F
  · have hnot : ¬ ∃ t' : ι, t' ≠ t ∧
        s((F t).points i, (F t).points j) ∈ SimplexSpline.triEdgeSet (F t') := by
      rintro ⟨t', hne, ht'⟩
      exact notMem_triEdgeSet_of_boundary Δ hne
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij) hbd ht'
    rw [ssBasisEdge_eq_boundary Δ q hij hik hjk hbd,
      edgeNeighborBeta_ssBasisEdgeBoundaryInner Δ q t hij hik hjk hbd t p, dite_eq_right hnot]
    simp
  · obtain ⟨t', i', j', k', hne, hij', hik', hjk', he_eq⟩ :=
      exists_other_of_notMem_boundary Δ hij hbd
    have ht' : s((F t).points i, (F t).points j) ∈ SimplexSpline.triEdgeSet (F t') :=
      he_eq ▸ SimplexSpline.edge_mem_triEdgeSet_of_ne (F t') hij'
    have hex : ∃ s : ι, s ≠ t ∧
        s((F t).points i, (F t).points j) ∈ SimplexSpline.triEdgeSet (F s) := ⟨t', hne.symm, ht'⟩
    have hs_eq : Classical.choose hex = t' :=
      existsUnique_other_of_edge Δ hne.symm hij ht'
    set u := Classical.choose hex
    have hp_spec := Classical.choose_spec (PowellSabinRefinement.existsUnique_subTriIdx_eq
      (F := F) u (Classical.choose_spec hex).2).exists
    set q₀ := Classical.choose (PowellSabinRefinement.existsUnique_subTriIdx_eq
      (F := F) u (Classical.choose_spec hex).2).exists
    have hk'_eq : otherIdx q₀ = k' := by
      have hp_spec' : (F t').points q₀.1.1 = (F t).points i ∧
          (F t').points q₀.1.2 = (F t).points j := hs_eq ▸ hp_spec
      have he2 : s((F t').points q₀.1.1, (F t').points q₀.1.2) =
          s((F t').points i', (F t').points j') := by
        rw [hp_spec'.1, hp_spec'.2]; exact he_eq.symm
      rw [Sym2.eq_iff] at he2
      rcases he2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have hq0 : q₀ = ⟨(i', j'), hij'⟩ :=
          Subtype.ext (Prod.ext ((F t').independent.injective e1) ((F t').independent.injective e2))
        rw [hq0]; exact (otherIdx_eq_iff ⟨(i', j'), hij'⟩).mpr ⟨hik'.symm, hjk'.symm⟩
      · have hq0 : q₀ = ⟨(j', i'), hij'.symm⟩ :=
          Subtype.ext (Prod.ext ((F t').independent.injective e1) ((F t').independent.injective e2))
        rw [hq0]; exact (otherIdx_eq_iff ⟨(j', i'), hij'.symm⟩).mpr ⟨hjk'.symm, hik'.symm⟩
    rw [ssBasisEdge_eq_interior Δ q hne hij hik hjk hij' hik' hjk' he_eq,
      edgeNeighborBeta_ssBasisEdgeInterior Δ q hne hij hik hjk hij' hik' hjk' he_eq t p,
      dite_eq_left hex]
    change (if t = t ∧ (p.1 = (i, j) ∨ p.1 = (j, i)) then
        omegaWeightInterior Δ t' t s((F t).points i, (F t).points j) k' k
      else if t = t' ∧ (p.1 = (i', j') ∨ p.1 = (j', i')) then
        1 - omegaWeightInterior Δ t t' s((F t).points i, (F t).points j) k k'
      else 0) = if p.1 = (i, j) ∨ p.1 = (j, i) then
        omegaWeightInterior Δ u t s((F t).points i, (F t).points j) (otherIdx q₀) k else 0
    simp only [true_and, hne, false_and, ↓reduceIte, hs_eq, hk'_eq]

private lemma radial_rel_ssBasisEdge_own (q : VertexTriangles Δ) {t : ι}
    (hts : t ∈ Δ.symTriangles) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (1 - nuWeight Δ t ((F t).points i) ((F t).points j) ((F t).points k)) *
      betaSubTri Δ (t, ⟨(i, j), hij⟩) (ssBasisEdge Δ q t ⟨(i, j), hij⟩) +
    nuWeight Δ t ((F t).points i) ((F t).points j) ((F t).points k) *
      edgeNeighborBeta Δ t ⟨(i, j), hij⟩ (ssBasisEdge Δ q t ⟨(i, j), hij⟩) = 1 := by
  classical
  rw [betaSubTri_ssBasisEdge_own Δ q t hij hik hjk ⟨(i, j), hij⟩,
    edgeNeighborBeta_ssBasisEdge_own Δ q t hij hik hjk ⟨(i, j), hij⟩]
  simp only [true_or, ↓reduceIte]
  split_ifs with hex
  · set t' := Classical.choose hex
    have hspec := Classical.choose_spec hex
    have hp_spec := Classical.choose_spec (PowellSabinRefinement.existsUnique_subTriIdx_eq
      (F := F) t' hspec.2).exists
    set p' := Classical.choose (PowellSabinRefinement.existsUnique_subTriIdx_eq
      (F := F) t' hspec.2).exists
    obtain ⟨k', hik', hjk'⟩ := exists_third_fin3 p'.2
    have hk'eq : otherIdx p' = k' := (otherIdx_eq_iff p').mpr ⟨hik'.symm, hjk'.symm⟩
    have he_eq : s((F t').points p'.1.1, (F t').points p'.1.2) =
        s((F t).points i, (F t).points j) := by
      rw [hp_spec.1, hp_spec.2]
    rw [hk'eq]
    exact lem_relations_omega_nu Δ hspec.1.symm hij hik hjk p'.2 hik' hjk' he_eq hts
  · simp only [mul_zero, add_zero]
    have hbd : s((F t).points i, (F t).points j) ∈ boundaryEdges F := by
      rw [← psEdge_def F (t, ⟨(i, j), hij⟩)]
      exact psEdge_boundary_of_not_other Δ hex
    exact lem_relations_omega_nu_boundary Δ hij hik hjk hbd hts

/-- Blossom evaluation for Section 5 (Lemmas 18--19):
$\mathcal{B}[B_{ij,k}^e|_{t_{i,j,k}}](v_i, v_j, v_k) = 1$ when $t \in T_{\mathrm{S}}$. -/
theorem blossom_ssBasisEdge_own_same (q : VertexTriangles Δ) {t : ι} (hts : t ∈ Δ.symTriangles)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    cubicBlossom (subTriPoly Δ (ssBasisEdge Δ q t ⟨(i, j), hij⟩) t
      ((F t).points i) ((F t).points j) (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij))
      ((F t).points i) ((F t).points j) ((F t).points k) = 1 := by
  have hcol := ((Δ.mem_symTriangles_iff).mp hts) hij hik hjk
  rw [cubicBlossom_subTriPoly_eq_nu_beta Δ _ hij hcol]
  exact radial_rel_ssBasisEdge_own Δ q hts hij hik hjk

/-- Blossom evaluation for Section 5 (Lemmas 18--19):
$\mathcal{B}[B_{ij,k}^e|_{t_{i,k,j}}](v_i, v_j, v_k) = 0$ when $t \in T_{\mathrm{S}}$. -/
theorem blossom_ssBasisEdge_own_other (q : VertexTriangles Δ) {t : ι} (hts : t ∈ Δ.symTriangles)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    cubicBlossom (subTriPoly Δ (ssBasisEdge Δ q t ⟨(i, j), hij⟩) t
      ((F t).points i) ((F t).points k) (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hik))
      ((F t).points i) ((F t).points j) ((F t).points k) = 0 := by
  classical
  have hcol_j : Collinear ℝ ({(F t).points j, Δ.triSplit t,
      Δ.edgeSplit s((F t).points i, (F t).points k)} : Set E2) :=
    Sym2.eq_swap ▸ ((Δ.mem_symTriangles_iff).mp hts) hik.symm hjk.symm hij
  rw [cubicBlossom_comm23, cubicBlossom_subTriPoly_eq_nu_beta Δ _ hik hcol_j,
    betaSubTri_ssBasisEdge_own Δ q t hij hik hjk ⟨(i, k), hik⟩,
    edgeNeighborBeta_ssBasisEdge_own Δ q t hij hik hjk ⟨(i, k), hik⟩]
  simp [hik.symm, hjk.symm]

/-- **Proposition 13**: for $t_{ijk} \in T_{\mathrm{S}}$, the
restriction of $B_{ijk}^t$ to $t_{ijk}$ is $C^2$ smooth. -/
theorem pro_c2_smoothness_t_bt (q : VertexTriangles Δ) {t : ι} (hts : t ∈ Δ.symTriangles) :
    ContDiffOn ℝ 2 (extendDomain (ssBasisSymTri Δ q t).1) (F t).closedSimplex := by
  classical
  let B := ssBasisSymTri Δ q t
  have hbisec : ∀ p : SubTriIdx,
      betaSubTri Δ (t, p) B = betaSubTri Δ (t, subTriSwap p) B ∧
      edgeNeighborBeta Δ t p B = edgeNeighborBeta Δ t (subTriSwap p) B := by
    intro ⟨⟨a, b⟩, hab⟩
    obtain ⟨c, hac, hbc⟩ := exists_third_fin3 hab
    rw [show B = ssBasisSymTri Δ q t from rfl, ssBasisSymTri_perm Δ q t hab hac hbc]
    simp only [map_add, subTriSwap_def]
    rw [betaSubTri_ssBasisEdge_own Δ q t hab hac hbc ⟨(a, b), hab⟩,
      betaSubTri_ssBasisEdge_own Δ q t hbc hab.symm hac.symm ⟨(a, b), hab⟩,
      betaSubTri_ssBasisEdge_own Δ q t hac.symm hbc.symm hab ⟨(a, b), hab⟩,
      betaSubTri_ssBasisEdge_own Δ q t hab hac hbc ⟨(b, a), hab.symm⟩,
      betaSubTri_ssBasisEdge_own Δ q t hbc hab.symm hac.symm ⟨(b, a), hab.symm⟩,
      betaSubTri_ssBasisEdge_own Δ q t hac.symm hbc.symm hab ⟨(b, a), hab.symm⟩,
      edgeNeighborBeta_ssBasisEdge_own Δ q t hab hac hbc ⟨(a, b), hab⟩,
      edgeNeighborBeta_ssBasisEdge_own Δ q t hbc hab.symm hac.symm ⟨(a, b), hab⟩,
      edgeNeighborBeta_ssBasisEdge_own Δ q t hac.symm hbc.symm hab ⟨(a, b), hab⟩,
      edgeNeighborBeta_ssBasisEdge_own Δ q t hab hac hbc ⟨(b, a), hab.symm⟩,
      edgeNeighborBeta_ssBasisEdge_own Δ q t hbc hab.symm hac.symm ⟨(b, a), hab.symm⟩,
      edgeNeighborBeta_ssBasisEdge_own Δ q t hac.symm hbc.symm hab ⟨(b, a), hab.symm⟩]
    simp [hab, hab.symm, hac, hbc]
  refine contDiffOn_closedSimplex_of_beta Δ B ((Δ.mem_symTriangles_iff).mp hts) hbisec ?_
  intro a b c hab hac hbc
  have hrad_side : ∀ {x y z : Fin 3} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z),
      (1 - nuWeight Δ t ((F t).points x) ((F t).points y) ((F t).points z)) *
        betaSubTri Δ (t, ⟨(x, y), hxy⟩) B +
      nuWeight Δ t ((F t).points x) ((F t).points y) ((F t).points z) *
        edgeNeighborBeta Δ t ⟨(x, y), hxy⟩ B = 1 := fun {x y z} hxy hxz hyz ↦ by
    rw [show B = ssBasisSymTri Δ q t from rfl, ssBasisSymTri_perm Δ q t hxy hxz hyz]
    simp only [map_add]
    rw [betaSubTri_ssBasisEdge_own Δ q t hxy hxz hyz ⟨(x, y), hxy⟩,
      betaSubTri_ssBasisEdge_own Δ q t hyz hxy.symm hxz.symm ⟨(x, y), hxy⟩,
      betaSubTri_ssBasisEdge_own Δ q t hxz.symm hyz.symm hxy ⟨(x, y), hxy⟩,
      edgeNeighborBeta_ssBasisEdge_own Δ q t hxy hxz hyz ⟨(x, y), hxy⟩,
      edgeNeighborBeta_ssBasisEdge_own Δ q t hyz hxy.symm hxz.symm ⟨(x, y), hxy⟩,
      edgeNeighborBeta_ssBasisEdge_own Δ q t hxz.symm hyz.symm hxy ⟨(x, y), hxy⟩]
    simp only [hxy, hxy.symm, hxz, hyz, Prod.mk.injEq, and_false, false_and,
      or_false, ↓reduceIte, add_zero]
    have h0 := radial_rel_ssBasisEdge_own Δ q hts hxy hxz hyz
    rwa [betaSubTri_ssBasisEdge_own Δ q t hxy hxz hyz ⟨(x, y), hxy⟩,
      edgeNeighborBeta_ssBasisEdge_own Δ q t hxy hxz hyz ⟨(x, y), hxy⟩,
      ite_eq_left (Or.inl rfl), ite_eq_left (Or.inl rfl)] at h0
  exact (hrad_side hab hac hbc).trans (hrad_side hac hab hbc.symm).symm

/-- **Proposition 14**: for $t_{ijk} \in T_{\mathrm{S}}$, an
interior edge $e_{ij} \in E \setminus E^b$, and the second triangle $t_{ijk'}$ attached to $e_{ij}$,
if $t_{ijk'} \in T_{\mathrm{S}}$ then the restriction of $B_{ijk}^t$ to $t_{ijk'}$ is $C^2$ smooth;
otherwise it is $C^2$ smooth across $[v_{ij}, v_{ijk'}]$, $[v_{jk'}, v_{ijk'}]$,
$[v_{k'i}, v_{ijk'}]$ and at $v_{ijk'}$. -/
theorem pro_c2_smoothness_nt_bt (q : VertexTriangles Δ) {t t' : ι} (hne : t ≠ t')
    {i j k i' j' k' : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hij' : i' ≠ j') (hik' : i' ≠ k') (hjk' : j' ≠ k')
    (he_eq : s((F t').points i', (F t').points j') = s((F t).points i, (F t).points j)) :
    ((∀ p : SubTriIdx, IsSmoothAcrossEdge 2
      (Δ.subTriangle t' (psPt0 F (t', p)) (psPt1 F (t', p)) (psEdge_mem_triEdgeSet' t' p))
      (Δ.subTriangle t' (psPt1 F (t', p)) (psPt0 F (t', p))
        (psEdge_mem_triEdgeSet' t' (subTriSwap p)))
      (extendDomain (ssBasisSymTri Δ q t).1)) ∧
     DifferentiableAt ℝ (fderiv ℝ (extendDomain (ssBasisSymTri Δ q t).1)) (Δ.triSplit t')) ∧
    (t' ∈ Δ.symTriangles →
      ContDiffOn ℝ 2 (extendDomain (ssBasisSymTri Δ q t).1) (F t').closedSimplex) := by
  classical
  have ht : s((F t).points i, (F t).points j) ∈ SimplexSpline.triEdgeSet (F t) :=
    SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij
  have ht' : s((F t).points i, (F t).points j) ∈ SimplexSpline.triEdgeSet (F t') :=
    he_eq ▸ SimplexSpline.edge_mem_triEdgeSet_of_ne (F t') hij'
  have huniq : ∀ {p : SubTriIdx},
      s((F t).points p.1.1, (F t).points p.1.2) ≠ s((F t).points i, (F t).points j) →
      s((F t).points p.1.1, (F t).points p.1.2) ∉ SimplexSpline.triEdgeSet (F t') := by
    intro p hne_e hp_t'
    exact hne_e (eq_of_mem_triEdgeSet_twice Δ.conformal hne
      (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p.2) hp_t' ht ht')
  have hzero_other : ∀ p : SubTriIdx,
      s((F t).points p.1.1, (F t).points p.1.2) ≠ s((F t).points i, (F t).points j) →
      ∀ x (hx : x ∈ (F t').closedSimplex),
        (ssBasisEdge Δ q t p).1 ⟨x, Set.mem_iUnion.mpr ⟨t', hx⟩⟩ = 0 := fun p hp _ hx ↦
    ssBasisEdge_eq_zero_of_notMem Δ q t p (huniq hp) hx
  have heq_t' : ∀ x (hx : x ∈ (F t').closedSimplex),
      (ssBasisSymTri Δ q t).1 ⟨x, Set.mem_iUnion.mpr ⟨t', hx⟩⟩ =
      (ssBasisEdgeInterior Δ q t t' i j k i' j' k' hij hij').1
        ⟨x, Set.mem_iUnion.mpr ⟨t', hx⟩⟩ := by
    intro x hx
    rw [ssBasisSymTri_perm Δ q t hij hik hjk]
    have h1 : s((F t).points j, (F t).points k) ≠ s((F t).points i, (F t).points j) := by
      intro heq; rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hij ((F t).independent.injective h1.symm)
      · exact hik ((F t).independent.injective h2.symm)
    have h2 : s((F t).points k, (F t).points i) ≠ s((F t).points i, (F t).points j) := by
      intro heq; rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hik ((F t).independent.injective h1.symm)
      · exact hjk ((F t).independent.injective h1.symm)
    dsimp only [Submodule.coe_add, Pi.add_apply]
    rw [hzero_other ⟨(j, k), hjk⟩ h1 x hx, hzero_other ⟨(k, i), hik.symm⟩ h2 x hx,
      ssBasisEdge_eq_interior Δ q hne hij hik hjk hij' hik' hjk' he_eq]
    ring
  have hpro := pro_c2_smoothness_be Δ q hne.symm hij' hik' hjk' hij hik hjk he_eq.symm
  have hagree : Set.EqOn
      (extendDomain (ssBasisSymTri Δ q t).1)
      (extendDomain (ssBasisEdgeInterior Δ q t t' i j k i' j' k' hij hij').1)
      (F t').closedSimplex := fun x hx ↦ by
    have hxdom : x ∈ SimplexSpline.triDomain F := Set.mem_iUnion.mpr ⟨t', hx⟩
    rw [extendDomain_apply_mem (ssBasisSymTri Δ q t).1 hxdom,
      extendDomain_apply_mem (ssBasisEdgeInterior Δ q t t' i j k i' j' k' hij hij').1 hxdom]
    exact heq_t' x hx
  have hagree_open :
      (extendDomain (ssBasisSymTri Δ q t).1) =ᶠ[𝓝 (Δ.triSplit t')]
      (extendDomain (ssBasisEdgeInterior Δ q t t' i j k i' j' k' hij hij').1) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨(F t').openSimplex, (F t').isOpen_openSimplex.mem_nhds (Δ.triSplit_mem_openSimplex t'),
        fun x hx ↦ hagree ((F t').openSimplex_subset_closedSimplex hx)⟩
  have hsm : ∀ p : SubTriIdx, IsSmoothAcrossEdge 2
      (Δ.subTriangle t' (psPt0 F (t', p)) (psPt1 F (t', p)) (psEdge_mem_triEdgeSet' t' p))
      (Δ.subTriangle t' (psPt1 F (t', p)) (psPt0 F (t', p))
        (psEdge_mem_triEdgeSet' t' (subTriSwap p)))
      (extendDomain (ssBasisSymTri Δ q t).1) := fun p ↦ by
    rw [isSmoothAcrossEdge_iff]
    refine hpro.2.1.1 p |>.congr (fun x hx ↦ hagree ?_)
    have hsub := interior_subset hx
    rcases hsub with hx1 | hx2
    · exact Δ.psTriangle_closedSimplex_subset t' p
        (Δ.subTriangle_eq_psTriangle t' (psEdge_mem_triEdgeSet' t' p) (p := p) rfl rfl ▸ hx1)
    · exact Δ.psTriangle_closedSimplex_subset t' (subTriSwap p)
        (Δ.subTriangle_eq_psTriangle t' (psEdge_mem_triEdgeSet' t' (subTriSwap p))
          (p := subTriSwap p) (psPt1_def F (t', p) ▸ rfl)
          (psPt0_def F (t', p) ▸ rfl) ▸ hx2)
  refine ⟨⟨hsm, ?_⟩, fun ht's ↦ (hpro.2.2 ht's).congr hagree⟩
  exact hpro.2.1.2.congr_of_eventuallyEq hagree_open.fderiv

end SymmetricTriangleBasisC2

end Papers.arxiv_2411_05170
