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

public import Papers.arxiv_2411_05170.C1Spline

/-!
# $C^2$ Super-Smoothness Conditions on Powell--Sabin Refinements

This module formalizes Section 3 of Grošelj and Speleers
(`arXiv:2411.05170v1`): the blossom characterizations of $C^2$ smoothness across bisector edges
$[v_{ij}, v_{ijk}]$ (Proposition 3), split-point derivative matching and twice Fréchet
differentiability at $v_{ijk}$ (Remark 4), the collinearity weight $\nu_{ij,k}$ and radial-edge
blossom identities (Lemmas 5 and 6), the $C^2$ smoothness criterion across radial edges
$[v_i, v_{ijk}]$ (Proposition 7), and full $C^2$ smoothness on a macro-triangle from $C^2$
regularity across its six interior sub-edges (`contDiffOn_openSimplex_of_c2_subEdges`).

## Main declarations (`namespace Papers.arxiv_2411_05170`)

- **Bisector $C^2$ smoothness (Section 3.1)**: `pro_c2_smoothness_et_boundary`,
  `pro_c2_smoothness_et_interior`, `pro_c2_smoothness_et_boundary_beta`,
  `pro_c2_smoothness_et_interior_beta`, `rem_c2_smoothness_et`,
  `rem_c2_smoothness_et_hasFDerivAt`.
- **Radial $C^2$ smoothness (Section 3.2)**: `nuWeight` ($\nu_{ij,k}$), `nuWeight_def`,
  `nuWeight_spec_interior`, `nuWeight_spec_boundary`, `lem_c2_smooth_vt_bloss_v_interior`,
  `lem_c2_smooth_vt_bloss_v_boundary`, `lem_c2_smooth_vt_bloss_t`, `pro_c2_smoothness_vt`,
  `pro_c2_smoothness_vt_expanded`, `pro_c2_smoothness_vt_int_int`,
  `pro_c2_smoothness_vt_bdry_bdry`.
- **Macro-triangle $C^2$ smoothness**: `contDiffOn_closedSimplex_of_c2_subEdges`,
  `contDiffOn_openSimplex_of_c2_subEdges`, `contDiffAt_triSplit_of_c2_subEdges`.

## Source correspondence

- `ps3_symmetries.tex` (arXiv:2411.05170v1):
  - Section 3.1 (`\label{sec:c2_super_smooth}`, lines 335--384): Proposition 3
    (`\label{pro:c2_smoothness_et}`, `\eqref{eq:c2_smooth_blossom_et}`,
    `\eqref{eq:c2_smoothness_et}`) and Remark 4.
  - Section 3.2 (lines 386--480): weight $\nu_{ij,k}$ (`\eqref{eq:nu}`), Lemma 5, Lemma 6, and
    Proposition 7.

## Formalization Notes

- **Remark 4 (`\label{rem:c2_smoothness_et}`, line 383)**: the source states that $C^2$ smoothness
  across the three bisector edges $[v_{ij}, v_{ijk}]$, $[v_{jk}, v_{ijk}]$, and
  $[v_{ki}, v_{ijk}]$ implies "$S$ is also $C^2$ smooth at the split point $v_{ijk}$". In
  Mathlib, `ContDiffAt ℝ 2 f x` requires $f$ to be $C^2$ on an entire open neighborhood of $x$,
  which can fail arbitrarily close to $v_{ijk}$ along the radial edges $(v_i, v_{ijk})$ when $S$
  is only $C^1$ there (e.g., via a nontrivial cubic syzygy $\sum_{i=0}^2 c_i \ell_i^2 = 0$ with
  $c_i(v_{ijk}) = 0$). Pointwise $C^2$ regularity at $v_{ijk}$ holds in the exact sense that all
  six polynomial pieces share the same derivatives up to order $2$ at $v_{ijk}$ and
  `fderiv ℝ (extendDomain S.1)` is Fréchet differentiable at $v_{ijk}$ (`rem_c2_smoothness_et`),
  while `ContDiffAt ℝ 2 (extendDomain S.1) (Δ.triSplit t)` holds once $C^2$ smoothness also
  holds across the radial edges (`contDiffAt_triSplit_of_c2_subEdges`).
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2411_05170

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

section AuxiliaryGeometry

variable {ι : Type*} [Fintype ι]
variable {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
variable (Δ : PowellSabinRefinement F)

private lemma snd_mem_affineSpan_fst_edgeSplit {t : ι} {vi vj : E2}
    (h : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t)) :
    vj ∈ affineSpan ℝ ({vi, Δ.edgeSplit s(vi, vj)} : Set E2) := by
  have he : s(vi, vj) ∈ SimplexSpline.triEdges F := (SimplexSpline.mem_triEdges_iff F).mpr ⟨t, h⟩
  have hlam0 : Δ.edgeSplitRatio vi vj ≠ 0 := (Δ.edgeSplitRatio_pos he).ne'
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨(Δ.edgeSplitRatio vi vj)⁻¹, ?_⟩
  rw [AffineMap.lineMap_apply_module, Δ.edgeSplit_eq_smul_add_smul he]
  have hinv : (Δ.edgeSplitRatio vi vj)⁻¹ * Δ.edgeSplitRatio vi vj = 1 := inv_mul_cancel₀ hlam0
  have hinv' : Δ.edgeSplitRatio vi vj * (Δ.edgeSplitRatio vi vj)⁻¹ = 1 := mul_inv_cancel₀ hlam0
  calc (1 - (Δ.edgeSplitRatio vi vj)⁻¹) • vi +
        (Δ.edgeSplitRatio vi vj)⁻¹ •
          ((1 - Δ.edgeSplitRatio vi vj) • vi + Δ.edgeSplitRatio vi vj • vj)
      = (1 - Δ.edgeSplitRatio vi vj * (Δ.edgeSplitRatio vi vj)⁻¹) • vi +
          ((Δ.edgeSplitRatio vi vj)⁻¹ * Δ.edgeSplitRatio vi vj) • vj := by module
    _ = vj := by rw [hinv', hinv, sub_self, zero_smul, zero_add, one_smul]

private lemma mem_affineSpan_edgeSplit_triSplit_of_collinear {t : ι} {vi vj vk : E2}
    (h : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t))
    (hcol : Collinear ℝ ({vk, Δ.triSplit t, Δ.edgeSplit s(vi, vj)} : Set E2)) :
    vk ∈ affineSpan ℝ ({Δ.edgeSplit s(vi, vj), Δ.triSplit t} : Set E2) := by
  have hne : Δ.edgeSplit s(vi, vj) ≠ Δ.triSplit t :=
    (Δ.triSplit_ne_edgeSplit ((SimplexSpline.mem_triEdges_iff F).mpr ⟨t, h⟩)).symm
  exact hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne

private lemma triVertexSet_eq_three (T : Affine.Triangle ℝ E2) :
    SimplexSpline.triVertexSet T = {T.points 0, T.points 1, T.points 2} := by
  ext x
  rw [SimplexSpline.mem_triVertexSet_iff_exists]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨m, hm⟩ ↦ by fin_cases m <;> simp [← hm],
    by rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩

private lemma triVertexSet_swap12 {T : Affine.Triangle ℝ E2} {a b c : E2}
    (hV : SimplexSpline.triVertexSet T = {a, b, c}) :
    SimplexSpline.triVertexSet T = {b, a, c} := by
  ext x; simp only [hV, Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma triVertexSet_swap23 {T : Affine.Triangle ℝ E2} {a b c : E2}
    (hV : SimplexSpline.triVertexSet T = {a, b, c}) :
    SimplexSpline.triVertexSet T = {a, c, b} := by
  ext x; simp only [hV, Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma triVertexSet_rot {T : Affine.Triangle ℝ E2} {a b c : E2}
    (hV : SimplexSpline.triVertexSet T = {a, b, c}) :
    SimplexSpline.triVertexSet T = {b, c, a} := by
  ext x; simp only [hV, Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma fderiv_extendDomain_eq_piecePoly (S : C1SplineSpace Δ) (t : ι) (p : SubTriIdx)
    {x : E2} (hxo : x ∈ (F t).openSimplex) (hxp : x ∈ (Δ.psTriangle (t, p)).closedSimplex) :
    fderiv ℝ (extendDomain S.1) x = fderiv ℝ (piecePoly Δ S (t, p)).1 x := by
  have hcd : ContDiffOn ℝ 1 (extendDomain S.1) (F t).openSimplex :=
    S.2.1.mono fun z hz ↦ Set.mem_iUnion.mpr ⟨t, (F t).openSimplex_subset_closedSimplex hz⟩
  have hd_open : HasFDerivAt (extendDomain S.1) (fderiv ℝ (extendDomain S.1) x) x :=
    (((hcd.differentiableOn one_ne_zero) x hxo).differentiableAt
      (IsOpen.mem_nhds (F t).isOpen_openSimplex hxo)).hasFDerivAt
  have hp := ((SimplexSpline.contDiff_of_mem_polyFun2
    (piecePoly Δ S (t, p)).2).differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
    (s := (Δ.psTriangle (t, p)).closedSimplex)
  have hp_congr := hp.congr
    (fun z hz ↦ (extendDomain_apply_mem S.1 (psTriangle_mem_triDomain Δ (t, p) hz)).trans
      (piecePoly_apply Δ S (t, p) hz).symm)
    ((extendDomain_apply_mem S.1 (psTriangle_mem_triDomain Δ (t, p) hxp)).trans
      (piecePoly_apply Δ S (t, p) hxp).symm)
  have hud : UniqueDiffOn ℝ (Δ.psTriangle (t, p)).closedSimplex := by
    have h := uniqueDiffOn_iUnion_closedSimplex (fun _ : Unit ↦ Δ.psTriangle (t, p))
    rwa [Set.iUnion_const] at h
  exact ((hd_open.hasFDerivWithinAt (s := (Δ.psTriangle (t, p)).closedSimplex)).fderivWithin
    (hud x hxp)).symm.trans (hp_congr.fderivWithin (hud x hxp))

private lemma piecePoly_blossom_eq_of_c2_bisectors (S : C1SplineSpace Δ) (t : ι)
    (h01 : IsSmoothAcrossEdge 2
      (Δ.subTriangle t ((F t).points 0) ((F t).points 1)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (Δ.subTriangle t ((F t).points 1) ((F t).points 0)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (extendDomain S.1))
    (h12 : IsSmoothAcrossEdge 2
      (Δ.subTriangle t ((F t).points 1) ((F t).points 2)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (Δ.subTriangle t ((F t).points 2) ((F t).points 1)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (extendDomain S.1))
    (h20 : IsSmoothAcrossEdge 2
      (Δ.subTriangle t ((F t).points 2) ((F t).points 0)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (Δ.subTriangle t ((F t).points 0) ((F t).points 2)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (extendDomain S.1))
    (p₁ p₂ : SubTriIdx) (a b : E2) :
    cubicBlossom (piecePoly Δ S (t, p₁)) (Δ.triSplit t) a b =
      cubicBlossom (piecePoly Δ S (t, p₂)) (Δ.triSplit t) a b := by
  let c := Δ.triSplit t
  let v : Fin 3 → E2 := (F t).points
  let p01 : SubTriIdx := ⟨(0, 1), by decide⟩
  let p10 : SubTriIdx := ⟨(1, 0), by decide⟩
  let p12 : SubTriIdx := ⟨(1, 2), by decide⟩
  let p21 : SubTriIdx := ⟨(2, 1), by decide⟩
  let p20 : SubTriIdx := ⟨(2, 0), by decide⟩
  let p02 : SubTriIdx := ⟨(0, 2), by decide⟩
  have hV012 : SimplexSpline.triVertexSet (F t) = {v 0, v 1, v 2} := triVertexSet_eq_three (F t)
  have bisec_eq : ∀ {i j : Fin 3} (hij : i ≠ j)
      (hsm : IsSmoothAcrossEdge 2
        (Δ.subTriangle t (v i) (v j) (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij))
        (Δ.subTriangle t (v j) (v i) (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij.symm))
        (extendDomain S.1)) (x y : E2),
      cubicBlossom (piecePoly Δ S (t, ⟨(i, j), hij⟩)) c x y =
        cubicBlossom (piecePoly Δ S (t, ⟨(j, i), hij.symm⟩)) c x y := fun {i j} hij hsm x y ↦ by
    have e1 := SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij
    have e2 := SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij.symm
    have he1 : s(Δ.edgeSplit s(v i, v j), c) ∈
        SimplexSpline.triEdgeSet (Δ.subTriangle t (v i) (v j) e1) := by
      rw [SimplexSpline.mem_triEdgeSet_iff]; right; left; simp [c]
    have he2 : s(Δ.edgeSplit s(v i, v j), c) ∈
        SimplexSpline.triEdgeSet (Δ.subTriangle t (v j) (v i) e2) := by
      rw [SimplexSpline.mem_triEdgeSet_iff]; right; left; simp [c, Sym2.eq_swap]
    have hbl := (isSmoothAcrossEdge_two_iff_cubicBlossom_line he1 he2
      (Δ.subTriangle_closedSimplex_inter_swap t e1 e2)
      (fun z hz ↦ (extendDomain_apply_mem S.1 _).trans (subTriPoly_apply Δ S t e1 hz).symm)
      (fun z hz ↦ (extendDomain_apply_mem S.1 _).trans (subTriPoly_apply Δ S t e2 hz).symm)).mp
      hsm c (right_mem_affineSpan_pair ℝ _ _) x y
    rwa [subTriPoly_eq_piecePoly Δ S t e1 (p := ⟨(i, j), hij⟩) rfl rfl,
      subTriPoly_eq_piecePoly Δ S t e2 (p := ⟨(j, i), hij.symm⟩) rfl rfl] at hbl
  have b01_10 := bisec_eq (by decide) h01
  have b12_21 := bisec_eq (by decide) h12
  have b20_02 := bisec_eq (by decide) h20
  have rad_eq : ∀ {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
      (hV : SimplexSpline.triVertexSet (F t) = {v i, v j, v k}) (y : E2),
      cubicBlossom (piecePoly Δ S (t, ⟨(i, j), hij⟩)) c (v i) y =
        cubicBlossom (piecePoly Δ S (t, ⟨(i, k), hik⟩)) c (v i) y := fun {i j k} hij hik hV y ↦ by
    have e1 := SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij
    have e2 := SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hik
    have hbl := subTriPoly_blossom_eq_adjacent Δ S t hV e1 e2
      (right_mem_affineSpan_pair ℝ (v i) c) (left_mem_affineSpan_pair ℝ (v i) c) y
    rwa [subTriPoly_eq_piecePoly Δ S t e1 (p := ⟨(i, j), hij⟩) rfl rfl,
      subTriPoly_eq_piecePoly Δ S t e2 (p := ⟨(i, k), hik⟩) rfl rfl] at hbl
  have r0 := rad_eq (by decide) (by decide) hV012
  have r1 := rad_eq (by decide) (by decide) (triVertexSet_swap12 hV012)
  have r2 := rad_eq (by decide) (by decide) (triVertexSet_rot (triVertexSet_rot hV012))
  let B : Fin 3 → E2 → E2 → ℝ := fun idx x y ↦
    match idx with
    | 0 => cubicBlossom (piecePoly Δ S (t, p01)) c x y
    | 1 => cubicBlossom (piecePoly Δ S (t, p12)) c x y
    | 2 => cubicBlossom (piecePoly Δ S (t, p20)) c x y
  have B_symm : ∀ idx x y, B idx x y = B idx y x := fun idx x y ↦ by
    fin_cases idx <;> exact cubicBlossom_comm23 _ c x y
  have e01 : B 0 (v 0) (v 1) = B 1 (v 0) (v 1) ∧ B 1 (v 0) (v 1) = B 2 (v 0) (v 1) := by
    have h01' : B 0 (v 0) (v 1) = B 1 (v 0) (v 1) := by
      calc B 0 (v 0) (v 1) = B 0 (v 1) (v 0) := B_symm 0 _ _
        _ = cubicBlossom (piecePoly Δ S (t, p10)) c (v 1) (v 0) := b01_10 _ _
        _ = B 1 (v 1) (v 0) := r1 _
        _ = B 1 (v 0) (v 1) := B_symm 1 _ _
    exact ⟨h01', h01'.symm.trans ((r0 (v 1)).trans (b20_02 (v 0) (v 1)).symm)⟩
  have e02 : B 0 (v 0) (v 2) = B 1 (v 0) (v 2) ∧ B 1 (v 0) (v 2) = B 2 (v 0) (v 2) := by
    have h02' : B 0 (v 0) (v 2) = B 2 (v 0) (v 2) := (r0 (v 2)).trans (b20_02 (v 0) (v 2)).symm
    have h12' : B 1 (v 0) (v 2) = B 2 (v 0) (v 2) := by
      calc B 1 (v 0) (v 2) = B 1 (v 2) (v 0) := B_symm 1 _ _
        _ = cubicBlossom (piecePoly Δ S (t, p21)) c (v 2) (v 0) := b12_21 _ _
        _ = B 2 (v 2) (v 0) := (r2 _).symm
        _ = B 2 (v 0) (v 2) := B_symm 2 _ _
    exact ⟨h02'.trans h12'.symm, h12'⟩
  have e12 : B 0 (v 1) (v 2) = B 1 (v 1) (v 2) ∧ B 1 (v 1) (v 2) = B 2 (v 1) (v 2) := by
    refine ⟨(b01_10 (v 1) (v 2)).trans (r1 (v 2)), ?_⟩
    calc B 1 (v 1) (v 2) = B 1 (v 2) (v 1) := B_symm 1 _ _
      _ = cubicBlossom (piecePoly Δ S (t, p21)) c (v 2) (v 1) := b12_21 _ _
      _ = B 2 (v 2) (v 1) := (r2 _).symm
      _ = B 2 (v 1) (v 2) := B_symm 2 _ _
  have B_center : ∀ idx y, B idx c y = cubicBlossom (piecePoly Δ S (t, p01)) c c y := by
    intro idx y
    have hq : ∀ q : SubTriIdx,
        cubicBlossom (piecePoly Δ S (t, q)) c c y =
          cubicBlossom (piecePoly Δ S (t, p01)) c c y := fun q ↦ by
      have hc_mem : ∀ q' : SubTriIdx, c ∈ (Δ.psTriangle (t, q')).closedSimplex := fun q' ↦
        (show (Δ.psTriangle (t, q')).points 2 = c from rfl) ▸
          (Δ.psTriangle (t, q')).point_mem_closedSimplex 2
      have hval : (piecePoly Δ S (t, q)).1 c = (piecePoly Δ S (t, p01)).1 c :=
        (piecePoly_apply Δ S (t, q) (hc_mem q)).trans
          (piecePoly_apply Δ S (t, p01) (hc_mem p01)).symm
      rw [cubicBlossom_two_same_eq_fderiv, cubicBlossom_two_same_eq_fderiv, hval,
        ← fderiv_extendDomain_eq_piecePoly Δ S t q (Δ.triSplit_mem_openSimplex t) (hc_mem q),
        ← fderiv_extendDomain_eq_piecePoly Δ S t p01 (Δ.triSplit_mem_openSimplex t) (hc_mem p01)]
    fin_cases idx
    exacts [rfl, hq p12, hq p20]
  have B_expand : ∀ idx y, B idx c y =
      Δ.triSplitBary t 0 * B idx (v 0) y + Δ.triSplitBary t 1 * B idx (v 1) y +
        Δ.triSplitBary t 2 * B idx (v 2) y := fun idx y ↦ by
    have step : ∀ P : SimplexSpline.polyFun2 3,
        cubicBlossom P c c y =
          Δ.triSplitBary t 0 * cubicBlossom P c (v 0) y +
          Δ.triSplitBary t 1 * cubicBlossom P c (v 1) y +
          Δ.triSplitBary t 2 * cubicBlossom P c (v 2) y := fun P ↦ by
      have hc_eq : c = ∑ m, Δ.triSplitBary t m • v m := (Δ.sum_triSplitBary_smul t).symm
      have h1 : cubicBlossom P c c y =
          cubicBlossom P (∑ m, Δ.triSplitBary t m • v m) c y := by rw [← hc_eq]
      rw [h1,
        cubicBlossom_sum_smul_fst Finset.univ (Δ.triSplitBary t) v (Δ.sum_triSplitBary t),
        Fin.sum_univ_three, cubicBlossom_comm12 P (v 0), cubicBlossom_comm12 P (v 1),
        cubicBlossom_comm12 P (v 2)]
    fin_cases idx <;> exact step _
  have e00 : B 0 (v 0) (v 0) = B 1 (v 0) (v 0) ∧ B 1 (v 0) (v 0) = B 2 (v 0) (v 0) := by
    have hγ0 : Δ.triSplitBary t 0 ≠ 0 := (Δ.triSplitBary_pos t 0).ne'
    have h01' := (B_center 0 (v 0)).trans (B_center 1 (v 0)).symm
    have h12' := (B_center 1 (v 0)).trans (B_center 2 (v 0)).symm
    rw [B_expand 0 (v 0), B_expand 1 (v 0), B_symm 0 (v 1) (v 0), B_symm 1 (v 1) (v 0),
      B_symm 0 (v 2) (v 0), B_symm 1 (v 2) (v 0), e01.1, e02.1] at h01'
    rw [B_expand 1 (v 0), B_expand 2 (v 0), B_symm 1 (v 1) (v 0), B_symm 2 (v 1) (v 0),
      B_symm 1 (v 2) (v 0), B_symm 2 (v 2) (v 0), e01.2, e02.2] at h12'
    exact ⟨mul_left_cancel₀ hγ0 (by linarith), mul_left_cancel₀ hγ0 (by linarith)⟩
  have e11 : B 0 (v 1) (v 1) = B 1 (v 1) (v 1) ∧ B 1 (v 1) (v 1) = B 2 (v 1) (v 1) := by
    have hγ1 : Δ.triSplitBary t 1 ≠ 0 := (Δ.triSplitBary_pos t 1).ne'
    have h01' := (B_center 0 (v 1)).trans (B_center 1 (v 1)).symm
    have h12' := (B_center 1 (v 1)).trans (B_center 2 (v 1)).symm
    rw [B_expand 0 (v 1), B_expand 1 (v 1), B_symm 0 (v 2) (v 1), B_symm 1 (v 2) (v 1),
      e01.1, e12.1] at h01'
    rw [B_expand 1 (v 1), B_expand 2 (v 1), B_symm 1 (v 2) (v 1), B_symm 2 (v 2) (v 1),
      e01.2, e12.2] at h12'
    exact ⟨mul_left_cancel₀ hγ1 (by linarith), mul_left_cancel₀ hγ1 (by linarith)⟩
  have e22 : B 0 (v 2) (v 2) = B 1 (v 2) (v 2) ∧ B 1 (v 2) (v 2) = B 2 (v 2) (v 2) := by
    have hγ2 : Δ.triSplitBary t 2 ≠ 0 := (Δ.triSplitBary_pos t 2).ne'
    have h01' := (B_center 0 (v 2)).trans (B_center 1 (v 2)).symm
    have h12' := (B_center 1 (v 2)).trans (B_center 2 (v 2)).symm
    rw [B_expand 0 (v 2), B_expand 1 (v 2), e02.1, e12.1] at h01'
    rw [B_expand 1 (v 2), B_expand 2 (v 2), e02.2, e12.2] at h12'
    exact ⟨mul_left_cancel₀ hγ2 (by linarith), mul_left_cancel₀ hγ2 (by linarith)⟩
  have hB01 : ∀ x y, B 0 x y = B 1 x y := fun x y ↦ by
    have hexp : ∀ idx, B idx x y =
        ∑ r : Fin 3, baryCoord (F t) r x * ∑ s : Fin 3, baryCoord (F t) s y *
          B idx (v r) (v s) := fun idx ↦ by
      have step : ∀ P : SimplexSpline.polyFun2 3,
          cubicBlossom P c x y =
            ∑ r : Fin 3, baryCoord (F t) r x * ∑ s : Fin 3, baryCoord (F t) s y *
              cubicBlossom P c (v r) (v s) := fun P ↦ by
        conv_lhs => rw [← sum_baryCoord_smul (F t) x]
        rw [cubicBlossom_sum_smul_snd Finset.univ (fun r ↦ baryCoord (F t) r x) v
          (sum_baryCoord (F t) x)]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        conv_lhs => rw [← sum_baryCoord_smul (F t) y]
        rw [cubicBlossom_sum_smul_thd Finset.univ (fun s ↦ baryCoord (F t) s y) v
          (sum_baryCoord (F t) y), Finset.mul_sum]
      fin_cases idx <;> exact step _
    rw [hexp 0, hexp 1]
    refine Finset.sum_congr rfl fun r _ ↦ congrArg _ (Finset.sum_congr rfl fun s _ ↦ ?_)
    fin_cases r <;> fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact congrArg _ e00.1
    · exact congrArg _ e01.1
    · exact congrArg _ e02.1
    · rw [B_symm 0 (v 1) (v 0), B_symm 1 (v 1) (v 0)]; exact congrArg _ e01.1
    · exact congrArg _ e11.1
    · exact congrArg _ e12.1
    · rw [B_symm 0 (v 2) (v 0), B_symm 1 (v 2) (v 0)]; exact congrArg _ e02.1
    · rw [B_symm 0 (v 2) (v 1), B_symm 1 (v 2) (v 1)]; exact congrArg _ e12.1
    · exact congrArg _ e22.1
  have hB12 : ∀ x y, B 1 x y = B 2 x y := fun x y ↦ by
    have hexp : ∀ idx, B idx x y =
        ∑ r : Fin 3, baryCoord (F t) r x * ∑ s : Fin 3, baryCoord (F t) s y *
          B idx (v r) (v s) := fun idx ↦ by
      have step : ∀ P : SimplexSpline.polyFun2 3,
          cubicBlossom P c x y =
            ∑ r : Fin 3, baryCoord (F t) r x * ∑ s : Fin 3, baryCoord (F t) s y *
              cubicBlossom P c (v r) (v s) := fun P ↦ by
        conv_lhs => rw [← sum_baryCoord_smul (F t) x]
        rw [cubicBlossom_sum_smul_snd Finset.univ (fun r ↦ baryCoord (F t) r x) v
          (sum_baryCoord (F t) x)]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        conv_lhs => rw [← sum_baryCoord_smul (F t) y]
        rw [cubicBlossom_sum_smul_thd Finset.univ (fun s ↦ baryCoord (F t) s y) v
          (sum_baryCoord (F t) y), Finset.mul_sum]
      fin_cases idx <;> exact step _
    rw [hexp 1, hexp 2]
    refine Finset.sum_congr rfl fun r _ ↦ congrArg _ (Finset.sum_congr rfl fun s _ ↦ ?_)
    fin_cases r <;> fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact congrArg _ e00.2
    · exact congrArg _ e01.2
    · exact congrArg _ e02.2
    · rw [B_symm 1 (v 1) (v 0), B_symm 2 (v 1) (v 0)]; exact congrArg _ e01.2
    · exact congrArg _ e11.2
    · exact congrArg _ e12.2
    · rw [B_symm 1 (v 2) (v 0), B_symm 2 (v 2) (v 0)]; exact congrArg _ e02.2
    · rw [B_symm 1 (v 2) (v 1), B_symm 2 (v 2) (v 1)]; exact congrArg _ e12.2
    · exact congrArg _ e22.2
  have hP_to_B : ∀ p : SubTriIdx,
      cubicBlossom (piecePoly Δ S (t, p)) c a b = B 0 a b := fun p ↦ by
    rcases p with ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij ⊢
    · exact absurd rfl hij
    · rfl
    · exact (b20_02 a b).symm.trans ((hB01 a b).trans (hB12 a b)).symm
    · exact (b01_10 a b).symm
    · exact absurd rfl hij
    · exact (hB01 a b).symm
    · exact ((hB01 a b).trans (hB12 a b)).symm
    · exact (b12_21 a b).symm.trans (hB01 a b).symm
    · exact absurd rfl hij
  exact (hP_to_B p₁).trans (hP_to_B p₂).symm

private lemma iteratedFDeriv_eq_of_cubicBlossom_center_eq
    {P Q : SimplexSpline.polyFun2 3} {c : E2}
    (hbl : ∀ a b : E2, cubicBlossom P c a b = cubicBlossom Q c a b)
    {m : ℕ} (hm : m ≤ 2) :
    iteratedFDeriv ℝ m P.1 c = iteratedFDeriv ℝ m Q.1 c := by
  let D : SimplexSpline.polyFun2 3 := P - Q
  have hD : ∀ a b : E2, cubicBlossom D c a b = 0 := fun a b ↦ by
    simp [D, map_sub, hbl a b]
  have h0 : D.1 c = 0 := by rw [← cubicBlossom_diag D c, hD c c]
  have h1 : fderiv ℝ D.1 c = 0 := by
    ext w
    have hbw := hD c (c + w)
    rw [cubicBlossom_two_same_eq_fderiv, h0, add_sub_cancel_left, zero_add] at hbw
    exact (mul_eq_zero.mp hbw).resolve_left (by norm_num)
  have h2 : iteratedFDeriv ℝ 2 D.1 c = 0 := by
    ext v
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv]
    have hbv := hD (c + v 0) (c + v 1)
    rw [cubicBlossom_one_same_eq_iteratedFDeriv_two D h0 h1,
      add_sub_cancel_left, add_sub_cancel_left] at hbv
    change iteratedFDeriv ℝ 2 D.1 c ![v 0, v 1] = 0
    linarith
  have hcP : ContDiff ℝ m P.1 := (SimplexSpline.contDiff_of_mem_polyFun2 P.2).of_le le_top
  have hcQ : ContDiff ℝ m Q.1 := (SimplexSpline.contDiff_of_mem_polyFun2 Q.2).of_le le_top
  have hsub : D.1 = P.1 - Q.1 := rfl
  have hDm : iteratedFDeriv ℝ m D.1 c = 0 := by
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
    · ext; simp [iteratedFDeriv_zero_apply, h0]
    · ext v; simp [iteratedFDeriv_one_apply, h1]
    · exact h2
  rw [hsub, iteratedFDeriv_sub hcP hcQ, Pi.sub_apply, sub_eq_zero] at hDm
  exact hDm

end AuxiliaryGeometry

/-! ### 1. $C^2$ Smoothness Across $[v_{ij}, v_{ijk}]$ (Section 3.1) -/

section BisectorEdgeC2

variable {ι : Type*} [Fintype ι]
variable {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
variable (Δ : PowellSabinRefinement F)

/-- **Proposition 3 (boundary / bisector blossom form)**: for
an edge $e_{ij} = s(v_i, v_j)$ of triangle $t$, a spline
$S \in \mathbb{S}_3^1(\Delta_{\mathrm{PS}})$ is $C^2$ smooth across $[v_{ij}, v_{ijk}]$ iff
$\mathcal{B}[S|_{t_{i,j,k}}]$ and $\mathcal{B}[S|_{t_{j,i,k}}]$ match at $(v_i, v_j, v_{ijk})$ and
$(v_i, v_j, v_{ij})$. -/
theorem pro_c2_smoothness_et_boundary (S : C1SplineSpace Δ) {t : ι}
    {vi vj : EuclideanSpace ℝ (Fin 2)}
    (ht : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t))
    (hts : s(vj, vi) ∈ SimplexSpline.triEdgeSet (F t)) :
    IsSmoothAcrossEdge 2 (Δ.subTriangle t vi vj ht) (Δ.subTriangle t vj vi hts)
      (extendDomain S.1) ↔
      cubicBlossom (subTriPoly Δ S t vi vj ht) vi vj (Δ.triSplit t) =
        cubicBlossom (subTriPoly Δ S t vj vi hts) vj vi (Δ.triSplit t) ∧
      cubicBlossom (subTriPoly Δ S t vi vj ht) vi vj (Δ.edgeSplit s(vi, vj)) =
        cubicBlossom (subTriPoly Δ S t vj vi hts) vj vi (Δ.edgeSplit s(vi, vj)) := by
  have he₁ : s(Δ.triSplit t, Δ.edgeSplit s(vi, vj)) ∈
      SimplexSpline.triEdgeSet (Δ.subTriangle t vi vj ht) := by
    rw [SimplexSpline.mem_triEdgeSet_iff]; right; left; simp [Sym2.eq_swap]
  have he₂ : s(Δ.triSplit t, Δ.edgeSplit s(vi, vj)) ∈
      SimplexSpline.triEdgeSet (Δ.subTriangle t vj vi hts) := by
    rw [SimplexSpline.mem_triEdgeSet_iff]; right; left; simp [Sym2.eq_swap]
  have hinter : (Δ.subTriangle t vi vj ht).closedSimplex ∩
      (Δ.subTriangle t vj vi hts).closedSimplex =
        segment ℝ (Δ.triSplit t) (Δ.edgeSplit s(vi, vj)) := by
    rw [segment_symm]
    exact Δ.subTriangle_closedSimplex_inter_swap t ht hts
  have hq₁ : vi ∉ affineSpan ℝ
      ({Δ.triSplit t, Δ.edgeSplit s(vi, vj)} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [Set.pair_comm]; exact Δ.vertex_notMem_affineSpan_edgeSplit_triSplit t ht
  have hq₂ : vj ∉ affineSpan ℝ
      ({Δ.triSplit t, Δ.edgeSplit s(vi, vj)} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [Set.pair_comm]; exact Δ.snd_vertex_notMem_affineSpan_edgeSplit_triSplit t ht
  rw [smoothness_edge_c2 he₁ he₂ hinter
    (fun x hx ↦ (extendDomain_apply_mem S.1 _).trans (subTriPoly_apply Δ S t ht hx).symm)
    (fun x hx ↦ (extendDomain_apply_mem S.1 _).trans (subTriPoly_apply Δ S t hts hx).symm)
    (isSmoothAcrossEdge_swap Δ S t ht hts)
    (left_mem_affineSpan_pair ℝ _ _) (right_mem_affineSpan_pair ℝ _ _)
    (Δ.triSplit_ne_edgeSplit ((SimplexSpline.mem_triEdges_iff F).mpr ⟨t, ht⟩)) hq₁ hq₂]
  have hrot₁ : ∀ z, cubicBlossom (subTriPoly Δ S t vi vj ht) z vi vj =
      cubicBlossom (subTriPoly Δ S t vi vj ht) vi vj z := fun z ↦
    cubicBlossom_rot _ z vi vj
  have hrot₂ : ∀ z, cubicBlossom (subTriPoly Δ S t vj vi hts) z vi vj =
      cubicBlossom (subTriPoly Δ S t vj vi hts) vj vi z := fun z ↦
    (cubicBlossom_rot _ z vi vj).trans (cubicBlossom_comm12 _ vi vj z)
  rw [hrot₁, hrot₂, hrot₁, hrot₂]

/-- **Proposition 3 (interior edge case)**:
for an interior edge $e_{ij} = s(v_i, v_j)$ shared by distinct triangles $t \ne t'$,
$S \in \mathbb{S}_3^1(\Delta_{\mathrm{PS}})$ is $C^2$ smooth across $[v_{ij}, v_{ijk}]$ iff
$\beta_{i,j,k}^t(S) = \beta_{j,i,k}^t(S)$ and $\beta_{i,j,k'}^t(S) = \beta_{j,i,k'}^t(S)$. -/
theorem pro_c2_smoothness_et_interior (S : C1SplineSpace Δ) {t t' : ι} (hne : t ≠ t')
    {vi vj : EuclideanSpace ℝ (Fin 2)}
    (ht : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t))
    (hts : s(vj, vi) ∈ SimplexSpline.triEdgeSet (F t))
    (ht' : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t'))
    (hts' : s(vj, vi) ∈ SimplexSpline.triEdgeSet (F t')) :
    IsSmoothAcrossEdge 2 (Δ.subTriangle t vi vj ht) (Δ.subTriangle t vj vi hts)
      (extendDomain S.1) ↔
      cubicBlossom (subTriPoly Δ S t vi vj ht) vi vj (Δ.triSplit t) =
        cubicBlossom (subTriPoly Δ S t vj vi hts) vj vi (Δ.triSplit t) ∧
      cubicBlossom (subTriPoly Δ S t' vi vj ht') vi vj (Δ.triSplit t') =
        cubicBlossom (subTriPoly Δ S t' vj vi hts') vj vi (Δ.triSplit t') := by
  rw [pro_c2_smoothness_et_boundary Δ S ht hts]
  let μ := Δ.triSplitEdgeRatio t t' s(vi, vj)
  have hμ0 : μ ≠ 0 := (Δ.triSplitEdgeRatio_pos hne ht ht').ne'
  have hm_eq := Δ.edgeSplit_eq_triSplit_smul_add_smul hne ht ht'
  have hc1_ij := subTriPoly_blossom_eq_other Δ S hne ht ht'
    (left_mem_affineSpan_pair ℝ _ _) (snd_mem_affineSpan_fst_edgeSplit Δ ht) (Δ.triSplit t')
  have hc1_ji := subTriPoly_blossom_eq_other Δ S hne hts hts'
    (left_mem_affineSpan_pair ℝ _ _) (snd_mem_affineSpan_fst_edgeSplit Δ hts) (Δ.triSplit t')
  have hexp₁ : cubicBlossom (subTriPoly Δ S t vi vj ht) vi vj (Δ.edgeSplit s(vi, vj)) =
      (1 - μ) * cubicBlossom (subTriPoly Δ S t vi vj ht) vi vj (Δ.triSplit t) +
        μ * cubicBlossom (subTriPoly Δ S t' vi vj ht') vi vj (Δ.triSplit t') := by
    rw [hm_eq, cubicBlossom_affine_thd, hc1_ij]
  have hexp₂ : cubicBlossom (subTriPoly Δ S t vj vi hts) vj vi (Δ.edgeSplit s(vi, vj)) =
      (1 - μ) * cubicBlossom (subTriPoly Δ S t vj vi hts) vj vi (Δ.triSplit t) +
        μ * cubicBlossom (subTriPoly Δ S t' vj vi hts') vj vi (Δ.triSplit t') := by
    rw [hm_eq, cubicBlossom_affine_thd, hc1_ji]
  rw [hexp₁, hexp₂]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, mul_left_cancel₀ hμ0 (by rw [h1] at h2; linarith)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, by rw [h1, h2]⟩⟩

/-- Dual-functional form of `pro_c2_smoothness_et_boundary` in terms of `betaSubTri` and
`betaBdryEdge`. -/
theorem pro_c2_smoothness_et_boundary_beta (S : C1SplineSpace Δ) {t : ι}
    {p₁ p₂ : SubTriIdx} (hp_swap : p₂ = ⟨(p₁.1.2, p₁.1.1), p₁.2.symm⟩)
    {e₁ e₂ : Δ.psBoundaryEdges}
    (he₁ : e₁.1 = s((F t).points p₁.1.1,
      Δ.edgeSplit s((F t).points p₁.1.1, (F t).points p₁.1.2)))
    (he₂ : e₂.1 = s((F t).points p₂.1.1,
      Δ.edgeSplit s((F t).points p₂.1.1, (F t).points p₂.1.2))) :
    IsSmoothAcrossEdge 2
      (Δ.subTriangle t ((F t).points p₁.1.1) ((F t).points p₁.1.2)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p₁.2))
      (Δ.subTriangle t ((F t).points p₂.1.1) ((F t).points p₂.1.2)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p₂.2))
      (extendDomain S.1) ↔
      betaSubTri Δ (t, p₁) S = betaSubTri Δ (t, p₂) S ∧
      betaBdryEdge Δ e₁ S = betaBdryEdge Δ e₂ S := by
  subst hp_swap
  have h1 := SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p₁.2
  have h2 := SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p₁.2.symm
  rw [pro_c2_smoothness_et_boundary Δ S h1 h2,
    betaSubTri_eq_subTriPoly Δ S t h1 rfl rfl,
    betaSubTri_eq_subTriPoly Δ S t h2 rfl rfl,
    betaBdryEdge_eq_subTriPoly Δ S e₁ h1 he₁,
    betaBdryEdge_eq_subTriPoly Δ S e₂ h2 he₂]
  simp only [Sym2.eq_swap]

/-- Dual-functional form of `pro_c2_smoothness_et_interior` in terms of `betaSubTri`. -/
theorem pro_c2_smoothness_et_interior_beta (S : C1SplineSpace Δ) {t t' : ι} (hne : t ≠ t')
    {p₁ p₂ : SubTriIdx} (hp_swap : p₂ = ⟨(p₁.1.2, p₁.1.1), p₁.2.symm⟩)
    {q₁ q₂ : SubTriIdx}
    (hq₁_1 : (F t').points q₁.1.1 = (F t).points p₁.1.1)
    (hq₁_2 : (F t').points q₁.1.2 = (F t).points p₁.1.2)
    (hq₂_1 : (F t').points q₂.1.1 = (F t).points p₂.1.1)
    (hq₂_2 : (F t').points q₂.1.2 = (F t).points p₂.1.2) :
    IsSmoothAcrossEdge 2
      (Δ.subTriangle t ((F t).points p₁.1.1) ((F t).points p₁.1.2)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p₁.2))
      (Δ.subTriangle t ((F t).points p₂.1.1) ((F t).points p₂.1.2)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p₂.2))
      (extendDomain S.1) ↔
      betaSubTri Δ (t, p₁) S = betaSubTri Δ (t, p₂) S ∧
      betaSubTri Δ (t', q₁) S = betaSubTri Δ (t', q₂) S := by
  subst hp_swap
  have h1 := SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p₁.2
  have h2 := SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p₁.2.symm
  have h1' := SimplexSpline.edge_mem_triEdgeSet_of_ne (F t') q₁.2
  have h2' := SimplexSpline.edge_mem_triEdgeSet_of_ne (F t') q₂.2
  have h1'' : s((F t).points p₁.1.1, (F t).points p₁.1.2) ∈
      SimplexSpline.triEdgeSet (F t') := hq₁_1 ▸ hq₁_2 ▸ h1'
  have h2'' : s((F t).points p₁.1.2, (F t).points p₁.1.1) ∈
      SimplexSpline.triEdgeSet (F t') := hq₂_1 ▸ hq₂_2 ▸ h2'
  rw [pro_c2_smoothness_et_interior Δ S hne h1 h2 h1'' h2'',
    betaSubTri_eq_subTriPoly Δ S t h1 rfl rfl,
    betaSubTri_eq_subTriPoly Δ S t h2 rfl rfl,
    betaSubTri_eq_subTriPoly Δ S t' h1'' hq₁_1 hq₁_2,
    betaSubTri_eq_subTriPoly Δ S t' h2'' hq₂_1 hq₂_2]

/-- Explicit second Fréchet derivative of `extendDomain S.1` at `Δ.triSplit t` under the
bisector $C^2$ smoothness conditions of Remark 4. -/
theorem rem_c2_smoothness_et_hasFDerivAt (S : C1SplineSpace Δ) (t : ι)
    (h01 : IsSmoothAcrossEdge 2
      (Δ.subTriangle t ((F t).points 0) ((F t).points 1)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (Δ.subTriangle t ((F t).points 1) ((F t).points 0)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (extendDomain S.1))
    (h12 : IsSmoothAcrossEdge 2
      (Δ.subTriangle t ((F t).points 1) ((F t).points 2)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (Δ.subTriangle t ((F t).points 2) ((F t).points 1)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (extendDomain S.1))
    (h20 : IsSmoothAcrossEdge 2
      (Δ.subTriangle t ((F t).points 2) ((F t).points 0)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (Δ.subTriangle t ((F t).points 0) ((F t).points 2)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (extendDomain S.1))
    (p : SubTriIdx) :
    HasFDerivAt (fderiv ℝ (extendDomain S.1))
      (fderiv ℝ (fderiv ℝ (piecePoly Δ S (t, p)).1) (Δ.triSplit t)) (Δ.triSplit t) := by
  have hderiv : ∀ m ≤ 2, ∀ p₁ p₂ : SubTriIdx,
      iteratedFDeriv ℝ m (piecePoly Δ S (t, p₁)).1 (Δ.triSplit t) =
        iteratedFDeriv ℝ m (piecePoly Δ S (t, p₂)).1 (Δ.triSplit t) := fun m hm p₁ p₂ ↦
    iteratedFDeriv_eq_of_cubicBlossom_center_eq
      (piecePoly_blossom_eq_of_c2_bisectors Δ S t h01 h12 h20 p₁ p₂) hm
  let c := Δ.triSplit t
  let g₀ : E2 → E2 →L[ℝ] ℝ := fderiv ℝ (piecePoly Δ S (t, p)).1
  let L₂ : E2 →L[ℝ] E2 →L[ℝ] ℝ := fderiv ℝ g₀ c
  have hg₀c : fderiv ℝ (extendDomain S.1) c = g₀ c := by
    have hc_mem : c ∈ (Δ.psTriangle (t, p)).closedSimplex :=
      (show (Δ.psTriangle (t, p)).points 2 = c from rfl) ▸
        (Δ.psTriangle (t, p)).point_mem_closedSimplex 2
    exact fderiv_extendDomain_eq_piecePoly Δ S t p (Δ.triSplit_mem_openSimplex t) hc_mem
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hp_nhds : ∀ q : SubTriIdx, ∀ᶠ h in 𝓝 (0 : E2),
      ‖fderiv ℝ (piecePoly Δ S (t, q)).1 (c + h) - g₀ c - L₂ h‖ ≤ ε * ‖h‖ := fun q ↦ by
    have hCd : ContDiff ℝ 2 (piecePoly Δ S (t, q)).1 :=
      (SimplexSpline.contDiff_of_mem_polyFun2 (piecePoly Δ S (t, q)).2).of_le le_top
    have hF' : DifferentiableAt ℝ (fderiv ℝ (piecePoly Δ S (t, q)).1) c :=
      ((hCd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
        one_ne_zero) c
    have hval_eq : fderiv ℝ (piecePoly Δ S (t, q)).1 c = g₀ c := by
      ext w; simpa [g₀, iteratedFDeriv_one_apply] using congrArg (fun M ↦ M ![w])
        (hderiv 1 (by decide) q p)
    have hder_eq : fderiv ℝ (fderiv ℝ (piecePoly Δ S (t, q)).1) c = L₂ := by
      ext u w; simpa [L₂, g₀, iteratedFDeriv_two_apply] using congrArg (fun M ↦ M ![u, w])
        (hderiv 2 (by decide) q p)
    have hlin := hF'.hasFDerivAt
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, hval_eq, hder_eq, Asymptotics.isLittleO_iff] at hlin
    exact hlin hε
  have hopen_zero : ∀ᶠ h in 𝓝 (0 : E2), c + h ∈ (F t).openSimplex := by
    have hcont : Continuous (fun h : E2 ↦ c + h) := continuous_const.add continuous_id
    have h0 : c + (0 : E2) ∈ (F t).openSimplex := by simpa [c] using Δ.triSplit_mem_openSimplex t
    exact (hcont.isOpen_preimage _ (F t).isOpen_openSimplex).mem_nhds h0
  filter_upwards [hopen_zero, Filter.eventually_all.mpr hp_nhds] with h hxo hpall
  have hxcl : c + h ∈ (F t).closedSimplex := (F t).openSimplex_subset_closedSimplex hxo
  rw [← Δ.iUnion_psTriangle_closedSimplex t, Set.mem_iUnion] at hxcl
  obtain ⟨q, hxq⟩ := hxcl
  rw [hg₀c, fderiv_extendDomain_eq_piecePoly Δ S t q hxo hxq]
  exact hpall q

/-- **Remark 4**: if `S : C1SplineSpace Δ` satisfies
`IsSmoothAcrossEdge 2` across all three bisector edges $[v_{ij}, v_{ijk}]$, $[v_{jk}, v_{ijk}]$,
and $[v_{ki}, v_{ijk}]$ of macro-triangle `t`, then:
(a) all six subtriangle polynomial pieces share the same iterated Fréchet derivatives up to
order $2$ at `Δ.triSplit t`, and
(b) `fderiv ℝ (extendDomain S.1)` is Fréchet differentiable at `Δ.triSplit t`. -/
theorem rem_c2_smoothness_et (S : C1SplineSpace Δ) (t : ι)
    (h01 : IsSmoothAcrossEdge 2
      (Δ.subTriangle t ((F t).points 0) ((F t).points 1)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (Δ.subTriangle t ((F t).points 1) ((F t).points 0)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (extendDomain S.1))
    (h12 : IsSmoothAcrossEdge 2
      (Δ.subTriangle t ((F t).points 1) ((F t).points 2)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (Δ.subTriangle t ((F t).points 2) ((F t).points 1)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (extendDomain S.1))
    (h20 : IsSmoothAcrossEdge 2
      (Δ.subTriangle t ((F t).points 2) ((F t).points 0)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (Δ.subTriangle t ((F t).points 0) ((F t).points 2)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (extendDomain S.1)) :
    (∀ m ≤ 2, ∀ p₁ p₂ : SubTriIdx,
      iteratedFDeriv ℝ m (piecePoly Δ S (t, p₁)).1 (Δ.triSplit t) =
        iteratedFDeriv ℝ m (piecePoly Δ S (t, p₂)).1 (Δ.triSplit t)) ∧
    DifferentiableAt ℝ (fderiv ℝ (extendDomain S.1)) (Δ.triSplit t) :=
  ⟨fun m hm p₁ p₂ ↦
    iteratedFDeriv_eq_of_cubicBlossom_center_eq
      (piecePoly_blossom_eq_of_c2_bisectors Δ S t h01 h12 h20 p₁ p₂) hm,
   (rem_c2_smoothness_et_hasFDerivAt Δ S t h01 h12 h20 ⟨(0, 1), by decide⟩).differentiableAt⟩

end BisectorEdgeC2

/-! ### 2. $C^2$ Smoothness Across $[v_i, v_{ijk}]$ (Section 3.2) -/

section RadialEdgeC2

variable {ι : Type*} [Fintype ι]
variable {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
variable (Δ : PowellSabinRefinement F)

/-- The collinearity weight $\nu_{ij,k} \in \mathbb{R}$ (`\eqref{eq:nu}`): the affine coordinate
of $v_k$ along $[v_{ijk}, v_{ijk'}]$ when $e_{ij} = s(v_i, v_j)$ is an interior edge shared
with $t' \ne t$, and along $[v_{ijk}, v_{ij}]$ when $e_{ij}$ is a boundary edge. -/
@[expose] noncomputable def nuWeight (t : ι) (vi vj vk : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let u : EuclideanSpace ℝ (Fin 2) :=
    @dite (EuclideanSpace ℝ (Fin 2))
      (∃ t' : ι, t' ≠ t ∧ s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t'))
      (Classical.propDecidable _)
      (fun h ↦ Δ.triSplit (Classical.choose h))
      (fun _ ↦ Δ.edgeSplit s(vi, vj))
  inner ℝ (vk - Δ.triSplit t) (u - Δ.triSplit t) / ‖u - Δ.triSplit t‖ ^ 2

/-- Definitional unfolding of `nuWeight`. -/
theorem nuWeight_def (t : ι) (vi vj vk : EuclideanSpace ℝ (Fin 2)) :
    nuWeight Δ t vi vj vk =
      let u : EuclideanSpace ℝ (Fin 2) :=
        @dite (EuclideanSpace ℝ (Fin 2))
          (∃ t' : ι, t' ≠ t ∧ s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t'))
          (Classical.propDecidable _)
          (fun h ↦ Δ.triSplit (Classical.choose h))
          (fun _ ↦ Δ.edgeSplit s(vi, vj))
      inner ℝ (vk - Δ.triSplit t) (u - Δ.triSplit t) / ‖u - Δ.triSplit t‖ ^ 2 := rfl

private lemma nuWeight_eq_interior {t t' : ι} (hne : t ≠ t')
    {vi vj : E2} (vk : E2)
    (ht : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t))
    (ht' : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t')) :
    nuWeight Δ t vi vj vk =
      inner ℝ (vk - Δ.triSplit t) (Δ.triSplit t' - Δ.triSplit t) /
        ‖Δ.triSplit t' - Δ.triSplit t‖ ^ 2 := by
  classical
  have hex : ∃ s : ι, s ≠ t ∧ s(vi, vj) ∈ SimplexSpline.triEdgeSet (F s) := ⟨t', hne.symm, ht'⟩
  rw [nuWeight_def]
  dsimp only
  rw [dite_eq_left hex]
  set s := Classical.choose hex
  obtain ⟨hs_ne, hs_mem⟩ := Classical.choose_spec hex
  have hst' : s = t' := by
    by_contra hst'_ne
    have hcard := card_attachedTriangles_le_two Δ.conformal s(vi, vj)
    have hsub : ({t, t', s} : Finset ι) ⊆ attachedTriangles F s(vi, vj) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;>
        exact mem_attachedTriangles_iff.mpr (by first | exact ht | exact ht' | exact hs_mem)
    have hcard3 : ({t, t', s} : Finset ι).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hst'_ne)]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne, hs_ne.symm⟩
    have := Finset.card_le_card hsub; omega
  rw [hst']

private lemma nuWeight_eq_boundary {t : ι} {vi vj : E2} (vk : E2)
    (he : s(vi, vj) ∈ boundaryEdges F)
    (ht : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t)) :
    nuWeight Δ t vi vj vk =
      inner ℝ (vk - Δ.triSplit t) (Δ.edgeSplit s(vi, vj) - Δ.triSplit t) /
        ‖Δ.edgeSplit s(vi, vj) - Δ.triSplit t‖ ^ 2 := by
  classical
  have hnot : ¬ ∃ s : ι, s ≠ t ∧ s(vi, vj) ∈ SimplexSpline.triEdgeSet (F s) := by
    rintro ⟨s, hs_ne, hs_mem⟩
    have hcard1 := (mem_boundaryEdges_iff_card_attachedTriangles Δ.conformal
      (boundaryEdges_subset_triEdges F he)).mp he
    have hsub : ({t, s} : Finset ι) ⊆ attachedTriangles F s(vi, vj) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;>
        exact mem_attachedTriangles_iff.mpr (by first | exact ht | exact hs_mem)
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hs_ne.symm, hcard1] at this; omega
  rw [nuWeight_def]
  dsimp only
  rw [dite_eq_right hnot]

/-- Characterization of `nuWeight` on an interior edge shared by `t ≠ t'`:
$v_k = (1 - \nu_{ij,k}) v_{ijk} + \nu_{ij,k} v_{ijk'}$ whenever $v_k, v_{ijk}, v_{ij}$ are
collinear. -/
theorem nuWeight_spec_interior {t t' : ι} (hne : t ≠ t')
    {vi vj vk : EuclideanSpace ℝ (Fin 2)}
    (ht : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t))
    (ht' : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t'))
    (hcol : Collinear ℝ ({vk, Δ.triSplit t, Δ.edgeSplit s(vi, vj)} :
      Set (EuclideanSpace ℝ (Fin 2)))) :
    vk = (1 - nuWeight Δ t vi vj vk) • Δ.triSplit t +
      nuWeight Δ t vi vj vk • Δ.triSplit t' := by
  rw [nuWeight_eq_interior Δ hne vk ht ht']
  have hmem := mem_affineSpan_edgeSplit_triSplit_of_collinear Δ ht hcol
  obtain ⟨α, hα⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
  rw [AffineMap.lineMap_apply_module, Δ.edgeSplit_eq_triSplit_smul_add_smul hne ht ht'] at hα
  set μ := Δ.triSplitEdgeRatio t t' s(vi, vj)
  set c := Δ.triSplit t
  set c' := Δ.triSplit t'
  have hvk_c : vk - c = ((1 - α) * μ) • (c' - c) := by
    calc vk - c = ((1 - α) • ((1 - μ) • c + μ • c') + α • c) - c := by rw [← hα]
      _ = ((1 - α) * μ) • (c' - c) := by module
  have hnorm0 : ‖c' - c‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Δ.triSplit_ne_of_ne hne).symm)
  have hratio : inner ℝ (vk - c) (c' - c) / ‖c' - c‖ ^ 2 = (1 - α) * μ := by
    rw [hvk_c, real_inner_smul_left, real_inner_self_eq_norm_sq,
      mul_div_cancel_right₀ _ (by positivity)]
  rw [hratio]
  calc vk = c + (vk - c) := by abel
    _ = c + ((1 - α) * μ) • (c' - c) := by rw [hvk_c]
    _ = (1 - (1 - α) * μ) • c + ((1 - α) * μ) • c' := by module

/-- Characterization of `nuWeight` on a boundary edge of `t`:
$v_k = (1 - \nu_{ij,k}) v_{ijk} + \nu_{ij,k} v_{ij}$ whenever $v_k, v_{ijk}, v_{ij}$ are
collinear. -/
theorem nuWeight_spec_boundary {t : ι}
    {vi vj vk : EuclideanSpace ℝ (Fin 2)}
    (he : s(vi, vj) ∈ boundaryEdges F)
    (ht : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t))
    (hcol : Collinear ℝ ({vk, Δ.triSplit t, Δ.edgeSplit s(vi, vj)} :
      Set (EuclideanSpace ℝ (Fin 2)))) :
    vk = (1 - nuWeight Δ t vi vj vk) • Δ.triSplit t +
      nuWeight Δ t vi vj vk • Δ.edgeSplit s(vi, vj) := by
  rw [nuWeight_eq_boundary Δ vk he ht]
  have hmem := mem_affineSpan_edgeSplit_triSplit_of_collinear Δ ht hcol
  obtain ⟨α, hα⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
  rw [AffineMap.lineMap_apply_module] at hα
  set c := Δ.triSplit t
  set m := Δ.edgeSplit s(vi, vj)
  have hvk_c : vk - c = (1 - α) • (m - c) := by
    calc vk - c = ((1 - α) • m + α • c) - c := by rw [← hα]
      _ = (1 - α) • (m - c) := by module
  have hne_mc : m ≠ c :=
    (Δ.triSplit_ne_edgeSplit ((SimplexSpline.mem_triEdges_iff F).mpr ⟨t, ht⟩)).symm
  have hnorm0 : ‖m - c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne_mc)
  have hratio : inner ℝ (vk - c) (m - c) / ‖m - c‖ ^ 2 = 1 - α := by
    rw [hvk_c, real_inner_smul_left, real_inner_self_eq_norm_sq,
      mul_div_cancel_right₀ _ (by positivity)]
  rw [hratio]
  calc vk = c + (vk - c) := by abel
    _ = c + (1 - α) • (m - c) := by rw [hvk_c]
    _ = (1 - (1 - α)) • c + (1 - α) • m := by module

/-- **Lemma 5 (interior edge case)**:
for an interior edge $s(v_i, v_j)$ shared by $t \ne t'$, if $v_k, v_{ijk}, v_{ij}$ are collinear,
then $\mathcal{B}[S|_{t_{i,j,k}}](v_i, v_j, v_k) = (1 - \nu_{ij,k}) \beta_{i,j,k}^t(S) +
\nu_{ij,k} \beta_{i,j,k'}^t(S)$. -/
theorem lem_c2_smooth_vt_bloss_v_interior (S : C1SplineSpace Δ) {t t' : ι} (hne : t ≠ t')
    {vi vj vk : EuclideanSpace ℝ (Fin 2)}
    (hij : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t))
    (ht' : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t'))
    (hcol : Collinear ℝ ({vk, Δ.triSplit t, Δ.edgeSplit s(vi, vj)} :
      Set (EuclideanSpace ℝ (Fin 2)))) :
    cubicBlossom (subTriPoly Δ S t vi vj hij) vi vj vk =
      (1 - nuWeight Δ t vi vj vk) *
        cubicBlossom (subTriPoly Δ S t vi vj hij) vi vj (Δ.triSplit t) +
      nuWeight Δ t vi vj vk *
        cubicBlossom (subTriPoly Δ S t' vi vj ht') vi vj (Δ.triSplit t') := by
  have hvk := nuWeight_spec_interior Δ hne hij ht' hcol
  conv_lhs => rw [hvk]
  rw [cubicBlossom_affine_thd]
  have hc1 := subTriPoly_blossom_eq_other Δ S hne hij ht'
    (left_mem_affineSpan_pair ℝ _ _) (snd_mem_affineSpan_fst_edgeSplit Δ hij) (Δ.triSplit t')
  rw [hc1]

/-- **Lemma 5 (boundary edge case)**:
for a boundary edge $s(v_i, v_j)$ of $t$, if $v_k, v_{ijk}, v_{ij}$ are collinear, then
$\mathcal{B}[S|_{t_{i,j,k}}](v_i, v_j, v_k) = (1 - \nu_{ij,k}) \beta_{i,j,k}^t(S) +
\nu_{ij,k} \beta_{i,j}^e(S)$. -/
theorem lem_c2_smooth_vt_bloss_v_boundary (S : C1SplineSpace Δ) {t : ι}
    {vi vj vk : EuclideanSpace ℝ (Fin 2)}
    (he : s(vi, vj) ∈ boundaryEdges F)
    (hij : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t))
    (hcol : Collinear ℝ ({vk, Δ.triSplit t, Δ.edgeSplit s(vi, vj)} :
      Set (EuclideanSpace ℝ (Fin 2)))) :
    cubicBlossom (subTriPoly Δ S t vi vj hij) vi vj vk =
      (1 - nuWeight Δ t vi vj vk) *
        cubicBlossom (subTriPoly Δ S t vi vj hij) vi vj (Δ.triSplit t) +
      nuWeight Δ t vi vj vk *
        cubicBlossom (subTriPoly Δ S t vi vj hij) vi vj (Δ.edgeSplit s(vi, vj)) := by
  have hvk := nuWeight_spec_boundary Δ he hij hcol
  conv_lhs => rw [hvk]
  rw [cubicBlossom_affine_thd]

/-- **Lemma 6**: if $v_k, v_{ijk}, v_{ij}$ are collinear, then
$\mathcal{B}[S|_{t_{i,j,k}}](v_{ijk}, v_j, v_k) = \beta_{j,k,i}^t(S)$ for every
$S \in \mathbb{S}_3^1(\Delta_{\mathrm{PS}})$. -/
theorem lem_c2_smooth_vt_bloss_t (S : C1SplineSpace Δ) {t : ι}
    {vi vj vk : EuclideanSpace ℝ (Fin 2)}
    (hV : SimplexSpline.triVertexSet (F t) = {vi, vj, vk})
    (hij : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t))
    (hjk : s(vj, vk) ∈ SimplexSpline.triEdgeSet (F t))
    (hcol : Collinear ℝ ({vk, Δ.triSplit t, Δ.edgeSplit s(vi, vj)} :
      Set (EuclideanSpace ℝ (Fin 2)))) :
    cubicBlossom (subTriPoly Δ S t vi vj hij) (Δ.triSplit t) vj vk =
      cubicBlossom (subTriPoly Δ S t vj vk hjk) vj vk (Δ.triSplit t) := by
  have hji : s(vj, vi) ∈ SimplexSpline.triEdgeSet (F t) := Sym2.eq_swap ▸ hij
  have hvk_span := mem_affineSpan_edgeSplit_triSplit_of_collinear Δ hij hcol
  have hc1_swap := subTriPoly_blossom_eq_swap Δ S t hij hji
    (right_mem_affineSpan_pair ℝ _ _) hvk_span vj
  have hc1_adj := subTriPoly_blossom_eq_adjacent Δ S t (triVertexSet_swap12 hV) hji hjk
    (right_mem_affineSpan_pair ℝ _ _) (left_mem_affineSpan_pair ℝ _ _) vk
  calc cubicBlossom (subTriPoly Δ S t vi vj hij) (Δ.triSplit t) vj vk
      = cubicBlossom (subTriPoly Δ S t vi vj hij) (Δ.triSplit t) vk vj :=
        cubicBlossom_comm23 _ _ _ _
    _ = cubicBlossom (subTriPoly Δ S t vj vi hji) (Δ.triSplit t) vk vj := hc1_swap
    _ = cubicBlossom (subTriPoly Δ S t vj vi hji) (Δ.triSplit t) vj vk :=
        cubicBlossom_comm23 _ _ _ _
    _ = cubicBlossom (subTriPoly Δ S t vj vk hjk) (Δ.triSplit t) vj vk := hc1_adj
    _ = cubicBlossom (subTriPoly Δ S t vj vk hjk) vj vk (Δ.triSplit t) :=
        cubicBlossom_rot _ _ _ _

/-- **Proposition 7**: when $(v_k, v_{ijk}, v_{ij})$ and
$(v_j, v_{ijk}, v_{ki})$ are collinear, a spline $S \in \mathbb{S}_3^1(\Delta_{\mathrm{PS}})$ is
$C^2$ smooth across the radial edge $[v_i, v_{ijk}]$ iff
$\mathcal{B}[S|_{t_{i,j,k}}](v_i, v_j, v_k) = \mathcal{B}[S|_{t_{i,k,j}}](v_i, v_k, v_j)$ and
$\beta_{j,k,i}^t(S) = \beta_{k,j,i}^t(S)$. -/
theorem pro_c2_smoothness_vt (S : C1SplineSpace Δ) {t : ι}
    {vi vj vk : EuclideanSpace ℝ (Fin 2)}
    (hV : SimplexSpline.triVertexSet (F t) = {vi, vj, vk})
    (hij : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t))
    (hik : s(vi, vk) ∈ SimplexSpline.triEdgeSet (F t))
    (hjk : s(vj, vk) ∈ SimplexSpline.triEdgeSet (F t))
    (hkj : s(vk, vj) ∈ SimplexSpline.triEdgeSet (F t))
    (hcol_k : Collinear ℝ ({vk, Δ.triSplit t, Δ.edgeSplit s(vi, vj)} :
      Set (EuclideanSpace ℝ (Fin 2))))
    (hcol_j : Collinear ℝ ({vj, Δ.triSplit t, Δ.edgeSplit s(vk, vi)} :
      Set (EuclideanSpace ℝ (Fin 2)))) :
    IsSmoothAcrossEdge 2 (Δ.subTriangle t vi vj hij) (Δ.subTriangle t vi vk hik)
      (extendDomain S.1) ↔
      cubicBlossom (subTriPoly Δ S t vi vj hij) vi vj vk =
        cubicBlossom (subTriPoly Δ S t vi vk hik) vi vk vj ∧
      cubicBlossom (subTriPoly Δ S t vj vk hjk) vj vk (Δ.triSplit t) =
        cubicBlossom (subTriPoly Δ S t vk vj hkj) vk vj (Δ.triSplit t) := by
  have he₁ : s(vi, Δ.triSplit t) ∈ SimplexSpline.triEdgeSet (Δ.subTriangle t vi vj hij) := by
    rw [SimplexSpline.mem_triEdgeSet_iff]; right; right; simp [Sym2.eq_swap]
  have he₂ : s(vi, Δ.triSplit t) ∈ SimplexSpline.triEdgeSet (Δ.subTriangle t vi vk hik) := by
    rw [SimplexSpline.mem_triEdgeSet_iff]; right; right; simp [Sym2.eq_swap]
  have hvi_ne : vi ≠ Δ.triSplit t :=
    Δ.vertex_ne_triSplit ((SimplexSpline.mem_triVertices_iff F).mpr ⟨t, by simp [hV]⟩) t
  have hqj : vj ∉ affineSpan ℝ ({vi, Δ.triSplit t} : Set (EuclideanSpace ℝ (Fin 2))) :=
    Δ.other_vertex_notMem_affineSpan_vertex_triSplit t hV
  have hqk : vk ∉ affineSpan ℝ ({vi, Δ.triSplit t} : Set (EuclideanSpace ℝ (Fin 2))) :=
    Δ.other_vertex_notMem_affineSpan_vertex_triSplit t (triVertexSet_swap23 hV)
  rw [smoothness_edge_c2 he₁ he₂ (Δ.subTriangle_closedSimplex_inter_adjacent t hV hij hik)
    (fun x hx ↦ (extendDomain_apply_mem S.1 _).trans (subTriPoly_apply Δ S t hij hx).symm)
    (fun x hx ↦ (extendDomain_apply_mem S.1 _).trans (subTriPoly_apply Δ S t hik hx).symm)
    (isSmoothAcrossEdge_adjacent Δ S t hij hik)
    (left_mem_affineSpan_pair ℝ _ _) (right_mem_affineSpan_pair ℝ _ _) hvi_ne hqj hqk]
  have hrhs1 : cubicBlossom (subTriPoly Δ S t vi vk hik) vi vj vk =
      cubicBlossom (subTriPoly Δ S t vi vk hik) vi vk vj :=
    cubicBlossom_comm23 _ vi vj vk
  have hlhs2 : cubicBlossom (subTriPoly Δ S t vi vj hij) (Δ.triSplit t) vj vk =
      cubicBlossom (subTriPoly Δ S t vj vk hjk) vj vk (Δ.triSplit t) :=
    lem_c2_smooth_vt_bloss_t Δ S hV hij hjk hcol_k
  have hrhs2 : cubicBlossom (subTriPoly Δ S t vi vk hik) (Δ.triSplit t) vj vk =
      cubicBlossom (subTriPoly Δ S t vk vj hkj) vk vj (Δ.triSplit t) := by
    rw [cubicBlossom_comm23 _ (Δ.triSplit t) vj vk]
    exact lem_c2_smooth_vt_bloss_t Δ S (triVertexSet_swap23 hV) hik hkj
      (by simpa [Sym2.eq_swap] using hcol_j)
  rw [hrhs1, hlhs2, hrhs2]

private lemma blossom_vt_expanded (S : C1SplineSpace Δ) {t : ι}
    {vi vj vk : E2}
    (hij : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t))
    (hcol : Collinear ℝ ({vk, Δ.triSplit t, Δ.edgeSplit s(vi, vj)} : Set E2)) :
    cubicBlossom (subTriPoly Δ S t vi vj hij) vi vj vk =
      (1 - nuWeight Δ t vi vj vk) *
        cubicBlossom (subTriPoly Δ S t vi vj hij) vi vj (Δ.triSplit t) +
      nuWeight Δ t vi vj vk *
        by
          classical
          exact if h : ∃ t' : ι, t' ≠ t ∧ s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t') then
            cubicBlossom (subTriPoly Δ S (Classical.choose h) vi vj (Classical.choose_spec h).2)
              vi vj (Δ.triSplit (Classical.choose h))
          else
            cubicBlossom (subTriPoly Δ S t vi vj hij) vi vj (Δ.edgeSplit s(vi, vj)) := by
  classical
  split_ifs with h
  · exact lem_c2_smooth_vt_bloss_v_interior Δ S (Classical.choose_spec h).1.symm hij
      (Classical.choose_spec h).2 hcol
  · have he_tri : s(vi, vj) ∈ SimplexSpline.triEdges F :=
      (SimplexSpline.mem_triEdges_iff F).mpr ⟨t, hij⟩
    have he_bdry : s(vi, vj) ∈ boundaryEdges F := by
      rw [mem_boundaryEdges_iff_card_attachedTriangles Δ.conformal he_tri]
      refine Finset.card_eq_one.mpr ⟨t, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨mem_attachedTriangles_iff.mpr hij, fun s hs ↦ ?_⟩⟩
      by_contra hne
      exact h ⟨s, hne, mem_attachedTriangles_iff.mp hs⟩
    exact lem_c2_smooth_vt_bloss_v_boundary Δ S he_bdry hij hcol

/-- **Proposition 7 (expanded $\nu$-weight form)**: combines
`pro_c2_smoothness_vt` with Lemma 5 (`lem_c2_smooth_vt_bloss_v_interior` /
`lem_c2_smooth_vt_bloss_v_boundary`) on both edges $e_{ij}$ and $e_{ki}$. -/
theorem pro_c2_smoothness_vt_expanded (S : C1SplineSpace Δ) {t : ι}
    {vi vj vk : EuclideanSpace ℝ (Fin 2)}
    (hV : SimplexSpline.triVertexSet (F t) = {vi, vj, vk})
    (hij : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t))
    (hik : s(vi, vk) ∈ SimplexSpline.triEdgeSet (F t))
    (hjk : s(vj, vk) ∈ SimplexSpline.triEdgeSet (F t))
    (hkj : s(vk, vj) ∈ SimplexSpline.triEdgeSet (F t))
    (hcol_k : Collinear ℝ ({vk, Δ.triSplit t, Δ.edgeSplit s(vi, vj)} :
      Set (EuclideanSpace ℝ (Fin 2))))
    (hcol_j : Collinear ℝ ({vj, Δ.triSplit t, Δ.edgeSplit s(vk, vi)} :
      Set (EuclideanSpace ℝ (Fin 2)))) :
    IsSmoothAcrossEdge 2 (Δ.subTriangle t vi vj hij) (Δ.subTriangle t vi vk hik)
      (extendDomain S.1) ↔
      ((1 - nuWeight Δ t vi vj vk) *
          cubicBlossom (subTriPoly Δ S t vi vj hij) vi vj (Δ.triSplit t) +
        nuWeight Δ t vi vj vk *
          by
            classical
            exact if h : ∃ t' : ι, t' ≠ t ∧ s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t') then
              cubicBlossom (subTriPoly Δ S (Classical.choose h) vi vj (Classical.choose_spec h).2)
                vi vj (Δ.triSplit (Classical.choose h))
            else
              cubicBlossom (subTriPoly Δ S t vi vj hij) vi vj (Δ.edgeSplit s(vi, vj))) =
      ((1 - nuWeight Δ t vi vk vj) *
          cubicBlossom (subTriPoly Δ S t vi vk hik) vi vk (Δ.triSplit t) +
        nuWeight Δ t vi vk vj *
          by
            classical
            exact if h : ∃ t' : ι, t' ≠ t ∧ s(vi, vk) ∈ SimplexSpline.triEdgeSet (F t') then
              cubicBlossom (subTriPoly Δ S (Classical.choose h) vi vk (Classical.choose_spec h).2)
                vi vk (Δ.triSplit (Classical.choose h))
            else
              cubicBlossom (subTriPoly Δ S t vi vk hik) vi vk (Δ.edgeSplit s(vi, vk))) ∧
      cubicBlossom (subTriPoly Δ S t vj vk hjk) vj vk (Δ.triSplit t) =
        cubicBlossom (subTriPoly Δ S t vk vj hkj) vk vj (Δ.triSplit t) := by
  rw [pro_c2_smoothness_vt Δ S hV hij hik hjk hkj hcol_k hcol_j,
    blossom_vt_expanded Δ S hij hcol_k,
    blossom_vt_expanded Δ S hik (by simpa [Sym2.eq_swap] using hcol_j)]

/-- Explicit interior-interior specialization of Proposition 7. -/
theorem pro_c2_smoothness_vt_int_int (S : C1SplineSpace Δ) {t t'₁ t'₂ : ι}
    (hne₁ : t ≠ t'₁) (hne₂ : t ≠ t'₂)
    {vi vj vk : EuclideanSpace ℝ (Fin 2)}
    (hV : SimplexSpline.triVertexSet (F t) = {vi, vj, vk})
    (hij : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t))
    (hik : s(vi, vk) ∈ SimplexSpline.triEdgeSet (F t))
    (hjk : s(vj, vk) ∈ SimplexSpline.triEdgeSet (F t))
    (hkj : s(vk, vj) ∈ SimplexSpline.triEdgeSet (F t))
    (ht'₁ : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t'₁))
    (ht'₂ : s(vi, vk) ∈ SimplexSpline.triEdgeSet (F t'₂))
    (hcol_k : Collinear ℝ ({vk, Δ.triSplit t, Δ.edgeSplit s(vi, vj)} :
      Set (EuclideanSpace ℝ (Fin 2))))
    (hcol_j : Collinear ℝ ({vj, Δ.triSplit t, Δ.edgeSplit s(vk, vi)} :
      Set (EuclideanSpace ℝ (Fin 2)))) :
    IsSmoothAcrossEdge 2 (Δ.subTriangle t vi vj hij) (Δ.subTriangle t vi vk hik)
      (extendDomain S.1) ↔
      (1 - nuWeight Δ t vi vj vk) *
          cubicBlossom (subTriPoly Δ S t vi vj hij) vi vj (Δ.triSplit t) +
        nuWeight Δ t vi vj vk *
          cubicBlossom (subTriPoly Δ S t'₁ vi vj ht'₁) vi vj (Δ.triSplit t'₁) =
      (1 - nuWeight Δ t vi vk vj) *
          cubicBlossom (subTriPoly Δ S t vi vk hik) vi vk (Δ.triSplit t) +
        nuWeight Δ t vi vk vj *
          cubicBlossom (subTriPoly Δ S t'₂ vi vk ht'₂) vi vk (Δ.triSplit t'₂) ∧
      cubicBlossom (subTriPoly Δ S t vj vk hjk) vj vk (Δ.triSplit t) =
        cubicBlossom (subTriPoly Δ S t vk vj hkj) vk vj (Δ.triSplit t) := by
  rw [pro_c2_smoothness_vt Δ S hV hij hik hjk hkj hcol_k hcol_j,
    lem_c2_smooth_vt_bloss_v_interior Δ S hne₁ hij ht'₁ hcol_k,
    lem_c2_smooth_vt_bloss_v_interior Δ S hne₂ hik ht'₂ (by simpa [Sym2.eq_swap] using hcol_j)]

/-- Explicit boundary-boundary specialization of Proposition 7. -/
theorem pro_c2_smoothness_vt_bdry_bdry (S : C1SplineSpace Δ) {t : ι}
    {vi vj vk : EuclideanSpace ℝ (Fin 2)}
    (hV : SimplexSpline.triVertexSet (F t) = {vi, vj, vk})
    (hij : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t))
    (hik : s(vi, vk) ∈ SimplexSpline.triEdgeSet (F t))
    (hjk : s(vj, vk) ∈ SimplexSpline.triEdgeSet (F t))
    (hkj : s(vk, vj) ∈ SimplexSpline.triEdgeSet (F t))
    (heb₁ : s(vi, vj) ∈ boundaryEdges F)
    (heb₂ : s(vi, vk) ∈ boundaryEdges F)
    (hcol_k : Collinear ℝ ({vk, Δ.triSplit t, Δ.edgeSplit s(vi, vj)} :
      Set (EuclideanSpace ℝ (Fin 2))))
    (hcol_j : Collinear ℝ ({vj, Δ.triSplit t, Δ.edgeSplit s(vk, vi)} :
      Set (EuclideanSpace ℝ (Fin 2)))) :
    IsSmoothAcrossEdge 2 (Δ.subTriangle t vi vj hij) (Δ.subTriangle t vi vk hik)
      (extendDomain S.1) ↔
      (1 - nuWeight Δ t vi vj vk) *
          cubicBlossom (subTriPoly Δ S t vi vj hij) vi vj (Δ.triSplit t) +
        nuWeight Δ t vi vj vk *
          cubicBlossom (subTriPoly Δ S t vi vj hij) vi vj (Δ.edgeSplit s(vi, vj)) =
      (1 - nuWeight Δ t vi vk vj) *
          cubicBlossom (subTriPoly Δ S t vi vk hik) vi vk (Δ.triSplit t) +
        nuWeight Δ t vi vk vj *
          cubicBlossom (subTriPoly Δ S t vi vk hik) vi vk (Δ.edgeSplit s(vi, vk)) ∧
      cubicBlossom (subTriPoly Δ S t vj vk hjk) vj vk (Δ.triSplit t) =
        cubicBlossom (subTriPoly Δ S t vk vj hkj) vk vj (Δ.triSplit t) := by
  rw [pro_c2_smoothness_vt Δ S hV hij hik hjk hkj hcol_k hcol_j,
    lem_c2_smooth_vt_bloss_v_boundary Δ S heb₁ hij hcol_k,
    lem_c2_smooth_vt_bloss_v_boundary Δ S heb₂ hik (by simpa [Sym2.eq_swap] using hcol_j)]

end RadialEdgeC2

/-! ### 3. Macro-Triangle $C^2$ Smoothness -/

section MacroTriangleC2

variable {ι : Type*} [Fintype ι]
variable {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
variable (Δ : PowellSabinRefinement F)

private lemma c2_bisec_iteratedFDeriv (S : C1SplineSpace Δ) (t : ι)
    {i j : Fin 3} (hij : i ≠ j)
    (hsm : IsSmoothAcrossEdge 2
      (Δ.subTriangle t ((F t).points i) ((F t).points j)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij))
      (Δ.subTriangle t ((F t).points j) ((F t).points i)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij.symm))
      (extendDomain S.1))
    (n : ℕ) (hn : n ≤ 2) {x : E2}
    (hx : x ∈ (Δ.psTriangle (t, ⟨(i, j), hij⟩)).closedSimplex ∩
      (Δ.psTriangle (t, ⟨(j, i), hij.symm⟩)).closedSimplex) :
    iteratedFDeriv ℝ n (piecePoly Δ S (t, ⟨(i, j), hij⟩)).1 x =
      iteratedFDeriv ℝ n (piecePoly Δ S (t, ⟨(j, i), hij.symm⟩)).1 x := by
  have e1 := SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij
  have e2 := SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij.symm
  rw [← Δ.subTriangle_eq_psTriangle t e1 (p := ⟨(i, j), hij⟩) rfl rfl,
    ← Δ.subTriangle_eq_psTriangle t e2 (p := ⟨(j, i), hij.symm⟩) rfl rfl,
    Δ.subTriangle_closedSimplex_inter_swap t e1 e2] at hx
  have he1 : s(Δ.edgeSplit s((F t).points i, (F t).points j), Δ.triSplit t) ∈
      SimplexSpline.triEdgeSet (Δ.subTriangle t ((F t).points i) ((F t).points j) e1) := by
    rw [SimplexSpline.mem_triEdgeSet_iff]; right; left; simp
  have he2 : s(Δ.edgeSplit s((F t).points i, (F t).points j), Δ.triSplit t) ∈
      SimplexSpline.triEdgeSet (Δ.subTriangle t ((F t).points j) ((F t).points i) e2) := by
    rw [SimplexSpline.mem_triEdgeSet_iff]; right; left; simp [Sym2.eq_swap]
  have hseg := (isSmoothAcrossEdge_iff_iteratedFDeriv_eq_on_segment he1 he2
    (Δ.subTriangle_closedSimplex_inter_swap t e1 e2)
    (fun z hz ↦ (extendDomain_apply_mem S.1 _).trans (subTriPoly_apply Δ S t e1 hz).symm)
    (fun z hz ↦ (extendDomain_apply_mem S.1 _).trans (subTriPoly_apply Δ S t e2 hz).symm)).mp
    hsm n hn x hx
  rwa [subTriPoly_eq_piecePoly Δ S t e1 (p := ⟨(i, j), hij⟩) rfl rfl,
    subTriPoly_eq_piecePoly Δ S t e2 (p := ⟨(j, i), hij.symm⟩) rfl rfl] at hseg

private lemma c2_rad_iteratedFDeriv (S : C1SplineSpace Δ) (t : ι)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hV : SimplexSpline.triVertexSet (F t) = {(F t).points i, (F t).points j, (F t).points k})
    (hsm : IsSmoothAcrossEdge 2
      (Δ.subTriangle t ((F t).points i) ((F t).points j)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij))
      (Δ.subTriangle t ((F t).points i) ((F t).points k)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hik))
      (extendDomain S.1))
    (n : ℕ) (hn : n ≤ 2) {x : E2}
    (hx : x ∈ (Δ.psTriangle (t, ⟨(i, j), hij⟩)).closedSimplex ∩
      (Δ.psTriangle (t, ⟨(i, k), hik⟩)).closedSimplex) :
    iteratedFDeriv ℝ n (piecePoly Δ S (t, ⟨(i, j), hij⟩)).1 x =
      iteratedFDeriv ℝ n (piecePoly Δ S (t, ⟨(i, k), hik⟩)).1 x := by
  have e1 := SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij
  have e2 := SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hik
  rw [← Δ.subTriangle_eq_psTriangle t e1 (p := ⟨(i, j), hij⟩) rfl rfl,
    ← Δ.subTriangle_eq_psTriangle t e2 (p := ⟨(i, k), hik⟩) rfl rfl,
    Δ.subTriangle_closedSimplex_inter_adjacent t hV e1 e2] at hx
  have he1 : s((F t).points i, Δ.triSplit t) ∈
      SimplexSpline.triEdgeSet (Δ.subTriangle t ((F t).points i) ((F t).points j) e1) := by
    rw [SimplexSpline.mem_triEdgeSet_iff]; right; right; simp [Sym2.eq_swap]
  have he2 : s((F t).points i, Δ.triSplit t) ∈
      SimplexSpline.triEdgeSet (Δ.subTriangle t ((F t).points i) ((F t).points k) e2) := by
    rw [SimplexSpline.mem_triEdgeSet_iff]; right; right; simp [Sym2.eq_swap]
  have hseg := (isSmoothAcrossEdge_iff_iteratedFDeriv_eq_on_segment he1 he2
    (Δ.subTriangle_closedSimplex_inter_adjacent t hV e1 e2)
    (fun z hz ↦ (extendDomain_apply_mem S.1 _).trans (subTriPoly_apply Δ S t e1 hz).symm)
    (fun z hz ↦ (extendDomain_apply_mem S.1 _).trans (subTriPoly_apply Δ S t e2 hz).symm)).mp
    hsm n hn x hx
  rwa [subTriPoly_eq_piecePoly Δ S t e1 (p := ⟨(i, j), hij⟩) rfl rfl,
    subTriPoly_eq_piecePoly Δ S t e2 (p := ⟨(i, k), hik⟩) rfl rfl] at hseg

private lemma psTriangle_inter_eq_triSplit_of_nonadj (t : ι) {p₁ p₂ : SubTriIdx}
    (hne : p₁ ≠ p₂) (hnswap : ¬(p₂.1.1 = p₁.1.2 ∧ p₂.1.2 = p₁.1.1))
    (hnsame : p₂.1.1 ≠ p₁.1.1) {x : E2}
    (hx : x ∈ (Δ.psTriangle (t, p₁)).closedSimplex ∩
      (Δ.psTriangle (t, p₂)).closedSimplex) :
    x = Δ.triSplit t := by
  rcases Δ.isConformalTriangulation_psTriangle_local t p₁ p₂ hne with
    hemp | ⟨w, _, _, hinter⟩ | ⟨a, b, ha1, ha2, hinter⟩
  · rw [hemp] at hx; exact hx.elim
  · have hmem : Δ.triSplit t ∈ ({w} : Set E2) :=
      hinter ▸ ⟨(Δ.psTriangle (t, p₁)).point_mem_closedSimplex 2,
        (Δ.psTriangle (t, p₂)).point_mem_closedSimplex 2⟩
    rw [Set.mem_singleton_iff.mp hmem]
    exact Set.mem_singleton_iff.mp (hinter ▸ hx)
  · exfalso
    have hc_mem : Δ.triSplit t ∈ segment ℝ a b :=
      hinter ▸ ⟨(Δ.psTriangle (t, p₁)).point_mem_closedSimplex 2,
        (Δ.psTriangle (t, p₂)).point_mem_closedSimplex 2⟩
    let v : Fin 3 → E2 := (F t).points
    rw [SimplexSpline.mem_triEdgeSet_iff] at ha1 ha2
    have hcases : ∀ {p : SubTriIdx},
        s(a, b) = s(v p.1.1, Δ.edgeSplit s(v p.1.1, v p.1.2)) ∨
        s(a, b) = s(Δ.edgeSplit s(v p.1.1, v p.1.2), Δ.triSplit t) ∨
        s(a, b) = s(Δ.triSplit t, v p.1.1) →
        s(a, b) = s(Δ.edgeSplit s(v p.1.1, v p.1.2), Δ.triSplit t) ∨
        s(a, b) = s(Δ.triSplit t, v p.1.1) := fun {p} hp ↦ by
      rcases hp with h0 | h1 | h2
      · exfalso
        have hmem_seg : Δ.triSplit t ∈ segment ℝ (v p.1.1) (Δ.edgeSplit s(v p.1.1, v p.1.2)) := by
          rcases Sym2.eq_iff.mp h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hc_mem
          · rwa [segment_symm]
        have hseg : segment ℝ (v p.1.1) (Δ.edgeSplit s(v p.1.1, v p.1.2)) ⊆
            segment ℝ (v p.1.1) (v p.1.2) := by
          obtain ⟨α, β, hα0, hβ0, hαβ, hβ_eq⟩ :=
            openSegment_subset_segment ℝ _ _ (Δ.edgeSplit_mem_openSegment_of_triEdgeSet
              (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p.2))
          rintro z ⟨φ, ψ, hφ0, hψ0, hφψ, rfl⟩
          refine ⟨1 - ψ * β, ψ * β, ?_, mul_nonneg hψ0 hβ0, sub_add_cancel _ _, ?_⟩
          · have hψ1 : ψ ≤ 1 := by linarith
            have hβ1 : β ≤ 1 := by linarith
            nlinarith
          · rw [← hβ_eq]
            have hφ_eq : φ = 1 - ψ := by linarith
            have hα_eq : α = 1 - β := by linarith
            rw [hφ_eq, hα_eq]; module
        exact Set.disjoint_left.mp
          (SimplexSpline.disjoint_openSimplex_segment_of_mem_triEdgeSet (F t)
            (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p.2))
          (Δ.triSplit_mem_openSimplex t) (hseg hmem_seg)
      · exact Or.inl h1
      · exact Or.inr h2
    rcases hcases ha1 with h1a | h1b <;> rcases hcases ha2 with h2a | h2b
    · rcases Sym2.eq_iff.mp (h1a.symm.trans h2a) with ⟨hm, _⟩ | ⟨hm, _⟩
      · have heq_e := Δ.edgeSplit_injOn_triEdges
          ((SimplexSpline.mem_triEdges_iff F).mpr
            ⟨t, SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p₁.2⟩)
          ((SimplexSpline.mem_triEdges_iff F).mpr
            ⟨t, SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p₂.2⟩) hm
        rcases Sym2.eq_iff.mp heq_e with ⟨h11, h22⟩ | ⟨h12, h21⟩
        · exact hne (Subtype.ext (Prod.ext
            ((F t).independent.injective h11) ((F t).independent.injective h22)))
        · exact hnswap ⟨(F t).independent.injective h21.symm, (F t).independent.injective h12.symm⟩
      · exact Δ.triSplit_ne_edgeSplit ((SimplexSpline.mem_triEdges_iff F).mpr
          ⟨t, SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p₁.2⟩) hm.symm
    · rcases Sym2.eq_iff.mp (h1a.symm.trans h2b) with ⟨hm, _⟩ | ⟨hm, _⟩
      · exact Δ.triSplit_ne_edgeSplit ((SimplexSpline.mem_triEdges_iff F).mpr
          ⟨t, SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p₁.2⟩) hm.symm
      · exact Δ.edgeSplit_notMem_triVertices ((SimplexSpline.mem_triEdges_iff F).mpr
          ⟨t, SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p₁.2⟩)
          (hm ▸ SimplexSpline.point_mem_triVertices F t p₂.1.1)
    · rcases Sym2.eq_iff.mp (h1b.symm.trans h2a) with ⟨hm, _⟩ | ⟨_, hm⟩
      · exact Δ.triSplit_ne_edgeSplit ((SimplexSpline.mem_triEdges_iff F).mpr
          ⟨t, SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p₂.2⟩) hm
      · exact Δ.edgeSplit_notMem_triVertices ((SimplexSpline.mem_triEdges_iff F).mpr
          ⟨t, SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p₂.2⟩)
          (hm.symm ▸ SimplexSpline.point_mem_triVertices F t p₁.1.1)
    · rcases Sym2.eq_iff.mp (h1b.symm.trans h2b) with ⟨_, hw⟩ | ⟨hw, _⟩
      · exact hnsame ((F t).independent.injective hw.symm)
      · exact Δ.vertex_ne_triSplit (SimplexSpline.point_mem_triVertices F t p₂.1.1) t hw.symm

/-- If a spline `S : C1SplineSpace Δ` satisfies `IsSmoothAcrossEdge 2` across all six interior
sub-edges of macro-triangle `t` (the three bisector edges $[v_{ij}, v_{ijk}]$ and the three
radial edges $[v_i, v_{ijk}]$), then `extendDomain S.1` is $C^2$ on `(F t).closedSimplex`. -/
theorem contDiffOn_closedSimplex_of_c2_subEdges (S : C1SplineSpace Δ) (t : ι)
    (h01 : IsSmoothAcrossEdge 2
      (Δ.subTriangle t ((F t).points 0) ((F t).points 1)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (Δ.subTriangle t ((F t).points 1) ((F t).points 0)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (extendDomain S.1))
    (h12 : IsSmoothAcrossEdge 2
      (Δ.subTriangle t ((F t).points 1) ((F t).points 2)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (Δ.subTriangle t ((F t).points 2) ((F t).points 1)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (extendDomain S.1))
    (h20 : IsSmoothAcrossEdge 2
      (Δ.subTriangle t ((F t).points 2) ((F t).points 0)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (Δ.subTriangle t ((F t).points 0) ((F t).points 2)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (extendDomain S.1))
    (hr0 : IsSmoothAcrossEdge 2
      (Δ.subTriangle t ((F t).points 0) ((F t).points 1)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (Δ.subTriangle t ((F t).points 0) ((F t).points 2)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (extendDomain S.1))
    (hr1 : IsSmoothAcrossEdge 2
      (Δ.subTriangle t ((F t).points 1) ((F t).points 2)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (Δ.subTriangle t ((F t).points 1) ((F t).points 0)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (extendDomain S.1))
    (hr2 : IsSmoothAcrossEdge 2
      (Δ.subTriangle t ((F t).points 2) ((F t).points 0)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (Δ.subTriangle t ((F t).points 2) ((F t).points 1)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (extendDomain S.1)) :
    ContDiffOn ℝ 2 (extendDomain S.1) (F t).closedSimplex := by
  have hcenter := (rem_c2_smoothness_et Δ S t h01 h12 h20).1
  have hV012 := triVertexSet_eq_three (F t)
  rw [← Δ.iUnion_psTriangle_closedSimplex t]
  refine (contDiffOn_iUnion_closedSimplex_iff
    (fun p : SubTriIdx ↦ Δ.psTriangle (t, p)) 2
    (P := fun p : SubTriIdx ↦ (piecePoly Δ S (t, p)).1)
    (fun p ↦ (SimplexSpline.contDiff_of_mem_polyFun2 (piecePoly Δ S (t, p)).2).of_le le_top)
    (fun p x hx ↦ (extendDomain_apply_mem S.1 (psTriangle_mem_triDomain Δ (t, p) hx)).trans
      (piecePoly_apply Δ S (t, p) hx).symm)).mpr fun p₁ p₂ n hn x hx ↦ ?_
  by_cases heq : p₁ = p₂
  · subst heq; rfl
  by_cases hswap : p₂.1.1 = p₁.1.2 ∧ p₂.1.2 = p₁.1.1
  · have hp₂ : p₂ = ⟨(p₁.1.2, p₁.1.1), p₁.2.symm⟩ := Subtype.ext (Prod.ext hswap.1 hswap.2)
    subst hp₂
    rcases p₁ with ⟨⟨i, j⟩, hij⟩
    have hbisec_case : ∀ (a b : Fin 3) (hab : a ≠ b),
        (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨
        (a = 2 ∧ b = 1) ∨ (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 2) := fun a b ↦ by
      fin_cases a <;> fin_cases b <;> decide
    rcases hbisec_case i j hij with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact c2_bisec_iteratedFDeriv Δ S t (by decide) h01 n hn hx
    · exact (c2_bisec_iteratedFDeriv Δ S t (by decide) h01 n hn ⟨hx.2, hx.1⟩).symm
    · exact c2_bisec_iteratedFDeriv Δ S t (by decide) h12 n hn hx
    · exact (c2_bisec_iteratedFDeriv Δ S t (by decide) h12 n hn ⟨hx.2, hx.1⟩).symm
    · exact c2_bisec_iteratedFDeriv Δ S t (by decide) h20 n hn hx
    · exact (c2_bisec_iteratedFDeriv Δ S t (by decide) h20 n hn ⟨hx.2, hx.1⟩).symm
  by_cases hsame : p₂.1.1 = p₁.1.1
  · rcases p₁ with ⟨⟨i₁, j₁⟩, hij₁⟩; rcases p₂ with ⟨⟨i₂, j₂⟩, hij₂⟩
    dsimp only at hsame; subst hsame
    have hjne : j₁ ≠ j₂ := fun h ↦ heq (Subtype.ext (Prod.ext rfl h))
    have hrad_case : ∀ (a b d : Fin 3) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d),
        (a = 0 ∧ b = 1 ∧ d = 2) ∨ (a = 0 ∧ b = 2 ∧ d = 1) ∨
        (a = 1 ∧ b = 2 ∧ d = 0) ∨ (a = 1 ∧ b = 0 ∧ d = 2) ∨
        (a = 2 ∧ b = 0 ∧ d = 1) ∨ (a = 2 ∧ b = 1 ∧ d = 0) := fun a b d ↦ by
      fin_cases a <;> fin_cases b <;> fin_cases d <;> decide
    rcases hrad_case i₂ j₁ j₂ hij₁ hij₂ hjne with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact c2_rad_iteratedFDeriv Δ S t (by decide) (by decide) hV012 hr0 n hn hx
    · exact (c2_rad_iteratedFDeriv Δ S t (by decide) (by decide) hV012 hr0 n hn ⟨hx.2, hx.1⟩).symm
    · exact c2_rad_iteratedFDeriv Δ S t (by decide) (by decide)
        (triVertexSet_rot hV012) hr1 n hn hx
    · exact (c2_rad_iteratedFDeriv Δ S t (by decide) (by decide)
        (triVertexSet_rot hV012) hr1 n hn ⟨hx.2, hx.1⟩).symm
    · exact c2_rad_iteratedFDeriv Δ S t (by decide) (by decide)
        (triVertexSet_rot (triVertexSet_rot hV012)) hr2 n hn hx
    · exact (c2_rad_iteratedFDeriv Δ S t (by decide) (by decide)
        (triVertexSet_rot (triVertexSet_rot hV012)) hr2 n hn ⟨hx.2, hx.1⟩).symm
  rw [psTriangle_inter_eq_triSplit_of_nonadj Δ t heq hswap hsame hx]
  exact hcenter n hn p₁ p₂

/-- **Macro-triangle $C^2$ smoothness theorem**: if a spline `S : C1SplineSpace Δ` satisfies
`IsSmoothAcrossEdge 2` across all six interior sub-edges of macro-triangle `t` (the three
bisector edges $[v_{ij}, v_{ijk}]$ and the three radial edges $[v_i, v_{ijk}]$), then
`extendDomain S.1` is $C^2$ smooth on the interior `(F t).openSimplex`. -/
theorem contDiffOn_openSimplex_of_c2_subEdges (S : C1SplineSpace Δ) (t : ι)
    (h01 : IsSmoothAcrossEdge 2
      (Δ.subTriangle t ((F t).points 0) ((F t).points 1)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (Δ.subTriangle t ((F t).points 1) ((F t).points 0)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (extendDomain S.1))
    (h12 : IsSmoothAcrossEdge 2
      (Δ.subTriangle t ((F t).points 1) ((F t).points 2)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (Δ.subTriangle t ((F t).points 2) ((F t).points 1)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (extendDomain S.1))
    (h20 : IsSmoothAcrossEdge 2
      (Δ.subTriangle t ((F t).points 2) ((F t).points 0)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (Δ.subTriangle t ((F t).points 0) ((F t).points 2)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (extendDomain S.1))
    (hr0 : IsSmoothAcrossEdge 2
      (Δ.subTriangle t ((F t).points 0) ((F t).points 1)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (Δ.subTriangle t ((F t).points 0) ((F t).points 2)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (extendDomain S.1))
    (hr1 : IsSmoothAcrossEdge 2
      (Δ.subTriangle t ((F t).points 1) ((F t).points 2)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (Δ.subTriangle t ((F t).points 1) ((F t).points 0)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (extendDomain S.1))
    (hr2 : IsSmoothAcrossEdge 2
      (Δ.subTriangle t ((F t).points 2) ((F t).points 0)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (Δ.subTriangle t ((F t).points 2) ((F t).points 1)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (extendDomain S.1)) :
    ContDiffOn ℝ 2 (extendDomain S.1) (F t).openSimplex :=
  (contDiffOn_closedSimplex_of_c2_subEdges Δ S t h01 h12 h20 hr0 hr1 hr2).mono
    (F t).openSimplex_subset_closedSimplex

/-- When `S : C1SplineSpace Δ` satisfies `IsSmoothAcrossEdge 2` across all six interior
sub-edges of macro-triangle `t`, `extendDomain S.1` satisfies `ContDiffAt ℝ 2` at the split
point `Δ.triSplit t`. -/
theorem contDiffAt_triSplit_of_c2_subEdges (S : C1SplineSpace Δ) (t : ι)
    (h01 : IsSmoothAcrossEdge 2
      (Δ.subTriangle t ((F t).points 0) ((F t).points 1)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (Δ.subTriangle t ((F t).points 1) ((F t).points 0)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (extendDomain S.1))
    (h12 : IsSmoothAcrossEdge 2
      (Δ.subTriangle t ((F t).points 1) ((F t).points 2)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (Δ.subTriangle t ((F t).points 2) ((F t).points 1)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (extendDomain S.1))
    (h20 : IsSmoothAcrossEdge 2
      (Δ.subTriangle t ((F t).points 2) ((F t).points 0)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (Δ.subTriangle t ((F t).points 0) ((F t).points 2)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (extendDomain S.1))
    (hr0 : IsSmoothAcrossEdge 2
      (Δ.subTriangle t ((F t).points 0) ((F t).points 1)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (Δ.subTriangle t ((F t).points 0) ((F t).points 2)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (extendDomain S.1))
    (hr1 : IsSmoothAcrossEdge 2
      (Δ.subTriangle t ((F t).points 1) ((F t).points 2)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (Δ.subTriangle t ((F t).points 1) ((F t).points 0)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (extendDomain S.1))
    (hr2 : IsSmoothAcrossEdge 2
      (Δ.subTriangle t ((F t).points 2) ((F t).points 0)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (Δ.subTriangle t ((F t).points 2) ((F t).points 1)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (by decide)))
      (extendDomain S.1)) :
    ContDiffAt ℝ 2 (extendDomain S.1) (Δ.triSplit t) :=
  (contDiffOn_openSimplex_of_c2_subEdges Δ S t h01 h12 h20 hr0 hr1 hr2).contDiffAt
    (IsOpen.mem_nhds (F t).isOpen_openSimplex (Δ.triSplit_mem_openSimplex t))

end MacroTriangleC2

end Papers.arxiv_2411_05170
