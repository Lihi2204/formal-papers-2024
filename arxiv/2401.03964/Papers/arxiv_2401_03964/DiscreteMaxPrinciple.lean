module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Knobloch, Dmitri Kuzmin, Abhinav Jha,
   "Well-balanced convex limiting for finite element discretizations of steady
   convection-diffusion-reaction equations", arXiv:2401.03964 (v1),
   https://arxiv.org/abs/2401.03964. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.P1Nodal
public import «Papers».arxiv_2401_03964.FluxContinuity
public import «Papers».arxiv_2401_03964.NumericalExamples

import «Papers».arxiv_2401_03964.Existence

/-!
# Discrete Maximum Principles and Positivity Preservation for Well-Balanced MCL

This module formalizes the second half of Section 5 (`\label{sec:analysis}`, lines 867–1044) of
Knobloch, Kuzmin, and Jha (`arXiv:2401.03964v1`), together with Remark 3 fixed-point weight
properties (`lines 565–580`), Remark 5 discrete maximum principles (`\label{remark:simpler}`,
`lines 671–672`), and joint non-vacuity on `unitIntervalTwoElemMesh`:

1. **Remark 3 fixed-point weight properties (`lines 565–580`)**:
   nonnegativity of the off-diagonal weights `2 d_{ij} / a_i` and `-a_{ij}^D / a_i` under
   `a_{ij}^D ≤ 0` (`j ≠ i`), and unit sum `∑_{j ∈ 𝒩_i \ {i}} (2 d_{ij} - a_{ij}^D) / a_i = 1`
   when `a_i^R = 0`.
2. **Lemma 2 defect flux bounds (`\label{lemmma1}`, `\label{eq:bounds}`)**:
   two-sided bounds `2 d_{ij} (u_i - ū_i^{max}) ≤ (a_{ij}^C + a_{ij}^R)(u_j - u_i) -
   2 d_{ij} (b_i / a_i^C) + f_{ij}^s - f_{ij}^{s,*} ≤ 2 d_{ij} (u_i - ū_i^{min})`.
3. **Interior diffusion stiffness positivity (`lines 939–940`)**:
   strictly positive diagonal entries `a_{ii}^D > 0` for interior nodes `i = 1, ..., M_h` via
   `FiniteElement.pressureGradNormSq_eq_zero_iff_zero_of_zeroOnFacets`, and existence of at least
   one strictly negative off-diagonal entry `a_{ij}^D < 0` (`j ∈ 𝒩_i \ {i}`) when `ε > 0`.
4. **Theorem 2 local DMPs (`\label{ldmp1}`, `\label{ldmp2}`) & Remark 5 local DMP**:
   local discrete maximum and minimum principles at every interior node `i = 1, ..., M_h`,
   both for general `c ≥ 0` and in sharp form when `a_i^R = 0`.
5. **Theorem 3 global DMPs (`\label{gdmp1}`, `\label{gdmp2}`) & Remark 5 global DMP**:
   global discrete maximum and minimum principles bounded by Dirichlet boundary values under
   diffusion connectivity (`\label{eq:connect}`), in sharp equality form when `c ≡ 0` in `Ω`.
6. **Corollary 1 positivity preservation & Remark 5 positivity preservation**:
   nonnegativity `u_h ≥ 0` on `closure Ω` whenever `f ≥ 0` in `Ω` and `u_D ≥ 0` on `Γ_D`.
7. **Joint non-vacuity on `unitIntervalTwoElemMesh`**:
   verification that `unitIntervalTwoElemMesh` simultaneously satisfies `HasNonposOffDiagDiff`,
   `IsDiffConnected`, `HasNonStagnantVelocity`, nonempty Dirichlet boundary nodes, exact linear
   equilibrium preservation, Theorem 1 existence, Theorem 2/3 DMPs, Corollary 1 positivity, and
   Remark 5 simplified-limiter properties.

## Main declarations

* `Papers.arxiv_2401_03964.P1LagrangeMesh.fixedPoint_weights_nonneg`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.fixedPoint_weights_sum_one_of_lumpedReac_eq_zero`:
  Remark 3 fixed-point weight nonnegativity and partition-of-unity properties.
* `Papers.arxiv_2401_03964.P1LagrangeMesh.wbFlux_defect_bounds`:
  Lemma 2 (`\label{lemmma1}`, `\label{eq:bounds}`) flux-defect bounds.
* `Papers.arxiv_2401_03964.P1LagrangeMesh.diffMat_diag_pos`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.exists_offDiag_diffMat_neg`:
  strictly positive diagonal and strictly negative off-diagonal interior diffusion entries.
* `Papers.arxiv_2401_03964.P1LagrangeMesh.wmc_local_dmp_with`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.wmc_local_dmp`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.simplified_wmc_local_dmp`:
  Theorem 2 (`\label{ldmp1}`, `\label{ldmp2}`) and Remark 5 local DMPs.
* `Papers.arxiv_2401_03964.P1LagrangeMesh.wmc_global_dmp_with`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.wmc_global_dmp`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.simplified_wmc_global_dmp`:
  Theorem 3 (`\label{gdmp1}`, `\label{gdmp2}`) and Remark 5 global DMPs.
* `Papers.arxiv_2401_03964.P1LagrangeMesh.wmc_positivity_preservation`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.simplified_wmc_positivity_preservation`:
  Corollary 1 and Remark 5 positivity preservation on `closure Ω`.
* `Papers.arxiv_2401_03964.unitIntervalTwoElemMesh_isDiffConnected`,
  `Papers.arxiv_2401_03964.unitIntervalTwoElemMesh_joint_hypotheses`,
  `Papers.arxiv_2401_03964.unitIntervalTwoElemMesh_joint_wmc_witness`:
  joint non-vacuity witnesses on `unitIntervalTwoElemMesh`.

## Source correspondence

Corresponds to `AFC_Source_Terms.tex` (`arXiv:2401.03964v1`):
* Remark 3 (`lines 565–580`), Remark 5 (`\label{remark:simpler}`, `lines 671–672`),
  Section 5 (`\label{sec:analysis}`, `lines 867–1044`), Lemma 2 (`\label{lemmma1}`,
  `\label{eq:bounds}`), Theorem 2 (`\label{ldmp1}`, `\label{ldmp2}`), diffusion connectivity
  (`\label{eq:connect}`), Theorem 3 (`\label{gdmp1}`, `\label{gdmp2}`), and Corollary 1.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_03964

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

namespace P1LagrangeMesh

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {N M : ℕ}

/-! ### 1. Remark 3 Fixed-Point Weight Properties (`lines 565–580`) -/

/-- **Remark 3 fixed-point weight nonnegativity**: for `c ≥ 0` on `Ω`, `δ > 0`, and
`a_{ij}^D ≤ 0` (`i ≠ j`), both weights `2 d_{ij} / a_i` and `-a_{ij}^D / a_i` in the fixed-point
iteration at any interior node `i : Fin M` and neighbor `j ∈ 𝒩_i \ {i}` are nonnegative. -/
theorem fixedPoint_weights_nonneg (m : P1LagrangeMesh hmesh N M) {data : CDRData d}
    (hc : ∀ x ∈ Ω, 0 ≤ data.reac x) {δ : ℝ} (hδ : 0 < δ)
    (hdiff : m.HasNonposOffDiagDiff data.eps) (i : Fin M) {j : Fin N}
    (hij : j ∈ m.offDiagNbr (m.intIdx i)) :
    0 ≤ 2 * m.artDiff data.vel δ (m.intIdx i) j / m.fixedPointDiag data δ i ∧
      0 ≤ -m.diffMat data.eps (m.intIdx i) j / m.fixedPointDiag data δ i := by
  have ha : 0 < m.fixedPointDiag data δ i := m.fixedPointDiag_pos hc hδ hdiff i
  have hd : 0 < m.artDiff data.vel δ (m.intIdx i) j := m.artDiff_offDiag_pos data.vel hδ hij
  have hD : m.diffMat data.eps (m.intIdx i) j ≤ 0 :=
    hdiff _ _ (m.mem_offDiagNbr_iff.mp hij).1.symm
  exact ⟨div_nonneg (by linarith) ha.le, div_nonneg (neg_nonneg.mpr hD) ha.le⟩

/-- **Remark 3 fixed-point partition of unity**: when additionally `a_i^R = 0`, the fixed-point
weights `(2 d_{ij} - a_{ij}^D) / a_i` over `j ∈ 𝒩_i \ {i}` sum to `1`. -/
theorem fixedPoint_weights_sum_one_of_lumpedReac_eq_zero (m : P1LagrangeMesh hmesh N M)
    {data : CDRData d} (hc : ∀ x ∈ Ω, 0 ≤ data.reac x) {δ : ℝ} (hδ : 0 < δ)
    (hdiff : m.HasNonposOffDiagDiff data.eps) (i : Fin M)
    (haR : m.lumpedReac data.reac (m.intIdx i) = 0) :
    ∑ j ∈ m.offDiagNbr (m.intIdx i),
      (2 * m.artDiff data.vel δ (m.intIdx i) j - m.diffMat data.eps (m.intIdx i) j) /
        m.fixedPointDiag data δ i = 1 := by
  have ha : m.fixedPointDiag data δ i ≠ 0 := (m.fixedPointDiag_pos hc hδ hdiff i).ne'
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  have hnum : (∑ j ∈ m.offDiagNbr (m.intIdx i), 2 * m.artDiff data.vel δ (m.intIdx i) j) -
      ∑ j ∈ m.offDiagNbr (m.intIdx i), m.diffMat data.eps (m.intIdx i) j =
      m.fixedPointDiag data δ i := by
    change m.lumpedConv data.vel δ (m.intIdx i) -
      ∑ j ∈ m.offDiagNbr (m.intIdx i), m.diffMat data.eps (m.intIdx i) j = _
    simp only [fixedPointDiag, haR, zero_add]
  rw [hnum, div_self ha]

/-! ### 2. Lemma 2 Defect Flux Bounds (`\label{lemmma1}`, `\label{eq:bounds}`) -/

/-- **Lemma 2 (`\label{lemmma1}`, `\label{eq:bounds}`)**: for every nodal vector `u`, interior
node `i : Fin M`, and neighbor `j ∈ 𝒩_i \ {i}`,
`2 d_{ij} (u_i - ū_i^{max}) ≤ (a_{ij}^C + a_{ij}^R)(u_j - u_i) - 2 d_{ij} (b_i / a_i^C) +
  f_{ij}^s - f_{ij}^{s,*} ≤ 2 d_{ij} (u_i - ū_i^{min})`. -/
theorem wbFlux_defect_bounds (m : P1LagrangeMesh hmesh N M) (data : CDRData d) {δ : ℝ}
    (hδ : 0 < δ) (α : Fin N → Fin N → ℝ) (u : Fin N → ℝ) (i : Fin M) {j : Fin N}
    (hij : j ∈ m.offDiagNbr (m.intIdx i)) :
    2 * m.artDiff data.vel δ (m.intIdx i) j * (u (m.intIdx i) - m.wbBarMax data δ α u i) ≤
        (m.convMat data.vel (m.intIdx i) j + m.reacMat data.reac (m.intIdx i) j) *
            (u j - u (m.intIdx i)) -
          2 * m.artDiff data.vel δ (m.intIdx i) j *
            (m.loadVec data.src (m.intIdx i) / m.lumpedConv data.vel δ (m.intIdx i)) +
          (m.wbFlux data δ α u (m.intIdx i) j - m.wbLimitedFlux data δ α u (m.intIdx i) j) ∧
      (m.convMat data.vel (m.intIdx i) j + m.reacMat data.reac (m.intIdx i) j) *
            (u j - u (m.intIdx i)) -
          2 * m.artDiff data.vel δ (m.intIdx i) j *
            (m.loadVec data.src (m.intIdx i) / m.lumpedConv data.vel δ (m.intIdx i)) +
          (m.wbFlux data δ α u (m.intIdx i) j - m.wbLimitedFlux data δ α u (m.intIdx i) j) ≤
        2 * m.artDiff data.vel δ (m.intIdx i) j * (u (m.intIdx i) - m.wbBarMin data δ α u i) := by
  have hd : 0 < m.artDiff data.vel δ (m.intIdx i) j := m.artDiff_offDiag_pos data.vel hδ hij
  have h2d : 0 ≤ 2 * m.artDiff data.vel δ (m.intIdx i) j := by linarith
  have hbar_lo : m.wbBarMin data δ α u i ≤ m.wbBarState data δ α u i j :=
    Finset.inf'_le _ hij
  have hbar_hi : m.wbBarState data δ α u i j ≤ m.wbBarMax data δ α u i :=
    Finset.le_sup' _ hij
  have hq_eq :
      (m.convMat data.vel (m.intIdx i) j + m.reacMat data.reac (m.intIdx i) j) *
          (u j - u (m.intIdx i)) -
        2 * m.artDiff data.vel δ (m.intIdx i) j *
          (m.loadVec data.src (m.intIdx i) / m.lumpedConv data.vel δ (m.intIdx i)) +
        (m.wbFlux data δ α u (m.intIdx i) j - m.wbLimitedFlux data δ α u (m.intIdx i) j) =
      2 * m.artDiff data.vel δ (m.intIdx i) j *
          (u (m.intIdx i) - m.wbBarState data δ α u i j) -
        m.wbLimitedFlux data δ α u (m.intIdx i) j := by
    have hf := m.wbFlux_eq_barState_form data hδ α u i hij
    linear_combination hf
  rw [hq_eq]
  set fij := m.wbFlux data δ α u (m.intIdx i) j
  set d2 := 2 * m.artDiff data.vel δ (m.intIdx i) j
  set ub := m.wbBarState data δ α u i j
  dsimp only [wbLimitedFlux]
  rw [dite_eq_left (show (m.intIdx i).1 < M from i.2)]
  by_cases hj : j.1 < M
  · rw [dite_eq_left hj]
    let jM : Fin M := ⟨j.1, hj⟩
    have hji : m.intIdx i ∈ m.offDiagNbr (m.intIdx jM) := m.offDiagNbr_symm.mp hij
    set rhsj := d2 * (m.wbBarState data δ α u jM (m.intIdx i) - m.wbBarMin data δ α u jM)
    set rhsj' := d2 * (m.wbBarState data δ α u jM (m.intIdx i) - m.wbBarMax data δ α u jM)
    change d2 * (u (m.intIdx i) - m.wbBarMax data δ α u i) ≤
        d2 * (u (m.intIdx i) - ub) -
          (if 0 < fij then min fij (min (d2 * (m.wbBarMax data δ α u i - ub)) rhsj)
           else if fij = 0 then 0
           else max fij (max (d2 * (m.wbBarMin data δ α u i - ub)) rhsj')) ∧
      d2 * (u (m.intIdx i) - ub) -
          (if 0 < fij then min fij (min (d2 * (m.wbBarMax data δ α u i - ub)) rhsj)
           else if fij = 0 then 0
           else max fij (max (d2 * (m.wbBarMin data δ α u i - ub)) rhsj')) ≤
        d2 * (u (m.intIdx i) - m.wbBarMin data δ α u i)
    rcases lt_trichotomy fij 0 with hneg | hzero | hpos
    · rw [ite_eq_right (not_lt.mpr hneg.le), ite_eq_right hneg.ne]
      have hle0 : max fij (max (d2 * (m.wbBarMin data δ α u i - ub)) rhsj') ≤ 0 :=
        max_le hneg.le (max_le (mul_nonpos_of_nonneg_of_nonpos h2d (sub_nonpos.mpr hbar_lo))
          (mul_nonpos_of_nonneg_of_nonpos h2d (sub_nonpos.mpr (Finset.le_sup' _ hji))))
      have hge : d2 * (m.wbBarMin data δ α u i - ub) ≤
          max fij (max (d2 * (m.wbBarMin data δ α u i - ub)) rhsj') :=
        (le_max_left _ _).trans (le_max_right _ _)
      exact ⟨by nlinarith, by linarith⟩
    · rw [ite_eq_right (by linarith), ite_eq_left hzero]
      exact ⟨by nlinarith, by nlinarith⟩
    · rw [ite_eq_left hpos]
      have hge0 : 0 ≤ min fij (min (d2 * (m.wbBarMax data δ α u i - ub)) rhsj) :=
        le_min hpos.le (le_min (mul_nonneg h2d (sub_nonneg.mpr hbar_hi))
          (mul_nonneg h2d (sub_nonneg.mpr (Finset.inf'_le _ hji))))
      have hle : min fij (min (d2 * (m.wbBarMax data δ α u i - ub)) rhsj) ≤
          d2 * (m.wbBarMax data δ α u i - ub) :=
        (min_le_right _ _).trans (min_le_left _ _)
      exact ⟨by linarith, by nlinarith⟩
  · rw [dite_eq_right hj]
    change d2 * (u (m.intIdx i) - m.wbBarMax data δ α u i) ≤
        d2 * (u (m.intIdx i) - ub) -
          (if 0 < fij then min fij (d2 * (m.wbBarMax data δ α u i - ub))
           else if fij = 0 then 0
           else max fij (d2 * (m.wbBarMin data δ α u i - ub))) ∧
      d2 * (u (m.intIdx i) - ub) -
          (if 0 < fij then min fij (d2 * (m.wbBarMax data δ α u i - ub))
           else if fij = 0 then 0
           else max fij (d2 * (m.wbBarMin data δ α u i - ub))) ≤
        d2 * (u (m.intIdx i) - m.wbBarMin data δ α u i)
    rcases lt_trichotomy fij 0 with hneg | hzero | hpos
    · rw [ite_eq_right (not_lt.mpr hneg.le), ite_eq_right hneg.ne]
      have hle0 : max fij (d2 * (m.wbBarMin data δ α u i - ub)) ≤ 0 :=
        max_le hneg.le (mul_nonpos_of_nonneg_of_nonpos h2d (sub_nonpos.mpr hbar_lo))
      have hge : d2 * (m.wbBarMin data δ α u i - ub) ≤
          max fij (d2 * (m.wbBarMin data δ α u i - ub)) := le_max_right _ _
      exact ⟨by nlinarith, by linarith⟩
    · rw [ite_eq_right (by linarith), ite_eq_left hzero]
      exact ⟨by nlinarith, by nlinarith⟩
    · rw [ite_eq_left hpos]
      have hge0 : 0 ≤ min fij (d2 * (m.wbBarMax data δ α u i - ub)) :=
        le_min hpos.le (mul_nonneg h2d (sub_nonneg.mpr hbar_hi))
      have hle : min fij (d2 * (m.wbBarMax data δ α u i - ub)) ≤
          d2 * (m.wbBarMax data δ α u i - ub) := min_le_right _ _
      exact ⟨by linarith, by nlinarith⟩

/-! ### 3. Interior Diffusion Stiffness Positivity (`lines 939–940`) -/

/-- Strict positivity `a_{ii}^D > 0` of the diagonal diffusion stiffness entry at every interior
node `i : Fin M` when `ε > 0`, deduced from
`FiniteElement.pressureGradNormSq_eq_zero_iff_zero_of_zeroOnFacets`. -/
theorem diffMat_diag_pos (m : P1LagrangeMesh hmesh N M) {eps : ℝ} (heps : 0 < eps) (i : Fin M) :
    0 < m.diffMat eps (m.intIdx i) (m.intIdx i) := by
  set φ : FiniteElement.ConformingScalarFE hmesh 1 :=
    FiniteElement.toConformingScalarFE hmesh (m.basis (m.intIdx i))
  have hφ_zero : φ ∈ FiniteElement.zeroOnFacetsScalarSubmodule hmesh 1
      (FiniteElement.boundaryMeshFacets Ω mesh) := by
    refine FiniteElement.mem_zeroOnFacetsScalarSubmodule_allDirichlet_iff.mpr fun x hx ↦ ?_
    rw [FiniteElement.toConformingScalarFE_apply_of_mem_closure hmesh (m.basis (m.intIdx i))
      (frontier_subset_closure hx)]
    exact m.basis_interior_zero_frontier i x hx
  have hnorm_pos : 0 < FiniteElement.pressureGradNormSq hmesh 1 φ := by
    refine lt_of_le_of_ne (FiniteElement.pressureGradNormSq_nonneg hmesh φ) fun h0 ↦ ?_
    have hφ0 : φ = 0 :=
      (FiniteElement.pressureGradNormSq_eq_zero_iff_zero_of_zeroOnFacets hmesh hφ_zero).mp h0.symm
    have hval := congrFun (congrArg DFunLike.coe hφ0) (m.node (m.intIdx i))
    rw [FiniteElement.toConformingScalarFE_apply_of_mem_closure hmesh (m.basis (m.intIdx i))
      (m.node_mem_closure (m.intIdx i)), m.basis_node] at hval
    simp at hval
  have hgrad_eq : ∀ x : Euc[d],
      φ.grad x = FiniteElement.piecewiseGrad (m.basis (m.intIdx i)) x := by
    intro x
    change FiniteElement.piecewiseGrad (FiniteElement.ConformingFE.toSubmoduleLM φ) x =
      FiniteElement.piecewiseGrad (m.basis (m.intIdx i)) x
    by_cases hmem : x ∈ ⋃ T ∈ mesh, interior T.closedInterior
    · obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.mp hmem
      rw [hmesh.piecewiseGrad_eq_of_mem_interior hT _ hxT,
        hmesh.piecewiseGrad_eq_of_mem_interior hT _ hxT]
      have hrep : FiniteElement.localPolyRep hT (FiniteElement.ConformingFE.toSubmoduleLM φ) =
          FiniteElement.localPolyRep hT (m.basis (m.intIdx i)) :=
        FiniteElement.localPolyRep_eq_of_eqOn hT fun y hy ↦
          (FiniteElement.toConformingScalarFE_apply_of_mem_closure hmesh
            (m.basis (m.intIdx i)) (hmesh.closedInterior_subset_closure hT hy)).trans
            (FiniteElement.eqOn_localPolyRep hT (m.basis (m.intIdx i)) hy)
      rw [hrep]
    · rw [FiniteElement.piecewiseGrad_eq_zero_of_notMem hmem,
        FiniteElement.piecewiseGrad_eq_zero_of_notMem hmem]
  have heq : m.diffMat eps (m.intIdx i) (m.intIdx i) =
      eps * FiniteElement.pressureGradNormSq hmesh 1 φ := by
    simp only [diffMat, Matrix.of_apply, FiniteElement.pressureGradNormSq_def,
      FiniteElement.pressureGradInner_def, hgrad_eq]
  rw [heq]
  exact mul_pos heps hnorm_pos

/-- Under `ε > 0`, every interior node `i : Fin M` has at least one off-diagonal neighbor
`j ∈ 𝒩_i \ {i}` with strictly negative stiffness `a_{ij}^D < 0`. -/
theorem exists_offDiag_diffMat_neg (m : P1LagrangeMesh hmesh N M) {eps : ℝ} (heps : 0 < eps)
    (i : Fin M) :
    ∃ j ∈ m.offDiagNbr (m.intIdx i), m.diffMat eps (m.intIdx i) j < 0 := by
  have hnbr : ∑ j ∈ m.nbr (m.intIdx i), m.diffMat eps (m.intIdx i) j = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ _)
      (fun j _ hj ↦ m.diffMat_eq_zero_of_notMem_nbr eps hj)]
    exact m.sum_diffMat_row eps (m.intIdx i)
  have hsplit := Finset.add_sum_erase (m.nbr (m.intIdx i))
    (fun j ↦ m.diffMat eps (m.intIdx i) j) (m.self_mem_nbr (m.intIdx i))
  have hdiag : 0 < m.diffMat eps (m.intIdx i) (m.intIdx i) := m.diffMat_diag_pos heps i
  have hsum_neg : ∑ j ∈ m.offDiagNbr (m.intIdx i), m.diffMat eps (m.intIdx i) j < 0 := by
    change ∑ j ∈ (m.nbr (m.intIdx i)).erase (m.intIdx i), m.diffMat eps (m.intIdx i) j < 0
    linarith
  by_contra hall
  push Not at hall
  have hsum_nn : 0 ≤ ∑ j ∈ m.offDiagNbr (m.intIdx i), m.diffMat eps (m.intIdx i) j :=
    Finset.sum_nonneg hall
  linarith

/-! ### 4. Local Discrete Maximum Principles (Theorem 2 & Remark 5) -/

private lemma wmc_row_defect_ineqs (m : P1LagrangeMesh hmesh N M) (data : CDRData d) {δ : ℝ}
    (hδ : 0 < δ) {α : (Fin N → ℝ) → Fin N → Fin N → ℝ} {u : Fin N → ℝ}
    (hu : m.IsWMCSolutionWith data δ α u) (i : Fin M) :
    (m.lumpedReac data.reac (m.intIdx i) * u (m.intIdx i) +
      ∑ j ∈ m.offDiagNbr (m.intIdx i),
        (m.diffMat data.eps (m.intIdx i) j * (u j - u (m.intIdx i)) +
          2 * m.artDiff data.vel δ (m.intIdx i) j *
            (u (m.intIdx i) - m.wbBarMax data δ (α u) u i)) ≤ 0) ∧
    (0 ≤ m.lumpedReac data.reac (m.intIdx i) * u (m.intIdx i) +
      ∑ j ∈ m.offDiagNbr (m.intIdx i),
        (m.diffMat data.eps (m.intIdx i) j * (u j - u (m.intIdx i)) +
          2 * m.artDiff data.vel δ (m.intIdx i) j *
            (u (m.intIdx i) - m.wbBarMin data δ (α u) u i))) := by
  have hgal := (m.wmc_row_iff_galerkin_defect data hδ (α u) u i).mp (hu.1 i)
  have haC : m.lumpedConv data.vel δ (m.intIdx i) ≠ 0 :=
    (m.lumpedConv_pos data.vel hδ i).ne'
  have hsrc_sum :
      (∑ j ∈ m.offDiagNbr (m.intIdx i),
        2 * m.artDiff data.vel δ (m.intIdx i) j *
          (m.loadVec data.src (m.intIdx i) / m.lumpedConv data.vel δ (m.intIdx i))) =
      m.loadVec data.src (m.intIdx i) := by
    rw [← Finset.sum_mul]
    change m.lumpedConv data.vel δ (m.intIdx i) *
      (m.loadVec data.src (m.intIdx i) / m.lumpedConv data.vel δ (m.intIdx i)) = _
    exact mul_div_cancel₀ _ haC
  have hlo_sum :
      (∑ j ∈ m.offDiagNbr (m.intIdx i),
        (m.diffMat data.eps (m.intIdx i) j * (u j - u (m.intIdx i)) +
          2 * m.artDiff data.vel δ (m.intIdx i) j *
            (u (m.intIdx i) - m.wbBarMax data δ (α u) u i))) +
      m.loadVec data.src (m.intIdx i) ≤
      (∑ j ∈ m.offDiagNbr (m.intIdx i),
        (m.diffMat data.eps (m.intIdx i) j + m.convMat data.vel (m.intIdx i) j +
          m.reacMat data.reac (m.intIdx i) j) * (u j - u (m.intIdx i))) +
      ∑ j ∈ m.offDiagNbr (m.intIdx i),
        (m.wbFlux data δ (α u) u (m.intIdx i) j -
          m.wbLimitedFlux data δ (α u) u (m.intIdx i) j) := by
    rw [← hsrc_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    linarith [(m.wbFlux_defect_bounds data hδ (α u) u i hj).1]
  have hhi_sum :
      (∑ j ∈ m.offDiagNbr (m.intIdx i),
        (m.diffMat data.eps (m.intIdx i) j + m.convMat data.vel (m.intIdx i) j +
          m.reacMat data.reac (m.intIdx i) j) * (u j - u (m.intIdx i))) +
      (∑ j ∈ m.offDiagNbr (m.intIdx i),
        (m.wbFlux data δ (α u) u (m.intIdx i) j -
          m.wbLimitedFlux data δ (α u) u (m.intIdx i) j)) ≤
      (∑ j ∈ m.offDiagNbr (m.intIdx i),
        (m.diffMat data.eps (m.intIdx i) j * (u j - u (m.intIdx i)) +
          2 * m.artDiff data.vel δ (m.intIdx i) j *
            (u (m.intIdx i) - m.wbBarMin data δ (α u) u i))) +
      m.loadVec data.src (m.intIdx i) := by
    rw [← hsrc_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    linarith [(m.wbFlux_defect_bounds data hδ (α u) u i hj).2]
  exact ⟨by linarith, by linarith⟩

private lemma wmc_local_sup_of_reac_mul_nonneg (m : P1LagrangeMesh hmesh N M) {data : CDRData d}
    (heps : 0 < data.eps) {δ : ℝ} (hδ : 0 < δ) (hdiff : m.HasNonposOffDiagDiff data.eps)
    {α : (Fin N → ℝ) → Fin N → Fin N → ℝ} {u : Fin N → ℝ}
    (hu : m.IsWMCSolutionWith data δ α u) (i : Fin M)
    (hbar_max : u (m.intIdx i) = m.localMax u (m.intIdx i) →
      m.loadVec data.src (m.intIdx i) ≤ 0 →
      ∀ j ∈ m.offDiagNbr (m.intIdx i),
        m.wbBarState data δ (α u) u i j ≤ max (u (m.intIdx i)) (u j))
    (hb : m.loadVec data.src (m.intIdx i) ≤ 0)
    (hreac : 0 ≤ m.lumpedReac data.reac (m.intIdx i) * u (m.intIdx i)) :
    u (m.intIdx i) ≤ (m.offDiagNbr (m.intIdx i)).sup' (m.nbr_nonempty_offDiag i) u := by
  by_contra hlt
  push Not at hlt
  have hnbr_lt : ∀ j ∈ m.offDiagNbr (m.intIdx i), u j < u (m.intIdx i) :=
    fun j hj ↦ lt_of_le_of_lt (Finset.le_sup' u hj) hlt
  have hmax : u (m.intIdx i) = m.localMax u (m.intIdx i) := by
    refine le_antisymm (m.self_le_localMax u (m.intIdx i)) (Finset.sup'_le _ _ fun k hk ↦ ?_)
    by_cases hki : k = m.intIdx i
    · rw [hki]
    · exact (hnbr_lt k (Finset.mem_erase.mpr ⟨hki, hk⟩)).le
  have hbar_le : m.wbBarMax data δ (α u) u i ≤ u (m.intIdx i) :=
    Finset.sup'_le _ _ fun j hj ↦ (hbar_max hmax hb j hj).trans (max_le le_rfl (hnbr_lt j hj).le)
  have hterm_nn : ∀ j ∈ m.offDiagNbr (m.intIdx i),
      0 ≤ m.diffMat data.eps (m.intIdx i) j * (u j - u (m.intIdx i)) := fun j hj ↦
    mul_nonneg_of_nonpos_of_nonpos (hdiff _ _ (m.mem_offDiagNbr_iff.mp hj).1.symm)
      (sub_nonpos.mpr (hnbr_lt j hj).le)
  obtain ⟨j₀, hj₀, hD₀⟩ := m.exists_offDiag_diffMat_neg heps i
  have hsumD_pos : 0 < ∑ j ∈ m.offDiagNbr (m.intIdx i),
      m.diffMat data.eps (m.intIdx i) j * (u j - u (m.intIdx i)) :=
    Finset.sum_pos' hterm_nn ⟨j₀, hj₀, mul_pos_of_neg_of_neg hD₀ (sub_neg.mpr (hnbr_lt j₀ hj₀))⟩
  have hsumB_nn : 0 ≤ ∑ j ∈ m.offDiagNbr (m.intIdx i),
      2 * m.artDiff data.vel δ (m.intIdx i) j *
        (u (m.intIdx i) - m.wbBarMax data δ (α u) u i) :=
    Finset.sum_nonneg fun j hj ↦
      mul_nonneg (by linarith [m.artDiff_offDiag_pos data.vel hδ hj]) (sub_nonneg.mpr hbar_le)
  have hlo := (m.wmc_row_defect_ineqs data hδ hu i).1
  rw [Finset.sum_add_distrib] at hlo
  linarith

private lemma wmc_local_inf_of_reac_mul_nonpos (m : P1LagrangeMesh hmesh N M) {data : CDRData d}
    (heps : 0 < data.eps) {δ : ℝ} (hδ : 0 < δ) (hdiff : m.HasNonposOffDiagDiff data.eps)
    {α : (Fin N → ℝ) → Fin N → Fin N → ℝ} {u : Fin N → ℝ}
    (hu : m.IsWMCSolutionWith data δ α u) (i : Fin M)
    (hbar_min : u (m.intIdx i) = m.localMin u (m.intIdx i) →
      0 ≤ m.loadVec data.src (m.intIdx i) →
      ∀ j ∈ m.offDiagNbr (m.intIdx i),
        min (u (m.intIdx i)) (u j) ≤ m.wbBarState data δ (α u) u i j)
    (hb : 0 ≤ m.loadVec data.src (m.intIdx i))
    (hreac : m.lumpedReac data.reac (m.intIdx i) * u (m.intIdx i) ≤ 0) :
    (m.offDiagNbr (m.intIdx i)).inf' (m.nbr_nonempty_offDiag i) u ≤ u (m.intIdx i) := by
  by_contra hlt
  push Not at hlt
  have hnbr_gt : ∀ j ∈ m.offDiagNbr (m.intIdx i), u (m.intIdx i) < u j :=
    fun j hj ↦ lt_of_lt_of_le hlt (Finset.inf'_le u hj)
  have hmin : u (m.intIdx i) = m.localMin u (m.intIdx i) := by
    refine le_antisymm (Finset.le_inf' _ _ fun k hk ↦ ?_) (m.localMin_le_self u (m.intIdx i))
    by_cases hki : k = m.intIdx i
    · rw [hki]
    · exact (hnbr_gt k (Finset.mem_erase.mpr ⟨hki, hk⟩)).le
  have hbar_ge : u (m.intIdx i) ≤ m.wbBarMin data δ (α u) u i :=
    Finset.le_inf' _ _ fun j hj ↦ (le_min le_rfl (hnbr_gt j hj).le).trans (hbar_min hmin hb j hj)
  have hterm_np : ∀ j ∈ m.offDiagNbr (m.intIdx i),
      m.diffMat data.eps (m.intIdx i) j * (u j - u (m.intIdx i)) ≤ 0 := fun j hj ↦
    mul_nonpos_of_nonpos_of_nonneg (hdiff _ _ (m.mem_offDiagNbr_iff.mp hj).1.symm)
      (sub_nonneg.mpr (hnbr_gt j hj).le)
  obtain ⟨j₀, hj₀, hD₀⟩ := m.exists_offDiag_diffMat_neg heps i
  have hsumD_neg : ∑ j ∈ m.offDiagNbr (m.intIdx i),
      m.diffMat data.eps (m.intIdx i) j * (u j - u (m.intIdx i)) < 0 :=
    Finset.sum_neg' hterm_np ⟨j₀, hj₀, mul_neg_of_neg_of_pos hD₀ (sub_pos.mpr (hnbr_gt j₀ hj₀))⟩
  have hsumB_np : ∑ j ∈ m.offDiagNbr (m.intIdx i),
      2 * m.artDiff data.vel δ (m.intIdx i) j *
        (u (m.intIdx i) - m.wbBarMin data δ (α u) u i) ≤ 0 :=
    Finset.sum_nonpos fun j hj ↦
      mul_nonpos_of_nonneg_of_nonpos (by linarith [m.artDiff_offDiag_pos data.vel hδ hj])
        (sub_nonpos.mpr hbar_ge)
  have hhi := (m.wmc_row_defect_ineqs data hδ hu i).2
  rw [Finset.sum_add_distrib] at hhi
  linarith

/-- **General local discrete maximum principles (`\label{ldmp1}`, `\label{ldmp2}`)**:
for any WMC solution `u` with symmetric limiter `α` satisfying the bar-state extremum bounds,
`ε > 0`, `c ≥ 0` on `Ω`, `δ > 0`, and `a_{ij}^D ≤ 0` (`i ≠ j`), all four local DMP bounds
hold at every interior node `i : Fin M`. -/
theorem wmc_local_dmp_with (m : P1LagrangeMesh hmesh N M) {data : CDRData d}
    (heps : 0 < data.eps) (hc : ∀ x ∈ Ω, 0 ≤ data.reac x) {δ : ℝ} (hδ : 0 < δ)
    (hdiff : m.HasNonposOffDiagDiff data.eps) {α : (Fin N → ℝ) → Fin N → Fin N → ℝ}
    {u : Fin N → ℝ} (hu : m.IsWMCSolutionWith data δ α u) (i : Fin M)
    (hbar_max : u (m.intIdx i) = m.localMax u (m.intIdx i) →
      m.loadVec data.src (m.intIdx i) ≤ 0 →
      ∀ j ∈ m.offDiagNbr (m.intIdx i),
        m.wbBarState data δ (α u) u i j ≤ max (u (m.intIdx i)) (u j))
    (hbar_min : u (m.intIdx i) = m.localMin u (m.intIdx i) →
      0 ≤ m.loadVec data.src (m.intIdx i) →
      ∀ j ∈ m.offDiagNbr (m.intIdx i),
        min (u (m.intIdx i)) (u j) ≤ m.wbBarState data δ (α u) u i j) :
    (m.loadVec data.src (m.intIdx i) ≤ 0 →
      u (m.intIdx i) ≤
        (m.offDiagNbr (m.intIdx i)).sup' (m.nbr_nonempty_offDiag i) (fun j ↦ max (u j) 0)) ∧
    (0 ≤ m.loadVec data.src (m.intIdx i) →
      (m.offDiagNbr (m.intIdx i)).inf' (m.nbr_nonempty_offDiag i) (fun j ↦ min (u j) 0) ≤
        u (m.intIdx i)) ∧
    (m.lumpedReac data.reac (m.intIdx i) = 0 →
      m.loadVec data.src (m.intIdx i) ≤ 0 →
      u (m.intIdx i) ≤ (m.offDiagNbr (m.intIdx i)).sup' (m.nbr_nonempty_offDiag i) u) ∧
    (m.lumpedReac data.reac (m.intIdx i) = 0 →
      0 ≤ m.loadVec data.src (m.intIdx i) →
      (m.offDiagNbr (m.intIdx i)).inf' (m.nbr_nonempty_offDiag i) u ≤ u (m.intIdx i)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hb
    by_cases hpos : 0 < u (m.intIdx i)
    · have hreac := mul_nonneg (m.lumpedReac_nonneg hc (m.intIdx i)) hpos.le
      exact (m.wmc_local_sup_of_reac_mul_nonneg heps hδ hdiff hu i hbar_max hb hreac).trans
        (Finset.sup'_mono_fun fun j _ ↦ le_max_left _ _)
    · obtain ⟨j₀, hj₀⟩ := m.nbr_nonempty_offDiag i
      exact ((not_lt.mp hpos).trans (le_max_right _ _)).trans
        (Finset.le_sup' (fun j ↦ max (u j) 0) hj₀)
  · intro hb
    by_cases hneg : u (m.intIdx i) < 0
    · have hreac := mul_nonpos_of_nonneg_of_nonpos (m.lumpedReac_nonneg hc (m.intIdx i)) hneg.le
      exact (Finset.inf'_mono_fun fun j _ ↦ min_le_left _ _).trans
        (m.wmc_local_inf_of_reac_mul_nonpos heps hδ hdiff hu i hbar_min hb hreac)
    · obtain ⟨j₀, hj₀⟩ := m.nbr_nonempty_offDiag i
      exact (Finset.inf'_le (fun j ↦ min (u j) 0) hj₀).trans
        ((min_le_right _ _).trans (not_lt.mp hneg))
  · intro haR hb
    exact m.wmc_local_sup_of_reac_mul_nonneg heps hδ hdiff hu i hbar_max hb (by rw [haR, zero_mul])
  · intro haR hb
    exact m.wmc_local_inf_of_reac_mul_nonpos heps hδ hdiff hu i hbar_min hb (by rw [haR, zero_mul])

/-- **Theorem 2 (`\label{ldmp1}`, `\label{ldmp2}`)**: local discrete maximum and minimum
principles for a standard WMC solution `m.IsWMCSolution data δ u`. -/
theorem wmc_local_dmp (m : P1LagrangeMesh hmesh N M) {data : CDRData d}
    (heps : 0 < data.eps) (hc : ∀ x ∈ Ω, 0 ≤ data.reac x) {δ : ℝ} (hδ : 0 < δ)
    (hdiff : m.HasNonposOffDiagDiff data.eps) {u : Fin N → ℝ}
    (hu : m.IsWMCSolution data δ u) (i : Fin M) :
    (m.loadVec data.src (m.intIdx i) ≤ 0 →
      u (m.intIdx i) ≤
        (m.offDiagNbr (m.intIdx i)).sup' (m.nbr_nonempty_offDiag i) (fun j ↦ max (u j) 0)) ∧
    (0 ≤ m.loadVec data.src (m.intIdx i) →
      (m.offDiagNbr (m.intIdx i)).inf' (m.nbr_nonempty_offDiag i) (fun j ↦ min (u j) 0) ≤
        u (m.intIdx i)) ∧
    (m.lumpedReac data.reac (m.intIdx i) = 0 →
      m.loadVec data.src (m.intIdx i) ≤ 0 →
      u (m.intIdx i) ≤ (m.offDiagNbr (m.intIdx i)).sup' (m.nbr_nonempty_offDiag i) u) ∧
    (m.lumpedReac data.reac (m.intIdx i) = 0 →
      0 ≤ m.loadVec data.src (m.intIdx i) →
      (m.offDiagNbr (m.intIdx i)).inf' (m.nbr_nonempty_offDiag i) u ≤ u (m.intIdx i)) :=
  m.wmc_local_dmp_with heps hc hδ hdiff hu i
    (fun hmax hb _ hj ↦ m.wbBarState_le_max_of_eq_max data hδ u i hj hmax hb)
    (fun hmin hb _ hj ↦ m.min_le_wbBarState_of_eq_min data hδ u i hj hmin hb)

/-- **Remark 5 (`\label{remark:simpler}`) local DMP**: local discrete maximum and minimum
principles for a solution of the simplified fictitious-node-free WMC scheme. -/
theorem simplified_wmc_local_dmp (m : P1LagrangeMesh hmesh N M) {data : CDRData d}
    (heps : 0 < data.eps) (hc : ∀ x ∈ Ω, 0 ≤ data.reac x) {δ : ℝ} (hδ : 0 < δ)
    (hdiff : m.HasNonposOffDiagDiff data.eps) {u : Fin N → ℝ}
    (hu : m.IsWMCSolutionWith data δ (m.simplifiedCorrFactor data δ) u) (i : Fin M) :
    (m.loadVec data.src (m.intIdx i) ≤ 0 →
      u (m.intIdx i) ≤
        (m.offDiagNbr (m.intIdx i)).sup' (m.nbr_nonempty_offDiag i) (fun j ↦ max (u j) 0)) ∧
    (0 ≤ m.loadVec data.src (m.intIdx i) →
      (m.offDiagNbr (m.intIdx i)).inf' (m.nbr_nonempty_offDiag i) (fun j ↦ min (u j) 0) ≤
        u (m.intIdx i)) ∧
    (m.lumpedReac data.reac (m.intIdx i) = 0 →
      m.loadVec data.src (m.intIdx i) ≤ 0 →
      u (m.intIdx i) ≤ (m.offDiagNbr (m.intIdx i)).sup' (m.nbr_nonempty_offDiag i) u) ∧
    (m.lumpedReac data.reac (m.intIdx i) = 0 →
      0 ≤ m.loadVec data.src (m.intIdx i) →
      (m.offDiagNbr (m.intIdx i)).inf' (m.nbr_nonempty_offDiag i) u ≤ u (m.intIdx i)) :=
  m.wmc_local_dmp_with heps hc hδ hdiff hu i
    (fun _ hb _ hj ↦ (m.simplifiedWBBarState_bounds data hδ u i hj).1 hb)
    (fun _ hb _ hj ↦ (m.simplifiedWBBarState_bounds data hδ u i hj).2 hb)

/-! ### 5. Global Discrete Maximum Principles (Theorem 3 & Remark 5) -/

private lemma wmc_global_chain_attained (m : P1LagrangeMesh hmesh N M) {eps : ℝ}
    (hconn : m.IsDiffConnected eps) {u : Fin N → ℝ} {c : ℝ} {i₀ : Fin N} (hi₀ : u i₀ = c)
    (hstep : ∀ p : Fin M, u (m.intIdx p) = c →
      ∀ j ∈ m.offDiagNbr (m.intIdx p), m.diffMat eps (m.intIdx p) j * (u j - u (m.intIdx p)) = 0) :
    ∃ k ∈ Finset.univ.filter (fun k : Fin N ↦ M ≤ k.1), u k = c := by
  by_cases hi₀M : M ≤ i₀.1
  · exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀M⟩, hi₀⟩
  · let p₀ : Fin M := ⟨i₀.1, Nat.lt_of_not_ge hi₀M⟩
    obtain ⟨l, path, k, hkM, hpath0, hinj, hpath_diff, hlast_diff⟩ := hconn p₀
    have hpath_eq : ∀ (r : ℕ) (hr : r < l + 1), u (m.intIdx (path ⟨r, hr⟩)) = c := by
      intro r
      induction r with
      | zero => intro hr; rw [show path ⟨0, hr⟩ = p₀ from hpath0]; exact hi₀
      | succ r ih =>
        intro hr
        have hr_lt : r < l := Nat.lt_of_succ_lt_succ hr
        have hp_c : u (m.intIdx (path ⟨r, Nat.lt_trans hr_lt (Nat.lt_succ_self _)⟩)) = c :=
          ih (Nat.lt_trans hr_lt (Nat.lt_succ_self _))
        let p := path ⟨r, Nat.lt_trans hr_lt (Nat.lt_succ_self _)⟩
        let q := m.intIdx (path ⟨r + 1, hr⟩)
        have hdiff_ne : m.diffMat eps (m.intIdx p) q ≠ 0 := hpath_diff ⟨r, hr_lt⟩
        have hq_nbr : q ∈ m.nbr (m.intIdx p) := by
          by_contra hnot
          exact hdiff_ne (m.diffMat_eq_zero_of_notMem_nbr eps hnot)
        have hq_ne : q ≠ m.intIdx p := by
          intro hq_eq
          have hq_eq' : m.intIdx (path ⟨r + 1, hr⟩) = m.intIdx p := hq_eq
          have hp_inj : path ⟨r + 1, hr⟩ = p :=
            Fin.ext (congrArg (Fin.val : Fin N → ℕ) hq_eq')
          have hval_eq := congrArg Fin.val (hinj hp_inj)
          dsimp at hval_eq
          omega
        rcases mul_eq_zero.mp (hstep p hp_c q (Finset.mem_erase.mpr ⟨hq_ne, hq_nbr⟩)) with
          hD0 | hsub0
        · exact absurd hD0 hdiff_ne
        · linarith
    let plast := path (Fin.last l)
    have hplast_c : u (m.intIdx plast) = c := hpath_eq l (Nat.lt_succ_self l)
    have hk_nbr : k ∈ m.nbr (m.intIdx plast) := by
      by_contra hnot
      exact hlast_diff (m.diffMat_eq_zero_of_notMem_nbr eps hnot)
    have hk_ne : k ≠ m.intIdx plast := by
      intro hk_eq
      have hval := congrArg Fin.val hk_eq
      have hlt : (m.intIdx plast).1 < M := plast.2
      omega
    rcases mul_eq_zero.mp (hstep plast hplast_c k (Finset.mem_erase.mpr ⟨hk_ne, hk_nbr⟩)) with
      hD0 | hsub0
    · exact absurd hD0 hlast_diff
    · exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkM⟩, by linarith⟩

private lemma wmc_global_max_attained_on_boundary (m : P1LagrangeMesh hmesh N M)
    {data : CDRData d} {δ : ℝ} (hδ : 0 < δ) (hdiff : m.HasNonposOffDiagDiff data.eps)
    (hconn : m.IsDiffConnected data.eps)
    (hbnd : (Finset.univ.filter (fun k : Fin N ↦ M ≤ k.1)).Nonempty)
    {α : (Fin N → ℝ) → Fin N → Fin N → ℝ} {u : Fin N → ℝ}
    (hu : m.IsWMCSolutionWith data δ α u)
    (hbar_max : ∀ i : Fin M, u (m.intIdx i) = m.localMax u (m.intIdx i) →
      m.loadVec data.src (m.intIdx i) ≤ 0 →
      ∀ j ∈ m.offDiagNbr (m.intIdx i),
        m.wbBarState data δ (α u) u i j ≤ max (u (m.intIdx i)) (u j))
    (hb : ∀ i : Fin M, m.loadVec data.src (m.intIdx i) ≤ 0)
    (hreac : ∀ i : Fin M, u (m.intIdx i) =
      (Finset.univ : Finset (Fin N)).sup' (hbnd.mono (Finset.filter_subset _ _)) u →
      0 ≤ m.lumpedReac data.reac (m.intIdx i) * u (m.intIdx i)) :
    ∃ k ∈ Finset.univ.filter (fun k : Fin N ↦ M ≤ k.1),
      u k = (Finset.univ : Finset (Fin N)).sup' (hbnd.mono (Finset.filter_subset _ _)) u := by
  let hN : (Finset.univ : Finset (Fin N)).Nonempty := hbnd.mono (Finset.filter_subset _ _)
  let umax : ℝ := (Finset.univ : Finset (Fin N)).sup' hN u
  have humax_ge : ∀ q : Fin N, u q ≤ umax := fun q ↦ Finset.le_sup' u (Finset.mem_univ q)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hN u
  refine m.wmc_global_chain_attained hconn hi₀.symm fun p hp ↦ ?_
  have hp_local : u (m.intIdx p) = m.localMax u (m.intIdx p) :=
    le_antisymm (m.self_le_localMax u (m.intIdx p))
      (Finset.sup'_le _ _ fun q _ ↦ hp ▸ humax_ge q)
  have hbar_le : m.wbBarMax data δ (α u) u p ≤ u (m.intIdx p) :=
    Finset.sup'_le _ _ fun j hj ↦
      (hbar_max p hp_local (hb p) j hj).trans (max_le le_rfl (hp ▸ humax_ge j))
  have hlo := (m.wmc_row_defect_ineqs data hδ hu p).1
  rw [Finset.sum_add_distrib] at hlo
  have hsumB_nn : 0 ≤ ∑ j ∈ m.offDiagNbr (m.intIdx p),
      2 * m.artDiff data.vel δ (m.intIdx p) j *
        (u (m.intIdx p) - m.wbBarMax data δ (α u) u p) :=
    Finset.sum_nonneg fun j hj ↦
      mul_nonneg (by linarith [m.artDiff_offDiag_pos data.vel hδ hj]) (sub_nonneg.mpr hbar_le)
  have htermD_nn : ∀ j ∈ m.offDiagNbr (m.intIdx p),
      0 ≤ m.diffMat data.eps (m.intIdx p) j * (u j - u (m.intIdx p)) := fun j hj ↦
    mul_nonneg_of_nonpos_of_nonpos (hdiff _ _ (m.mem_offDiagNbr_iff.mp hj).1.symm)
      (sub_nonpos.mpr (hp ▸ humax_ge j))
  have hr := hreac p hp
  exact (Finset.sum_eq_zero_iff_of_nonneg htermD_nn).mp
    (le_antisymm (by linarith) (Finset.sum_nonneg htermD_nn))

private lemma wmc_global_min_attained_on_boundary (m : P1LagrangeMesh hmesh N M)
    {data : CDRData d} {δ : ℝ} (hδ : 0 < δ) (hdiff : m.HasNonposOffDiagDiff data.eps)
    (hconn : m.IsDiffConnected data.eps)
    (hbnd : (Finset.univ.filter (fun k : Fin N ↦ M ≤ k.1)).Nonempty)
    {α : (Fin N → ℝ) → Fin N → Fin N → ℝ} {u : Fin N → ℝ}
    (hu : m.IsWMCSolutionWith data δ α u)
    (hbar_min : ∀ i : Fin M, u (m.intIdx i) = m.localMin u (m.intIdx i) →
      0 ≤ m.loadVec data.src (m.intIdx i) →
      ∀ j ∈ m.offDiagNbr (m.intIdx i),
        min (u (m.intIdx i)) (u j) ≤ m.wbBarState data δ (α u) u i j)
    (hb : ∀ i : Fin M, 0 ≤ m.loadVec data.src (m.intIdx i))
    (hreac : ∀ i : Fin M, u (m.intIdx i) =
      (Finset.univ : Finset (Fin N)).inf' (hbnd.mono (Finset.filter_subset _ _)) u →
      m.lumpedReac data.reac (m.intIdx i) * u (m.intIdx i) ≤ 0) :
    ∃ k ∈ Finset.univ.filter (fun k : Fin N ↦ M ≤ k.1),
      u k = (Finset.univ : Finset (Fin N)).inf' (hbnd.mono (Finset.filter_subset _ _)) u := by
  let hN : (Finset.univ : Finset (Fin N)).Nonempty := hbnd.mono (Finset.filter_subset _ _)
  let umin : ℝ := (Finset.univ : Finset (Fin N)).inf' hN u
  have humin_le : ∀ q : Fin N, umin ≤ u q := fun q ↦ Finset.inf'_le u (Finset.mem_univ q)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hN u
  refine m.wmc_global_chain_attained hconn hi₀.symm fun p hp ↦ ?_
  have hp_local : u (m.intIdx p) = m.localMin u (m.intIdx p) :=
    le_antisymm (Finset.le_inf' _ _ fun q _ ↦ hp ▸ humin_le q)
      (m.localMin_le_self u (m.intIdx p))
  have hbar_ge : u (m.intIdx p) ≤ m.wbBarMin data δ (α u) u p :=
    Finset.le_inf' _ _ fun j hj ↦
      (le_min le_rfl (hp ▸ humin_le j)).trans (hbar_min p hp_local (hb p) j hj)
  have hhi := (m.wmc_row_defect_ineqs data hδ hu p).2
  rw [Finset.sum_add_distrib] at hhi
  have hsumB_np : ∑ j ∈ m.offDiagNbr (m.intIdx p),
      2 * m.artDiff data.vel δ (m.intIdx p) j *
        (u (m.intIdx p) - m.wbBarMin data δ (α u) u p) ≤ 0 :=
    Finset.sum_nonpos fun j hj ↦
      mul_nonpos_of_nonneg_of_nonpos (by linarith [m.artDiff_offDiag_pos data.vel hδ hj])
        (sub_nonpos.mpr hbar_ge)
  have htermD_np : ∀ j ∈ m.offDiagNbr (m.intIdx p),
      m.diffMat data.eps (m.intIdx p) j * (u j - u (m.intIdx p)) ≤ 0 := fun j hj ↦
    mul_nonpos_of_nonpos_of_nonneg (hdiff _ _ (m.mem_offDiagNbr_iff.mp hj).1.symm)
      (sub_nonneg.mpr (hp ▸ humin_le j))
  have hr := hreac p hp
  exact (Finset.sum_eq_zero_iff_of_nonpos htermD_np).mp
    (le_antisymm (Finset.sum_nonpos htermD_np) (by linarith))

/-- **General global discrete maximum principles (`\label{gdmp1}`, `\label{gdmp2}`)**:
for any WMC solution `u` with symmetric limiter `α` satisfying the bar-state extremum bounds,
`c ≥ 0` on `Ω`, `δ > 0`, `a_{ij}^D ≤ 0` (`i ≠ j`), diffusion connectivity
`m.IsDiffConnected data.eps`, and nonempty Dirichlet boundary nodes, all four global DMP bounds
hold (with sharp boundary-attainment equalities when `c ≡ 0` in `Ω`). Note that when `M > 0`,
nonpositive off-diagonal stiffness and diffusion connectivity already force `0 < data.eps`, while
boundary-only meshes (`M = 0`) hold for any `data.eps`. -/
theorem wmc_global_dmp_with (m : P1LagrangeMesh hmesh N M) {data : CDRData d}
    (hc : ∀ x ∈ Ω, 0 ≤ data.reac x) {δ : ℝ} (hδ : 0 < δ)
    (hdiff : m.HasNonposOffDiagDiff data.eps) (hconn : m.IsDiffConnected data.eps)
    (hbnd : (Finset.univ.filter (fun k : Fin N ↦ M ≤ k.1)).Nonempty)
    {α : (Fin N → ℝ) → Fin N → Fin N → ℝ} {u : Fin N → ℝ}
    (hu : m.IsWMCSolutionWith data δ α u)
    (hbar_max : ∀ i : Fin M, u (m.intIdx i) = m.localMax u (m.intIdx i) →
      m.loadVec data.src (m.intIdx i) ≤ 0 →
      ∀ j ∈ m.offDiagNbr (m.intIdx i),
        m.wbBarState data δ (α u) u i j ≤ max (u (m.intIdx i)) (u j))
    (hbar_min : ∀ i : Fin M, u (m.intIdx i) = m.localMin u (m.intIdx i) →
      0 ≤ m.loadVec data.src (m.intIdx i) →
      ∀ j ∈ m.offDiagNbr (m.intIdx i),
        min (u (m.intIdx i)) (u j) ≤ m.wbBarState data δ (α u) u i j) :
    ((∀ i : Fin M, m.loadVec data.src (m.intIdx i) ≤ 0) →
      (Finset.univ : Finset (Fin N)).sup' (hbnd.mono (Finset.filter_subset _ _)) u ≤
        (Finset.univ.filter (fun k : Fin N ↦ M ≤ k.1)).sup' hbnd (fun k ↦ max (u k) 0)) ∧
    ((∀ i : Fin M, 0 ≤ m.loadVec data.src (m.intIdx i)) →
      (Finset.univ.filter (fun k : Fin N ↦ M ≤ k.1)).inf' hbnd (fun k ↦ min (u k) 0) ≤
        (Finset.univ : Finset (Fin N)).inf' (hbnd.mono (Finset.filter_subset _ _)) u) ∧
    ((∀ x ∈ Ω, data.reac x = 0) →
      (∀ i : Fin M, m.loadVec data.src (m.intIdx i) ≤ 0) →
      (Finset.univ : Finset (Fin N)).sup' (hbnd.mono (Finset.filter_subset _ _)) u =
        (Finset.univ.filter (fun k : Fin N ↦ M ≤ k.1)).sup' hbnd u) ∧
    ((∀ x ∈ Ω, data.reac x = 0) →
      (∀ i : Fin M, 0 ≤ m.loadVec data.src (m.intIdx i)) →
      (Finset.univ : Finset (Fin N)).inf' (hbnd.mono (Finset.filter_subset _ _)) u =
        (Finset.univ.filter (fun k : Fin N ↦ M ≤ k.1)).inf' hbnd u) := by
  let hN : (Finset.univ : Finset (Fin N)).Nonempty := hbnd.mono (Finset.filter_subset _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hb
    by_cases hpos : 0 < (Finset.univ : Finset (Fin N)).sup' hN u
    · obtain ⟨k, hk_mem, huk⟩ := m.wmc_global_max_attained_on_boundary hδ hdiff hconn hbnd hu
        hbar_max hb fun i hi ↦
          mul_nonneg (m.lumpedReac_nonneg hc (m.intIdx i)) (hi ▸ hpos).le
      have h1 : (Finset.univ : Finset (Fin N)).sup' hN u ≤ max (u k) 0 := by
        rw [← huk]
        exact le_max_left _ _
      exact h1.trans (Finset.le_sup' (fun k ↦ max (u k) 0) hk_mem)
    · obtain ⟨k₀, hk₀_mem⟩ := hbnd
      exact ((not_lt.mp hpos).trans (le_max_right (u k₀) 0)).trans
        (Finset.le_sup' (fun k ↦ max (u k) 0) hk₀_mem)
  · intro hb
    by_cases hneg : (Finset.univ : Finset (Fin N)).inf' hN u < 0
    · obtain ⟨k, hk_mem, huk⟩ := m.wmc_global_min_attained_on_boundary hδ hdiff hconn hbnd hu
        hbar_min hb fun i hi ↦
          mul_nonpos_of_nonneg_of_nonpos (m.lumpedReac_nonneg hc (m.intIdx i)) (hi ▸ hneg).le
      exact (Finset.inf'_le (fun k ↦ min (u k) 0) hk_mem).trans (huk ▸ min_le_left (u k) 0)
    · obtain ⟨k₀, hk₀_mem⟩ := hbnd
      exact (Finset.inf'_le (fun k ↦ min (u k) 0) hk₀_mem).trans
        ((min_le_right (u k₀) 0).trans (not_lt.mp hneg))
  · intro hc0 hb
    have hreac0 : ∀ i : Fin M, m.lumpedReac data.reac (m.intIdx i) = 0 := fun i ↦
      Finset.sum_eq_zero fun j _ ↦ by
        simp only [reacMat, Matrix.of_apply]
        exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hc0 x hx]
    obtain ⟨k, hk_mem, huk⟩ := m.wmc_global_max_attained_on_boundary hδ hdiff hconn hbnd hu
      hbar_max hb fun i _ ↦ by rw [hreac0 i, zero_mul]
    exact le_antisymm (huk ▸ Finset.le_sup' u hk_mem)
      (Finset.sup'_mono u (Finset.filter_subset _ _) hbnd)
  · intro hc0 hb
    have hreac0 : ∀ i : Fin M, m.lumpedReac data.reac (m.intIdx i) = 0 := fun i ↦
      Finset.sum_eq_zero fun j _ ↦ by
        simp only [reacMat, Matrix.of_apply]
        exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hc0 x hx]
    obtain ⟨k, hk_mem, huk⟩ := m.wmc_global_min_attained_on_boundary hδ hdiff hconn hbnd hu
      hbar_min hb fun i _ ↦ by rw [hreac0 i, zero_mul]
    exact le_antisymm (Finset.inf'_mono u (Finset.filter_subset _ _) hbnd)
      (huk ▸ Finset.inf'_le u hk_mem)

/-- **Theorem 3 (`\label{gdmp1}`, `\label{gdmp2}`)**: global discrete maximum and minimum
principles for a standard WMC solution `m.IsWMCSolution data δ u` under nonpositive off-diagonal
diffusion and diffusion connectivity (which enforce `ε > 0` whenever `M > 0`). -/
theorem wmc_global_dmp (m : P1LagrangeMesh hmesh N M) {data : CDRData d}
    (hc : ∀ x ∈ Ω, 0 ≤ data.reac x) {δ : ℝ} (hδ : 0 < δ)
    (hdiff : m.HasNonposOffDiagDiff data.eps) (hconn : m.IsDiffConnected data.eps)
    (hbnd : (Finset.univ.filter (fun k : Fin N ↦ M ≤ k.1)).Nonempty)
    {u : Fin N → ℝ} (hu : m.IsWMCSolution data δ u) :
    ((∀ i : Fin M, m.loadVec data.src (m.intIdx i) ≤ 0) →
      (Finset.univ : Finset (Fin N)).sup' (hbnd.mono (Finset.filter_subset _ _)) u ≤
        (Finset.univ.filter (fun k : Fin N ↦ M ≤ k.1)).sup' hbnd (fun k ↦ max (u k) 0)) ∧
    ((∀ i : Fin M, 0 ≤ m.loadVec data.src (m.intIdx i)) →
      (Finset.univ.filter (fun k : Fin N ↦ M ≤ k.1)).inf' hbnd (fun k ↦ min (u k) 0) ≤
        (Finset.univ : Finset (Fin N)).inf' (hbnd.mono (Finset.filter_subset _ _)) u) ∧
    ((∀ x ∈ Ω, data.reac x = 0) →
      (∀ i : Fin M, m.loadVec data.src (m.intIdx i) ≤ 0) →
      (Finset.univ : Finset (Fin N)).sup' (hbnd.mono (Finset.filter_subset _ _)) u =
        (Finset.univ.filter (fun k : Fin N ↦ M ≤ k.1)).sup' hbnd u) ∧
    ((∀ x ∈ Ω, data.reac x = 0) →
      (∀ i : Fin M, 0 ≤ m.loadVec data.src (m.intIdx i)) →
      (Finset.univ : Finset (Fin N)).inf' (hbnd.mono (Finset.filter_subset _ _)) u =
        (Finset.univ.filter (fun k : Fin N ↦ M ≤ k.1)).inf' hbnd u) :=
  m.wmc_global_dmp_with hc hδ hdiff hconn hbnd hu
    (fun i hmax hb _ hj ↦ m.wbBarState_le_max_of_eq_max data hδ u i hj hmax hb)
    (fun i hmin hb _ hj ↦ m.min_le_wbBarState_of_eq_min data hδ u i hj hmin hb)

/-- **Remark 5 (`\label{remark:simpler}`) global DMP**: global discrete maximum and minimum
principles for a solution of the simplified fictitious-node-free WMC scheme under nonpositive
off-diagonal diffusion and diffusion connectivity. -/
theorem simplified_wmc_global_dmp (m : P1LagrangeMesh hmesh N M) {data : CDRData d}
    (hc : ∀ x ∈ Ω, 0 ≤ data.reac x) {δ : ℝ} (hδ : 0 < δ)
    (hdiff : m.HasNonposOffDiagDiff data.eps) (hconn : m.IsDiffConnected data.eps)
    (hbnd : (Finset.univ.filter (fun k : Fin N ↦ M ≤ k.1)).Nonempty)
    {u : Fin N → ℝ} (hu : m.IsWMCSolutionWith data δ (m.simplifiedCorrFactor data δ) u) :
    ((∀ i : Fin M, m.loadVec data.src (m.intIdx i) ≤ 0) →
      (Finset.univ : Finset (Fin N)).sup' (hbnd.mono (Finset.filter_subset _ _)) u ≤
        (Finset.univ.filter (fun k : Fin N ↦ M ≤ k.1)).sup' hbnd (fun k ↦ max (u k) 0)) ∧
    ((∀ i : Fin M, 0 ≤ m.loadVec data.src (m.intIdx i)) →
      (Finset.univ.filter (fun k : Fin N ↦ M ≤ k.1)).inf' hbnd (fun k ↦ min (u k) 0) ≤
        (Finset.univ : Finset (Fin N)).inf' (hbnd.mono (Finset.filter_subset _ _)) u) ∧
    ((∀ x ∈ Ω, data.reac x = 0) →
      (∀ i : Fin M, m.loadVec data.src (m.intIdx i) ≤ 0) →
      (Finset.univ : Finset (Fin N)).sup' (hbnd.mono (Finset.filter_subset _ _)) u =
        (Finset.univ.filter (fun k : Fin N ↦ M ≤ k.1)).sup' hbnd u) ∧
    ((∀ x ∈ Ω, data.reac x = 0) →
      (∀ i : Fin M, 0 ≤ m.loadVec data.src (m.intIdx i)) →
      (Finset.univ : Finset (Fin N)).inf' (hbnd.mono (Finset.filter_subset _ _)) u =
        (Finset.univ.filter (fun k : Fin N ↦ M ≤ k.1)).inf' hbnd u) :=
  m.wmc_global_dmp_with hc hδ hdiff hconn hbnd hu
    (fun i _ hb _ hj ↦ (m.simplifiedWBBarState_bounds data hδ u i hj).1 hb)
    (fun i _ hb _ hj ↦ (m.simplifiedWBBarState_bounds data hδ u i hj).2 hb)

/-! ### 6. Positivity Preservation (Corollary 1 & Remark 5) -/

private lemma wmc_positivity_preservation_of_global_min (m : P1LagrangeMesh hmesh N M)
    {data : CDRData d} {δ : ℝ}
    (hbnd : (Finset.univ.filter (fun k : Fin N ↦ M ≤ k.1)).Nonempty)
    {α : (Fin N → ℝ) → Fin N → Fin N → ℝ} {u : Fin N → ℝ}
    (hu : m.IsWMCSolutionWith data δ α u)
    (hmin : (Finset.univ.filter (fun k : Fin N ↦ M ≤ k.1)).inf' hbnd (fun k ↦ min (u k) 0) ≤
      (Finset.univ : Finset (Fin N)).inf' (hbnd.mono (Finset.filter_subset _ _)) u)
    (hbc : ∀ k : Fin N, M ≤ k.1 → 0 ≤ data.bc (m.node k)) :
    ∀ x ∈ closure Ω, 0 ≤ (m.feApprox u : Euc[d] → ℝ) x := by
  have hbnd_nn : 0 ≤ (Finset.univ.filter (fun k : Fin N ↦ M ≤ k.1)).inf' hbnd
      (fun k ↦ min (u k) 0) :=
    Finset.le_inf' _ _ fun k hk ↦ by
      have hkM : M ≤ k.1 := (Finset.mem_filter.mp hk).2
      exact le_min (hu.2 k hkM ▸ hbc k hkM) le_rfl
  have hu_nn : ∀ j : Fin N, 0 ≤ u j := fun j ↦
    (hbnd_nn.trans hmin).trans (Finset.inf'_le u (Finset.mem_univ j))
  intro x hx
  rw [m.feApprox_apply]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hu_nn j) (m.basis_nonneg j x hx)

/-- **Corollary 1 (positivity preservation)**: if `c ≥ 0` in `Ω`, `a_{ij}^D ≤ 0` (`i ≠ j`),
diffusion connectivity `IsDiffConnected data.eps` holds, `f ≥ 0` in `Ω`, and `u_D ≥ 0` at the
Dirichlet boundary nodes, then any standard WMC finite element solution
`u_h = ∑_{j=1}^{N_h} u_j φ_j` satisfies `u_h(x) ≥ 0` everywhere on `closure Ω`. -/
theorem wmc_positivity_preservation (m : P1LagrangeMesh hmesh N M) {data : CDRData d}
    (hc : ∀ x ∈ Ω, 0 ≤ data.reac x) {δ : ℝ} (hδ : 0 < δ)
    (hdiff : m.HasNonposOffDiagDiff data.eps) (hconn : m.IsDiffConnected data.eps)
    (hbnd : (Finset.univ.filter (fun k : Fin N ↦ M ≤ k.1)).Nonempty)
    {u : Fin N → ℝ} (hu : m.IsWMCSolution data δ u)
    (hf : ∀ x ∈ Ω, 0 ≤ data.src x)
    (hbc : ∀ k : Fin N, M ≤ k.1 → 0 ≤ data.bc (m.node k)) :
    ∀ x ∈ closure Ω, 0 ≤ (m.feApprox u : Euc[d] → ℝ) x :=
  m.wmc_positivity_preservation_of_global_min hbnd hu
    ((m.wmc_global_dmp hc hδ hdiff hconn hbnd hu).2.1
      fun i ↦ m.loadVec_nonneg hf (m.intIdx i)) hbc

/-- **Remark 5 (`\label{remark:simpler}`) positivity preservation**: nonnegativity of the
finite element approximation `u_h` on `closure Ω` for the simplified fictitious-node-free WMC
scheme when `f ≥ 0` in `Ω` and `u_D ≥ 0` on `Γ_D`. -/
theorem simplified_wmc_positivity_preservation (m : P1LagrangeMesh hmesh N M) {data : CDRData d}
    (hc : ∀ x ∈ Ω, 0 ≤ data.reac x) {δ : ℝ} (hδ : 0 < δ)
    (hdiff : m.HasNonposOffDiagDiff data.eps) (hconn : m.IsDiffConnected data.eps)
    (hbnd : (Finset.univ.filter (fun k : Fin N ↦ M ≤ k.1)).Nonempty)
    {u : Fin N → ℝ} (hu : m.IsWMCSolutionWith data δ (m.simplifiedCorrFactor data δ) u)
    (hf : ∀ x ∈ Ω, 0 ≤ data.src x)
    (hbc : ∀ k : Fin N, M ≤ k.1 → 0 ≤ data.bc (m.node k)) :
    ∀ x ∈ closure Ω, 0 ≤ (m.feApprox u : Euc[d] → ℝ) x :=
  m.wmc_positivity_preservation_of_global_min hbnd hu
    ((m.simplified_wmc_global_dmp hc hδ hdiff hconn hbnd hu).2.1
      fun i ↦ m.loadVec_nonneg hf (m.intIdx i)) hbc

end P1LagrangeMesh

/-! ### 7. Joint Non-Vacuity Witness on `unitIntervalTwoElemMesh` -/

section JointNonVacuityWitness

/-- For every `ε > 0`, `unitIntervalTwoElemMesh` satisfies `IsDiffConnected ε`
(`\label{eq:connect}`) via the direct path `0 → 1` from interior node `x_0 = 1/2` to Dirichlet
boundary node `x_1 = 0`. -/
theorem unitIntervalTwoElemMesh_isDiffConnected {eps : ℝ} (heps : 0 < eps) :
    unitIntervalTwoElemMesh.IsDiffConnected eps := by
  intro i
  fin_cases i
  refine ⟨0, fun _ ↦ ⟨0, Nat.zero_lt_one⟩, 1, le_rfl, rfl,
    fun a b _ ↦ by fin_cases a; fin_cases b; rfl, fun r ↦ Fin.elim0 r, ?_⟩
  exact (unitIntervalTwoElemMesh_diff_links heps).1

/-- Joint non-vacuity witness: for any `ε > 0`, the concrete two-element mesh
`unitIntervalTwoElemMesh` simultaneously satisfies nonpositive off-diagonal diffusion stiffness
`HasNonposOffDiagDiff ε`, diffusion connectivity `IsDiffConnected ε`, non-stagnant velocity
`HasNonStagnantVelocity (fun _ ↦ EuclideanSpace.single 0 1)`, and nonemptiness of the Dirichlet
boundary node set `{k : Fin 3 | 1 ≤ k.1}`. -/
theorem unitIntervalTwoElemMesh_joint_hypotheses {eps : ℝ} (heps : 0 < eps) :
    unitIntervalTwoElemMesh.HasNonposOffDiagDiff eps ∧
      unitIntervalTwoElemMesh.IsDiffConnected eps ∧
      unitIntervalTwoElemMesh.HasNonStagnantVelocity
        (fun _ ↦ EuclideanSpace.single 0 1) ∧
      (Finset.univ.filter (fun k : Fin 3 ↦ 1 ≤ k.1)).Nonempty :=
  ⟨unitIntervalTwoElemMesh_nonposOffDiagDiff heps,
    unitIntervalTwoElemMesh_isDiffConnected heps,
    unitIntervalTwoElemMesh_hasNonStagnantVelocity,
    ⟨1, by decide⟩⟩

/-- End-to-end joint non-vacuity witness on `unitIntervalTwoElemMesh`: for any `ε > 0` and
`δ > 0` with constant velocity `v ≡ 1`, zero reaction `c ≡ 0`, constant source `f ≡ 1`, and
linear Dirichlet data `u_D(x) = x_0`, data admissibility, mesh hypotheses, Remark 4 exact
well-balancedness, Theorem 1 solvability, Theorem 2 local DMP, Theorem 3 global DMP, Corollary 1
positivity preservation, and Remark 5 simplified-limiter solvability/DMPs/positivity all hold
simultaneously. -/
theorem unitIntervalTwoElemMesh_joint_wmc_witness {eps δ : ℝ} (heps : 0 < eps) (hδ : 0 < δ) :
    let data : CDRData 1 :=
      { eps := eps
        vel := fun _ ↦ EuclideanSpace.single 0 1
        reac := fun _ ↦ 0
        src := fun _ ↦ 1
        bc := fun x ↦ x 0 }
    IsIntegrableCDRData data unitIntervalOpen ∧
      unitIntervalTwoElemMesh.HasNonposOffDiagDiff data.eps ∧
      unitIntervalTwoElemMesh.IsDiffConnected data.eps ∧
      unitIntervalTwoElemMesh.HasNonStagnantVelocity data.vel ∧
      (Finset.univ.filter (fun k : Fin 3 ↦ 1 ≤ k.1)).Nonempty ∧
      unitIntervalTwoElemMesh.IsWMCSolution data δ
        (fun k ↦ linearEquilibriumState (EuclideanSpace.single 0 1) 1
          (unitIntervalTwoElemMesh.node k)) ∧
      (∃ u : Fin 3 → ℝ,
        unitIntervalTwoElemMesh.IsWMCSolution data δ u ∧
          (0 ≤ unitIntervalTwoElemMesh.loadVec data.src (unitIntervalTwoElemMesh.intIdx 0) →
            (unitIntervalTwoElemMesh.offDiagNbr (unitIntervalTwoElemMesh.intIdx 0)).inf'
              (unitIntervalTwoElemMesh.nbr_nonempty_offDiag 0) u ≤
              u (unitIntervalTwoElemMesh.intIdx 0)) ∧
          ((Finset.univ : Finset (Fin 3)).inf' ⟨0, Finset.mem_univ _⟩ u =
            (Finset.univ.filter (fun k : Fin 3 ↦ 1 ≤ k.1)).inf' ⟨1, by decide⟩ u) ∧
          (∀ x ∈ closure unitIntervalOpen,
            0 ≤ (unitIntervalTwoElemMesh.feApprox u : Euc[1] → ℝ) x)) ∧
      (∃ u : Fin 3 → ℝ,
        unitIntervalTwoElemMesh.IsWMCSolutionWith data δ
            (unitIntervalTwoElemMesh.simplifiedCorrFactor data δ) u ∧
          (0 ≤ unitIntervalTwoElemMesh.loadVec data.src (unitIntervalTwoElemMesh.intIdx 0) →
            (unitIntervalTwoElemMesh.offDiagNbr (unitIntervalTwoElemMesh.intIdx 0)).inf'
              (unitIntervalTwoElemMesh.nbr_nonempty_offDiag 0) u ≤
              u (unitIntervalTwoElemMesh.intIdx 0)) ∧
          ((Finset.univ : Finset (Fin 3)).inf' ⟨0, Finset.mem_univ _⟩ u =
            (Finset.univ.filter (fun k : Fin 3 ↦ 1 ≤ k.1)).inf' ⟨1, by decide⟩ u) ∧
          (∀ x ∈ closure unitIntervalOpen,
            0 ≤ (unitIntervalTwoElemMesh.feApprox u : Euc[1] → ℝ) x)) := by
  intro data
  have hint : IsIntegrableCDRData data unitIntervalOpen :=
    isIntegrableCDRData_of_continuousOn isConformingMesh_unitIntervalTwoElem heps.le
      (fun _ _ ↦ le_rfl) continuousOn_const continuousOn_const continuousOn_const
  obtain ⟨hdiff, hconn, hvel_ns, hbnd⟩ := unitIntervalTwoElemMesh_joint_hypotheses heps
  have hv1 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : Euc[1]) ≠ 0 := by simp
  have hbc_eq : data.bc = linearEquilibriumState (EuclideanSpace.single 0 1) 1 := by
    ext x
    simp [data, linearEquilibriumState, EuclideanSpace.inner_single_right]
  let dataWB : CDRData 1 :=
    { eps := eps
      vel := fun _ ↦ EuclideanSpace.single 0 1
      reac := fun _ ↦ 0
      src := fun _ ↦ 1
      bc := linearEquilibriumState (EuclideanSpace.single 0 1) 1 }
  have hdata_eq : data = dataWB := by
    change CDRData.mk eps (fun _ ↦ EuclideanSpace.single 0 1) (fun _ ↦ 0) (fun _ ↦ 1) data.bc =
      CDRData.mk eps (fun _ ↦ EuclideanSpace.single 0 1) (fun _ ↦ 0) (fun _ ↦ 1)
        (linearEquilibriumState (EuclideanSpace.single 0 1) 1)
    rw [hbc_eq]
  have hwb : unitIntervalTwoElemMesh.IsWMCSolution data δ
      (fun k ↦ linearEquilibriumState (EuclideanSpace.single 0 1) 1
        (unitIntervalTwoElemMesh.node k)) := by
    rw [hdata_eq]
    exact (unitIntervalTwoElemMesh.wellBalanced_linearEquilibrium eps hv1 1 hδ).2.2.2.2
  have hvel_smooth : ContDiffOn ℝ 1 data.vel (closure unitIntervalOpen) :=
    contDiff_const.contDiffOn
  have hdiv : ∀ x ∈ unitIntervalOpen,
      LinearMap.trace ℝ Euc[1] (fderiv ℝ data.vel x : Euc[1] →ₗ[ℝ] Euc[1]) = 0 := by
    intro x _
    simp [data]
  have hc0 : ∀ x ∈ closure unitIntervalOpen, data.reac x = 0 := fun _ _ ↦ rfl
  have hc_nn : ∀ x ∈ unitIntervalOpen, 0 ≤ data.reac x := fun _ _ ↦ le_rfl
  have hf_nn : ∀ x ∈ unitIntervalOpen, 0 ≤ data.src x := fun _ _ ↦ zero_le_one
  have hb_nn : ∀ i : Fin 1,
      0 ≤ unitIntervalTwoElemMesh.loadVec data.src (unitIntervalTwoElemMesh.intIdx i) :=
    fun i ↦ unitIntervalTwoElemMesh.loadVec_nonneg hf_nn (unitIntervalTwoElemMesh.intIdx i)
  have hbc_nn : ∀ k : Fin 3, 1 ≤ k.1 → 0 ≤ data.bc (unitIntervalTwoElemMesh.node k) := by
    intro k hk
    fin_cases k
    · exact absurd hk (by decide)
    · simp [data, unitIntervalTwoElemMesh_node]
    · simp [data, unitIntervalTwoElemMesh_node]
  have hlump0 :
      unitIntervalTwoElemMesh.lumpedReac data.reac (unitIntervalTwoElemMesh.intIdx 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [P1LagrangeMesh.reacMat, Matrix.of_apply]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by simp [data]
  obtain ⟨u, hu⟩ := unitIntervalTwoElemMesh.exists_wmc_solution data hδ heps hvel_smooth hdiv hc0
  have hloc := unitIntervalTwoElemMesh.wmc_local_dmp heps hc_nn hδ hdiff hu 0
  have hglo := unitIntervalTwoElemMesh.wmc_global_dmp hc_nn hδ hdiff hconn hbnd hu
  have hpos := unitIntervalTwoElemMesh.wmc_positivity_preservation hc_nn hδ hdiff hconn hbnd
    hu hf_nn hbc_nn
  obtain ⟨uS, huS⟩ :=
    unitIntervalTwoElemMesh.exists_simplified_wmc_solution data hδ heps hvel_smooth hdiv hc0
  have hlocS := unitIntervalTwoElemMesh.simplified_wmc_local_dmp heps hc_nn hδ hdiff huS 0
  have hgloS := unitIntervalTwoElemMesh.simplified_wmc_global_dmp hc_nn hδ hdiff hconn hbnd huS
  have hposS := unitIntervalTwoElemMesh.simplified_wmc_positivity_preservation hc_nn hδ hdiff
    hconn hbnd huS hf_nn hbc_nn
  exact ⟨hint, hdiff, hconn, hvel_ns, hbnd, hwb,
    ⟨u, hu, fun _ ↦ hloc.2.2.2 hlump0 (hb_nn 0), hglo.2.2.2 (fun x _ ↦ rfl) hb_nn, hpos⟩,
    ⟨uS, huS, fun _ ↦ hlocS.2.2.2 hlump0 (hb_nn 0), hgloS.2.2.2 (fun x _ ↦ rfl) hb_nn, hposS⟩⟩

end JointNonVacuityWitness

end Papers.arxiv_2401_03964
