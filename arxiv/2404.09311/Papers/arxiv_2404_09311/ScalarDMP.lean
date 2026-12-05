module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tuan Anh Dao, Murtazo Nazarov, "A nodal based high order nonlinear stabilization for finite element
approximation of Magnetohydrodynamics", arXiv:2404.09311 (v1, 2024-04-14),
https://arxiv.org/abs/2404.09311v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_09311.MeshExamples
public import Papers.arxiv_2404_09311.NodalViscosity
public import Papers.arxiv_2404_09311.ScalarScheme
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Discrete Maximum Principle and CFL Analysis for Scalar Conservation Laws

Establishes the discrete maximum principle, hyperbolic CFL rewriting, edge-based viscosity
sharpness, uniform one-dimensional Lax–Friedrichs and CFL corollaries, nonlinear Burgers witnesses,
and the two-dimensional obtuse-simplex counterexample for continuous piecewise-linear (`P₁`) nodal
artificial viscosity from Dao–Nazarov (`arXiv:2404.09311v1`, 2024-04-14), proved under
standard Lean axioms:

1. **Viscosity bound and discrete maximum principle**:
   `scalarNodalViscosityInclusive_le_meshQuality_bound`, `diagCoeff_nonneg`, `offDiagCoeff_nonneg`,
   `scalar_local_discrete_maximum_principle`, `scalar_global_discrete_maximum_principle`,
   `scalar_local_discrete_maximum_principle_cfl_inv`,
   `scalar_galerkin_euler_discrete_maximum_principle`, `scalarSchemeIter`,
   `scalar_iterated_discrete_maximum_principle`, and
   `scalar_local_discrete_maximum_principle_dim_one`.
2. **Hyperbolic CFL rewriting, edge-based viscosity, and uniform 1D corollaries**: `cflFactor`,
   `cflFactor_quasiUniform_lowDim`, `inf_inv_shapeGradNorm_eq_inv_globalMaxGradNorm`,
   `cfl_condition_iff_remark`, `edgeBasedViscosity`, `edgeBasedViscosity_le_scalarNodalViscosity`,
   `edgeBasedViscosity_le_nodal`, `firstOrderNodalViscosity_uniform1D_laxFriedrichs`,
   `firstOrderNodalViscosity_uniform1D_operator_eq`, and `printedCflFormula_ne_cfl_mul_h_div_beta`.
3. **Nonlinear Burgers witnesses and 2D obtuse counterexample**:
   `uniformIntervalMesh_burgers_dmp_witness`, `unitSquareTwoTriMesh_burgers_dmp_witness`, and
   `obtuseSingleTriMesh2D_strict_excl_violates_dmp`.

## Source correspondence

* Staged source `mhd2.tex`: Section 3.1.1 (Remark 3.1), Section 3.2, and Appendix A: Theorem A.1
  (`\label{eq:cfl:burger}`, lines 1266–1522), Remark A.1
  (`\label{remark:cfl}`, lines 1524–1542), and Remark A.2
  (`\label{eq:eps_ij}`, lines 1552–1561).

## Formalization Notes

* Strict neighbor exclusion `i ≠ j` in `\label{eq:eps:scal}` can violate `offDiagCoeff ≥ 0` and the
  discrete maximum principle in `d ≥ 2` (`obtuseSingleTriMesh2D_strict_excl_violates_dmp`), whereas
  the inclusive patch maximum on line 1446 guarantees positivity (`offDiagCoeff_nonneg`); in `d = 1`
  both coincide (`scalar_local_discrete_maximum_principle_dim_one`). Equation `\label{eq:cfl}`
  multiplies rather than divides by `max_i (λ_{max,i} Φ_i^{fine})`
  (`printedCflFormula_ne_cfl_mul_h_div_beta`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2404_09311

open MeasureTheory Set FiniteElement
open scoped RealInnerProductSpace

noncomputable section

private lemma abs_convective_cell_integral_le {d : ℕ} [NeZero d] {κ ι : Type*}
    [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] (M : SimplicialP1Mesh d κ ι)
    {fDeriv : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Continuous fDeriv) (Q : ι → ℝ)
    {K : κ} {i j : ι} (hKi : K ∈ M.patchCells i) (hKj : K ∈ M.patchCells j) :
    |∫ x in (M.cell K).closedInterior,
      ⟪fDeriv (M.evalOnCell K Q x), M.cellShapeGrad K j⟫ * M.cellShape K i x ∂volume| ≤
    cellFluxSup M fDeriv Q K * M.shapeGradNorm j * (M.cellVol K / ((d : ℝ) + 1)) := by
  let cK := cellFluxSup M fDeriv Q K; have hcK_nn : 0 ≤ cK := cellFluxSup_nonneg M fDeriv Q K
  have hle_norm : |∫ x in (M.cell K).closedInterior,
        ⟪fDeriv (M.evalOnCell K Q x), M.cellShapeGrad K j⟫ * M.cellShape K i x ∂volume| ≤
      ∫ x in (M.cell K).closedInterior,
        |⟪fDeriv (M.evalOnCell K Q x), M.cellShapeGrad K j⟫ * M.cellShape K i x| ∂volume := by
    simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
      (f := fun x ↦ ⟪fDeriv (M.evalOnCell K Q x), M.cellShapeGrad K j⟫ * M.cellShape K i x)
  have hint1 : IntegrableOn
      (fun x ↦ |⟪fDeriv (M.evalOnCell K Q x), M.cellShapeGrad K j⟫ * M.cellShape K i x|)
      (M.cell K).closedInterior volume :=
    ((((hf.comp (M.evalOnCell K Q).continuous_of_finiteDimensional).inner continuous_const).mul
      (M.cellShape K i).continuous_of_finiteDimensional).abs).continuousOn.integrableOn_compact
      (M.cellClosedInterior_isCompact K)
  have hint2 : IntegrableOn (fun x ↦ (cK * M.shapeGradNorm j) * M.cellShape K i x)
      (M.cell K).closedInterior volume :=
    ((M.cellShape K i).continuous_of_finiteDimensional.const_mul
      _).continuousOn.integrableOn_compact (M.cellClosedInterior_isCompact K)
  have hpt : ∀ x ∈ (M.cell K).closedInterior,
      |⟪fDeriv (M.evalOnCell K Q x), M.cellShapeGrad K j⟫ * M.cellShape K i x| ≤
        (cK * M.shapeGradNorm j) * M.cellShape K i x := fun x hx ↦ by
    rw [abs_mul, abs_of_nonneg (M.cellShape_nonneg K i hx)]
    exact mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (norm_fDeriv_le_cellFluxSup M hf Q K hx)
        (M.norm_cellShapeGrad_le_shapeGradNorm hKj) (norm_nonneg _) hcK_nn))
      (M.cellShape_nonneg K i hx)
  have hmono := MeasureTheory.setIntegral_mono_on hint1 hint2
    (M.cellClosedInterior_isCompact K).isClosed.measurableSet hpt
  rw [integral_const_mul, M.setIntegral_cellShape_eq_cellVol_div hKi] at hmono
  exact hle_norm.trans hmono

/-! ### 1. Nodal Viscosity Bound, Coefficient Positivity, and Discrete Maximum Principle -/

section DiscreteMaximumPrinciple

variable {d : ℕ} [NeZero d] {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- Upper bound on `scalarNodalViscosityInclusive` in terms of nodal mesh quality `ϰ_i`,
`gnAlpha d`, `meshFluxSup`, and `globalMaxGradNorm`. -/
theorem scalarNodalViscosityInclusive_le_meshQuality_bound [Nonempty ι]
    (M : SimplicialP1Mesh d κ ι) (fDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (Q : ι → ℝ) (i : ι) :
    scalarNodalViscosityInclusive M fDeriv Q i ≤
      (M.meshQuality i / gnAlpha d) * (1 / ((d : ℝ) + 1)) *
        meshFluxSup M fDeriv Q * globalMaxGradNorm M := by
  rw [scalarNodalViscosityInclusive_def, nodalViscosityConst_eq_inv_gnAlpha, M.meshQuality_def]
  have ha := gnAlpha_pos d; have hnel := M.nel_cast_pos i; have hmin := M.minPatchVol_pos i
  have hm_le := M.lumpedMass_le_nel_mul_maxPatchVol_div i; have hm_nn := (M.lumpedMass_pos i).le
  have hsp_le := patchFluxSup_le_meshFluxSup M fDeriv Q i
  have hgs_nn := meshFluxSup_nonneg M fDeriv Q; have hgrad_nn := patchGradMaxInclusive_nonneg M i
  have hgrad_le := patchGradMaxInclusive_le_globalMaxGradNorm M i
  have hC_nn : 0 ≤ (1 / (gnAlpha d * (M.nel i : ℝ))) * (1 / M.minPatchVol i) := by positivity
  have h1 : (1 / (gnAlpha d * (M.nel i : ℝ))) * (1 / M.minPatchVol i) * M.lumpedMass i ≤
      (M.maxPatchVol i / M.minPatchVol i / gnAlpha d) * (1 / ((d : ℝ) + 1)) := by
    refine (mul_le_mul_of_nonneg_left hm_le hC_nn).trans_eq ?_
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp [ha.ne', hnel.ne', hmin.ne', hd1]
  have h1_nn : 0 ≤ (M.maxPatchVol i / M.minPatchVol i / gnAlpha d) * (1 / ((d : ℝ) + 1)) := by
    have := M.maxPatchVol_pos i; positivity
  have h2 := (mul_le_mul_of_nonneg_left hsp_le (mul_nonneg hC_nn hm_nn)).trans
    (mul_le_mul_of_nonneg_right h1 hgs_nn)
  exact (mul_le_mul_of_nonneg_right h2 hgrad_nn).trans
    (mul_le_mul_of_nonneg_left hgrad_le (mul_nonneg h1_nn hgs_nn))

/-- Nonnegativity of `diagCoeff` for continuous `fDeriv`, `τ ≥ 0`, and product CFL bound. -/
theorem diagCoeff_nonneg [Nonempty ι] (M : SimplicialP1Mesh d κ ι)
    {fDeriv : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Continuous fDeriv) (Q : ι → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hcfl : τ * ((1 + (gnGamma d / gnAlpha d) * globalMaxMeshQuality M) *
      meshFluxSup M fDeriv Q * globalMaxGradNorm M * globalMaxMeshQuality M) ≤ 1)
    (i : ι) :
    0 ≤ diagCoeff M fDeriv (scalarNodalViscosityInclusive M fDeriv Q) τ Q i := by
  let ε := scalarNodalViscosityInclusive M fDeriv Q; let β := meshFluxSup M fDeriv Q
  let G := globalMaxGradNorm M; let ϰ := globalMaxMeshQuality M
  have hβ_nn := meshFluxSup_nonneg M fDeriv Q; have hG_nn := globalMaxGradNorm_nonneg M
  have hϰ_ge1 := one_le_globalMaxMeshQuality M; have ha_pos := gnAlpha_pos d
  have hg_nn := gnGamma_nonneg d; have hm_pos := M.lumpedMass_pos i
  have hcell_le : ∀ K ∈ M.patchCells i,
      (∫ x in (M.cell K).closedInterior,
          ⟪fDeriv (M.evalOnCell K Q x), M.cellShapeGrad K i⟫ * M.cellShape K i x ∂volume) +
        (∫ x in (M.cell K).closedInterior, M.evalOnCell K ε x *
          ⟪M.cellJacobianAdj K (M.cellShapeGrad K i),
            M.cellJacobianAdj K (M.cellShapeGrad K i)⟫ ∂volume) ≤
      β * G * (M.cellVol K / ((d : ℝ) + 1)) * (1 + (gnGamma d / gnAlpha d) * ϰ) := fun K hK ↦ by
    have hmem : i ∈ M.cellVerts K := (M.mem_patchCells_iff).mp hK
    have hconv_le := ((le_abs_self _).trans (abs_convective_cell_integral_le M hf Q hK hK)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul (cellFluxSup_le_meshFluxSup M fDeriv Q K)
        (shapeGradNorm_le_globalMaxGradNorm M i) (M.shapeGradNorm_nonneg i) hβ_nn)
        (div_nonneg (M.cellVol_nonneg K) (by positivity)))
    have hvisc_le : ∫ x in (M.cell K).closedInterior, M.evalOnCell K ε x *
          ⟪M.cellJacobianAdj K (M.cellShapeGrad K i),
            M.cellJacobianAdj K (M.cellShapeGrad K i)⟫ ∂volume ≤
        β * G * (M.cellVol K / ((d : ℝ) + 1)) * ((gnGamma d / gnAlpha d) * ϰ) := by
      rw [M.setIntegral_visc_inner_cellShapeGrad K ε i i,
        M.setIntegral_cellJacobianAdj_shapeGrad hmem hmem,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      let ub : ℝ := (ϰ / gnAlpha d) * (1 / ((d : ℝ) + 1)) * β * G
      have hsum_le : ∑ l ∈ M.cellVerts K, ε l ≤ ((d : ℝ) + 1) * ub := by
        have hpt : ∀ l ∈ M.cellVerts K, ε l ≤ ub := fun l _ ↦
          (scalarNodalViscosityInclusive_le_meshQuality_bound M fDeriv Q l).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
                (meshQuality_le_globalMaxMeshQuality M l) ha_pos.le) (by positivity)) hβ_nn) hG_nn)
        refine (Finset.sum_le_sum hpt).trans_eq ?_
        rw [Finset.sum_const, M.card_cellVerts, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      have hfac_nn : 0 ≤ ((d : ℝ) + 1)⁻¹ * (gnGamma d * M.cellVol K) := by
        have := M.cellVol_nonneg K; positivity
      rw [show (((d : ℝ) + 1)⁻¹ * ∑ l ∈ M.cellVerts K, ε l) * (gnGamma d * M.cellVol K) =
          (∑ l ∈ M.cellVerts K, ε l) * (((d : ℝ) + 1)⁻¹ * (gnGamma d * M.cellVol K)) by ring]
      refine (mul_le_mul_of_nonneg_right hsum_le hfac_nn).trans_eq ?_
      have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [ub]; field_simp [hd1, ha_pos.ne']
    linarith
  have hsum_eq : ∑ K ∈ M.patchCells i,
        β * G * (M.cellVol K / ((d : ℝ) + 1)) * (1 + (gnGamma d / gnAlpha d) * ϰ) =
      M.lumpedMass i * (β * G * (1 + (gnGamma d / gnAlpha d) * ϰ)) := by
    rw [M.lumpedMass_eq_sum_cellVol_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [diagCoeff_def]
  have h1 := mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hcell_le).trans_eq hsum_eq)
    (div_nonneg hτ hm_pos.le)
  rw [show (τ / M.lumpedMass i) * (M.lumpedMass i * (β * G * (1 + (gnGamma d / gnAlpha d) * ϰ))) =
      τ * ((1 + (gnGamma d / gnAlpha d) * ϰ) * β * G) by field_simp [hm_pos.ne']] at h1
  have hϰ_mul := mul_le_mul_of_nonneg_left hϰ_ge1
    (by positivity : 0 ≤ (1 + (gnGamma d / gnAlpha d) * ϰ) * β * G)
  rw [mul_one] at hϰ_mul; linarith [h1.trans ((mul_le_mul_of_nonneg_left hϰ_mul hτ).trans hcfl)]

/-- Nonnegativity of `offDiagCoeff` on `K ∈ S_i` and `j ∈ I(K) \ {i}` for continuous `fDeriv` and
`τ ≥ 0`. -/
theorem offDiagCoeff_nonneg (M : SimplicialP1Mesh d κ ι)
    {fDeriv : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Continuous fDeriv) (Q : ι → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) {i : ι} {K : κ} {j : ι}
    (hK : K ∈ M.patchCells i) (hj : j ∈ (M.cellVerts K).erase i) :
    0 ≤ offDiagCoeff M fDeriv (scalarNodalViscosityInclusive M fDeriv Q) τ Q i K j := by
  let ε := scalarNodalViscosityInclusive M fDeriv Q; let cK := cellFluxSup M fDeriv Q K
  have hcK_nn := cellFluxSup_nonneg M fDeriv Q K; have ha_pos := gnAlpha_pos d
  have hiK : i ∈ M.cellVerts K := (M.mem_patchCells_iff).mp hK
  obtain ⟨hji, hjK⟩ := Finset.mem_erase.mp hj
  have hconv_le := (le_abs_self _).trans
    (abs_convective_cell_integral_le M hf Q hK ((M.mem_patchCells_iff).mpr hjK))
  have hε_lb : ∀ l ∈ M.cellVerts K,
      (1 / (gnAlpha d * ((d : ℝ) + 1))) * cK * M.shapeGradNorm j ≤ ε l := fun l hlK ↦ by
    change _ ≤ scalarNodalViscosityInclusive M fDeriv Q l; rw [scalarNodalViscosityInclusive_def]
    have hKl : K ∈ M.patchCells l := (M.mem_patchCells_iff).mpr hlK
    have hgrad_lb := shapeGradNorm_le_patchGradMaxInclusive M
      (M.cellVerts_subset_patchVerts hKl hjK)
    have hnel := M.nel_cast_pos l; have hmin := M.minPatchVol_pos l
    have hC_pos : 0 < (1 / (gnAlpha d * (M.nel l : ℝ))) * (1 / M.minPatchVol l) := by positivity
    have hCm_lb : 1 / (gnAlpha d * ((d : ℝ) + 1)) ≤ nodalViscosityConst M l * M.lumpedMass l := by
      rw [nodalViscosityConst_eq_inv_gnAlpha]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (M.lumpedMass_ge_nel_mul_minPatchVol_div l) hC_pos.le)
      have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
      field_simp [ha_pos.ne', hnel.ne', hmin.ne', hd1]; exact le_rfl
    have h1 := (mul_le_mul_of_nonneg_right hCm_lb hcK_nn).trans
      (mul_le_mul_of_nonneg_left (cellFluxSup_le_patchFluxSup M fDeriv Q hKl)
        (mul_nonneg (nodalViscosityConst_pos M l).le (M.lumpedMass_pos l).le))
    exact (mul_le_mul_of_nonneg_right h1 (M.shapeGradNorm_nonneg j)).trans
      (mul_le_mul_of_nonneg_left hgrad_lb (mul_nonneg
        (mul_nonneg (nodalViscosityConst_pos M l).le (M.lumpedMass_pos l).le)
        (patchFluxSup_nonneg M fDeriv Q l)))
  have hsum_lb : ((d : ℝ) + 1) * ((1 / (gnAlpha d * ((d : ℝ) + 1))) * cK * M.shapeGradNorm j) ≤
      ∑ l ∈ M.cellVerts K, ε l := by
    refine le_trans ?_ (Finset.sum_le_sum hε_lb)
    rw [Finset.sum_const, M.card_cellVerts, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [offDiagCoeff_def, M.setIntegral_visc_inner_cellShapeGrad K ε i j,
    M.setIntegral_cellJacobianAdj_shapeGrad hiK hjK,
    ite_eq_right_iff.mpr fun h ↦ absurd h.symm hji]
  have hfac_nn : 0 ≤ ((d : ℝ) + 1)⁻¹ * (gnAlpha d * M.cellVol K) := by
    have := M.cellVol_nonneg K; positivity
  have hvisc_lb : cK * M.shapeGradNorm j * (M.cellVol K / ((d : ℝ) + 1)) ≤
      (∑ l ∈ M.cellVerts K, ε l) * (((d : ℝ) + 1)⁻¹ * (gnAlpha d * M.cellVol K)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum_lb hfac_nn)
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hd1, ha_pos.ne']; exact le_rfl
  refine mul_nonneg (div_nonneg hτ (M.lumpedMass_pos i).le) ?_
  have hrew : (((d : ℝ) + 1)⁻¹ * ∑ l ∈ M.cellVerts K, ε l) * (-gnAlpha d * M.cellVol K) =
      -((∑ l ∈ M.cellVerts K, ε l) * (((d : ℝ) + 1)⁻¹ * (gnAlpha d * M.cellVol K))) := by ring
  change 0 ≤ -_ - (((d : ℝ) + 1)⁻¹ * ∑ l ∈ M.cellVerts K, ε l) * (-gnAlpha d * M.cellVol K)
  rw [hrew]; linarith

/-- **Local Discrete Maximum Principle (Product-CFL Form)**: for continuous `fDeriv` and `τ ≥ 0`
satisfying the product CFL bound, `scalarEulerUpdate` with `scalarNodalViscosityInclusive` lies
between the patch minimum and maximum of `Q` on `I(S_i)`. -/
theorem scalar_local_discrete_maximum_principle [Nonempty ι] (M : SimplicialP1Mesh d κ ι)
    {fDeriv : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Continuous fDeriv) (Q : ι → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hcfl : τ * ((1 + (gnGamma d / gnAlpha d) * globalMaxMeshQuality M) *
      meshFluxSup M fDeriv Q * globalMaxGradNorm M * globalMaxMeshQuality M) ≤ 1)
    (i : ι) :
    (M.patchVerts i).inf' (M.patchVerts_nonempty i) Q ≤
      scalarEulerUpdate M fDeriv (scalarNodalViscosityInclusive M fDeriv Q) τ Q i ∧
    scalarEulerUpdate M fDeriv (scalarNodalViscosityInclusive M fDeriv Q) τ Q i ≤
      (M.patchVerts i).sup' (M.patchVerts_nonempty i) Q := by
  let ε := scalarNodalViscosityInclusive M fDeriv Q
  have ha := diagCoeff_nonneg M hf Q hτ hcfl i
  have hb : ∀ K ∈ M.patchCells i, ∀ j ∈ (M.cellVerts K).erase i,
      0 ≤ offDiagCoeff M fDeriv ε τ Q i K j := fun _ hK _ hj ↦ offDiagCoeff_nonneg M hf Q hτ hK hj
  have hsum1 := diagCoeff_add_sum_offDiagCoeff_eq_one M hf ε τ Q i
  have hfactor : ∀ c : ℝ, diagCoeff M fDeriv ε τ Q i * c +
        ∑ K ∈ M.patchCells i, ∑ j ∈ (M.cellVerts K).erase i,
          offDiagCoeff M fDeriv ε τ Q i K j * c = c := fun c ↦ by
    have hf1 : ∑ K ∈ M.patchCells i, ∑ j ∈ (M.cellVerts K).erase i,
          offDiagCoeff M fDeriv ε τ Q i K j * c =
        (∑ K ∈ M.patchCells i, ∑ j ∈ (M.cellVerts K).erase i,
          offDiagCoeff M fDeriv ε τ Q i K j) * c := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
    rw [hf1, ← add_mul, hsum1, one_mul]
  rw [scalarEulerUpdate_eq_linear_comb M hf]
  refine ⟨(hfactor _).symm.le.trans (add_le_add
    (mul_le_mul_of_nonneg_left (Finset.inf'_le Q (M.mem_patchVerts_self i)) ha) ?_),
    (add_le_add (mul_le_mul_of_nonneg_left (Finset.le_sup' Q (M.mem_patchVerts_self i)) ha)
      ?_).trans (hfactor _).le⟩
  · refine Finset.sum_le_sum fun K hK ↦ Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
      (Finset.inf'_le Q (M.cellVerts_subset_patchVerts hK (Finset.mem_erase.mp hj).2)) ?_
    exact hb K hK j hj
  · refine Finset.sum_le_sum fun K hK ↦ Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
      (Finset.le_sup' Q (M.cellVerts_subset_patchVerts hK (Finset.mem_erase.mp hj).2)) ?_
    exact hb K hK j hj

/-- Single-step local and global discrete maximum principle enclosure under `qMin ≤ Q_j ≤ qMax`. -/
theorem scalar_global_discrete_maximum_principle [Nonempty ι] (M : SimplicialP1Mesh d κ ι)
    {fDeriv : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Continuous fDeriv) (Q : ι → ℝ)
    {qMin qMax τ : ℝ} (hQ : ∀ j : ι, qMin ≤ Q j ∧ Q j ≤ qMax) (hτ : 0 ≤ τ)
    (hcfl : τ * ((1 + (gnGamma d / gnAlpha d) * globalMaxMeshQuality M) *
      meshFluxSup M fDeriv Q * globalMaxGradNorm M * globalMaxMeshQuality M) ≤ 1) (i : ι) :
    qMin ≤ (M.patchVerts i).inf' (M.patchVerts_nonempty i) Q ∧
    (M.patchVerts i).inf' (M.patchVerts_nonempty i) Q ≤
      scalarEulerUpdate M fDeriv (scalarNodalViscosityInclusive M fDeriv Q) τ Q i ∧
    scalarEulerUpdate M fDeriv (scalarNodalViscosityInclusive M fDeriv Q) τ Q i ≤
      (M.patchVerts i).sup' (M.patchVerts_nonempty i) Q ∧
    (M.patchVerts i).sup' (M.patchVerts_nonempty i) Q ≤ qMax := by
  obtain ⟨hlo, hhi⟩ := scalar_local_discrete_maximum_principle M hf Q hτ hcfl i
  exact ⟨(Finset.le_inf'_iff _ _).mpr fun j _ ↦ (hQ j).1, hlo, hhi,
    (Finset.sup'_le_iff _ _).mpr fun j _ ↦ (hQ j).2⟩

/-- **Local and Global Discrete Maximum Principle (Inverse-CFL Form)**: for `ContDiff ℝ 1 f` with
`0 < meshFluxSup M (deriv f) Q`, under the printed inverse CFL bound, `scalarEulerUpdate` satisfies
`qMin ≤ min_{j ∈ I(S_i)} Q_j ≤ Q_next_i ≤ max_{j ∈ I(S_i)} Q_j ≤ qMax`. -/
theorem scalar_local_discrete_maximum_principle_cfl_inv [Nonempty ι] (M : SimplicialP1Mesh d κ ι)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : ContDiff ℝ 1 f) (Q : ι → ℝ)
    {qMin qMax τ : ℝ} (hQ : ∀ j : ι, qMin ≤ Q j ∧ Q j ≤ qMax)
    (hpos : 0 < meshFluxSup M (deriv f) Q) (hτ : 0 ≤ τ)
    (hcfl : τ ≤ ((1 + (gnGamma d / gnAlpha d) * globalMaxMeshQuality M) *
      meshFluxSup M (deriv f) Q * globalMaxGradNorm M * globalMaxMeshQuality M)⁻¹) (i : ι) :
    qMin ≤ (M.patchVerts i).inf' (M.patchVerts_nonempty i) Q ∧
    (M.patchVerts i).inf' (M.patchVerts_nonempty i) Q ≤
      scalarEulerUpdate M (deriv f) (scalarNodalViscosityInclusive M (deriv f) Q) τ Q i ∧
    scalarEulerUpdate M (deriv f) (scalarNodalViscosityInclusive M (deriv f) Q) τ Q i ≤
      (M.patchVerts i).sup' (M.patchVerts_nonempty i) Q ∧
    (M.patchVerts i).sup' (M.patchVerts_nonempty i) Q ≤ qMax := by
  let D := (1 + (gnGamma d / gnAlpha d) * globalMaxMeshQuality M) *
    meshFluxSup M (deriv f) Q * globalMaxGradNorm M * globalMaxMeshQuality M
  have hD_pos : 0 < D := by
    dsimp only [D]; have := gnAlpha_pos d; have := gnGamma_nonneg d
    have := globalMaxMeshQuality_pos M; have := globalMaxGradNorm_pos M; positivity
  exact scalar_global_discrete_maximum_principle M (hf.continuous_deriv le_rfl) Q hQ hτ
    ((mul_le_mul_of_nonneg_right hcfl hD_pos.le).trans_eq (inv_mul_cancel₀ hD_pos.ne')) i

/-- **Galerkin Forward-Euler Discrete Maximum Principle (`\label{eq:lumped3}` -> Theorem A.1)**:
for `ContDiff ℝ 1 f`, `0 < τ` satisfying the printed inverse CFL condition, and any nodal state
`Q_next` solving the regularized lumped-mass Galerkin equation
`m_i (Q_next_i - Q_i) / τ + ∑_{K ∈ S_i} ∫_K (∇ · f(q_h)) φ_i dx + b(q_h, φ_i) = 0`, `Q_next`
satisfies `qMin ≤ min_{j ∈ I(S_i)} Q_j ≤ Q_next_i ≤ max_{j ∈ I(S_i)} Q_j ≤ qMax`. -/
theorem scalar_galerkin_euler_discrete_maximum_principle [Nonempty ι] (M : SimplicialP1Mesh d κ ι)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : ContDiff ℝ 1 f) (Q Q_next : ι → ℝ)
    {qMin qMax τ : ℝ} (hQ : SatisfiesDiscreteBounds Q qMin qMax)
    (hpos : 0 < meshFluxSup M (deriv f) Q) (hτ : 0 < τ)
    (hcfl : τ ≤ ((1 + (gnGamma d / gnAlpha d) * globalMaxMeshQuality M) *
      meshFluxSup M (deriv f) Q * globalMaxGradNorm M * globalMaxMeshQuality M)⁻¹)
    (hsol : ∀ i : ι, M.lumpedMass i * ((Q_next i - Q i) / τ) +
      (∑ K ∈ M.patchCells i,
        ∫ x in (M.cell K).closedInterior, cellFluxDiv M f Q K x * M.cellShape K i x ∂volume) +
      M.viscousForm (scalarNodalViscosityInclusive M (deriv f) Q) Q (Pi.single i 1) = 0)
    (i : ι) :
    qMin ≤ (M.patchVerts i).inf' (M.patchVerts_nonempty i) Q ∧
    (M.patchVerts i).inf' (M.patchVerts_nonempty i) Q ≤ Q_next i ∧
    Q_next i ≤ (M.patchVerts i).sup' (M.patchVerts_nonempty i) Q ∧
    (M.patchVerts i).sup' (M.patchVerts_nonempty i) Q ≤ qMax := by
  have heq : Q_next i =
      scalarEulerUpdate M (deriv f) (scalarNodalViscosityInclusive M (deriv f) Q) τ Q i :=
    (eq_scalarEulerUpdate_iff M (hf.differentiable one_ne_zero)
      (scalarNodalViscosityInclusive M (deriv f) Q) hτ.ne' Q Q_next i).mpr (hsol i)
  rw [heq]
  exact scalar_local_discrete_maximum_principle_cfl_inv M hf Q
    (satisfiesDiscreteBounds_iff Q qMin qMax |>.mp hQ) hpos hτ.le hcfl i

/-- Multi-step time-iterated state `Q^n` of the regularized lumped-mass forward-Euler scheme. -/
def scalarSchemeIter (M : SimplicialP1Mesh d κ ι)
    (fDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) (n : ℕ) (Q₀ : ι → ℝ) : ι → ℝ :=
  (fun Q ↦ scalarEulerUpdate M fDeriv (scalarNodalViscosityInclusive M fDeriv Q) τ Q)^[n] Q₀
theorem scalarSchemeIter_def (M : SimplicialP1Mesh d κ ι)
    (fDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) (n : ℕ) (Q₀ : ι → ℝ) :
    scalarSchemeIter M fDeriv τ n Q₀ =
      (fun Q ↦ scalarEulerUpdate M fDeriv (scalarNodalViscosityInclusive M fDeriv Q) τ Q)^[n] Q₀ :=
  by rfl
@[simp, grind =] theorem scalarSchemeIter_zero (M : SimplicialP1Mesh d κ ι)
    (fDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) (Q₀ : ι → ℝ) :
    scalarSchemeIter M fDeriv τ 0 Q₀ = Q₀ := by rfl
@[simp, grind =] theorem scalarSchemeIter_succ (M : SimplicialP1Mesh d κ ι)
    (fDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) (n : ℕ) (Q₀ : ι → ℝ) :
    scalarSchemeIter M fDeriv τ (n + 1) Q₀ =
      scalarEulerUpdate M fDeriv
        (scalarNodalViscosityInclusive M fDeriv (scalarSchemeIter M fDeriv τ n Q₀)) τ
        (scalarSchemeIter M fDeriv τ n Q₀) := by
  rw [scalarSchemeIter_def, scalarSchemeIter_def, Function.iterate_succ_apply']

/-- **Multi-Step Iterated Discrete Maximum Principle**: under uniform CFL on `[qMin, qMax]`, every
iterate `scalarSchemeIter M fDeriv τ n Q₀` (`n : ℕ`) stays in `[qMin, qMax]` at all `i : ι` and
satisfies the local patch discrete maximum principle from step `n` to step `n + 1`. -/
theorem scalar_iterated_discrete_maximum_principle [Nonempty ι] (M : SimplicialP1Mesh d κ ι)
    {fDeriv : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Continuous fDeriv)
    {Q₀ : ι → ℝ} {qMin qMax τ : ℝ} (hQ₀ : ∀ j : ι, qMin ≤ Q₀ j ∧ Q₀ j ≤ qMax) (hτ : 0 ≤ τ)
    (hcfl : τ * ((1 + (gnGamma d / gnAlpha d) * globalMaxMeshQuality M) *
      intervalFluxSup fDeriv qMin qMax * globalMaxGradNorm M * globalMaxMeshQuality M) ≤ 1)
    (n : ℕ) (i : ι) :
    (qMin ≤ scalarSchemeIter M fDeriv τ n Q₀ i ∧
      scalarSchemeIter M fDeriv τ n Q₀ i ≤ qMax) ∧
    ((M.patchVerts i).inf' (M.patchVerts_nonempty i) (scalarSchemeIter M fDeriv τ n Q₀) ≤
      scalarSchemeIter M fDeriv τ (n + 1) Q₀ i ∧
     scalarSchemeIter M fDeriv τ (n + 1) Q₀ i ≤
      (M.patchVerts i).sup' (M.patchVerts_nonempty i) (scalarSchemeIter M fDeriv τ n Q₀)) := by
  have hcfl_of_bounds : ∀ Q : ι → ℝ, (∀ j : ι, qMin ≤ Q j ∧ Q j ≤ qMax) →
      τ * ((1 + (gnGamma d / gnAlpha d) * globalMaxMeshQuality M) *
        meshFluxSup M fDeriv Q * globalMaxGradNorm M * globalMaxMeshQuality M) ≤ 1 := fun Q hQ ↦ by
    have hsup := meshFluxSup_le_intervalFluxSup M hf hQ
    have ha := gnAlpha_pos d; have hg := gnGamma_nonneg d
    have hϰ := globalMaxMeshQuality_nonneg M; have hG := globalMaxGradNorm_nonneg M
    have h1n : 0 ≤ 1 + (gnGamma d / gnAlpha d) * globalMaxMeshQuality M := by positivity
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsup h1n) hG) hϰ
    exact (mul_le_mul_of_nonneg_left h1 hτ).trans hcfl
  have hall : ∀ m : ℕ, ∀ j : ι,
      qMin ≤ scalarSchemeIter M fDeriv τ m Q₀ j ∧ scalarSchemeIter M fDeriv τ m Q₀ j ≤ qMax := by
    intro m; induction m with
    | zero => simpa using hQ₀
    | succ m ih =>
      intro j; rw [scalarSchemeIter_succ]
      have hdmp := scalar_global_discrete_maximum_principle M hf
        (scalarSchemeIter M fDeriv τ m Q₀) ih hτ
        (hcfl_of_bounds (scalarSchemeIter M fDeriv τ m Q₀) ih) j
      exact ⟨hdmp.1.trans hdmp.2.1, hdmp.2.2.1.trans hdmp.2.2.2⟩
  refine ⟨hall n i, ?_⟩
  rw [scalarSchemeIter_succ]
  exact scalar_local_discrete_maximum_principle M hf (scalarSchemeIter M fDeriv τ n Q₀) hτ
    (hcfl_of_bounds (scalarSchemeIter M fDeriv τ n Q₀) (hall n)) i

/-- **One-Dimensional Discrete Maximum Principle for Unmodified Printed Viscosity**: in `d = 1`,
`scalarNodalViscosity` (`j ≠ i`) coincides with `scalarNodalViscosityInclusive` and preserves both
the local and global discrete maximum principles. -/
theorem scalar_local_discrete_maximum_principle_dim_one {κ' ι' : Type*}
    [Fintype κ'] [Fintype ι'] [DecidableEq κ'] [DecidableEq ι'] [Nonempty ι']
    (M : SimplicialP1Mesh 1 κ' ι') {fDeriv : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hf : Continuous fDeriv) (Q : ι' → ℝ) {qMin qMax τ : ℝ}
    (hQ : ∀ j : ι', qMin ≤ Q j ∧ Q j ≤ qMax) (hτ : 0 ≤ τ)
    (hcfl : τ * ((1 + (gnGamma 1 / gnAlpha 1) * globalMaxMeshQuality M) *
      meshFluxSup M fDeriv Q * globalMaxGradNorm M * globalMaxMeshQuality M) ≤ 1)
    (i : ι') :
    qMin ≤ (M.patchVerts i).inf' (M.patchVerts_nonempty i) Q ∧
    (M.patchVerts i).inf' (M.patchVerts_nonempty i) Q ≤
      scalarEulerUpdate M fDeriv (scalarNodalViscosity M fDeriv Q) τ Q i ∧
    scalarEulerUpdate M fDeriv (scalarNodalViscosity M fDeriv Q) τ Q i ≤
      (M.patchVerts i).sup' (M.patchVerts_nonempty i) Q ∧
    (M.patchVerts i).sup' (M.patchVerts_nonempty i) Q ≤ qMax := by
  rw [scalarNodalViscosity_eq_inclusive_dim_one_fun M fDeriv Q]
  exact scalar_global_discrete_maximum_principle M hf Q hQ hτ hcfl i

end DiscreteMaximumPrinciple

/-! ### 2. CFL Equivalence, Edge-Based Viscosity, and Uniform One-Dimensional Corollaries -/

section RemarksAndUniform1D

/-- Dimension- and quality-dependent hyperbolic CFL prefactor `1 / ((1 + d ϰ) ϰ)`. -/
def cflFactor (d : ℕ) (ϰ : ℝ) : ℝ := 1 / ((1 + (d : ℝ) * ϰ) * ϰ)
theorem cflFactor_def : cflFactor = fun (d : ℕ) (ϰ : ℝ) ↦ 1 / ((1 + (d : ℝ) * ϰ) * ϰ) := by rfl
@[simp, grind =] theorem cflFactor_apply (d : ℕ) (ϰ : ℝ) :
    cflFactor d ϰ = 1 / ((1 + (d : ℝ) * ϰ) * ϰ) := by rfl

/-- Quasi-uniform CFL prefactors at unit nodal mesh quality `ϰ = 1` in dimensions `1, 2, 3`. -/
theorem cflFactor_quasiUniform_lowDim :
    cflFactor 1 1 = 1 / 2 ∧ cflFactor 2 1 = 1 / 3 ∧ cflFactor 3 1 = 1 / 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [cflFactor_apply]

section MeshRemarks

variable {d : ℕ} [NeZero d] {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- Identity `min_{j ∈ V} |∇φ_j|⁻¹ = (max_{j ∈ V} |∇φ_j|)⁻¹` for global mesh size `h`. -/
theorem inf_inv_shapeGradNorm_eq_inv_globalMaxGradNorm [Nonempty ι] (M : SimplicialP1Mesh d κ ι) :
    Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (M.shapeGradNorm j)⁻¹) =
      (globalMaxGradNorm M)⁻¹ := by
  rw [globalMaxGradNorm_def]
  refine le_antisymm ?_ ((Finset.le_inf'_iff _ _).mpr fun j hj ↦
    inv_anti₀ (M.shapeGradNorm_pos j) (Finset.le_sup' M.shapeGradNorm hj))
  obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty M.shapeGradNorm
  rw [hmax]; exact Finset.inf'_le (fun l ↦ (M.shapeGradNorm l)⁻¹) hj

/-- Equivalence between the inverse CFL condition and `τ ≤ cflFactor d ϰ * (h / β)` for `β > 0`. -/
theorem cfl_condition_iff_remark [Nonempty ι] (M : SimplicialP1Mesh d κ ι)
    {β τ : ℝ} (hβ : 0 < β) :
    (τ ≤ ((1 + (gnGamma d / gnAlpha d) * globalMaxMeshQuality M) *
        β * globalMaxGradNorm M * globalMaxMeshQuality M)⁻¹) ↔
      (τ ≤ cflFactor d (globalMaxMeshQuality M) * ((globalMaxGradNorm M)⁻¹ / β)) := by
  rw [gnGamma_div_gnAlpha, cflFactor_apply]
  have hG := globalMaxGradNorm_pos M; have hϰ := globalMaxMeshQuality_pos M
  have h1 : (0 : ℝ) < 1 + (d : ℝ) * globalMaxMeshQuality M := by positivity
  rw [show ((1 + (d : ℝ) * globalMaxMeshQuality M) * β * globalMaxGradNorm M *
        globalMaxMeshQuality M)⁻¹ =
      1 / ((1 + (d : ℝ) * globalMaxMeshQuality M) * globalMaxMeshQuality M) *
        ((globalMaxGradNorm M)⁻¹ / β) by field_simp [h1.ne', hβ.ne', hG.ne', hϰ.ne']]

/-- Edge-based artificial viscosity `C_i * |∑_{K ∈ S_i ∩ S_j} ∫_K ⟪f'(q_h^n), ∇φ_j⟫ φ_i dx|`. -/
def edgeBasedViscosity (M : SimplicialP1Mesh d κ ι)
    (fDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (Q : ι → ℝ) (i j : ι) : ℝ :=
  nodalViscosityConst M i * |∑ K ∈ M.patchCells i ∩ M.patchCells j,
    ∫ x in (M.cell K).closedInterior,
      ⟪fDeriv (M.evalOnCell K Q x), M.cellShapeGrad K j⟫ * M.cellShape K i x ∂volume|
theorem edgeBasedViscosity_def (M : SimplicialP1Mesh d κ ι)
    (fDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (Q : ι → ℝ) :
    edgeBasedViscosity M fDeriv Q = fun i j ↦ nodalViscosityConst M i *
      |∑ K ∈ M.patchCells i ∩ M.patchCells j, ∫ x in (M.cell K).closedInterior,
        ⟪fDeriv (M.evalOnCell K Q x), M.cellShapeGrad K j⟫ * M.cellShape K i x ∂volume| := by rfl
@[simp, grind =] theorem edgeBasedViscosity_apply (M : SimplicialP1Mesh d κ ι)
    (fDeriv : ℝ → EuclideanSpace ℝ (Fin d)) (Q : ι → ℝ) (i j : ι) :
    edgeBasedViscosity M fDeriv Q i j = nodalViscosityConst M i *
      |∑ K ∈ M.patchCells i ∩ M.patchCells j, ∫ x in (M.cell K).closedInterior,
        ⟪fDeriv (M.evalOnCell K Q x), M.cellShapeGrad K j⟫ * M.cellShape K i x ∂volume| := by rfl

private lemma abs_sum_convective_inter_le (M : SimplicialP1Mesh d κ ι)
    {fDeriv : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Continuous fDeriv) (Q : ι → ℝ) (i j : ι) :
    |∑ K ∈ M.patchCells i ∩ M.patchCells j, ∫ x in (M.cell K).closedInterior,
        ⟪fDeriv (M.evalOnCell K Q x), M.cellShapeGrad K j⟫ * M.cellShape K i x ∂volume| ≤
      M.lumpedMass i * patchFluxSup M fDeriv Q i * M.shapeGradNorm j := by
  let sp := patchFluxSup M fDeriv Q i; have hsp_nn : 0 ≤ sp := patchFluxSup_nonneg M fDeriv Q i
  have htri := Finset.abs_sum_le_sum_abs (fun K ↦ ∫ x in (M.cell K).closedInterior,
    ⟪fDeriv (M.evalOnCell K Q x), M.cellShapeGrad K j⟫ * M.cellShape K i x ∂volume)
    (M.patchCells i ∩ M.patchCells j)
  have hterm : ∀ K ∈ M.patchCells i ∩ M.patchCells j,
      |∫ x in (M.cell K).closedInterior,
        ⟪fDeriv (M.evalOnCell K Q x), M.cellShapeGrad K j⟫ * M.cellShape K i x ∂volume| ≤
      (sp * M.shapeGradNorm j) * (M.cellVol K / ((d : ℝ) + 1)) := fun K hKij ↦ by
    obtain ⟨hKi, hKj⟩ := Finset.mem_inter.mp hKij
    exact (abs_convective_cell_integral_le M hf Q hKi hKj).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (cellFluxSup_le_patchFluxSup M fDeriv Q hKi)
        (M.shapeGradNorm_nonneg j)) (div_nonneg (M.cellVol_nonneg K) (by positivity))
  have hsub : ∑ K ∈ M.patchCells i ∩ M.patchCells j,
        (sp * M.shapeGradNorm j) * (M.cellVol K / ((d : ℝ) + 1)) ≤
      ∑ K ∈ M.patchCells i, (sp * M.shapeGradNorm j) * (M.cellVol K / ((d : ℝ) + 1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun K _ _ ↦
      mul_nonneg (mul_nonneg hsp_nn (M.shapeGradNorm_nonneg j))
        (div_nonneg (M.cellVol_nonneg K) (by positivity))
  have heq : ∑ K ∈ M.patchCells i, (sp * M.shapeGradNorm j) * (M.cellVol K / ((d : ℝ) + 1)) =
      M.lumpedMass i * sp * M.shapeGradNorm j := by
    rw [← Finset.mul_sum, ← M.lumpedMass_eq_sum_cellVol_div]; ring
  exact (htri.trans (Finset.sum_le_sum hterm)).trans (hsub.trans_eq heq)

/-- For every strict neighbor `j ∈ I(S_i) \ {i}`, `edgeBasedViscosity ≤ scalarNodalViscosity`. -/
theorem edgeBasedViscosity_le_scalarNodalViscosity (M : SimplicialP1Mesh d κ ι)
    {fDeriv : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Continuous fDeriv) (Q : ι → ℝ)
    {i j : ι} (hj : j ∈ M.patchNeighbors i) :
    edgeBasedViscosity M fDeriv Q i j ≤ scalarNodalViscosity M fDeriv Q i := by
  rw [edgeBasedViscosity_apply, scalarNodalViscosity_def]
  have h1 := mul_le_mul_of_nonneg_left (shapeGradNorm_le_patchGradIndicator M hj)
    (mul_nonneg (M.lumpedMass_pos i).le (patchFluxSup_nonneg M fDeriv Q i))
  linarith [mul_le_mul_of_nonneg_left ((abs_sum_convective_inter_le M hf Q i j).trans h1)
    (nodalViscosityConst_pos M i).le]

/-- For every patch vertex `j ∈ I(S_i)`, `edgeBasedViscosity ≤ scalarNodalViscosityInclusive`. -/
theorem edgeBasedViscosity_le_nodal (M : SimplicialP1Mesh d κ ι)
    {fDeriv : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Continuous fDeriv) (Q : ι → ℝ)
    {i j : ι} (hj : j ∈ M.patchVerts i) :
    edgeBasedViscosity M fDeriv Q i j ≤ scalarNodalViscosityInclusive M fDeriv Q i := by
  rw [edgeBasedViscosity_apply, scalarNodalViscosityInclusive_def]
  have h1 := mul_le_mul_of_nonneg_left (shapeGradNorm_le_patchGradMaxInclusive M hj)
    (mul_nonneg (M.lumpedMass_pos i).le (patchFluxSup_nonneg M fDeriv Q i))
  linarith [mul_le_mul_of_nonneg_left ((abs_sum_convective_inter_le M hf Q i j).trans h1)
    (nodalViscosityConst_pos M i).le]

end MeshRemarks

open SimplicialP1Mesh in
/-- Concrete uniform 1D specialization: multiplying `firstOrderNodalViscosity` on
`uniformIntervalMesh hh n` by `h²` yields the Lax–Friedrichs flux `(1 / 2) * h * lamMax i`. -/
theorem firstOrderNodalViscosity_uniform1D_laxFriedrichs {h : ℝ} (hh : 0 < h) (n : ℕ) [NeZero n]
    (lamMax : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    firstOrderNodalViscosity (uniformIntervalMesh hh n) (uniformIntervalMesh hh n) lamMax i *
      h ^ 2 = (1 / 2 : ℝ) * h * lamMax i :=
  firstOrderNodalViscosity_uniformMesh_laxFriedrichs (uniformIntervalMesh hh n) lamMax i hh hh
    (fun K _ ↦ uniformIntervalMesh_cellVol hh n K)
    (fun j _ ↦ uniformIntervalMesh_shapeGradNorm hh n j)

open SimplicialP1Mesh in
/-- Exact operator form of Remark 3.1 on `uniformIntervalMesh hh n`: the tensor artificial viscosity
`ε_i^L • (J_K ∘L J_Kᵀ)` equals `((1 / 2) * h * lamMax i) • id` on every cell `K`. -/
theorem firstOrderNodalViscosity_uniform1D_operator_eq {h : ℝ} (hh : 0 < h) (n : ℕ) [NeZero n]
    (lamMax : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (K : Fin n) :
    firstOrderNodalViscosity (uniformIntervalMesh hh n) (uniformIntervalMesh hh n) lamMax i •
      (((equilateralAffineEquiv ((uniformIntervalMesh hh n).cell K)).toContinuousAffineEquiv
        ).toContinuousAffineMap.contLinear.comp ((uniformIntervalMesh hh n).cellJacobianAdj K)) =
      ((1 / 2 : ℝ) * h * lamMax i) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  rw [uniformIntervalMesh_jacobian_comp_adj hh n K, smul_smul,
    firstOrderNodalViscosity_uniform1D_laxFriedrichs hh n lamMax i]

open SimplicialP1Mesh in
/-- Concrete uniform 1D CFL comparison on `uniformIntervalMesh hh n`: `printedCflFormula` equals
`cfl * (β / h)`, `inverseCflTimeStep` equals `cfl * (h / β)`, and they differ whenever `β ≠ h`. -/
theorem printedCflFormula_ne_cfl_mul_h_div_beta {h β cfl : ℝ} (hh : 0 < h) (hβ : 0 < β)
    (hcfl : 0 < cfl) (n : ℕ) [NeZero n] :
    printedCflFormula (uniformIntervalMesh hh n) cfl (fun _ ↦ β) = cfl * (β / h) ∧
    inverseCflTimeStep (uniformIntervalMesh hh n) cfl (fun _ ↦ β) = cfl * (h / β) ∧
    (β ≠ h → printedCflFormula (uniformIntervalMesh hh n) cfl (fun _ ↦ β) ≠ cfl * (h / β)) :=
  printedCflFormula_vs_inverseCflTimeStep (uniformIntervalMesh hh n) hh hβ hcfl
    (uniformIntervalMesh_patchGradIndicator hh n)

end RemarksAndUniform1D

/-! ### 3. Nonlinear Burgers Intended-Domain Witnesses and 2D Obtuse Counterexample -/

section WitnessesAndCounterexample

open SimplicialP1Mesh

private lemma quadraticVec_contDiff_and_deriv {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ 1 (fun q : ℝ ↦ (q ^ 2 / 2) • v) ∧
      deriv (fun q : ℝ ↦ (q ^ 2 / 2) • v) = fun q : ℝ ↦ q • v := by
  refine ⟨((contDiff_id.pow 2).div_const 2).smul contDiff_const, funext fun q ↦ ?_⟩
  have hd : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) • v) (((2 * q ^ (2 - 1)) / 2) • v) q :=
    ((hasDerivAt_pow 2 q).div_const 2).smul_const v
  rw [hd.deriv]; congr 1; ring

/-- Concrete 1D nonlinear Burgers (`f(q) = q² / 2`) witness on `uniformIntervalMesh` (`n = 3`,
`h = 1/2`) with `Q = ![0, 1, 2, 1]` and `τ = 1 / 8 > 0`, establishing both the inverse-CFL
single-step discrete maximum principle and `0 ≤ scalarSchemeIter M fDeriv (1 / 8) n Q i ≤ 2`. -/
theorem uniformIntervalMesh_burgers_dmp_witness :
    let M := uniformIntervalMesh (h := 1 / 2) (by norm_num) 3
    let f : ℝ → EuclideanSpace ℝ (Fin 1) := fun q ↦ WithLp.toLp 2 ![q ^ 2 / 2]
    let fDeriv : ℝ → EuclideanSpace ℝ (Fin 1) := fun q ↦ WithLp.toLp 2 ![q]
    let Q : Fin 4 → ℝ := ![0, 1, 2, 1]
    ContDiff ℝ 1 f ∧ deriv f = fDeriv ∧ 0 < meshFluxSup M (deriv f) Q ∧
      (∀ i : Fin 4,
        0 ≤ (M.patchVerts i).inf' (M.patchVerts_nonempty i) Q ∧
        (M.patchVerts i).inf' (M.patchVerts_nonempty i) Q ≤
          scalarEulerUpdate M (deriv f) (scalarNodalViscosityInclusive M (deriv f) Q) (1 / 8) Q i ∧
        scalarEulerUpdate M (deriv f) (scalarNodalViscosityInclusive M (deriv f) Q) (1 / 8) Q i ≤
          (M.patchVerts i).sup' (M.patchVerts_nonempty i) Q ∧
        (M.patchVerts i).sup' (M.patchVerts_nonempty i) Q ≤ 2) ∧
      ∀ n : ℕ, ∀ i : Fin 4,
        0 ≤ scalarSchemeIter M fDeriv (1 / 8) n Q i ∧
          scalarSchemeIter M fDeriv (1 / 8) n Q i ≤ 2 := by
  intro M f fDeriv Q
  let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
  have hf_eq : f = fun q : ℝ ↦ (q ^ 2 / 2) • e1 := by ext q m; fin_cases m; simp [f, e1]
  have hfDeriv_eq : fDeriv = fun q : ℝ ↦ q • e1 := by ext q m; fin_cases m; simp [fDeriv, e1]
  obtain ⟨hcd, hderiv⟩ := quadraticVec_contDiff_and_deriv e1
  rw [← hf_eq] at hcd hderiv; rw [← hfDeriv_eq] at hderiv
  have hf_cont : Continuous fDeriv := hderiv ▸ hcd.continuous_deriv le_rfl
  have hQ : ∀ j : Fin 4, (0 : ℝ) ≤ Q j ∧ Q j ≤ 2 := fun j ↦ by fin_cases j <;> norm_num [Q]
  have hnorm : ∀ q : ℝ, ‖fDeriv q‖ = |q| := fun q ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [fDeriv, Real.sqrt_sq_eq_abs]
  have hint_sup : intervalFluxSup fDeriv 0 2 ≤ 2 :=
    intervalFluxSup_le_of_forall fDeriv (by norm_num) fun q hq ↦ by
      rw [hnorm, abs_of_nonneg hq.1]; exact hq.2
  have hϰ : globalMaxMeshQuality M = 1 := by
    refine le_antisymm ?_ (one_le_globalMaxMeshQuality M)
    rw [globalMaxMeshQuality_def, Finset.sup'_le_iff]
    exact fun j _ ↦ (uniformIntervalMesh_meshQuality (by norm_num) 3 j).le
  have hG : globalMaxGradNorm M = 2 := by
    refine le_antisymm ?_ ?_
    · rw [globalMaxGradNorm_def, Finset.sup'_le_iff]
      intro j _; rw [uniformIntervalMesh_shapeGradNorm (by norm_num) 3 j]; norm_num
    · have h0 := shapeGradNorm_le_globalMaxGradNorm M (0 : Fin 4)
      rw [uniformIntervalMesh_shapeGradNorm (by norm_num) 3 0] at h0; linarith
  have hcfl_int : (1 / 8 : ℝ) * ((1 + (gnGamma 1 / gnAlpha 1) * globalMaxMeshQuality M) *
      intervalFluxSup fDeriv 0 2 * globalMaxGradNorm M * globalMaxMeshQuality M) ≤ 1 := by
    rw [gnGamma_div_gnAlpha, hϰ, hG]; linarith
  have hpt_mem : (M.cell 2).points 0 ∈ (M.cell 2).closedInterior := by
    rw [← (M.cell 2).convexHull_eq_closedInterior]
    exact subset_convexHull ℝ _ (Set.mem_range_self 0)
  have hmesh_ge2 : 2 ≤ meshFluxSup M fDeriv Q := by
    have heval : M.evalOnCell 2 Q ((M.cell 2).points 0) = 2 := by
      rw [M.evalOnCell_vertex, uniformIntervalMesh_vert]; norm_num [Q]
    have hn := norm_fDeriv_le_cellFluxSup M hf_cont Q 2 hpt_mem
    rw [heval, hnorm, abs_of_nonneg (by norm_num)] at hn
    exact hn.trans (cellFluxSup_le_meshFluxSup M fDeriv Q 2)
  have hmesh_pos : 0 < meshFluxSup M (deriv f) Q := by rw [hderiv]; linarith
  have hcfl_inv : (1 / 8 : ℝ) ≤ ((1 + (gnGamma 1 / gnAlpha 1) * globalMaxMeshQuality M) *
      meshFluxSup M (deriv f) Q * globalMaxGradNorm M * globalMaxMeshQuality M)⁻¹ := by
    rw [hderiv, gnGamma_div_gnAlpha, hϰ, hG,
      le_antisymm ((meshFluxSup_le_intervalFluxSup M hf_cont hQ).trans hint_sup) hmesh_ge2]
    norm_num
  exact ⟨hcd, hderiv, hmesh_pos,
    fun i ↦ scalar_local_discrete_maximum_principle_cfl_inv M hcd Q hQ hmesh_pos (by norm_num)
      hcfl_inv i,
    fun n i ↦ (scalar_iterated_discrete_maximum_principle M hf_cont hQ (by norm_num)
      hcfl_int n i).1⟩

/-- Concrete 2D nonlinear Burgers (`f(q) = (q² / 2, q² / 2)`) witness on `unitSquareTwoTriMesh`
with `Q = ![0, 1, 2, 1]`, proving `∃ τ > 0` such that both global and local discrete maximum
principles hold for all `n : ℕ` and `i : Fin 4`. -/
theorem unitSquareTwoTriMesh_burgers_dmp_witness :
    let M := unitSquareTwoTriMesh
    let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun q ↦ WithLp.toLp 2 ![q ^ 2 / 2, q ^ 2 / 2]
    let fDeriv : ℝ → EuclideanSpace ℝ (Fin 2) := fun q ↦ WithLp.toLp 2 ![q, q]
    let Q : Fin 4 → ℝ := ![0, 1, 2, 1]
    ContDiff ℝ 1 f ∧ deriv f = fDeriv ∧
      ∃ τ : ℝ, 0 < τ ∧ ∀ n : ℕ, ∀ i : Fin 4,
        (0 ≤ scalarSchemeIter M fDeriv τ n Q i ∧ scalarSchemeIter M fDeriv τ n Q i ≤ 2) ∧
        ((M.patchVerts i).inf' (M.patchVerts_nonempty i) (scalarSchemeIter M fDeriv τ n Q) ≤
          scalarSchemeIter M fDeriv τ (n + 1) Q i ∧
         scalarSchemeIter M fDeriv τ (n + 1) Q i ≤
          (M.patchVerts i).sup' (M.patchVerts_nonempty i) (scalarSchemeIter M fDeriv τ n Q)) := by
  intro M f fDeriv Q
  let e2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
  have hf_eq : f = fun q : ℝ ↦ (q ^ 2 / 2) • e2 := by ext q m; fin_cases m <;> simp [f, e2]
  have hfDeriv_eq : fDeriv = fun q : ℝ ↦ q • e2 := by ext q m; fin_cases m <;> simp [fDeriv, e2]
  obtain ⟨hcd, hderiv⟩ := quadraticVec_contDiff_and_deriv e2
  rw [← hf_eq] at hcd hderiv; rw [← hfDeriv_eq] at hderiv
  have hf_cont : Continuous fDeriv := hderiv ▸ hcd.continuous_deriv le_rfl
  have hQ : ∀ j : Fin 4, (0 : ℝ) ≤ Q j ∧ Q j ≤ 2 := fun j ↦ by fin_cases j <;> norm_num [Q]
  let D : ℝ := (1 + (gnGamma 2 / gnAlpha 2) * globalMaxMeshQuality M) *
    intervalFluxSup fDeriv 0 2 * globalMaxGradNorm M * globalMaxMeshQuality M
  have hD_nn : 0 ≤ D := by
    have := gnAlpha_pos 2; have := gnGamma_nonneg 2
    have := globalMaxMeshQuality_nonneg M; have := globalMaxGradNorm_nonneg M
    have := intervalFluxSup_nonneg fDeriv 0 2; positivity
  let τ : ℝ := (D + 1)⁻¹; have hτ_pos : 0 < τ := inv_pos.mpr (by linarith)
  have hcfl : τ * D ≤ 1 := by
    rw [show τ = (D + 1)⁻¹ from rfl, inv_mul_le_iff₀ (by linarith : 0 < D + 1)]; linarith
  exact ⟨hcd, hderiv, τ, hτ_pos, fun n i ↦
    scalar_iterated_discrete_maximum_principle M hf_cont hQ hτ_pos.le hcfl n i⟩

private abbrev M_obt := obtuseSingleTriMesh2D

/-- Genuine 2D obtuse-triangle counterexample on `obtuseSingleTriMesh2D`: for `fDeriv = (0, 1)` and
`Q = ![0, 0, 1]`, at every `τ > 0` (including an explicit `τ > 0` satisfying the exact inverse CFL
bound) strict-exclusion `scalarNodalViscosity` yields `offDiagCoeff ... 0 0 2 < 0` and
`scalarEulerUpdate ... 0 < min_{j ∈ I(S_0)} Q_j`. -/
theorem obtuseSingleTriMesh2D_strict_excl_violates_dmp :
    let M := obtuseSingleTriMesh2D
    let fDeriv : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![(0 : ℝ), 1]
    let Q : Fin 3 → ℝ := ![0, 0, 1]
    (∃ τ : ℝ, 0 < τ ∧
      τ ≤ ((1 + (gnGamma 2 / gnAlpha 2) * globalMaxMeshQuality M) *
        meshFluxSup M fDeriv Q * globalMaxGradNorm M * globalMaxMeshQuality M)⁻¹ ∧
      offDiagCoeff M fDeriv (scalarNodalViscosity M fDeriv Q) τ Q 0 0 2 < 0 ∧
      scalarEulerUpdate M fDeriv (scalarNodalViscosity M fDeriv Q) τ Q 0 <
        (M.patchVerts 0).inf' (M.patchVerts_nonempty 0) Q) ∧
    (∀ τ : ℝ, 0 < τ →
      offDiagCoeff M fDeriv (scalarNodalViscosity M fDeriv Q) τ Q 0 0 2 < 0 ∧
      scalarEulerUpdate M fDeriv (scalarNodalViscosity M fDeriv Q) τ Q 0 <
        (M.patchVerts 0).inf' (M.patchVerts_nonempty 0) Q) := by
  dsimp only
  let fDeriv : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![(0 : ℝ), 1]
  let Q : Fin 3 → ℝ := ![0, 0, 1]
  have hnorm_v : ‖WithLp.toLp 2 ![(0 : ℝ), 1]‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
  have hCm : ∀ v : Fin 3, nodalViscosityConst M_obt v * M_obt.lumpedMass v = 1 / 2 := fun v ↦ by
    have hmin : M_obt.minPatchVol v = 1 / 8 := by rw [minPatchVol_def]; simp
    rw [nodalViscosityConst_eq_inv_gnAlpha, lumpedMass_eq_sum_cellVol_div, hmin, gnAlpha_def]
    simp; norm_num
  have hε0 : scalarNodalViscosity M_obt fDeriv Q 0 = 2 := by
    rw [scalarNodalViscosity_def, hCm 0, patchFluxSup_const, hnorm_v,
      obtuseSingleTriMesh2D_patchGradIndicator_zero]; norm_num
  have hε1 : scalarNodalViscosity M_obt fDeriv Q 1 = 2 := by
    rw [scalarNodalViscosity_def, hCm 1, patchFluxSup_const, hnorm_v,
      obtuseSingleTriMesh2D_patchGradIndicator_one]; norm_num
  have hε2 : scalarNodalViscosity M_obt fDeriv Q 2 = Real.sqrt 5 / 2 := by
    rw [scalarNodalViscosity_def, hCm 2, patchFluxSup_const, hnorm_v,
      obtuseSingleTriMesh2D_patchGradIndicator_two]; ring
  have hconv02 : ∫ x in (M_obt.cell 0).closedInterior,
      ⟪fDeriv (M_obt.evalOnCell 0 Q x), M_obt.cellShapeGrad 0 2⟫ * M_obt.cellShape 0 0 x ∂volume =
      (4 / 3 : ℝ) * M_obt.cellVol 0 := by
    have hinner : ∀ x, ⟪fDeriv (M_obt.evalOnCell 0 Q x), M_obt.cellShapeGrad 0 2⟫ = 4 := fun _ ↦ by
      rw [obtuseSingleTriMesh2D_cellShapeGrad_two, PiLp.inner_apply, Fin.sum_univ_two]
      simp [fDeriv]
    simp_rw [hinner]; rw [integral_const_mul, M_obt.setIntegral_cellShape_eq_cellVol_div (by simp)]
    norm_num
  have hvisc02 : ∫ x in (M_obt.cell 0).closedInterior,
        M_obt.evalOnCell 0 (scalarNodalViscosity M_obt fDeriv Q) x *
          ⟪M_obt.cellJacobianAdj 0 (M_obt.cellShapeGrad 0 2),
            M_obt.cellJacobianAdj 0 (M_obt.cellShapeGrad 0 0)⟫ ∂volume =
      -((8 + Real.sqrt 5) / 9) * M_obt.cellVol 0 := by
    rw [M_obt.setIntegral_visc_inner_cellShapeGrad 0 (scalarNodalViscosity M_obt fDeriv Q) 0 2,
      M_obt.setIntegral_cellJacobianAdj_shapeGrad (by simp) (by simp),
      obtuseSingleTriMesh2D_cellVerts, Fin.sum_univ_three, hε0, hε1, hε2, gnAlpha_def]
    simp only [Fin.reduceEq, ↓reduceIte]; ring
  have hsqrt5_lt4 : Real.sqrt 5 < 4 := by
    have hsq : Real.sqrt 5 ^ 2 < 4 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  have hall : ∀ τ : ℝ, 0 < τ →
      offDiagCoeff M_obt fDeriv (scalarNodalViscosity M_obt fDeriv Q) τ Q 0 0 2 < 0 ∧
      scalarEulerUpdate M_obt fDeriv (scalarNodalViscosity M_obt fDeriv Q) τ Q 0 <
        (M_obt.patchVerts 0).inf' (M_obt.patchVerts_nonempty 0) Q := fun τ hτ ↦ by
    have hoff_neg :
        offDiagCoeff M_obt fDeriv (scalarNodalViscosity M_obt fDeriv Q) τ Q 0 0 2 < 0 := by
      rw [offDiagCoeff_def, hconv02, hvisc02]; have := M_obt.cellVol_pos' 0
      exact mul_neg_of_pos_of_neg (div_pos hτ (M_obt.lumpedMass_pos 0)) (by nlinarith)
    have hupd_eq : scalarEulerUpdate M_obt fDeriv (scalarNodalViscosity M_obt fDeriv Q) τ Q 0 =
        offDiagCoeff M_obt fDeriv (scalarNodalViscosity M_obt fDeriv Q) τ Q 0 0 2 := by
      rw [scalarEulerUpdate_eq_linear_comb M_obt continuous_const,
        obtuseSingleTriMesh2D_patchCells, Finset.sum_singleton]
      have herase : (M_obt.cellVerts 0).erase 0 = {1, 2} := by ext v; fin_cases v <;> simp
      rw [herase, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
      change _ * 0 + (_ * 0 + _ * 1) = _; ring
    have hinf_zero : (M_obt.patchVerts 0).inf' (M_obt.patchVerts_nonempty 0) Q = 0 :=
      le_antisymm ((Finset.inf'_le Q (M_obt.mem_patchVerts_self 0)).trans_eq rfl)
        ((Finset.le_inf'_iff _ _).mpr fun j _ ↦ by fin_cases j <;> norm_num [Q])
    exact ⟨hoff_neg, by rw [hupd_eq, hinf_zero]; exact hoff_neg⟩
  let τ₀ : ℝ := ((1 + (gnGamma 2 / gnAlpha 2) * globalMaxMeshQuality M_obt) *
    meshFluxSup M_obt fDeriv Q * globalMaxGradNorm M_obt * globalMaxMeshQuality M_obt)⁻¹
  have hτ₀_pos : 0 < τ₀ := by
    dsimp only [τ₀]; rw [meshFluxSup_const, hnorm_v]
    have := gnAlpha_pos 2; have := gnGamma_nonneg 2
    have := globalMaxMeshQuality_pos M_obt; have := globalMaxGradNorm_pos M_obt; positivity
  exact ⟨⟨τ₀, hτ₀_pos, le_rfl, hall τ₀ hτ₀_pos⟩, hall⟩

end WitnessesAndCounterexample

end

end Papers.arxiv_2404_09311
