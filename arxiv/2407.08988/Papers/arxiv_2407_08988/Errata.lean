module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hongbin Chen, Changtao Sheng, and Li-Lian Wang,
"FEM on nonuniform meshes for nonlocal Laplacian: Semi-analytic Implementation in One Dimension",
arXiv:2407.08988 (v1), https://arxiv.org/abs/2407.08988. Original paper copyright (c) 2024 the
author(s), licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2407_08988/README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Papers.arxiv_2407_08988.Benchmarks
public import Papers.arxiv_2407_08988.LimitingKernels
public import Papers.arxiv_2407_08988.MeshRatios
public import Papers.arxiv_2407_08988.UniformToeplitz

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Verified Statement Discrepancies, Counterexamples, and Sharp Repairs (`arXiv:2407.08988v1`)

Machine-checked counterexamples on canonical real-analysis and finite-element carriers, paired with
verified sharp repairs under standard Lean axioms, for seven compiled-source statement
discrepancies, missing normalization factors, sign/scaling conventions, and domain-collar
conventions in Hongbin Chen, Changtao Sheng, and Li-Lian Wang, *FEM on nonuniform meshes for
nonlocal Laplacian: Semi-analytic Implementation in One Dimension* (`arXiv:2407.08988v1`).

## Main declarations

* `nonlocalStiffnessΩ_ne_nonlocalStiffnessℝ_witness`
* `infFracCoeff_denom_zero_and_blowup_at_one`, `infStiffnessMatrix_one_witness`
* `smallHorizon_missing_boundaryJumpCorrection_uniformKnots`,
  `nonuniformIEntry_missing_one_twelfth_witness`,
  `smallHorizon_last_meshStep_omitted_counterexample`
* `uniformKernelI_missing_one_twelfth_witness`
* `nonlocalLaplacian_localLimitExactSol_neg_two_scaling`,
  `nonlocalLaplacian_localLimitExactSol_zero_of_lt_two`,
  `nonlocalLaplacian_boxKernel_localLimitExactSol`
* `spectralCond_uniformKnots_unscaled_bound_counterexample`,
  `meshStepRatio_geometricMesh_missing_exponent_witness`
* `helmholtz_full_interval_zero_inconsistent`, `helmholtz_collar_zero_nontrivial_witness`

## Source correspondence

`arxiv-version-CSW2024.tex` (`arXiv:2407.08988v1`):
1. Bounded-domain `\label{Sjkform}` (line 236) vs full-line Fourier `\label{AuvM}` (lines 286–287).
2. Fractional-limit prefactor singularity at `α = 1` in `\label{HY2.3}` (lines 432–434).
3. Small-horizon expansion discrepancies in `\label{fracker0}` (line 467), `\label{limting0}`
   (line 486), `\label{Ijks1}` (lines 498–506), and `\label{Sjk2}` (line 534).
4. Omitted `1 / 12` factor in `\label{Iptaucomp}`, `\label{Ipge2}`
   (lines 724–752).
5. Factor `-2` sign/scaling convention between `\label{NonLOper}` (line 146) and
   `\label{VariationalF}` / `\label{examp4-2}` (lines 225, 1931–1946).
6. Conditioning prefactor constant in `\label{cond}` (line 1276) / `\label{cond1}` (line 1281) and
   omitted exponent `α - 1` after `\label{GeometricM3}` (line 1316).
7. Full-interval vanishing `[-L - δ, L + δ]` vs exterior collar `[-L - δ, -L] ∪ [L, L + δ]` in
   `\label{Helm}` (line 2082).
-/

public section

noncomputable section

open MeasureTheory Set Matrix Filter
open scoped BigOperators Topology

namespace Papers.arxiv_2407_08988

/-! ### 1. Bounded-Domain `\label{Sjkform}` vs Full-Line Fourier `\label{AuvM}` -/

private lemma strictSubdiv_three {a m b : ℝ} (ham : a < m) (hmb : m < b) :
    Order.IsStrictIntervalSubdivision ![a, m, b] a b := by
  refine Order.isStrictIntervalSubdivision_iff.mpr ⟨fun i j hij ↦ ?_, rfl, rfl⟩
  fin_cases i <;> fin_cases j <;> simp_all; linarith

private lemma meshMinStep_three {a m b : ℝ} :
    meshMinStep ![a, m, b] = min (m - a) (b - m) := by
  refine le_antisymm ?_ ?_
  · exact le_min (meshMinStep_le ![a, m, b] 0) (meshMinStep_le ![a, m, b] 1)
  · rw [meshMinStep_def]
    refine Finset.le_inf' _ _ fun j _ ↦ ?_
    fin_cases j
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- Concrete `N = 1` mesh `y = ![0, 1 / 2, 1]` with horizon `δ = 1 / 2` and kernel
`smallHorizonFracKernel (1 / 2) 1` showing that the bounded-domain stiffness matrix
`nonlocalStiffnessΩ` differs from the full-line stiffness matrix
`nonlocalStiffnessℝ`, whereas `nonlocalStiffnessℝ` equals
`fourierStiffnessMatrix`. -/
theorem nonlocalStiffnessΩ_ne_nonlocalStiffnessℝ_witness :
    let y : Fin 3 → ℝ := ![(0 : ℝ), 1 / 2, 1]
    let ρ : ℝ → ℝ := smallHorizonFracKernel (1 / 2) 1
    Order.IsStrictIntervalSubdivision y 0 1 ∧
      meshMinStep y = 1 / 2 ∧
      nonlocalStiffnessΩ 0 1 (1 / 2) ρ y 0 0 = 8 / 3 ∧
      nonlocalStiffnessℝ (1 / 2) ρ y 0 0 = 3 ∧
      nonlocalStiffnessΩ 0 1 (1 / 2) ρ y ≠ nonlocalStiffnessℝ (1 / 2) ρ y ∧
      nonlocalStiffnessℝ (1 / 2) ρ y = fourierStiffnessMatrix y (1 / 2) ρ := by
  intro y ρ
  have hy : Order.IsStrictIntervalSubdivision y 0 1 :=
    strictSubdiv_three (by norm_num) (by norm_num)
  have hmin : meshMinStep y = 1 / 2 := by
    rw [meshMinStep_three]; norm_num
  have hδ₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hδ : (1 / 2 : ℝ) ≤ meshMinStep y := by rw [hmin]
  have hα : (1 : ℝ) < 2 := one_lt_two
  have hS0 : localStiffnessMatrix y 0 0 = 4 := by
    rw [localStiffnessMatrix_eq_tridiag hy.strictMono]
    simp only [↓reduceIte]
    norm_num [y, meshStep_apply]
  have hS0_sq : (localStiffnessMatrix y ^ 2) 0 0 = 16 := by
    rw [pow_two, Matrix.mul_apply, Fin.sum_univ_one, hS0]; norm_num
  have hB : boundaryJumpCorrection y 0 0 = 8 := by
    norm_num [y, boundaryJumpCorrection_apply, meshStep_apply]
  have hΩ : nonlocalStiffnessΩ 0 1 (1 / 2) ρ y 0 0 = 8 / 3 := by
    rw [nonlocalStiffnessΩ_smallHorizonFracKernel hy hδ₀ hδ hα]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      smallHorizonC_apply, hS0, hS0_sq, hB]
    norm_num
  have hℝ : nonlocalStiffnessℝ (1 / 2) ρ y 0 0 = 3 := by
    rw [nonlocalStiffnessℝ_smallHorizonFracKernel hy.strictMono hδ₀ hδ hα]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      smallHorizonC_apply, hS0, hS0_sq, hB]
    norm_num
  refine ⟨hy, hmin, hΩ, hℝ, fun heq ↦ ?_,
    nonlocalStiffnessℝ_eq_fourierStiffnessMatrix hδ₀.le
      (intervalIntegrable_sq_mul_smallHorizonFracKernel hδ₀ hα) hy.strictMono⟩
  have h00 := congrFun (congrFun heq 0) 0
  linarith

/-! ### 2. Fractional-Limit Prefactor Singularity at `α = 1` in `\label{HY2.3}` -/

/-- At `α = 1 ∈ (0, 2)`, the printed prefactor denominator `2 * Γ(4 - α) * cos(α * π / 2)` in
`\label{HY2.3}` vanishes and `|(2 * Γ(4 - α) * cos(α * π / 2))⁻¹| → +∞` along the punctured
neighborhood filter `𝓝[≠] 1`. -/
theorem infFracCoeff_denom_zero_and_blowup_at_one :
    (1 : ℝ) ∈ Set.Ioo (0 : ℝ) 2 ∧
      2 * Real.Gamma (4 - 1) * Real.cos (1 * Real.pi / 2) = 0 ∧
      Tendsto (fun α : ℝ ↦ |(2 * Real.Gamma (4 - α) * Real.cos (α * Real.pi / 2))⁻¹|)
        (𝓝[≠] 1) atTop := by
  let d : ℝ → ℝ := fun α ↦ 2 * Real.Gamma (4 - α) * Real.cos (α * Real.pi / 2)
  have hd1 : d 1 = 0 := by simp [d, Real.cos_pi_div_two]
  have hd_cont : ContinuousAt d 1 := by
    have hG : ContinuousAt (fun α : ℝ ↦ Real.Gamma (4 - α)) 1 :=
      (Real.differentiableAt_Gamma fun m ↦
        by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.comp
        (continuous_const.sub continuous_id).continuousAt
    have hC : ContinuousAt (fun α : ℝ ↦ Real.cos (α * Real.pi / 2)) 1 := by fun_prop
    exact (continuousAt_const.mul hG).mul hC
  have hd_pos : ∀ᶠ α in 𝓝[≠] (1 : ℝ), 0 < |d α| := by
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds zero_lt_one one_lt_two),
      self_mem_nhdsWithin] with α hα hne
    rw [abs_pos]
    have hG_pos : 0 < Real.Gamma (4 - α) := Real.Gamma_pos_of_pos (by linarith [hα.2])
    have hcos_ne : Real.cos (α * Real.pi / 2) ≠ 0 := by
      rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hne) with hlt | hgt
      · exact (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hα.1],
          by nlinarith [Real.pi_pos, hlt]⟩).ne'
      · have hsub : Real.cos (α * Real.pi / 2) = -Real.cos (Real.pi - α * Real.pi / 2) := by
          rw [Real.cos_pi_sub, neg_neg]
        rw [hsub, neg_ne_zero]
        exact (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hα.2],
          by nlinarith [Real.pi_pos, hgt]⟩).ne'
    exact mul_ne_zero (mul_ne_zero two_ne_zero hG_pos.ne') hcos_ne
  have htend0 : Tendsto (fun α ↦ |d α|) (𝓝[≠] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [hd1] using tendsto_nhdsWithin_of_tendsto_nhds hd_cont.tendsto.abs, hd_pos⟩
  refine ⟨⟨zero_lt_one, one_lt_two⟩, hd1, ?_⟩
  exact (tendsto_inv_nhdsGT_zero.comp htend0).congr fun α ↦ (abs_inv (d α)).symm

/-- On the symmetric subdivision `y = ![-1, 0, 1]` of `[-1, 1]`, the repaired `α = 1` fractional
limit matrix entry `infStiffnessMatrix y 1 0 0` (`\label{HY2.3}` with prefactor `1 / (2 * π)`)
equals `(4 * log 2) / π > 0` and is the genuine `δ → +∞` limit of `nonlocalStiffnessℝ`. -/
theorem infStiffnessMatrix_one_witness :
    let y : Fin 3 → ℝ := ![(-1 : ℝ), 0, 1]
    Order.IsStrictIntervalSubdivision y (-1) 1 ∧
      infStiffnessMatrix y 1 0 0 = (4 * Real.log 2) / Real.pi ∧
      0 < infStiffnessMatrix y 1 0 0 ∧
      Tendsto (fun δ : ℝ ↦ nonlocalStiffnessℝ δ (truncFracKernel δ 1) y) atTop
        (𝓝 (infStiffnessMatrix y 1)) := by
  intro y
  have hy : Order.IsStrictIntervalSubdivision y (-1) 1 :=
    strictSubdiv_three (by norm_num) (by norm_num)
  have hval : infStiffnessMatrix y 1 0 0 = (4 * Real.log 2) / Real.pi := by
    rw [infStiffnessMatrix_apply, infFracCoeff_one]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_three,
      secondDiffStencil_zero, secondDiffStencil_one, secondDiffStencil_two,
      nodeDistMatrix_apply, nodeDist_apply, hatStencilNode_zero, hatStencilNode_one,
      hatStencilNode_two, infFracKernelEntry_one, meshStep_apply]
    norm_num [y]
    ring
  refine ⟨hy, hval, ?_,
    tendsto_nonlocalStiffnessℝ_truncFracKernel_atTop hy.strictMono zero_lt_one one_lt_two⟩
  rw [hval]
  exact div_pos (mul_pos (by norm_num) (Real.log_pos one_lt_two)) Real.pi_pos

/-! ### 3. Small-Horizon Expansion Discrepancies (`\label{fracker0}`–`\label{Sjk2}`) -/

/-- On the `N = 4` uniform mesh `y = FreeKnotSpline.uniformKnots 0 1 4` with `δ = 1 / 5 =
meshMinStep y` and `α = 1`, both `nonlocalStiffnessℝ` and `nonlocalStiffnessΩ` differ from the
uncorrected matrix `S₀ - (c_α * δ) • S₀ ^ 2` by their nonzero
boundary-jump correction multiples `-(c_α * δ) • B` and `-2 * (c_α * δ) • B`. -/
theorem smallHorizon_missing_boundaryJumpCorrection_uniformKnots :
    let y := FreeKnotSpline.uniformKnots 0 1 4
    let ρ := smallHorizonFracKernel (1 / 5) 1
    Order.IsStrictIntervalSubdivision y 0 1 ∧
      meshMinStep y = 1 / 5 ∧
      nonlocalStiffnessℝ (1 / 5) ρ y ≠
        localStiffnessMatrix y - (smallHorizonC 1 * (1 / 5)) • (localStiffnessMatrix y ^ 2) ∧
      nonlocalStiffnessΩ 0 1 (1 / 5) ρ y ≠
        localStiffnessMatrix y - (smallHorizonC 1 * (1 / 5)) • (localStiffnessMatrix y ^ 2) ∧
      nonlocalStiffnessℝ (1 / 5) ρ y =
        localStiffnessMatrix y -
          (smallHorizonC 1 * (1 / 5)) •
            (localStiffnessMatrix y ^ 2 + boundaryJumpCorrection y) ∧
      nonlocalStiffnessΩ 0 1 (1 / 5) ρ y =
        localStiffnessMatrix y -
          (smallHorizonC 1 * (1 / 5)) •
            (localStiffnessMatrix y ^ 2 + (2 : ℝ) • boundaryJumpCorrection y) := by
  intro y ρ
  have hy_mono : StrictMono y := FreeKnotSpline.strictMono_uniformKnots zero_lt_one 4
  have hy : Order.IsStrictIntervalSubdivision y 0 1 :=
    Order.isStrictIntervalSubdivision_iff.mpr
      ⟨hy_mono, FreeKnotSpline.uniformKnots_zero 0 1 4, FreeKnotSpline.uniformKnots_last 0 1 4⟩
  have hmin : meshMinStep y = 1 / 5 := by
    rw [meshMinStep_uniformKnots]; norm_num
  have hδ₀ : (0 : ℝ) < 1 / 5 := by norm_num
  have hδ : (1 / 5 : ℝ) ≤ meshMinStep y := by rw [hmin]
  have hα : (1 : ℝ) < 2 := one_lt_two
  have hℝ := nonlocalStiffnessℝ_smallHorizonFracKernel hy_mono hδ₀ hδ hα
  have hΩ := nonlocalStiffnessΩ_smallHorizonFracKernel hy hδ₀ hδ hα
  have hB00 : boundaryJumpCorrection y 0 0 = 25 := by
    rw [boundaryJumpCorrection_apply, meshStep_uniformKnots]
    norm_num
  refine ⟨hy, hmin, fun heq ↦ ?_, fun heq ↦ ?_, hℝ, hΩ⟩
  · have h00 := congrFun (congrFun (hℝ.symm.trans heq) 0) 0
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      smallHorizonC_apply, hB00] at h00
    linarith
  · have h00 := congrFun (congrFun (hΩ.symm.trans heq) 0) 0
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      smallHorizonC_apply, hB00] at h00
    linarith

/-- On `y = ![0, 1, 2]` (`h₁ = h₂ = 1`) at `s = 1 / 2 ∈ [0, meshMinStep y]`, the diagonal entry
`nonuniformIEntry y 0 0 (1 / 2)` equals `3 / 8`, whereas the unscaled formula in `\label{Ijks1}`
without the `1 / 12` factor evaluates to `9 / 2 ≠ 3 / 8` and matches after multiplying by
`1 / 12`. -/
theorem nonuniformIEntry_missing_one_twelfth_witness :
    let y : Fin 3 → ℝ := ![(0 : ℝ), 1, 2]
    Order.IsStrictIntervalSubdivision y 0 2 ∧
      (1 / 2 : ℝ) ∈ Set.Icc 0 (meshMinStep y) ∧
      nonuniformIEntry y 0 0 (1 / 2) = 3 / 8 ∧
      -2 * ((meshStep y 0)⁻¹ ^ 2 + ((meshStep y 0)⁻¹ + (meshStep y 1)⁻¹) ^ 2 +
          (meshStep y 1)⁻¹ ^ 2) * (1 / 2) ^ 3 +
        12 * ((meshStep y 0)⁻¹ + (meshStep y 1)⁻¹) * (1 / 2) ^ 2 = 9 / 2 ∧
      nonuniformIEntry y 0 0 (1 / 2) ≠
        -2 * ((meshStep y 0)⁻¹ ^ 2 + ((meshStep y 0)⁻¹ + (meshStep y 1)⁻¹) ^ 2 +
            (meshStep y 1)⁻¹ ^ 2) * (1 / 2) ^ 3 +
          12 * ((meshStep y 0)⁻¹ + (meshStep y 1)⁻¹) * (1 / 2) ^ 2 ∧
      (1 / 12 : ℝ) *
        (-2 * ((meshStep y 0)⁻¹ ^ 2 + ((meshStep y 0)⁻¹ + (meshStep y 1)⁻¹) ^ 2 +
            (meshStep y 1)⁻¹ ^ 2) * (1 / 2) ^ 3 +
          12 * ((meshStep y 0)⁻¹ + (meshStep y 1)⁻¹) * (1 / 2) ^ 2) =
        nonuniformIEntry y 0 0 (1 / 2) := by
  intro y
  have hy : Order.IsStrictIntervalSubdivision y 0 2 :=
    strictSubdiv_three zero_lt_one one_lt_two
  have hmin : meshMinStep y = 1 := by
    rw [meshMinStep_three]; norm_num
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc 0 (meshMinStep y) := by
    rw [hmin]; constructor <;> norm_num
  have hI : nonuniformIEntry y 0 0 (1 / 2) = 3 / 8 := by
    rw [nonuniformIEntry_fiveDiag_of_le_meshMinStep hy.strictMono 0 0 hmem.1 hmem.2]
    simp only [↓reduceIte]
    norm_num [y, meshStep_apply]
  have hunscaled : -2 * ((meshStep y 0)⁻¹ ^ 2 + ((meshStep y 0)⁻¹ + (meshStep y 1)⁻¹) ^ 2 +
      (meshStep y 1)⁻¹ ^ 2) * (1 / 2) ^ 3 +
      12 * ((meshStep y 0)⁻¹ + (meshStep y 1)⁻¹) * (1 / 2) ^ 2 = 9 / 2 := by
    norm_num [y, meshStep_apply]
  refine ⟨hy, hmem, hI, hunscaled, ?_, ?_⟩ <;> rw [hI, hunscaled] <;> norm_num

private lemma nonuniformIEntry_zero_two_three_diff {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ 3 / 2) :
    let y : Fin 3 → ℝ := ![(0 : ℝ), 2, 3]
    nonuniformIEntry y 0 0 s -
      (localStiffnessMatrix y 0 0 * s ^ 2 -
        (1 / 6 : ℝ) * (localStiffnessMatrix y ^ 2 + boundaryJumpCorrection y) 0 0 * s ^ 3) =
      (1 / 2 : ℝ) * (s - 1) ^ 3 := by
  intro y
  have hy : StrictMono y := (strictSubdiv_three (by norm_num) (by norm_num)).strictMono
  have hS0 : localStiffnessMatrix y 0 0 = 3 / 2 := by
    rw [localStiffnessMatrix_eq_tridiag hy]
    simp only [↓reduceIte]; norm_num [y, meshStep_apply]
  have hS0_sq : (localStiffnessMatrix y ^ 2) 0 0 = 9 / 4 := by
    rw [pow_two, Matrix.mul_apply, Fin.sum_univ_one, hS0]; norm_num
  have hB : boundaryJumpCorrection y 0 0 = 5 / 4 := by
    norm_num [y, boundaryJumpCorrection_apply, meshStep_apply]
  rw [nonuniformIEntry_eq_sum, Matrix.add_apply, hS0, hS0_sq, hB]
  simp only [Fin.sum_univ_three, secondDiffStencil_zero, secondDiffStencil_one,
    secondDiffStencil_two, nodeDistMatrix_apply, nodeDist_apply, hatStencilNode_zero,
    hatStencilNode_one, hatStencilNode_two, cubicStencilKernel_apply, meshStep_apply]
  norm_num [y]
  have ha0 : |s| = s := abs_of_nonneg (by linarith)
  have ha1p : |2 + s| = 2 + s := abs_of_nonneg (by linarith)
  have ha1m : |2 - s| = 2 - s := abs_of_nonneg (by linarith)
  have ha2p : |3 + s| = 3 + s := abs_of_nonneg (by linarith)
  have ha2m : |3 - s| = 3 - s := abs_of_nonneg (by linarith)
  have ha4p : |1 + s| = 1 + s := abs_of_nonneg (by linarith)
  have ha4m : |1 - s| = s - 1 := by rw [abs_of_nonpos (by linarith)]; ring
  rw [ha0, ha1p, ha1m, ha2p, ha2m, ha4p, ha4m]
  ring

/-- On `y = ![0, 2, 3]` (`N = 1`, `h₁ = 2`, `h₂ = 1`), choosing `δ = 3 / 2` satisfies the truncated
condition `∀ j : Fin 1, δ ≤ h_j` printed in `\label{fracker0}` (`3 / 2 ≤ 2`) while violating
`δ ≤ meshMinStep y = 1`, and the small-horizon formula `S₀ - (c_α * δ) • (S₀ ^ 2 + B)` strictly
underestimates `nonlocalStiffnessℝ (3 / 2) (smallHorizonFracKernel (3 / 2) 1) y` at `(0, 0)`. -/
theorem smallHorizon_last_meshStep_omitted_counterexample :
    let y : Fin 3 → ℝ := ![(0 : ℝ), 2, 3]
    let ρ : ℝ → ℝ := smallHorizonFracKernel (3 / 2) 1
    Order.IsStrictIntervalSubdivision y 0 3 ∧
      (∀ j : Fin 1, (3 / 2 : ℝ) ≤ meshStep y j.castSucc) ∧
      ¬ (3 / 2 : ℝ) ≤ meshMinStep y ∧
      (localStiffnessMatrix y -
          (smallHorizonC 1 * (3 / 2)) •
            (localStiffnessMatrix y ^ 2 + boundaryJumpCorrection y)) 0 0 <
        nonlocalStiffnessℝ (3 / 2) ρ y 0 0 ∧
      nonlocalStiffnessℝ (3 / 2) ρ y ≠
        localStiffnessMatrix y -
          (smallHorizonC 1 * (3 / 2)) •
            (localStiffnessMatrix y ^ 2 + boundaryJumpCorrection y) := by
  intro y ρ
  have hy : Order.IsStrictIntervalSubdivision y 0 3 :=
    strictSubdiv_three (by norm_num) (by norm_num)
  have hmin : meshMinStep y = 1 := by
    rw [meshMinStep_three]; norm_num
  have hj : ∀ j : Fin 1, (3 / 2 : ℝ) ≤ meshStep y j.castSucc := fun j ↦ by
    fin_cases j; norm_num [y, meshStep_apply]
  have hnot_min : ¬ (3 / 2 : ℝ) ≤ meshMinStep y := by rw [hmin]; norm_num
  have hδ₀ : (0 : ℝ) < 3 / 2 := by norm_num
  have hα : (1 : ℝ) < 2 := one_lt_two
  let P : ℝ → ℝ := fun s ↦ localStiffnessMatrix y 0 0 * s ^ 2 -
    (1 / 6 : ℝ) * (localStiffnessMatrix y ^ 2 + boundaryJumpCorrection y) 0 0 * s ^ 3
  have hρ_int2 := intervalIntegrable_sq_mul_smallHorizonFracKernel hδ₀ hα
  have hc3 : ∀ s ∈ uIoc (0 : ℝ) (3 / 2), s ^ 3 * ρ s = (2 / 3 : ℝ) * s := fun s hs ↦ by
    rw [uIoc_of_le hδ₀.le] at hs
    dsimp only [ρ]
    rw [smallHorizonFracKernel_apply]
    norm_num
    have hs_ne : s ≠ 0 := hs.1.ne'
    field_simp [hs_ne]
  have hρ_int3 : IntervalIntegrable (fun s : ℝ ↦ s ^ 3 * ρ s) volume 0 (3 / 2) :=
    ((continuous_id.const_mul (2 / 3 : ℝ)).intervalIntegrable 0 (3 / 2)).congr_ae
      (ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ (hc3 s hs).symm)
  have hint_s3 : ∫ s in (0 : ℝ)..(3 / 2), s ^ 3 * ρ s = 3 / 4 := by
    rw [intervalIntegral.integral_congr_ae (.of_forall hc3), intervalIntegral.integral_const_mul,
      integral_id]
    norm_num
  have hP_int : IntervalIntegrable (fun s ↦ P s * ρ s) volume 0 (3 / 2) := by
    have heq : (fun s ↦ P s * ρ s) = fun s ↦ localStiffnessMatrix y 0 0 * (s ^ 2 * ρ s) -
        ((1 / 6 : ℝ) * (localStiffnessMatrix y ^ 2 + boundaryJumpCorrection y) 0 0) *
          (s ^ 3 * ρ s) := by ext s; dsimp [P]; ring
    rw [heq]; exact (hρ_int2.const_mul _).sub (hρ_int3.const_mul _)
  have hP_eval : ∫ s in (0 : ℝ)..(3 / 2), P s * ρ s =
      (localStiffnessMatrix y - (smallHorizonC 1 * (3 / 2)) •
        (localStiffnessMatrix y ^ 2 + boundaryJumpCorrection y)) 0 0 := by
    have heq : (fun s ↦ P s * ρ s) = fun s ↦ localStiffnessMatrix y 0 0 * (s ^ 2 * ρ s) -
        ((1 / 6 : ℝ) * (localStiffnessMatrix y ^ 2 + boundaryJumpCorrection y) 0 0) *
          (s ^ 3 * ρ s) := by ext s; dsimp [P]; ring
    rw [heq, intervalIntegral.integral_sub (hρ_int2.const_mul _) (hρ_int3.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_sq_mul_smallHorizonFracKernel hδ₀ hα, hint_s3]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, smallHorizonC_apply]
    ring
  have hρ_contOn : ContinuousOn ρ (Set.Icc 1 (3 / 2)) := by
    rw [show ρ = fun s ↦ ((2 - 1) / (3 / 2 : ℝ) ^ (2 - (1 : ℝ))) / s ^ (1 + (1 : ℝ)) from
      funext (smallHorizonFracKernel_apply (3 / 2) 1)]
    exact continuousOn_const.div
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num))
      fun x hx ↦ (Real.rpow_pos_of_pos (by linarith [hx.1]) _).ne'
  have hI_int : IntervalIntegrable (fun s ↦ nonuniformIEntry y 0 0 s * ρ s) volume 0 (3 / 2) := by
    have hsplit : Set.uIcc (0 : ℝ) 1 ⊆ Set.uIcc 0 (3 / 2) :=
      Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hδ₀.le]; constructor <;> norm_num)
    have h01 : IntervalIntegrable (fun s ↦ nonuniformIEntry y 0 0 s * ρ s) volume 0 1 := by
      refine (hP_int.mono_set hsplit).congr ?_
      intro s hs; rw [Set.uIoc_of_le zero_le_one] at hs
      dsimp only [P]
      rw [nonuniformIEntry_of_le_meshMinStep hy.strictMono 0 0 hs.1.le (by rw [hmin]; exact hs.2)]
    have h12 : IntervalIntegrable (fun s ↦ nonuniformIEntry y 0 0 s * ρ s) volume 1 (3 / 2) := by
      have hc : ContinuousOn (fun s ↦ nonuniformIEntry y 0 0 s * ρ s) (Set.uIcc 1 (3 / 2)) := by
        rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3 / 2)]
        have hI_cont : Continuous (fun s ↦ nonuniformIEntry y 0 0 s) := by
          simp_rw [nonuniformIEntry_eq_sum, cubicStencilKernel_apply]; fun_prop
        exact hI_cont.continuousOn.mul hρ_contOn
      exact hc.intervalIntegrable
    exact h01.trans h12
  have hdiff_pos : 0 < nonlocalStiffnessℝ (3 / 2) ρ y 0 0 -
      (localStiffnessMatrix y - (smallHorizonC 1 * (3 / 2)) •
        (localStiffnessMatrix y ^ 2 + boundaryJumpCorrection y)) 0 0 := by
    rw [nonlocalStiffnessℝ_eq_fourierStiffnessMatrix hδ₀.le hρ_int2 hy.strictMono,
      fourierStiffnessMatrix_apply, ← hP_eval,
      ← intervalIntegral.integral_sub hI_int hP_int]
    have hsub_int : IntervalIntegrable (fun s ↦ nonuniformIEntry y 0 0 s * ρ s - P s * ρ s)
        volume 0 (3 / 2) := hI_int.sub hP_int
    have hm1 : (1 : ℝ) ∈ Set.uIcc 0 (3 / 2) := by
      rw [Set.uIcc_of_le hδ₀.le]; constructor <;> norm_num
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hsub_int.mono_set (Set.uIcc_subset_uIcc_left hm1))
      (hsub_int.mono_set (Set.uIcc_subset_uIcc_right hm1))]
    have hz : ∫ s in (0 : ℝ)..1, (nonuniformIEntry y 0 0 s * ρ s - P s * ρ s) = 0 := by
      refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans intervalIntegral.integral_zero
      rw [Set.uIcc_of_le zero_le_one] at hs
      dsimp only [P]
      rw [nonuniformIEntry_of_le_meshMinStep hy.strictMono 0 0 hs.1 (by rw [hmin]; exact hs.2),
        sub_self]
    rw [hz, zero_add]
    let g : ℝ → ℝ := fun s ↦ ((1 / 2 : ℝ) * (s - 1) ^ 3) * ρ s
    have hcongr : ∫ s in (1 : ℝ)..(3 / 2), (nonuniformIEntry y 0 0 s * ρ s - P s * ρ s) =
        ∫ s in (1 : ℝ)..(3 / 2), g s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3 / 2)] at hs
      have hd := nonuniformIEntry_zero_two_three_diff hs.1 hs.2
      dsimp only [g, P]; linarith [congrArg (· * ρ s) hd]
    rw [hcongr]
    have hg_cont : ContinuousOn g (Set.Icc 1 (3 / 2)) :=
      ((((continuous_id.sub continuous_const).pow 3).const_mul (1 / 2 : ℝ)).continuousOn).mul
        hρ_contOn
    refine intervalIntegral.integral_pos (by norm_num) hg_cont (fun s hs ↦ ?_)
      ⟨3 / 2, ⟨by norm_num, le_rfl⟩, ?_⟩
    · exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith [hs.1]) 3))
        (smallHorizonFracKernel_nonneg hδ₀ hα.le (by linarith [hs.1]))
    · exact mul_pos (by norm_num) (smallHorizonFracKernel_pos hδ₀ hα (by norm_num))
  refine ⟨hy, hj, hnot_min, sub_pos.mp hdiff_pos, fun heq ↦ ?_⟩
  have h00 := congrFun (congrFun heq 0) 0
  linarith

/-! ### 4. Omitted Factor `1 / 12` in Uniform Stencil Formulas -/

/-- At `τ = 1 / 2 ∈ (0, 1)`, the printed piecewise formulas in `\label{Ip=0}`, and
`\label{Ipge2}` (`p = 2`) omit the factor `1 / 12`, yielding `9 / 2`, `-2`, and `-1 / 4` instead
of the true `uniformKernelI` values `3 / 8`, `-1 / 6`, and `-1 / 48`, while multiplying each
printed expression by `1 / 12` recovers `uniformKernelI p (1 / 2)` exactly. -/
theorem uniformKernelI_missing_one_twelfth_witness :
    (uniformKernelI 0 (1 / 2) = 3 / 8 ∧
      12 * (2 - (1 / 2 : ℝ)) * (1 / 2) ^ 2 = 9 / 2 ∧
      uniformKernelI 0 (1 / 2) ≠ 12 * (2 - (1 / 2 : ℝ)) * (1 / 2) ^ 2 ∧
      (1 / 12 : ℝ) * (12 * (2 - (1 / 2 : ℝ)) * (1 / 2) ^ 2) = uniformKernelI 0 (1 / 2)) ∧
    (uniformKernelI 1 (1 / 2) = -(1 / 6) ∧
      -4 * (3 - 2 * (1 / 2 : ℝ)) * (1 / 2) ^ 2 = -2 ∧
      uniformKernelI 1 (1 / 2) ≠ -4 * (3 - 2 * (1 / 2 : ℝ)) * (1 / 2) ^ 2 ∧
      (1 / 12 : ℝ) * (-4 * (3 - 2 * (1 / 2 : ℝ)) * (1 / 2) ^ 2) = uniformKernelI 1 (1 / 2)) ∧
    (uniformKernelI 2 (1 / 2) = -(1 / 48) ∧
      2 * ((2 : ℝ) - 2 - (1 / 2 : ℝ)) ^ 3 = -(1 / 4) ∧
      uniformKernelI 2 (1 / 2) ≠ 2 * ((2 : ℝ) - 2 - (1 / 2 : ℝ)) ^ 3 ∧
      (1 / 12 : ℝ) * (2 * ((2 : ℝ) - 2 - (1 / 2 : ℝ)) ^ 3) = uniformKernelI 2 (1 / 2)) := by
  have h0 : uniformKernelI 0 (1 / 2) = 3 / 8 := by
    rw [uniformKernelI_zero (by norm_num)]; norm_num
  have h1 : uniformKernelI 1 (1 / 2) = -(1 / 6) := by
    rw [uniformKernelI_one (by norm_num)]; norm_num
  have h2 : uniformKernelI 2 (1 / 2) = -(1 / 48) := by
    rw [uniformKernelI_of_two_le (by decide) (by norm_num)]; norm_num
  refine ⟨⟨h0, by norm_num, by rw [h0]; norm_num, by rw [h0]; norm_num⟩,
    ⟨h1, by norm_num, by rw [h1]; norm_num, by rw [h1]; norm_num⟩,
    ⟨h2, by norm_num, by rw [h2]; norm_num, by rw [h2]; norm_num⟩⟩

/-! ### 5. Factor `-2` Sign/Scaling Convention (`\label{NonLOper}` vs `\label{examp4-2}`) -/

private lemma even_sq_mul_kernel_integral {δ : ℝ} (hδ : 0 ≤ δ) (ρ : ℝ → ℝ)
    (hρ_int : IntervalIntegrable (fun s : ℝ ↦ s ^ 2 * ρ s) volume 0 δ) :
    IntervalIntegrable (fun s : ℝ ↦ s ^ 2 * ρ |s|) volume (-δ) δ ∧
      ∫ s in (-δ)..δ, s ^ 2 * ρ |s| = 2 * ∫ s in (0 : ℝ)..δ, s ^ 2 * ρ s := by
  have hR : IntervalIntegrable (fun s : ℝ ↦ s ^ 2 * ρ |s|) volume 0 δ :=
    hρ_int.congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ by
      rw [Set.uIoc_of_le hδ] at hs; dsimp only; rw [abs_of_pos hs.1])
  have hL : IntervalIntegrable (fun s : ℝ ↦ s ^ 2 * ρ |s|) volume (-δ) 0 := by
    simpa only [mul_neg, mul_one, neg_sq, abs_neg, div_neg, div_one, neg_zero] using
      (hR.comp_mul_right (c := (-1 : ℝ))).symm
  have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := δ)
    (fun s : ℝ ↦ s ^ 2 * ρ |s|)
  simp only [neg_zero, neg_sq, abs_neg] at hneg
  have hpos : ∫ s in (0 : ℝ)..δ, s ^ 2 * ρ |s| = ∫ s in (0 : ℝ)..δ, s ^ 2 * ρ s :=
    intervalIntegral.integral_congr_ae (.of_forall fun s hs ↦ by
      rw [Set.uIoc_of_le hδ] at hs; rw [abs_of_pos hs.1])
  exact ⟨hL.trans hR, by linarith [intervalIntegral.integral_add_adjacent_intervals hL hR]⟩

private lemma odd_lin_mul_kernel_integral {δ : ℝ} (hδ : 0 ≤ δ) (ρ : ℝ → ℝ)
    (hρ_int1 : IntervalIntegrable (fun s : ℝ ↦ s * ρ s) volume 0 δ) :
    IntervalIntegrable (fun s : ℝ ↦ s * ρ |s|) volume (-δ) δ ∧
      ∫ s in (-δ)..δ, s * ρ |s| = 0 := by
  have hR : IntervalIntegrable (fun s : ℝ ↦ s * ρ |s|) volume 0 δ :=
    hρ_int1.congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ by
      rw [Set.uIoc_of_le hδ] at hs; dsimp only; rw [abs_of_pos hs.1])
  have hL : IntervalIntegrable (fun s : ℝ ↦ s * ρ |s|) volume (-δ) 0 := by
    simpa only [Pi.neg_apply, mul_neg, mul_one, abs_neg, neg_mul, neg_neg, div_neg, div_one,
      neg_zero] using (hR.neg.comp_mul_right (c := (-1 : ℝ))).symm
  have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := δ)
    (fun s : ℝ ↦ s * ρ |s|)
  simp only [neg_zero, abs_neg, neg_mul, intervalIntegral.integral_neg] at hneg
  exact ⟨hL.trans hR, by linarith [intervalIntegral.integral_add_adjacent_intervals hL hR]⟩

/-- For any `0 < δ`, `α < 1`, and `x ∈ (-1, 1)`, `localLimitExactSol x > 0`, the difference
integrand against `smallHorizonFracKernel δ α` is genuinely Bochner integrable on `[-δ, δ]`, and
`nonlocalLaplacian` evaluates to `-1` (`≠ 2`), whereas
`-2 * nonlocalLaplacian` equals `-u''(x) = 2`. -/
theorem nonlocalLaplacian_localLimitExactSol_neg_two_scaling {δ α x : ℝ} (hδ : 0 < δ)
    (hα : α < 1) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < localLimitExactSol x ∧
      IntervalIntegrable
        (fun s : ℝ ↦
          (localLimitExactSol (x + s) - localLimitExactSol x) * smallHorizonFracKernel δ α |s|)
        volume (-δ) δ ∧
      nonlocalLaplacian δ (smallHorizonFracKernel δ α) localLimitExactSol x = -1 ∧
      -2 * nonlocalLaplacian δ (smallHorizonFracKernel δ α) localLimitExactSol x = 2 ∧
      -deriv (deriv localLimitExactSol) x = 2 := by
  have hpos : 0 < localLimitExactSol x := by
    rw [localLimitExactSol_apply]; nlinarith [hx.1, hx.2]
  have hα2 : α < 2 := by linarith
  have h1 : IntervalIntegrable (fun s : ℝ ↦ s * smallHorizonFracKernel δ α s) volume 0 δ := by
    refine ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -α)).const_mul
      ((2 - α) / δ ^ (2 - α))).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [Set.uIoc_of_le hδ.le] at hs; rw [smallHorizonFracKernel_apply]
    calc ((2 - α) / δ ^ (2 - α)) * s ^ (-α)
        = ((2 - α) / δ ^ (2 - α)) * (s ^ (1 : ℝ) / s ^ (1 + α)) := by
          rw [← Real.rpow_sub hs.1]; ring_nf
      _ = s * (((2 - α) / δ ^ (2 - α)) / s ^ (1 + α)) := by rw [Real.rpow_one]; ring
  obtain ⟨hi1, hv1⟩ := odd_lin_mul_kernel_integral hδ.le (smallHorizonFracKernel δ α) h1
  obtain ⟨hi2, hv2⟩ := even_sq_mul_kernel_integral hδ.le (smallHorizonFracKernel δ α)
    (intervalIntegrable_sq_mul_smallHorizonFracKernel hδ hα2)
  have hfun : (fun s : ℝ ↦
      (localLimitExactSol (x + s) - localLimitExactSol x) * smallHorizonFracKernel δ α |s|) =
      fun s ↦ (-2 * x) * (s * smallHorizonFracKernel δ α |s|) -
        s ^ 2 * smallHorizonFracKernel δ α |s| := by
    ext s; simp only [localLimitExactSol_apply]; ring
  have hint : IntervalIntegrable (fun s : ℝ ↦
      (localLimitExactSol (x + s) - localLimitExactSol x) * smallHorizonFracKernel δ α |s|)
      volume (-δ) δ := by
    rw [hfun]; exact (hi1.const_mul (-2 * x)).sub hi2
  have hval : nonlocalLaplacian δ (smallHorizonFracKernel δ α) localLimitExactSol x = -1 := by
    rw [nonlocalLaplacian_apply, hfun,
      intervalIntegral.integral_sub (hi1.const_mul (-2 * x)) hi2,
      intervalIntegral.integral_const_mul, hv1, hv2,
      integral_sq_mul_smallHorizonFracKernel hδ hα2]
    ring
  exact ⟨hpos, hint, hval, by linarith, neg_deriv_deriv_localLimitExactSol x⟩

/-- At the interior midpoint `0 ∈ (-1, 1)`, for every `0 < δ` and every `α < 2` (including the
hypersingular range `1 ≤ α < 2`), the `localLimitExactSol` difference integrand is genuinely
Bochner integrable on `[-δ, δ]` and `nonlocalLaplacian` evaluates to `-1`, whereas
`-2 * nonlocalLaplacian` equals `-u''(0) = 2`. -/
theorem nonlocalLaplacian_localLimitExactSol_zero_of_lt_two {δ α : ℝ} (hδ : 0 < δ) (hα : α < 2) :
    (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 ∧
      IntervalIntegrable
        (fun s : ℝ ↦
          (localLimitExactSol (0 + s) - localLimitExactSol 0) * smallHorizonFracKernel δ α |s|)
        volume (-δ) δ ∧
      nonlocalLaplacian δ (smallHorizonFracKernel δ α) localLimitExactSol 0 = -1 ∧
      -2 * nonlocalLaplacian δ (smallHorizonFracKernel δ α) localLimitExactSol 0 = 2 ∧
      -deriv (deriv localLimitExactSol) 0 = 2 := by
  obtain ⟨hi2, hv2⟩ := even_sq_mul_kernel_integral hδ.le (smallHorizonFracKernel δ α)
    (intervalIntegrable_sq_mul_smallHorizonFracKernel hδ hα)
  have hfun : (fun s : ℝ ↦
      (localLimitExactSol (0 + s) - localLimitExactSol 0) * smallHorizonFracKernel δ α |s|) =
      fun s ↦ -(s ^ 2 * smallHorizonFracKernel δ α |s|) := by
    ext s; simp only [localLimitExactSol_apply]; ring
  have hval : nonlocalLaplacian δ (smallHorizonFracKernel δ α) localLimitExactSol 0 = -1 := by
    rw [nonlocalLaplacian_apply, hfun, intervalIntegral.integral_neg, hv2,
      integral_sq_mul_smallHorizonFracKernel hδ hα]
    ring
  exact ⟨⟨by norm_num, by norm_num⟩, hfun ▸ hi2.neg, hval, by linarith,
    neg_deriv_deriv_localLimitExactSol 0⟩

/-- For the constant box kernel `boxKernel δ` (`3 / δ ^ 3`) at any `0 < δ` and `x : ℝ`,
`nonlocalLaplacian δ (boxKernel δ) localLimitExactSol x = -1`, whereas
`-2 * nonlocalLaplacian δ (boxKernel δ) localLimitExactSol x = -u''(x) = 2`. -/
theorem nonlocalLaplacian_boxKernel_localLimitExactSol {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    nonlocalLaplacian δ (boxKernel δ) localLimitExactSol x = -1 ∧
      -2 * nonlocalLaplacian δ (boxKernel δ) localLimitExactSol x = 2 ∧
      -deriv (deriv localLimitExactSol) x = 2 := by
  obtain ⟨hi1, hv1⟩ := odd_lin_mul_kernel_integral hδ.le (boxKernel δ)
    ((continuous_id.mul (continuous_const (y := 3 / δ ^ 3))).intervalIntegrable 0 δ)
  obtain ⟨hi2, hv2⟩ := even_sq_mul_kernel_integral hδ.le (boxKernel δ)
    (((continuous_pow 2).mul (continuous_const (y := 3 / δ ^ 3))).intervalIntegrable 0 δ)
  have hfun : (fun s : ℝ ↦
      (localLimitExactSol (x + s) - localLimitExactSol x) * boxKernel δ |s|) =
      fun s ↦ (-2 * x) * (s * boxKernel δ |s|) - s ^ 2 * boxKernel δ |s| := by
    ext s; simp only [localLimitExactSol_apply]; ring
  have hval : nonlocalLaplacian δ (boxKernel δ) localLimitExactSol x = -1 := by
    rw [nonlocalLaplacian_apply, hfun,
      intervalIntegral.integral_sub (hi1.const_mul (-2 * x)) hi2,
      intervalIntegral.integral_const_mul, hv1, hv2, integral_sq_mul_boxKernel hδ]
    ring
  exact ⟨hval, by linarith, neg_deriv_deriv_localLimitExactSol x⟩

/-! ### 6. Conditioning Constant in `\label{cond}` and Exponent in `\label{GeometricM3}` -/

/-- On the four-element uniform partition `y = FreeKnotSpline.uniformKnots 0 12 3` (`3` interior
nodes, `4` elements, `meshStepRatio y = 1`) with `α = 1 ∈ (0, 2)` and `0 < δ = 5 ≤ (12 - 0) / 2`,
the `3 × 3` positive definite stiffness matrix `nonlocalStiffnessℝ 5 (smallHorizonFracKernel 5 1) y`
satisfies `1 ≤ spectralCond`, whereas the unscaled expressions `min (N ^ α * δ ^ (α - 2)) (N ^ 2)`
in `\label{cond}` and `\label{cond1}` evaluate to `3 / 5 < 1` (`N = 3`) and `4 / 5 < 1`
(`nElem = 4`), confirming that a positive constant prefactor `C` is suppressed. -/
theorem spectralCond_uniformKnots_unscaled_bound_counterexample :
    let y := FreeKnotSpline.uniformKnots 0 12 3
    let S := nonlocalStiffnessℝ 5 (smallHorizonFracKernel 5 1) y
    Order.IsStrictIntervalSubdivision y 0 12 ∧
      (5 : ℝ) ≤ (12 - 0) / 2 ∧
      meshStepRatio y = 1 ∧
      S.PosDef ∧
      min ((3 : ℝ) ^ (1 : ℝ) * (5 : ℝ) ^ ((1 : ℝ) - 2)) ((3 : ℝ) ^ 2) = 3 / 5 ∧
      min ((4 : ℝ) ^ (1 : ℝ) * (5 : ℝ) ^ ((1 : ℝ) - 2)) ((4 : ℝ) ^ 2) = 4 / 5 ∧
      (∀ hS : S.PosDef,
        min ((3 : ℝ) ^ (1 : ℝ) * (5 : ℝ) ^ ((1 : ℝ) - 2)) ((3 : ℝ) ^ 2) <
          hS.spectralCond ∧
        min ((4 : ℝ) ^ (1 : ℝ) * (5 : ℝ) ^ ((1 : ℝ) - 2)) ((4 : ℝ) ^ 2) <
          hS.spectralCond) := by
  intro y S
  have hab : (0 : ℝ) < 12 := by norm_num
  have hy_mono : StrictMono y := FreeKnotSpline.strictMono_uniformKnots hab 3
  have hy : Order.IsStrictIntervalSubdivision y 0 12 :=
    Order.isStrictIntervalSubdivision_iff.mpr
      ⟨hy_mono, FreeKnotSpline.uniformKnots_zero 0 12 3, FreeKnotSpline.uniformKnots_last 0 12 3⟩
  have hδ : (0 : ℝ) < 5 := by norm_num
  have hα : (1 : ℝ) < 2 := one_lt_two
  have hρ : ∀ s ∈ Set.Ioo (0 : ℝ) 5, 0 ≤ smallHorizonFracKernel 5 1 s :=
    fun _ hs ↦ (smallHorizonFracKernel_pos hδ hα hs.1).le
  have hρ_pos : 0 < volume {s ∈ Set.Ioo (0 : ℝ) 5 | 0 < smallHorizonFracKernel 5 1 s} := by
    rw [show {s ∈ Set.Ioo (0 : ℝ) 5 | 0 < smallHorizonFracKernel 5 1 s} = Set.Ioo 0 5 from
      Set.ext fun s ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, smallHorizonFracKernel_pos hδ hα h.1⟩⟩,
      Real.volume_Ioo]
    positivity
  have hPD : S.PosDef := posDef_nonlocalStiffnessℝ hδ hρ
    (intervalIntegrable_sq_mul_smallHorizonFracKernel hδ hα) hρ_pos hy_mono
  have hm3 : min ((3 : ℝ) ^ (1 : ℝ) * (5 : ℝ) ^ ((1 : ℝ) - 2)) ((3 : ℝ) ^ 2) = 3 / 5 := by
    rw [Real.rpow_one, show (1 : ℝ) - 2 = -1 by ring, Real.rpow_neg_one]; norm_num
  have hm4 : min ((4 : ℝ) ^ (1 : ℝ) * (5 : ℝ) ^ ((1 : ℝ) - 2)) ((4 : ℝ) ^ 2) = 4 / 5 := by
    rw [Real.rpow_one, show (1 : ℝ) - 2 = -1 by ring, Real.rpow_neg_one]; norm_num
  refine ⟨hy, by norm_num, meshStepRatio_uniformKnots hab 3, hPD, hm3, hm4, fun hS ↦ ?_⟩
  have h1 : 1 ≤ hS.spectralCond := hS.one_le_spectralCond
  exact ⟨by rw [hm3]; linarith, by rw [hm4]; linarith⟩

/-- On the symmetric geometric mesh family `geometricMesh 0 1 m (1 / 2)` (`q = 1 / 2 ∈ (0, 1)`,
`m ≥ 2`), at `α = 1 ∈ (0, 2)` the mesh-ratio factor `(h_max / h_min) ^ (α - 1)` in `\label{cond1}`
equals `1` for every `m ≥ 2`, whereas the factor `(1 / 2) ^ (1 - m)` printed after
`\label{GeometricM3}` diverges to `+∞` as `m → ∞` (omitting the exponent `α - 1` and changing the
asymptotic growth rate in `m`). -/
theorem meshStepRatio_geometricMesh_missing_exponent_witness :
    (∀ (m : ℕ) (hm : 2 ≤ m),
      let y : Fin (2 * m - 1 + 2) → ℝ :=
        geometricMesh 0 1 m (1 / 2) ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1)
      Order.IsStrictIntervalSubdivision y 0 1 ∧
        meshStepRatio y = (2 : ℝ) ^ (m - 2) ∧
        (meshStepRatio y) ^ ((1 : ℝ) - 1) = 1) ∧
    Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ ((1 : ℝ) - (m : ℝ))) atTop atTop := by
  refine ⟨fun m hm ↦ ?_, ?_⟩
  · intro y
    have hgm : Order.IsStrictIntervalSubdivision (geometricMesh 0 1 m (1 / 2)) 0 1 :=
      isStrictIntervalSubdivision_geometricMesh zero_lt_one (by omega : 0 < m)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have hy : Order.IsStrictIntervalSubdivision y 0 1 := by
      have hlast : Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1) (Fin.last (2 * m - 1 + 1)) =
          Fin.last (2 * m) := Fin.ext (by simp)
      refine Order.isStrictIntervalSubdivision_iff.mpr
        ⟨fun i j hij ↦ hgm.strictMono (by simpa using hij), hgm.isIntervalSubdivision.apply_zero,
          ?_⟩
      change geometricMesh 0 1 m (1 / 2) _ = 1
      rw [hlast]; exact hgm.isIntervalSubdivision.apply_last
    have hpow_le : (1 / 2 : ℝ) ^ (m - 1) ≤ 1 - (1 / 2 : ℝ) := by
      have hm1 : 1 ≤ m - 1 := by omega
      calc (1 / 2 : ℝ) ^ (m - 1) ≤ (1 / 2 : ℝ) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hm1
        _ = 1 - (1 / 2 : ℝ) := by norm_num
    have hratio : meshStepRatio y = (2 : ℝ) ^ (m - 2) := by
      dsimp only [y]
      rw [meshStepRatio_geometricMesh_of_ge_half zero_lt_one hm
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) le_rfl hpow_le]
      norm_num
    exact ⟨hy, hratio, by rw [hratio, sub_self, Real.rpow_zero]⟩
  · have heq : (fun m : ℕ ↦ (1 / 2 : ℝ) ^ ((1 : ℝ) - (m : ℝ))) =
        fun m : ℕ ↦ (1 / 2 : ℝ) * (2 : ℝ) ^ m := by
      ext m
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_one,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.rpow_natCast, ← inv_pow, inv_div,
        div_one]
    rw [heq]
    exact Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

/-! ### 7. Full-Interval Constraint vs Exterior Collar in `\label{Helm}` -/

/-- For any `0 < L`, `0 ≤ δ`, `k ≠ 0`, kernel `ρ`, and potential `n`, no function `u : ℝ → ℝ` can
satisfy the inhomogeneous nonlocal Helmholtz equation `L_δ u(x) - k ^ 2 * n(x) * u(x) = k ^ 2` on
`(-L, L)` together with the printed full-interval vanishing condition `u = 0` on
`[-L - δ, L + δ]`. -/
theorem helmholtz_full_interval_zero_inconsistent {L δ k : ℝ} (hL : 0 < L) (hδ : 0 ≤ δ)
    (hk : k ≠ 0) (ρ n : ℝ → ℝ) :
    ¬ ∃ u : ℝ → ℝ,
      (∀ x ∈ Set.Ioo (-L) L, nonlocalLaplacian δ ρ u x - k ^ 2 * n x * u x = k ^ 2) ∧
        (∀ x ∈ Set.Icc (-L - δ) (L + δ), u x = 0) := by
  rintro ⟨u, heq, hzero⟩
  have h0_in : (0 : ℝ) ∈ Set.Ioo (-L) L := ⟨by linarith, hL⟩
  have hu0 : u 0 = 0 := hzero 0 ⟨by linarith, by linarith⟩
  have hlap0 : nonlocalLaplacian δ ρ u 0 = 0 := by
    rw [nonlocalLaplacian_apply]
    have hint0 : ∫ s in (-δ)..δ, (u (0 + s) - u 0) * ρ |s| = 0 :=
      (intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le (by linarith : -δ ≤ δ)] at hs
        rw [zero_add, hzero s ⟨by linarith [hs.1], by linarith [hs.2]⟩, hu0, sub_self,
          zero_mul]).trans intervalIntegral.integral_zero
    rw [hint0, mul_zero]
  have h0 := heq 0 h0_in
  rw [hlap0, hu0, mul_zero, sub_zero] at h0
  exact pow_ne_zero 2 hk h0.symm

/-- When the homogeneous Dirichlet constraint in `\label{Helm}` is imposed on the nonempty exterior
collar `[-L - δ, -L] ∪ [L, L + δ]` rather than `[-L - δ, L + δ]`, interior values on `(-L, L)` are
unconstrained: there exists a continuous profile vanishing on the collar that is strictly positive
at `0`, and every conforming `P¹₀` finite element function on `[-L, L]` automatically vanishes on
the entire exterior collar. -/
theorem helmholtz_collar_zero_nontrivial_witness {L δ : ℝ} (hL : 0 < L) (hδ : 0 ≤ δ) :
    (Set.Icc (-L - δ) (-L) ∪ Set.Icc L (L + δ)).Nonempty ∧
    (∃ u : ℝ → ℝ, Continuous u ∧
      (∀ x ∈ Set.Icc (-L - δ) (-L) ∪ Set.Icc L (L + δ), u x = 0) ∧ 0 < u 0) ∧
    (∀ {N : ℕ} {y : Fin (N + 2) → ℝ}, Order.IsStrictIntervalSubdivision y (-L) L →
      ∀ u ∈ nonlocalFESpace y, ∀ x ∈ Set.Icc (-L - δ) (-L) ∪ Set.Icc L (L + δ), u x = 0) := by
  refine ⟨⟨L, Or.inr ⟨le_rfl, by linarith⟩⟩,
    ⟨fun x ↦ max (L ^ 2 - x ^ 2) 0,
      (continuous_const.sub (continuous_pow 2)).max continuous_const, fun x hx ↦ ?_, ?_⟩,
    fun hy u hu x hx ↦ ?_⟩
  · refine max_eq_right ?_
    rcases hx with hxL | hxR
    · nlinarith [hxL.2]
    · nlinarith [hxR.1]
  · simp [sq_pos_of_pos hL]
  · obtain ⟨c, rfl⟩ := mem_nonlocalFESpace_iff_exists_expansion.mp hu
    have hx_out : x ∉ Set.Ioo (-L) L := fun h ↦ by
      rcases hx with hxL | hxR <;> [linarith [h.1, hxL.2]; linarith [h.2, hxR.1]]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [nonlocalInteriorHat_eq_zero_of_notMem_domain hy j hx_out, mul_zero]

end Papers.arxiv_2407_08988
