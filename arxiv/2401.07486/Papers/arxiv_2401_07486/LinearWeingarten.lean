module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiki Jikumaru, "A derivation of first
   variation formulas from the strain-displacement relations in thin shell theory",
   arXiv:2401.07486 (v1), https://arxiv.org/abs/2401.07486. Original paper copyright (c) 2024
   Yoshiki Jikumaru, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   licensor is implied. See README.md.
-/

public import Papers.arxiv_2401_07486.AreaVolumePatch
public import Papers.arxiv_2401_07486.MeanCurvaturePatch

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Total Mean Curvature Variation and the Linear Weingarten Equilibrium Equation

First variation of the total mean curvature integral on curvature-line coordinate patches,
first variation of the linear Weingarten functional `E = ∬ (a H + b) dA + c V`, equivalence
between stationarity under interior-supported variations and the linear Weingarten equation
`a K + 2 b H = c`, and non-degenerate circular cylinder and round sphere curvature-line witnesses.

## Main declarations

- `Papers.arxiv_2401_07486.meanCurvatureFluxVec`,
  `Papers.arxiv_2401_07486.contDiffOn_meanCurvature`,
  `Papers.arxiv_2401_07486.continuousOn_gaussCurvature`,
  `Papers.arxiv_2401_07486.contDiffOn_meanCurvatureFluxVec`,
  `Papers.arxiv_2401_07486.hasDerivAt_meanCurvature_mul_areaElement`,
  `Papers.arxiv_2401_07486.exists_hasDerivAt_meanCurvature_mul_areaElement_bound`.
- `Papers.arxiv_2401_07486.patchMeanCurvature`,
  `Papers.arxiv_2401_07486.hasDerivAt_patchMeanCurvature`.
- `Papers.arxiv_2401_07486.weingartenFluxVec`, `Papers.arxiv_2401_07486.patchWeingartenEnergy`,
  `Papers.arxiv_2401_07486.patchWeingartenEnergy_eq`,
  `Papers.arxiv_2401_07486.hasDerivAt_patchWeingartenEnergy`,
  `Papers.arxiv_2401_07486.IsLinearWeingartenAt`,
  `Papers.arxiv_2401_07486.IsLinearWeingartenOn`, `Papers.arxiv_2401_07486.rectInterior`,
  `Papers.arxiv_2401_07486.patchBoundaryFlux_weingartenFluxVec_eq_zero_of_tsupport_subset`,
  `Papers.arxiv_2401_07486.hasDerivAt_patchWeingartenEnergy_of_tsupport_subset`,
  `Papers.arxiv_2401_07486.isLinearWeingartenOn_rectInterior_iff_stationary`,
  `Papers.arxiv_2401_07486.isLinearWeingartenOn_rectInterior_iff_stationary_c2`.
- `Papers.arxiv_2401_07486.meanCurvature_cylinderParam`,
  `Papers.arxiv_2401_07486.gaussCurvature_cylinderParam`,
  `Papers.arxiv_2401_07486.isLinearWeingartenOn_cylinderParam`,
  `Papers.arxiv_2401_07486.not_isLinearWeingartenAt_cylinderParam_zero`,
  `Papers.arxiv_2401_07486.sphereChartDomain`, `Papers.arxiv_2401_07486.sphereCurvParam`,
  `Papers.arxiv_2401_07486.isOpen_sphereChartDomain`,
  `Papers.arxiv_2401_07486.contDiff_sphereCurvParam`,
  `Papers.arxiv_2401_07486.isCurvatureLineOn_sphereCurvParam`,
  `Papers.arxiv_2401_07486.meanCurvature_sphereCurvParam`,
  `Papers.arxiv_2401_07486.gaussCurvature_sphereCurvParam`,
  `Papers.arxiv_2401_07486.isLinearWeingartenOn_sphereCurvParam`.

## Source correspondence

Corresponds to Section 6 (Theorem 6.4 and Theorem 6.5) of `variation.tex` (`arXiv:2401.07486v1`).

## Formalization notes

None.
-/

@[expose] public section

open Filter Matrix MeasureTheory PaperLib Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology Interval

noncomputable section

namespace Papers.arxiv_2401_07486

open ParametricSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Pointwise total-mean-curvature integrand variation and regularity -/

section MeanCurvatureIntegrandRegularity

/-- Tangential flux vector `(1 / 2) • ∇ vₙ + H • η` appearing in the boundary term of the first
variation of total mean curvature. -/
def meanCurvatureFluxVec (R V : ℝ² → ℝ³) (q : ℝ²) : ℝ³ :=
  (1 / 2 : ℝ) • curvatureLineGrad R (normalComp R V) q + meanCurvature R q • tangentialPart R V q

/-- Defining formula for `Papers.arxiv_2401_07486.meanCurvatureFluxVec`. -/
theorem meanCurvatureFluxVec_def (R V : ℝ² → ℝ³) (q : ℝ²) : meanCurvatureFluxVec R V q =
    (1 / 2 : ℝ) • curvatureLineGrad R (normalComp R V) q +
      meanCurvature R q • tangentialPart R V q := rfl

private lemma contDiffOn_paramTangent_of {R : ℝ² → ℝ³} {U : Set ℝ²} {m : ℕ}
    (hU : IsOpen U) (hR : ContDiffOn ℝ (m + 1 : ℕ) R U) (i : Fin 2) :
    ContDiffOn ℝ m (fun q ↦ paramTangent R q i) U := fun p hp ↦
  (contDiffAt_paramTangent ((hR p hp).contDiffAt (hU.mem_nhds hp)) i).contDiffWithinAt

private lemma continuousOn_paramSecondDeriv2 {R : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hR : ContDiffOn ℝ 2 R U) (i j : Fin 2) :
    ContinuousOn (fun q ↦ paramSecondDeriv R q i j) U := by
  rw [funext fun q ↦ paramSecondDeriv_def R q i j]
  exact ((contDiffOn_paramTangent_of (m := 1) hU hR j).continuousOn_fderiv_of_isOpen
    hU le_rfl).clm_apply (continuousOn_const (c := EuclideanSpace.single i 1))

private lemma contDiffOn_unitNormal_of {R : ℝ² → ℝ³} {U : Set ℝ²} {m : ℕ}
    (hU : IsOpen U) (hR : ContDiffOn ℝ (m + 1 : ℕ) R U) (hnc : ∀ p ∈ U, normalCross R p ≠ 0) :
    ContDiffOn ℝ m (unitNormal R) U := fun p hp ↦
  (contDiffAt_unitNormal ((hR p hp).contDiffAt (hU.mem_nhds hp)) (hnc p hp)).contDiffWithinAt

private lemma contDiffOn_firstFundForm_entry {R : ℝ² → ℝ³} {U : Set ℝ²} {m : ℕ}
    (hU : IsOpen U) (hR : ContDiffOn ℝ (m + 1 : ℕ) R U) (i j : Fin 2) :
    ContDiffOn ℝ m (fun q ↦ firstFundForm R q i j) U := by
  rw [funext fun q ↦ firstFundForm_apply R q i j]
  exact (contDiffOn_paramTangent_of hU hR i).inner ℝ (contDiffOn_paramTangent_of hU hR j)

private lemma continuousOn_secondFundFormMat_entry {R : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hR : ContDiffOn ℝ 2 R U) (hnc : ∀ p ∈ U, normalCross R p ≠ 0)
    (i j : Fin 2) : ContinuousOn (fun q ↦ secondFundFormMat R q i j) U := by
  rw [funext fun q ↦ secondFundFormMat_apply R q i j]
  exact (continuousOn_paramSecondDeriv2 hU hR i j).inner
    (contDiffOn_unitNormal_of (m := 1) hU hR hnc).continuousOn

private lemma firstFundForm_det_formula (R : ℝ² → ℝ³) (q : ℝ²) :
    (firstFundForm R q).det =
      firstFundForm R q 0 0 * firstFundForm R q 1 1 - firstFundForm R q 0 1 ^ 2 := by
  rw [Matrix.det_fin_two, (firstFundForm_isSymm R q).apply 0 1]; ring

/-- On an open domain `U` where a `C³` parametrization `R` is regular (`normalCross R p ≠ 0`),
`meanCurvature R` is `C¹`. -/
theorem contDiffOn_meanCurvature {R : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hR : ContDiffOn ℝ 3 R U) (hnc : ∀ p ∈ U, normalCross R p ≠ 0) :
    ContDiffOn ℝ 1 (meanCurvature R) U := by
  have hI : ∀ i j, ContDiffOn ℝ 1 (fun q ↦ firstFundForm R q i j) U := fun i j ↦
    (contDiffOn_firstFundForm_entry (m := 2) hU hR i j).of_le (by norm_num)
  have hII : ∀ i j, ContDiffOn ℝ 1 (fun q ↦ secondFundFormMat R q i j) U := fun i j ↦ by
    rw [funext fun q ↦ secondFundFormMat_apply R q i j]
    have hpsd : ContDiffOn ℝ 1 (fun q ↦ paramSecondDeriv R q i j) U := by
      rw [funext fun q ↦ paramSecondDeriv_def R q i j]
      exact fun p hp ↦ (((contDiffAt_paramTangent (m := 2) ((hR p hp).contDiffAt (hU.mem_nhds hp))
        j).fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const).contDiffWithinAt
    exact hpsd.inner ℝ ((contDiffOn_unitNormal_of (m := 2) hU hR hnc).of_le (by norm_num))
  have hnum := (((hII 0 0).mul (hI 1 1)).sub (((hII 0 1).add (hII 1 0)).mul (hI 0 1))).add
    ((hII 1 1).mul (hI 0 0))
  have hden : ContDiffOn ℝ 1
      (fun q ↦ 2 * (firstFundForm R q 0 0 * firstFundForm R q 1 1 - firstFundForm R q 0 1 ^ 2)) U :=
    contDiffOn_const.mul (((hI 0 0).mul (hI 1 1)).sub ((hI 0 1).pow 2))
  refine (hnum.div hden fun p hp ↦ ?_).congr fun p hp ↦ meanCurvature_eq_div (hnc p hp)
  rw [← firstFundForm_det_formula]
  exact mul_ne_zero two_ne_zero (((isUnit_firstFundForm_det_iff R p).mpr (hnc p hp)).ne_zero)

private lemma continuousOn_meanCurvature {R : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hR : ContDiffOn ℝ 2 R U) (hnc : ∀ p ∈ U, normalCross R p ≠ 0) :
    ContinuousOn (meanCurvature R) U := by
  have hI := fun i j ↦ (contDiffOn_firstFundForm_entry (m := 1) hU hR i j).continuousOn
  have hII := fun i j ↦ continuousOn_secondFundFormMat_entry hU hR hnc i j
  have hnum := (((hII 0 0).mul (hI 1 1)).sub (((hII 0 1).add (hII 1 0)).mul (hI 0 1))).add
    ((hII 1 1).mul (hI 0 0))
  have hden : ContinuousOn
      (fun q ↦ 2 * (firstFundForm R q 0 0 * firstFundForm R q 1 1 - firstFundForm R q 0 1 ^ 2)) U :=
    continuousOn_const.mul (((hI 0 0).mul (hI 1 1)).sub ((hI 0 1).pow 2))
  refine (hnum.div hden fun p hp ↦ ?_).congr fun p hp ↦ meanCurvature_eq_div (hnc p hp)
  rw [← firstFundForm_det_formula]
  exact mul_ne_zero two_ne_zero (((isUnit_firstFundForm_det_iff R p).mpr (hnc p hp)).ne_zero)

/-- On an open domain `U` where a `C²` parametrization `R` is regular (`normalCross R p ≠ 0`),
`gaussCurvature R` is continuous. -/
theorem continuousOn_gaussCurvature {R : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hR : ContDiffOn ℝ 2 R U) (hnc : ∀ p ∈ U, normalCross R p ≠ 0) :
    ContinuousOn (gaussCurvature R) U := by
  have hI := fun i j ↦ (contDiffOn_firstFundForm_entry (m := 1) hU hR i j).continuousOn
  have hII := fun i j ↦ continuousOn_secondFundFormMat_entry hU hR hnc i j
  have hnum : ContinuousOn (fun q ↦ (secondFundFormMat R q).det) U := by
    rw [funext fun q ↦ Matrix.det_fin_two (secondFundFormMat R q)]
    exact ((hII 0 0).mul (hII 1 1)).sub ((hII 0 1).mul (hII 1 0))
  have hden : ContinuousOn (fun q ↦ (firstFundForm R q).det) U := by
    rw [funext (firstFundForm_det_formula R)]
    exact ((hI 0 0).mul (hI 1 1)).sub ((hI 0 1).pow 2)
  exact (hnum.div hden fun p hp ↦ ((isUnit_firstFundForm_det_iff R p).mpr (hnc p hp)).ne_zero).congr
    fun p hp ↦ gaussCurvature_eq_det_div (hnc p hp)

private lemma contDiffOn_curvatureLineGrad2 {R : ℝ² → ℝ³} {f : ℝ² → ℝ} {U : Set ℝ²}
    (hU : IsOpen U) (hR : ContDiffOn ℝ 2 R U) (hnc : ∀ p ∈ U, normalCross R p ≠ 0)
    (hf : ContDiffOn ℝ 2 f U) : ContDiffOn ℝ 1 (curvatureLineGrad R f) U := by
  have hpd : ∀ i : Fin 2, ContDiffOn ℝ 1 (Curvilinear.partialDeriv i f) U := fun i ↦ by
    rw [funext fun q ↦ Curvilinear.partialDeriv_eq_fderiv i f q]
    exact fun p hp ↦ ((((hf p hp).contDiffAt (hU.mem_nhds hp)).fderiv_right (m := 1)
      le_rfl).clm_apply contDiffAt_const).contDiffWithinAt
  have hA1 : ContDiffOn ℝ 1 (scaleFactor1 R) U := fun p hp ↦
    (contDiffAt_scaleFactor1 ((hR p hp).contDiffAt (hU.mem_nhds hp)) (hnc p hp)).contDiffWithinAt
  have hA2 : ContDiffOn ℝ 1 (scaleFactor2 R) U := fun p hp ↦
    (contDiffAt_scaleFactor2 ((hR p hp).contDiffAt (hU.mem_nhds hp)) (hnc p hp)).contDiffWithinAt
  have he1 : ContDiffOn ℝ 1 (unitTangent1 R) U := fun p hp ↦
    (contDiffAt_unitTangent1 ((hR p hp).contDiffAt (hU.mem_nhds hp)) (hnc p hp)).contDiffWithinAt
  have he2 : ContDiffOn ℝ 1 (unitTangent2 R) U := fun p hp ↦
    (contDiffAt_unitTangent2 ((hR p hp).contDiffAt (hU.mem_nhds hp)) (hnc p hp)).contDiffWithinAt
  rw [funext (curvatureLineGrad_def R f)]
  exact (((hpd 0).div hA1 fun p hp ↦ (scaleFactor1_pos (hnc p hp)).ne').smul he1).add
    (((hpd 1).div hA2 fun p hp ↦ (scaleFactor2_pos (hnc p hp)).ne').smul he2)

private lemma contDiffOn_tangentialPart_c1 {R V : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hR : ContDiffOn ℝ 2 R U) (hnc : ∀ p ∈ U, normalCross R p ≠ 0)
    (hV : ContDiffOn ℝ 1 V U) : ContDiffOn ℝ 1 (tangentialPart R V) U := by
  have he1 : ContDiffOn ℝ 1 (unitTangent1 R) U := fun p hp ↦
    (contDiffAt_unitTangent1 ((hR p hp).contDiffAt (hU.mem_nhds hp)) (hnc p hp)).contDiffWithinAt
  have he2 : ContDiffOn ℝ 1 (unitTangent2 R) U := fun p hp ↦
    (contDiffAt_unitTangent2 ((hR p hp).contDiffAt (hU.mem_nhds hp)) (hnc p hp)).contDiffWithinAt
  have hfn : tangentialPart R V = fun q ↦
      inner ℝ (V q) (unitTangent1 R q) • unitTangent1 R q +
        inner ℝ (V q) (unitTangent2 R q) • unitTangent2 R q := by
    funext q; rw [tangentialPart_def, tangentialComp1_def, tangentialComp2_def]
  rw [hfn]; exact ((hV.inner ℝ he1).smul he1).add ((hV.inner ℝ he2).smul he2)

/-- On an open curvature-line domain `U` with `R` of class `C³` and `V` of class `C²`, the
boundary flux vector field `meanCurvatureFluxVec R V` is `C¹`. -/
theorem contDiffOn_meanCurvatureFluxVec {R V : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) : ContDiffOn ℝ 1 (meanCurvatureFluxVec R V) U := by
  have hnc : ∀ p ∈ U, normalCross R p ≠ 0 := fun p hp ↦ (hcurv p hp).1
  have hR2 : ContDiffOn ℝ 2 R U := hR.of_le (by norm_num)
  have hvn : ContDiffOn ℝ 2 (normalComp R V) U := by
    rw [funext (normalComp_def R V)]; exact hV.inner ℝ (contDiffOn_unitNormal_of (m := 2) hU hR hnc)
  rw [funext (meanCurvatureFluxVec_def R V)]
  exact ((contDiffOn_curvatureLineGrad2 hU hR2 hnc hvn).const_smul (1 / 2 : ℝ)).add
    ((contDiffOn_meanCurvature hU hR hnc).smul
      (contDiffOn_tangentialPart_c1 hU hR2 hnc (hV.of_le (by norm_num))))

/-- Pointwise first variation of the total-mean-curvature integrand `H dA` on an open
curvature-line domain:
`d/dt|_{t=0} (meanCurvature (R + t • V) p * areaElement (R + t • V) p) =
  (div ((1 / 2) ∇ vₙ + H η) - K vₙ) * areaElement R p`. -/
theorem hasDerivAt_meanCurvature_mul_areaElement {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) :
    HasDerivAt
      (fun t : ℝ ↦ meanCurvature (fun q ↦ R q + t • V q) p *
        areaElement (fun q ↦ R q + t • V q) p)
      ((curvatureLineDiv R (meanCurvatureFluxVec R V) p -
          gaussCurvature R p * normalComp R V p) * areaElement R p) 0 := by
  have h := hcurv p hp
  have hnc : ∀ q ∈ U, normalCross R q ≠ 0 := fun q hq ↦ (hcurv q hq).1
  have hR2 : ContDiffOn ℝ 2 R U := hR.of_le (by norm_num)
  have hRp2 : ContDiffAt ℝ 2 R p := (hR2 p hp).contDiffAt (hU.mem_nhds hp)
  have hVp_diff := ((hV p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)
  have hprod := (hasDerivAt_meanCurvature_variation hU hp hR hcurv hV).mul
    (hasDerivAt_areaElement_div_sub_two_meanCurvature hU hp hRp2 hcurv hVp_diff)
  rw [show (fun q ↦ R q + (0 : ℝ) • V q) = R from funext fun _ ↦ by simp] at hprod
  refine hprod.congr_deriv ?_
  have hvn : ContDiffOn ℝ 2 (normalComp R V) U := by
    rw [funext (normalComp_def R V)]; exact hV.inner ℝ (contDiffOn_unitNormal_of (m := 2) hU hR hnc)
  have hd_grad := ((contDiffOn_curvatureLineGrad2 hU hR2 hnc hvn p hp).contDiffAt
    (hU.mem_nhds hp)).differentiableAt one_ne_zero
  have hd_H := ((contDiffOn_meanCurvature hU hR hnc p hp).contDiffAt
    (hU.mem_nhds hp)).differentiableAt one_ne_zero
  have hd_η := ((contDiffOn_tangentialPart_c1 hU hR2 hnc (hV.of_le (by norm_num)) p hp).contDiffAt
    (hU.mem_nhds hp)).differentiableAt one_ne_zero
  have hd1 : DifferentiableAt ℝ (fun q ↦ (1 / 2 : ℝ) • curvatureLineGrad R (normalComp R V) q) p :=
    (differentiableAt_const (1 / 2 : ℝ)).smul hd_grad
  have hd2 : DifferentiableAt ℝ (fun q ↦ meanCurvature R q • tangentialPart R V q) p :=
    hd_H.smul hd_η
  rw [show curvatureLineDiv R (meanCurvatureFluxVec R V) p =
      (1 / 2 : ℝ) * curvatureLineDiv R (curvatureLineGrad R (normalComp R V)) p +
        inner ℝ (curvatureLineGrad R (meanCurvature R) p) (tangentialPart R V p) +
        meanCurvature R p * curvatureLineDiv R (tangentialPart R V) p by
    rw [funext (meanCurvatureFluxVec_def R V), curvatureLineDiv_add hRp2 h.1 hd1 hd2,
      curvatureLineDiv_smul hRp2 h (differentiableAt_const (1 / 2 : ℝ)) hd_grad,
      curvatureLineDiv_smul hRp2 h hd_H hd_η, curvatureLineGrad_def,
      Curvilinear.partialDeriv_const, Curvilinear.partialDeriv_const]
    simp only [zero_div, zero_smul, add_zero, inner_zero_left]; ring]
  ring

private lemma meanCurvature_mul_areaElement_eq_rat {σ : ℝ² → ℝ³} {q : ℝ²}
    (hnc : normalCross σ q ≠ 0) :
    let I := fun i j ↦ inner ℝ (paramTangent σ q i) (paramTangent σ q j)
    let L := fun i j ↦ inner ℝ (paramSecondDeriv σ q i j) (normalCross σ q)
    meanCurvature σ q * areaElement σ q =
      (L 0 0 * I 1 1 - (L 0 1 + L 1 0) * I 0 1 + L 1 1 * I 0 0) /
        (2 * inner ℝ (normalCross σ q) (normalCross σ q)) := by
  intro I L
  have hc : ‖normalCross σ q‖ ≠ 0 := norm_ne_zero_iff.mpr hnc
  have hII : ∀ i j, secondFundFormMat σ q i j = ‖normalCross σ q‖⁻¹ * L i j := fun i j ↦ by
    rw [secondFundFormMat_apply, unitNormal_def, real_inner_smul_right]
  have hI_eq : ∀ i j, firstFundForm σ q i j = I i j := fun i j ↦ firstFundForm_apply σ q i j
  have hdet : firstFundForm σ q 0 0 * firstFundForm σ q 1 1 - firstFundForm σ q 0 1 ^ 2 =
      ‖normalCross σ q‖ ^ 2 := by
    rw [← firstFundForm_det_formula, firstFundForm_det_eq_norm_sq_normalCross]
  rw [meanCurvature_eq_div hnc, areaElement_eq_norm_normalCross, real_inner_self_eq_norm_sq]
  change ((secondFundFormMat σ q 0 0 * firstFundForm σ q 1 1 -
        (secondFundFormMat σ q 0 1 + secondFundFormMat σ q 1 0) * firstFundForm σ q 0 1 +
        secondFundFormMat σ q 1 1 * firstFundForm σ q 0 0) /
      (2 * (firstFundForm σ q 0 0 * firstFundForm σ q 1 1 - firstFundForm σ q 0 1 ^ 2))) *
      ‖normalCross σ q‖ = _
  rw [hdet, hII 0 0, hII 0 1, hII 1 0, hII 1 1, hI_eq 0 0, hI_eq 0 1, hI_eq 1 1]
  field_simp [hc]

private lemma paramTangent_deform_eq {R V : ℝ² → ℝ³} {U : Set ℝ²} {q : ℝ²}
    (hU : IsOpen U) (hq : q ∈ U) (hR : ContDiffOn ℝ 2 R U) (hV : ContDiffOn ℝ 2 V U)
    (t : ℝ) (i : Fin 2) :
    paramTangent (fun y ↦ R y + t • V y) q i = paramTangent R q i + t • paramTangent V q i := by
  have hdR := ((hR q hq).contDiffAt (hU.mem_nhds hq)).differentiableAt (by norm_num)
  have hdV := ((hV q hq).contDiffAt (hU.mem_nhds hq)).differentiableAt (by norm_num)
  have hdtV : DifferentiableAt ℝ (fun y ↦ t • V y) q := (differentiableAt_const t).smul hdV
  rw [← vecPartialDeriv_self, vecPartialDeriv_add hdR hdtV i,
    vecPartialDeriv_const_smul t hdV i, vecPartialDeriv_self, vecPartialDeriv_self]

private lemma paramSecondDeriv_deform_eq {R V : ℝ² → ℝ³} {U : Set ℝ²} {q : ℝ²}
    (hU : IsOpen U) (hq : q ∈ U) (hR : ContDiffOn ℝ 2 R U) (hV : ContDiffOn ℝ 2 V U)
    (t : ℝ) (i j : Fin 2) :
    paramSecondDeriv (fun y ↦ R y + t • V y) q i j =
      paramSecondDeriv R q i j + t • paramSecondDeriv V q i j := by
  have hev : (fun y ↦ paramTangent (fun w ↦ R w + t • V w) y j) =ᶠ[𝓝 q]
      fun y ↦ paramTangent R y j + t • paramTangent V y j :=
    Eventually.mono (hU.mem_nhds hq) fun y hy ↦ paramTangent_deform_eq hU hy hR hV t j
  have hdR := (contDiffAt_paramTangent (m := 1)
    ((hR q hq).contDiffAt (hU.mem_nhds hq)) j).differentiableAt one_ne_zero
  have hdV := (contDiffAt_paramTangent (m := 1)
    ((hV q hq).contDiffAt (hU.mem_nhds hq)) j).differentiableAt one_ne_zero
  have hdtV : DifferentiableAt ℝ (fun y ↦ t • paramTangent V y j) q :=
    (differentiableAt_const t).smul hdV
  rw [← vecPartialDeriv_paramTangent, vecPartialDeriv_congr_eventuallyEq hev i,
    vecPartialDeriv_add hdR hdtV i, vecPartialDeriv_const_smul t hdV i,
    vecPartialDeriv_paramTangent, vecPartialDeriv_paramTangent]

private lemma contDiff_cross3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ³} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (fun x ↦ (toLp 2 (ofLp (f x) ⨯₃ ofLp (g x)) : ℝ³)) := by
  let pr : Fin 3 → ℝ³ →L[ℝ] ℝ := fun k ↦ PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) k
  let e : Fin 3 → ℝ³ := fun k ↦ EuclideanSpace.single k 1
  have hfc := fun k ↦ (pr k).contDiff.comp hf
  have hgc := fun k ↦ (pr k).contDiff.comp hg
  have hfn : (fun x ↦ (toLp 2 (ofLp (f x) ⨯₃ ofLp (g x)) : ℝ³)) = fun x ↦
      (pr 1 (f x) * pr 2 (g x) - pr 2 (f x) * pr 1 (g x)) • e 0 +
      (pr 2 (f x) * pr 0 (g x) - pr 0 (f x) * pr 2 (g x)) • e 1 +
      (pr 0 (f x) * pr 1 (g x) - pr 1 (f x) * pr 0 (g x)) • e 2 := by
    funext x; ext k; fin_cases k <;> simp [cross_apply, pr, e]
  rw [hfn]
  exact ((((hfc 1).mul (hgc 2)).sub ((hfc 2).mul (hgc 1))).smul contDiff_const).add
    ((((hfc 2).mul (hgc 0)).sub ((hfc 0).mul (hgc 2))).smul contDiff_const)
    |>.add ((((hfc 0).mul (hgc 1)).sub ((hfc 1).mul (hgc 0))).smul contDiff_const)

/-- Uniform tube `t`-derivative and bound for `H(R + t • V) * dA(R + t • V)` around any compact
subset `K ⊆ U` when `R` and `V` are `C²` and `R` is regular on `U`. -/
theorem exists_hasDerivAt_meanCurvature_mul_areaElement_bound
    {R V : ℝ² → ℝ³} {U K : Set ℝ²}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hR : ContDiffOn ℝ 2 R U) (hnc : ∀ p ∈ U, normalCross R p ≠ 0) (hV : ContDiffOn ℝ 2 V U) :
    ∃ (δ C : ℝ) (G' : ℝ → ℝ² → ℝ), 0 < δ ∧
      ContinuousOn (fun z : ℝ × ℝ² ↦
        meanCurvature (fun y ↦ R y + z.1 • V y) z.2 *
          areaElement (fun y ↦ R y + z.1 • V y) z.2) (Metric.closedBall 0 δ ×ˢ K) ∧
      ContinuousOn (fun z : ℝ × ℝ² ↦ G' z.1 z.2) (Metric.closedBall 0 δ ×ˢ K) ∧
      (∀ t ∈ Metric.closedBall (0 : ℝ) δ, ∀ q ∈ K, ‖G' t q‖ ≤ C) ∧
      (∀ t ∈ Metric.closedBall (0 : ℝ) δ, ∀ q ∈ K,
        HasDerivAt (fun s : ℝ ↦
          meanCurvature (fun y ↦ R y + s • V y) q *
            areaElement (fun y ↦ R y + s • V y) q) (G' t q) t) := by
  let Jet := (Fin 2 → ℝ³) × (Fin 2 → ℝ³) × (Fin 2 → Fin 2 → ℝ³) × (Fin 2 → Fin 2 → ℝ³)
  let pVec : Fin 2 → (Fin 2 → ℝ³) →L[ℝ] ℝ³ := fun i ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ³) i
  let pMat : Fin 2 → Fin 2 → (Fin 2 → Fin 2 → ℝ³) →L[ℝ] ℝ³ := fun i j ↦
    (pVec j).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 2 → ℝ³) i)
  let T : Fin 2 → ℝ × Jet → ℝ³ := fun i x ↦ x.2.1 i + x.1 • x.2.2.1 i
  let S : Fin 2 → Fin 2 → ℝ × Jet → ℝ³ := fun i j x ↦ x.2.2.2.1 i j + x.1 • x.2.2.2.2 i j
  let Ncr : ℝ × Jet → ℝ³ := fun x ↦ toLp 2 (ofLp (T 0 x) ⨯₃ ofLp (T 1 x))
  let Im : Fin 2 → Fin 2 → ℝ × Jet → ℝ := fun i j x ↦ inner ℝ (T i x) (T j x)
  let Lm : Fin 2 → Fin 2 → ℝ × Jet → ℝ := fun i j x ↦ inner ℝ (S i j x) (Ncr x)
  let Num : ℝ × Jet → ℝ := fun x ↦
    Lm 0 0 x * Im 1 1 x - (Lm 0 1 x + Lm 1 0 x) * Im 0 1 x + Lm 1 1 x * Im 0 0 x
  let Den : ℝ × Jet → ℝ := fun x ↦ 2 * inner ℝ (Ncr x) (Ncr x)
  have hT : ∀ i, ContDiff ℝ 1 (T i) := fun i ↦
    ((pVec i).contDiff.comp contDiff_snd.fst).add
      (contDiff_fst.smul ((pVec i).contDiff.comp contDiff_snd.snd.fst))
  have hS : ∀ i j, ContDiff ℝ 1 (S i j) := fun i j ↦
    ((pMat i j).contDiff.comp contDiff_snd.snd.snd.fst).add
      (contDiff_fst.smul ((pMat i j).contDiff.comp contDiff_snd.snd.snd.snd))
  have hNcr : ContDiff ℝ 1 Ncr := contDiff_cross3 (hT 0) (hT 1)
  have hIm : ∀ i j, ContDiff ℝ 1 (Im i j) := fun i j ↦ (hT i).inner ℝ (hT j)
  have hLm : ∀ i j, ContDiff ℝ 1 (Lm i j) := fun i j ↦ (hS i j).inner ℝ hNcr
  have hNum : ContDiff ℝ 1 Num :=
    (((hLm 0 0).mul (hIm 1 1)).sub (((hLm 0 1).add (hLm 1 0)).mul (hIm 0 1))).add
      ((hLm 1 1).mul (hIm 0 0))
  have hDen : ContDiff ℝ 1 Den := contDiff_const.mul (hNcr.inner ℝ hNcr)
  let Ω : Set (ℝ × Jet) := Den ⁻¹' {0}ᶜ
  have hΩ : IsOpen Ω := isOpen_compl_singleton.preimage hDen.continuous
  let Φ : ℝ × Jet → ℝ := fun x ↦ Num x / Den x
  have hΦ : ContDiffOn ℝ 1 Φ Ω := hNum.contDiffOn.div hDen.contDiffOn fun _ hx ↦ hx
  let Φ' : ℝ × Jet → ℝ := fun x ↦ fderiv ℝ Φ x (1, 0)
  have hΦ'_c : ContinuousOn Φ' Ω := (hΦ.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply
    (continuousOn_const (c := ((1 : ℝ), (0 : Jet))))
  let J : ℝ² → Jet := fun q ↦
    (paramTangent R q, paramTangent V q, paramSecondDeriv R q, paramSecondDeriv V q)
  have hJ_c : ContinuousOn J U :=
    (continuousOn_pi.mpr fun i ↦ (contDiffOn_paramTangent_of (m := 1) hU hR i).continuousOn).prodMk
      ((continuousOn_pi.mpr fun i ↦
          (contDiffOn_paramTangent_of (m := 1) hU hV i).continuousOn).prodMk
        ((continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
            continuousOn_paramSecondDeriv2 hU hR i j).prodMk
          (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
            continuousOn_paramSecondDeriv2 hU hV i j)))
  let U₂ : Set (ℝ × ℝ²) := Set.univ ×ˢ U
  let ι : ℝ × ℝ² → ℝ × Jet := fun z ↦ (z.1, J z.2)
  have hι_c : ContinuousOn ι U₂ :=
    continuousOn_fst.prodMk (hJ_c.comp continuousOn_snd fun _ hz ↦ hz.2)
  have hNcr_eq : ∀ z : ℝ × ℝ², z.2 ∈ U →
      Ncr (ι z) = normalCross (fun y ↦ R y + z.1 • V y) z.2 := fun z hz ↦ by
    rw [normalCross_def, paramTangent_deform_eq hU hz hR hV z.1 0,
      paramTangent_deform_eq hU hz hR hV z.1 1]
  let W : Set (ℝ × ℝ²) := U₂ ∩ ι ⁻¹' Ω
  have hW : IsOpen W := hι_c.isOpen_inter_preimage (isOpen_univ.prod hU) hΩ
  have hsubW : {(0 : ℝ)} ×ˢ K ⊆ W := by
    rintro ⟨t, q⟩ ⟨ht, hqK⟩
    have ht0 : t = 0 := Set.mem_singleton_iff.mp ht; have hqU : q ∈ U := hKU hqK
    refine ⟨⟨trivial, hqU⟩, ?_⟩; change 2 * inner ℝ (Ncr (ι (t, q))) (Ncr (ι (t, q))) ≠ 0
    rw [hNcr_eq (t, q) hqU, ht0, show (fun y ↦ R y + (0 : ℝ) • V y) = R from funext fun _ ↦ by simp,
      real_inner_self_eq_norm_sq]
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hnc q hqU)))
  have hΦ_eq : ∀ z ∈ W, Φ (ι z) =
      meanCurvature (fun y ↦ R y + z.1 • V y) z.2 *
        areaElement (fun y ↦ R y + z.1 • V y) z.2 := by
    intro z ⟨hzU, hDen_ne⟩; have hqU : z.2 ∈ U := hzU.2
    have hnc_z : normalCross (fun y ↦ R y + z.1 • V y) z.2 ≠ 0 := fun hzero ↦
      hDen_ne (by change 2 * inner ℝ (Ncr (ι z)) (Ncr (ι z)) = 0; rw [hNcr_eq z hqU, hzero]; simp)
    rw [meanCurvature_mul_areaElement_eq_rat hnc_z]; dsimp only [Φ, Num, Den, Lm, Im, S, T]
    rw [hNcr_eq z hqU]; simp only [ι, J, paramTangent_deform_eq hU hqU hR hV z.1,
      paramSecondDeriv_deform_eq hU hqU hR hV z.1]
  have hΦ_deriv : ∀ z ∈ W, HasDerivAt (fun s : ℝ ↦ meanCurvature (fun y ↦ R y + s • V y) z.2 *
      areaElement (fun y ↦ R y + s • V y) z.2) (Φ' (ι z)) z.1 := fun z hzW ↦ by
    have hdΦ := (((hΦ.differentiableOn one_ne_zero _ hzW.2).differentiableAt
      (hΩ.mem_nhds hzW.2)).hasFDerivAt).comp_hasDerivAt z.1
      (HasDerivAt.prodMk (hasDerivAt_id z.1) (hasDerivAt_const z.1 (J z.2)))
    have hopen_slice : IsOpen {s : ℝ | (s, z.2) ∈ W} :=
      hW.preimage (continuous_id.prodMk continuous_const)
    exact hdΦ.congr_of_eventuallyEq
      (Eventually.mono (hopen_slice.mem_nhds hzW) fun s hs ↦ (hΦ_eq (s, z.2) hs).symm)
  obtain ⟨u, v, huo, _, hu0, hvK, huv⟩ := generalized_tube_lemma isCompact_singleton hK hW hsubW
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.mp (huo.mem_nhds (hu0 (Set.mem_singleton 0)))
  let δ := δ₀ / 2; have hδ : 0 < δ := half_pos hδ₀
  have hKW : Metric.closedBall (0 : ℝ) δ ×ˢ K ⊆ W := fun z hz ↦
    huv ⟨hball (Metric.closedBall_subset_ball (half_lt_self hδ₀) hz.1), hvK hz.2⟩
  have hι_KW : Set.MapsTo ι (Metric.closedBall (0 : ℝ) δ ×ˢ K) Ω := fun _ hz ↦ (hKW hz).2
  have hι_cK : ContinuousOn ι (Metric.closedBall (0 : ℝ) δ ×ˢ K) := hι_c.mono fun _ hz ↦ (hKW hz).1
  have hG'_cK : ContinuousOn (fun z : ℝ × ℝ² ↦ Φ' (ι z)) (Metric.closedBall (0 : ℝ) δ ×ˢ K) :=
    hΦ'_c.comp hι_cK hι_KW
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) δ).prod hK).exists_bound_of_continuousOn hG'_cK
  refine ⟨δ, C, fun t q ↦ Φ' (ι (t, q)), hδ, ?_, hG'_cK,
    fun t ht q hq ↦ hC (t, q) ⟨ht, hq⟩, fun t ht q hq ↦ hΦ_deriv (t, q) (hKW ⟨ht, hq⟩)⟩
  exact (hΦ.continuousOn.comp hι_cK hι_KW).congr fun z hz ↦ (hΦ_eq z (hKW hz)).symm

end MeanCurvatureIntegrandRegularity

/-! ### First variation of total mean curvature on curvature-line patches -/

section PatchMeanCurvatureVariation

/-- Total mean curvature `∬_{[a₁,b₁]×[a₂,b₂]} H dA` on a coordinate rectangle. -/
def patchMeanCurvature (R : ℝ² → ℝ³) (a₁ b₁ a₂ b₂ : ℝ) : ℝ :=
  patchIntegral R a₁ b₁ a₂ b₂ (meanCurvature R)

/-- Defining formula for `Papers.arxiv_2401_07486.patchMeanCurvature`. -/
theorem patchMeanCurvature_def (R : ℝ² → ℝ³) (a₁ b₁ a₂ b₂ : ℝ) :
    patchMeanCurvature R a₁ b₁ a₂ b₂ = patchIntegral R a₁ b₁ a₂ b₂ (meanCurvature R) := rfl

private lemma contDiff_toLp_pair (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun z : ℝ × ℝ ↦ (toLp 2 ![z.1, z.2] : ℝ²)) := by
  rw [show (fun z : ℝ × ℝ ↦ (toLp 2 ![z.1, z.2] : ℝ²)) =
      fun z ↦ z.1 • EuclideanSpace.single 0 1 + z.2 • EuclideanSpace.single 1 1 by
    funext z; ext k; fin_cases k <;> simp]
  exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)

private lemma continuousOn_rect_comp {f : ℝ² → ℝ} {S : Set ℝ²} {a₁ b₁ a₂ b₂ : ℝ}
    (hsub : coordRect a₁ b₁ a₂ b₂ ⊆ S) (hf : ContinuousOn f S) :
    ContinuousOn (fun z : ℝ × ℝ ↦ f (toLp 2 ![z.1, z.2])) (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) :=
  hf.comp (contDiff_toLp_pair ∞).continuous.continuousOn fun _ hz ↦ hsub ⟨hz.1, hz.2⟩

private lemma isCompact_coordRect (a₁ b₁ a₂ b₂ : ℝ) : IsCompact (coordRect a₁ b₁ a₂ b₂) := by
  have heq : coordRect a₁ b₁ a₂ b₂ =
      (fun z : ℝ × ℝ ↦ (toLp 2 ![z.1, z.2] : ℝ²)) '' (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) := by
    ext q; simp only [coordRect_def, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod]
    refine ⟨fun hq ↦ ⟨(q 0, q 1), hq, by ext k; fin_cases k <;> rfl⟩, ?_⟩
    rintro ⟨⟨α, β⟩, ⟨hα, hβ⟩, rfl⟩; exact ⟨hα, hβ⟩
  rw [heq]; exact (isCompact_Icc.prod isCompact_Icc).image (contDiff_toLp_pair ∞).continuous

private lemma continuousOn_intervalIntegral_fst {g : ℝ × ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (ha₂ : a₂ ≤ b₂) (hg : ContinuousOn g (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂)) :
    ContinuousOn (fun α ↦ ∫ β in a₂..b₂, g (α, β)) (Set.Icc a₁ b₁) := by
  simp_rw [intervalIntegral.integral_of_le ha₂]
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg
  refine MeasureTheory.continuousOn_of_dominated (μ := volume.restrict (Set.Ioc a₂ b₂))
    (bound := fun _ ↦ C) ?_ ?_ (integrableOn_const (by simp)) ?_
  · intro α hα
    exact ((hg.comp (continuous_const.prodMk continuous_id).continuousOn
      fun β hβ ↦ ⟨hα, hβ⟩).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · intro α hα; filter_upwards [ae_restrict_mem measurableSet_Ioc] with β hβ
    exact hC (α, β) ⟨hα, Set.Ioc_subset_Icc_self hβ⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with β hβ
    exact hg.comp (continuous_id.prodMk continuous_const).continuousOn
      fun α hα ↦ ⟨hα, Set.Ioc_subset_Icc_self hβ⟩

private lemma doubleIntegral_add_of_continuousOn {f g : ℝ × ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (hf : ContinuousOn f (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂))
    (hg : ContinuousOn g (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂)) :
    (∫ α in a₁..b₁, ∫ β in a₂..b₂, (f (α, β) + g (α, β))) =
      (∫ α in a₁..b₁, ∫ β in a₂..b₂, f (α, β)) + (∫ α in a₁..b₁, ∫ β in a₂..b₂, g (α, β)) := by
  have hin : ∀ α ∈ Set.uIcc a₁ b₁,
      (∫ β in a₂..b₂, (f (α, β) + g (α, β))) =
        (∫ β in a₂..b₂, f (α, β)) + (∫ β in a₂..b₂, g (α, β)) := by
    intro α hα; rw [Set.uIcc_of_le ha₁] at hα
    exact intervalIntegral.integral_add
      ((hf.comp (continuous_const.prodMk continuous_id).continuousOn
        fun β hβ ↦ ⟨hα, by rwa [Set.uIcc_of_le ha₂] at hβ⟩).intervalIntegrable (μ := volume))
      ((hg.comp (continuous_const.prodMk continuous_id).continuousOn
        fun β hβ ↦ ⟨hα, by rwa [Set.uIcc_of_le ha₂] at hβ⟩).intervalIntegrable (μ := volume))
  rw [intervalIntegral.integral_congr hin]
  exact intervalIntegral.integral_add
    ((continuousOn_intervalIntegral_fst ha₂ hf).intervalIntegrable_of_Icc ha₁)
    ((continuousOn_intervalIntegral_fst ha₂ hg).intervalIntegrable_of_Icc ha₁)

private lemma hasDerivAt_singleIntegral_of_bound (F F' : ℝ → ℝ → ℝ) (B : ℝ) {t₀ r a b : ℝ}
    (hr : 0 < r) (hab : a ≤ b)
    (hF : ∀ t ∈ Metric.closedBall t₀ r, ContinuousOn (F t) (Set.Icc a b))
    (hF' : ContinuousOn (F' t₀) (Set.Icc a b))
    (hB : ∀ t ∈ Metric.closedBall t₀ r, ∀ x ∈ Set.Icc a b, ‖F' t x‖ ≤ B)
    (hd : ∀ t ∈ Metric.closedBall t₀ r, ∀ x ∈ Set.Icc a b, HasDerivAt (F · x) (F' t x) t) :
    HasDerivAt (fun t ↦ ∫ x in a..b, F t x) (∫ x in a..b, F' t₀ x) t₀ := by
  have ht₀ : t₀ ∈ Metric.closedBall t₀ r := Metric.mem_closedBall_self hr.le
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := a) (b := b) (F := F) (F' := F') (bound := fun _ ↦ B)
    (Metric.closedBall_mem_nhds t₀ hr) ?_ (hF t₀ ht₀ |>.intervalIntegrable_of_Icc hab) ?_ ?_
    intervalIntegrable_const ?_).2
  · filter_upwards [Metric.closedBall_mem_nhds t₀ hr] with t ht
    exact ((hF t ht).mono (by rw [Set.uIoc_of_le hab]; exact Set.Ioc_subset_Icc_self))
      |>.aestronglyMeasurable measurableSet_uIoc
  · exact (hF'.mono (by rw [Set.uIoc_of_le hab]; exact Set.Ioc_subset_Icc_self))
      |>.aestronglyMeasurable measurableSet_uIoc
  · exact Filter.Eventually.of_forall fun x hx t ht ↦
      hB t ht x (Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le hab] at hx))
  · exact Filter.Eventually.of_forall fun x hx t ht ↦
      hd t ht x (Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le hab] at hx))

private lemma hasDerivAt_doubleIntegral_of_tube {G G' : ℝ → ℝ² → ℝ} {δ C a₁ b₁ a₂ b₂ : ℝ}
    (hδ : 0 < δ) (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (hG : ContinuousOn (fun z : ℝ × ℝ² ↦ G z.1 z.2)
      (Metric.closedBall 0 δ ×ˢ coordRect a₁ b₁ a₂ b₂))
    (hG' : ContinuousOn (fun z : ℝ × ℝ² ↦ G' z.1 z.2)
      (Metric.closedBall 0 δ ×ˢ coordRect a₁ b₁ a₂ b₂))
    (hB : ∀ t ∈ Metric.closedBall (0 : ℝ) δ, ∀ q ∈ coordRect a₁ b₁ a₂ b₂, ‖G' t q‖ ≤ C)
    (hd : ∀ t ∈ Metric.closedBall (0 : ℝ) δ, ∀ q ∈ coordRect a₁ b₁ a₂ b₂,
      HasDerivAt (fun s : ℝ ↦ G s q) (G' t q) t) :
    HasDerivAt (fun t : ℝ ↦ ∫ α in a₁..b₁, ∫ β in a₂..b₂, G t (toLp 2 ![α, β]))
      (∫ α in a₁..b₁, ∫ β in a₂..b₂, G' 0 (toLp 2 ![α, β])) 0 := by
  have hsub_ball : ∀ t₁ ∈ Metric.closedBall (0 : ℝ) (δ / 2),
      Metric.closedBall t₁ (δ / 2) ⊆ Metric.closedBall (0 : ℝ) δ := fun t₁ ht₁ s hs ↦ by
    rw [Metric.mem_closedBall] at ht₁ hs ⊢
    exact (dist_triangle s t₁ 0).trans ((add_le_add hs ht₁).trans_eq (add_halves δ))
  have hslice_G : ∀ t ∈ Metric.closedBall (0 : ℝ) δ,
      ContinuousOn (fun z : ℝ × ℝ ↦ G t (toLp 2 ![z.1, z.2])) (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) :=
    fun t ht ↦ hG.comp (continuous_const.prodMk (contDiff_toLp_pair ∞).continuous).continuousOn
      fun z hz ↦ ⟨ht, hz.1, hz.2⟩
  have hslice_G' : ∀ t ∈ Metric.closedBall (0 : ℝ) δ,
      ContinuousOn (fun z : ℝ × ℝ ↦ G' t (toLp 2 ![z.1, z.2])) (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) :=
    fun t ht ↦ hG'.comp (continuous_const.prodMk (contDiff_toLp_pair ∞).continuous).continuousOn
      fun z hz ↦ ⟨ht, hz.1, hz.2⟩
  refine hasDerivAt_singleIntegral_of_bound (fun t α ↦ ∫ β in a₂..b₂, G t (toLp 2 ![α, β]))
    (fun t α ↦ ∫ β in a₂..b₂, G' t (toLp 2 ![α, β])) (C * (b₂ - a₂)) (half_pos hδ) ha₁
    (fun t₁ ht₁ ↦ continuousOn_intervalIntegral_fst ha₂
      (hslice_G t₁ (hsub_ball t₁ ht₁ (Metric.mem_closedBall_self (half_pos hδ).le))))
    (continuousOn_intervalIntegral_fst ha₂ (hslice_G' 0 (Metric.mem_closedBall_self hδ.le)))
    (fun t₁ ht₁ α hα ↦ ?_) (fun t₁ ht₁ α hα ↦ ?_)
  · have ht₁_δ := hsub_ball t₁ ht₁ (Metric.mem_closedBall_self (half_pos hδ).le)
    simpa [abs_of_nonneg (sub_nonneg.mpr ha₂), mul_comm] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := a₂) (b := b₂)
        (f := fun β ↦ G' t₁ (toLp 2 ![α, β])) (C := C) fun β hβ ↦
          hB t₁ ht₁_δ (toLp 2 ![α, β])
            ⟨hα, Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le ha₂] at hβ)⟩
  · have ht₁_δ := hsub_ball t₁ ht₁ (Metric.mem_closedBall_self (half_pos hδ).le)
    exact hasDerivAt_singleIntegral_of_bound
      (fun s β ↦ G s (toLp 2 ![α, β])) (fun s β ↦ G' s (toLp 2 ![α, β])) C (half_pos hδ) ha₂
      (fun s hs ↦ (hslice_G s (hsub_ball t₁ ht₁ hs)).comp
        (continuous_const.prodMk continuous_id).continuousOn fun β hβ ↦ ⟨hα, hβ⟩)
      ((hslice_G' t₁ ht₁_δ).comp (continuous_const.prodMk continuous_id).continuousOn
        fun β hβ ↦ ⟨hα, hβ⟩)
      (fun s hs β hβ ↦ hB s (hsub_ball t₁ ht₁ hs) (toLp 2 ![α, β]) ⟨hα, hβ⟩)
      (fun s hs β hβ ↦ hd s (hsub_ball t₁ ht₁ hs) (toLp 2 ![α, β]) ⟨hα, hβ⟩)

private lemma continuousOn_areaElement_of {R : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hR : ContDiffOn ℝ 2 R U) : ContinuousOn (areaElement R) U := by
  rw [funext (areaElement_eq_norm_normalCross R)]
  exact fun p hp ↦
    (contDiffAt_normalCross (m := 1) ((hR p hp).contDiffAt (hU.mem_nhds hp))).continuousAt.norm
      |>.continuousWithinAt

private lemma continuousOn_curvatureLineDiv_of {R W : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hR : ContDiffOn ℝ 2 R U) (hcurv : IsCurvatureLineOn R U)
    (hW : ContDiffOn ℝ 1 W U) : ContinuousOn (curvatureLineDiv R W) U := by
  have hnc : ∀ p ∈ U, normalCross R p ≠ 0 := fun p hp ↦ (hcurv p hp).1
  have hA1 : ContDiffOn ℝ 1 (scaleFactor1 R) U := fun p hp ↦
    (contDiffAt_scaleFactor1 ((hR p hp).contDiffAt (hU.mem_nhds hp)) (hnc p hp)).contDiffWithinAt
  have hA2 : ContDiffOn ℝ 1 (scaleFactor2 R) U := fun p hp ↦
    (contDiffAt_scaleFactor2 ((hR p hp).contDiffAt (hU.mem_nhds hp)) (hnc p hp)).contDiffWithinAt
  have he1 : ContDiffOn ℝ 1 (unitTangent1 R) U := fun p hp ↦
    (contDiffAt_unitTangent1 ((hR p hp).contDiffAt (hU.mem_nhds hp)) (hnc p hp)).contDiffWithinAt
  have he2 : ContDiffOn ℝ 1 (unitTangent2 R) U := fun p hp ↦
    (contDiffAt_unitTangent2 ((hR p hp).contDiffAt (hU.mem_nhds hp)) (hnc p hp)).contDiffWithinAt
  have hpd : ∀ (i : Fin 2) (f : ℝ² → ℝ), ContDiffOn ℝ 1 f U →
      ContinuousOn (Curvilinear.partialDeriv i f) U := fun i f hf ↦ by
    rw [funext fun q ↦ Curvilinear.partialDeriv_eq_fderiv i f q]
    exact (hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
      (continuousOn_const (c := EuclideanSpace.single i 1))
  rw [funext (curvatureLineDiv_def R W)]
  exact ((hA1.continuousOn.mul hA2.continuousOn).inv₀ fun p hp ↦
      (mul_pos (hcurv p hp).scaleFactor1_pos (hcurv p hp).scaleFactor2_pos).ne').mul
    ((hpd 0 _ ((hW.inner ℝ he1).mul hA2)).add (hpd 1 _ ((hW.inner ℝ he2).mul hA1)))

/-- First variation of total mean curvature on a compact curvature-line coordinate rectangle
`coordRect a₁ b₁ a₂ b₂ ⊆ U`:
`d/dt|_{t=0} patchMeanCurvature (R + t • V) a₁ b₁ a₂ b₂ =
  -patchIntegral R a₁ b₁ a₂ b₂ (fun q ↦ gaussCurvature R q * normalComp R V q) +
    patchBoundaryFlux R a₁ b₁ a₂ b₂ (meanCurvatureFluxVec R V)`. -/
theorem hasDerivAt_patchMeanCurvature {R V : ℝ² → ℝ³} {U : Set ℝ²} {a₁ b₁ a₂ b₂ : ℝ}
    (hU : IsOpen U) (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (hsub : coordRect a₁ b₁ a₂ b₂ ⊆ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) :
    HasDerivAt (fun t : ℝ ↦ patchMeanCurvature (fun q ↦ R q + t • V q) a₁ b₁ a₂ b₂)
      (-patchIntegral R a₁ b₁ a₂ b₂ (fun q ↦ gaussCurvature R q * normalComp R V q) +
        patchBoundaryFlux R a₁ b₁ a₂ b₂ (meanCurvatureFluxVec R V)) 0 := by
  have hnc : ∀ p ∈ U, normalCross R p ≠ 0 := fun p hp ↦ (hcurv p hp).1
  have hR2 : ContDiffOn ℝ 2 R U := hR.of_le (by norm_num)
  obtain ⟨δ, C, G', hδ, hG_c, hG'_c, hB, hd_tube⟩ :=
    exists_hasDerivAt_meanCurvature_mul_areaElement_bound hU
      (isCompact_coordRect a₁ b₁ a₂ b₂) hsub hR2 hnc hV
  have hdiff := hasDerivAt_doubleIntegral_of_tube hδ ha₁ ha₂ hG_c hG'_c hB hd_tube
  have hflux_cd := contDiffOn_meanCurvatureFluxVec hU hR hcurv hV
  have hdiv := patchIntegral_curvatureLineDiv_eq_patchBoundaryFlux hU ha₁ ha₂ hsub hR2 hcurv
    hflux_cd
  have hfn : (fun t : ℝ ↦ patchMeanCurvature (fun q ↦ R q + t • V q) a₁ b₁ a₂ b₂) =
      fun t : ℝ ↦ ∫ α in a₁..b₁, ∫ β in a₂..b₂,
        meanCurvature (fun y ↦ R y + t • V y) (toLp 2 ![α, β]) *
          areaElement (fun y ↦ R y + t • V y) (toLp 2 ![α, β]) := by
    funext t; rw [patchMeanCurvature_def, patchIntegral_def]
  rw [hfn]; refine hdiff.congr_deriv ?_
  have h0_δ : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) δ := Metric.mem_closedBall_self hδ.le
  have hpt : ∀ α ∈ Set.uIcc a₁ b₁, ∀ β ∈ Set.uIcc a₂ b₂,
      G' 0 (toLp 2 ![α, β]) =
        curvatureLineDiv R (meanCurvatureFluxVec R V) (toLp 2 ![α, β]) *
            areaElement R (toLp 2 ![α, β]) +
          (-(gaussCurvature R (toLp 2 ![α, β]) * normalComp R V (toLp 2 ![α, β])) *
            areaElement R (toLp 2 ![α, β])) := by
    intro α hα β hβ
    rw [Set.uIcc_of_le ha₁] at hα; rw [Set.uIcc_of_le ha₂] at hβ
    have hqK : toLp 2 ![α, β] ∈ coordRect a₁ b₁ a₂ b₂ := ⟨hα, hβ⟩
    have hu := (hd_tube 0 h0_δ (toLp 2 ![α, β]) hqK).unique
      (hasDerivAt_meanCurvature_mul_areaElement hU (hsub hqK) hR hcurv hV)
    linarith
  rw [intervalIntegral.integral_congr fun α hα ↦ intervalIntegral.integral_congr (hpt α hα)]
  have hvn_c : ContinuousOn (normalComp R V) U := by
    rw [funext (normalComp_def R V)]
    exact hV.continuousOn.inner (contDiffOn_unitNormal_of (m := 1) hU hR2 hnc).continuousOn
  have hc1 := continuousOn_rect_comp
    (f := fun q ↦ curvatureLineDiv R (meanCurvatureFluxVec R V) q * areaElement R q) hsub
    ((continuousOn_curvatureLineDiv_of hU hR2 hcurv hflux_cd).mul
      (continuousOn_areaElement_of hU hR2))
  have hc2 := continuousOn_rect_comp
    (f := fun q ↦ -(gaussCurvature R q * normalComp R V q) * areaElement R q) hsub
    ((((continuousOn_gaussCurvature hU hR2 hnc).mul hvn_c).neg).mul
      (continuousOn_areaElement_of hU hR2))
  have hsplit := doubleIntegral_add_of_continuousOn ha₁ ha₂ hc1 hc2; dsimp only at hsplit
  rw [hsplit, ← patchIntegral_def, hdiv]
  have hneg_int :
      (∫ α in a₁..b₁, ∫ β in a₂..b₂,
        -(gaussCurvature R (toLp 2 ![α, β]) * normalComp R V (toLp 2 ![α, β])) *
          areaElement R (toLp 2 ![α, β])) =
      -patchIntegral R a₁ b₁ a₂ b₂ (fun q ↦ gaussCurvature R q * normalComp R V q) := by
    rw [patchIntegral_def, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun α _ ↦ ?_
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun β _ ↦ by ring
  rw [hneg_int]; ring

end PatchMeanCurvatureVariation

/-! ### Linear Weingarten functional, first variation, and equilibrium condition -/

section LinearWeingartenEquilibrium

/-- Boundary conormal flux vector field
`a • ((1 / 2) • ∇ vₙ + H • η) + b • η + (c / 3) • (⟨R, N⟩ • η - vₙ • R)`
for the linear Weingarten functional. -/
def weingartenFluxVec (a b c : ℝ) (R V : ℝ² → ℝ³) (q : ℝ²) : ℝ³ :=
  a • meanCurvatureFluxVec R V q + b • tangentialPart R V q +
    (c / 3 : ℝ) • (inner ℝ (R q) (unitNormal R q) • tangentialPart R V q -
      normalComp R V q • R q)

/-- Defining formula for `Papers.arxiv_2401_07486.weingartenFluxVec`. -/
theorem weingartenFluxVec_def (a b c : ℝ) (R V : ℝ² → ℝ³) (q : ℝ²) :
    weingartenFluxVec a b c R V q =
      a • meanCurvatureFluxVec R V q + b • tangentialPart R V q +
        (c / 3 : ℝ) • (inner ℝ (R q) (unitNormal R q) • tangentialPart R V q -
          normalComp R V q • R q) := rfl

/-- Linear Weingarten patch functional `E = ∬ (a H + b) dA + c V` on `[a₁, b₁] × [a₂, b₂]`. -/
def patchWeingartenEnergy (a b c : ℝ) (R : ℝ² → ℝ³) (a₁ b₁ a₂ b₂ : ℝ) : ℝ :=
  patchIntegral R a₁ b₁ a₂ b₂ (fun q ↦ a * meanCurvature R q + b) +
    c * patchVolume R a₁ b₁ a₂ b₂

/-- Defining formula for `Papers.arxiv_2401_07486.patchWeingartenEnergy`. -/
theorem patchWeingartenEnergy_def (a b c : ℝ) (R : ℝ² → ℝ³) (a₁ b₁ a₂ b₂ : ℝ) :
    patchWeingartenEnergy a b c R a₁ b₁ a₂ b₂ =
      patchIntegral R a₁ b₁ a₂ b₂ (fun q ↦ a * meanCurvature R q + b) +
        c * patchVolume R a₁ b₁ a₂ b₂ := rfl

private lemma patchWeingartenEnergy_eq_of_continuousOn (a b c : ℝ) (σ : ℝ² → ℝ³)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (hHA : ContinuousOn (fun q ↦ meanCurvature σ q * areaElement σ q) (coordRect a₁ b₁ a₂ b₂))
    (hA : ContinuousOn (areaElement σ) (coordRect a₁ b₁ a₂ b₂)) :
    patchWeingartenEnergy a b c σ a₁ b₁ a₂ b₂ =
      a * patchMeanCurvature σ a₁ b₁ a₂ b₂ + b * patchArea σ a₁ b₁ a₂ b₂ +
        c * patchVolume σ a₁ b₁ a₂ b₂ := by
  rw [patchWeingartenEnergy_def, patchIntegral_def, patchMeanCurvature_def, patchIntegral_def,
    patchArea_def]
  congr 1
  have hcongr : (∫ α in a₁..b₁, ∫ β in a₂..b₂,
      (a * meanCurvature σ (toLp 2 ![α, β]) + b) * areaElement σ (toLp 2 ![α, β])) =
      ∫ α in a₁..b₁, ∫ β in a₂..b₂,
        (a * (meanCurvature σ (toLp 2 ![α, β]) * areaElement σ (toLp 2 ![α, β])) +
          b * areaElement σ (toLp 2 ![α, β])) :=
    intervalIntegral.integral_congr fun α _ ↦ intervalIntegral.integral_congr fun β _ ↦ by ring
  have hc1 : ContinuousOn
      (fun z : ℝ × ℝ ↦ a * (meanCurvature σ (toLp 2 ![z.1, z.2]) *
        areaElement σ (toLp 2 ![z.1, z.2]))) (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) :=
    continuousOn_const.mul (continuousOn_rect_comp Subset.rfl hHA)
  have hc2 : ContinuousOn (fun z : ℝ × ℝ ↦ b * areaElement σ (toLp 2 ![z.1, z.2]))
      (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) :=
    continuousOn_const.mul (continuousOn_rect_comp Subset.rfl hA)
  have hsplit := doubleIntegral_add_of_continuousOn ha₁ ha₂ hc1 hc2; dsimp only at hsplit
  rw [hcongr, hsplit]
  simp_rw [intervalIntegral.integral_const_mul]

/-- Decomposition of `patchWeingartenEnergy` into weighted total mean curvature, area, and
enclosed volume on a compact curvature-line coordinate rectangle. -/
theorem patchWeingartenEnergy_eq (a b c : ℝ) {R : ℝ² → ℝ³} {U : Set ℝ²} {a₁ b₁ a₂ b₂ : ℝ}
    (hU : IsOpen U) (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (hsub : coordRect a₁ b₁ a₂ b₂ ⊆ U) (hR : ContDiffOn ℝ 2 R U) (hcurv : IsCurvatureLineOn R U) :
    patchWeingartenEnergy a b c R a₁ b₁ a₂ b₂ =
      a * patchMeanCurvature R a₁ b₁ a₂ b₂ + b * patchArea R a₁ b₁ a₂ b₂ +
        c * patchVolume R a₁ b₁ a₂ b₂ := by
  have hnc : ∀ p ∈ U, normalCross R p ≠ 0 := fun p hp ↦ (hcurv p hp).1
  have hA := continuousOn_areaElement_of hU hR
  exact patchWeingartenEnergy_eq_of_continuousOn a b c R ha₁ ha₂
    (((continuousOn_meanCurvature hU hR hnc).mul hA).mono hsub) (hA.mono hsub)

private lemma patchIntegral_linear3 {R : ℝ² → ℝ³} {U : Set ℝ²} {a₁ b₁ a₂ b₂ : ℝ}
    (c₁ c₂ c₃ : ℝ) {f₁ f₂ f₃ : ℝ² → ℝ}
    (hU : IsOpen U) (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂) (hsub : coordRect a₁ b₁ a₂ b₂ ⊆ U)
    (hR : ContDiffOn ℝ 2 R U)
    (hf₁ : ContinuousOn f₁ U) (hf₂ : ContinuousOn f₂ U) (hf₃ : ContinuousOn f₃ U) :
    patchIntegral R a₁ b₁ a₂ b₂ (fun q ↦ c₁ * f₁ q + c₂ * f₂ q + c₃ * f₃ q) =
      c₁ * patchIntegral R a₁ b₁ a₂ b₂ f₁ + c₂ * patchIntegral R a₁ b₁ a₂ b₂ f₂ +
        c₃ * patchIntegral R a₁ b₁ a₂ b₂ f₃ := by
  have hA := continuousOn_areaElement_of hU hR
  have hc1 := continuousOn_rect_comp (f := fun q ↦ c₁ * f₁ q * areaElement R q) hsub
    ((continuousOn_const.mul hf₁).mul hA)
  have hc2 := continuousOn_rect_comp (f := fun q ↦ c₂ * f₂ q * areaElement R q) hsub
    ((continuousOn_const.mul hf₂).mul hA)
  have hc3 := continuousOn_rect_comp (f := fun q ↦ c₃ * f₃ q * areaElement R q) hsub
    ((continuousOn_const.mul hf₃).mul hA)
  have hcongr : patchIntegral R a₁ b₁ a₂ b₂ (fun q ↦ c₁ * f₁ q + c₂ * f₂ q + c₃ * f₃ q) =
      ∫ α in a₁..b₁, ∫ β in a₂..b₂,
        ((c₁ * f₁ (toLp 2 ![α, β]) * areaElement R (toLp 2 ![α, β]) +
          c₂ * f₂ (toLp 2 ![α, β]) * areaElement R (toLp 2 ![α, β])) +
          c₃ * f₃ (toLp 2 ![α, β]) * areaElement R (toLp 2 ![α, β])) := by
    rw [patchIntegral_def]
    exact intervalIntegral.integral_congr fun α _ ↦
      intervalIntegral.integral_congr fun β _ ↦ by ring
  have hc12 : ContinuousOn
      (fun z : ℝ × ℝ ↦ c₁ * f₁ (toLp 2 ![z.1, z.2]) * areaElement R (toLp 2 ![z.1, z.2]) +
        c₂ * f₂ (toLp 2 ![z.1, z.2]) * areaElement R (toLp 2 ![z.1, z.2]))
      (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) := hc1.add hc2
  have hs123 := doubleIntegral_add_of_continuousOn ha₁ ha₂ hc12 hc3
  have hs12 := doubleIntegral_add_of_continuousOn ha₁ ha₂ hc1 hc2
  dsimp only at hs123 hs12
  rw [hcongr, hs123, hs12, patchIntegral_def, patchIntegral_def, patchIntegral_def]
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul]

private lemma patchBoundaryFlux_linear3 {R W₁ W₂ W₃ : ℝ² → ℝ³} {U : Set ℝ²} {a₁ b₁ a₂ b₂ : ℝ}
    (c₁ c₂ c₃ : ℝ) (hU : IsOpen U) (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (hsub : coordRect a₁ b₁ a₂ b₂ ⊆ U) (hR : ContDiffOn ℝ 2 R U)
    (hnc : ∀ p ∈ U, normalCross R p ≠ 0)
    (hW₁ : ContinuousOn W₁ U) (hW₂ : ContinuousOn W₂ U) (hW₃ : ContinuousOn W₃ U) :
    patchBoundaryFlux R a₁ b₁ a₂ b₂ (fun q ↦ c₁ • W₁ q + c₂ • W₂ q + c₃ • W₃ q) =
      c₁ * patchBoundaryFlux R a₁ b₁ a₂ b₂ W₁ + c₂ * patchBoundaryFlux R a₁ b₁ a₂ b₂ W₂ +
        c₃ * patchBoundaryFlux R a₁ b₁ a₂ b₂ W₃ := by
  have he1 : ContinuousOn (unitTangent1 R) U := fun p hp ↦
    (contDiffAt_unitTangent1 (m := 1) ((hR p hp).contDiffAt (hU.mem_nhds hp))
      (hnc p hp)).continuousAt.continuousWithinAt
  have he2 : ContinuousOn (unitTangent2 R) U := fun p hp ↦
    (contDiffAt_unitTangent2 (m := 1) ((hR p hp).contDiffAt (hU.mem_nhds hp))
      (hnc p hp)).continuousAt.continuousWithinAt
  have hA1 : ContinuousOn (scaleFactor1 R) U := fun p hp ↦
    (contDiffAt_scaleFactor1 (m := 1) ((hR p hp).contDiffAt (hU.mem_nhds hp))
      (hnc p hp)).continuousAt.continuousWithinAt
  have hA2 : ContinuousOn (scaleFactor2 R) U := fun p hp ↦
    (contDiffAt_scaleFactor2 (m := 1) ((hR p hp).contDiffAt (hU.mem_nhds hp))
      (hnc p hp)).continuousAt.continuousWithinAt
  have hedge : ∀ {u₁ u₂ : ℝ} {γ : ℝ → ℝ²} {e : ℝ² → ℝ³} {A : ℝ² → ℝ},
      Continuous γ → (∀ s ∈ Set.uIcc u₁ u₂, γ s ∈ U) → ContinuousOn e U → ContinuousOn A U →
      (∫ s in u₁..u₂, inner ℝ (c₁ • W₁ (γ s) + c₂ • W₂ (γ s) + c₃ • W₃ (γ s)) (e (γ s)) *
          A (γ s)) =
        c₁ * (∫ s in u₁..u₂, inner ℝ (W₁ (γ s)) (e (γ s)) * A (γ s)) +
        c₂ * (∫ s in u₁..u₂, inner ℝ (W₂ (γ s)) (e (γ s)) * A (γ s)) +
        c₃ * (∫ s in u₁..u₂, inner ℝ (W₃ (γ s)) (e (γ s)) * A (γ s)) := by
    intro u₁ u₂ γ e A hγ hγU he hA
    have mk_int : ∀ {W : ℝ² → ℝ³} (c : ℝ), ContinuousOn W U →
        IntervalIntegrable (fun s ↦ c * (inner ℝ (W (γ s)) (e (γ s)) * A (γ s))) volume u₁ u₂ :=
      fun c hW ↦ (continuousOn_const.mul (((hW.inner he).mul hA).comp hγ.continuousOn hγU))
        |>.intervalIntegrable (μ := volume)
    have hi1 := mk_int c₁ hW₁; have hi2 := mk_int c₂ hW₂; have hi3 := mk_int c₃ hW₃
    have hi12 : IntervalIntegrable
        (fun s ↦ c₁ * (inner ℝ (W₁ (γ s)) (e (γ s)) * A (γ s)) +
          c₂ * (inner ℝ (W₂ (γ s)) (e (γ s)) * A (γ s))) volume u₁ u₂ := hi1.add hi2
    have hcongr : (∫ s in u₁..u₂,
        inner ℝ (c₁ • W₁ (γ s) + c₂ • W₂ (γ s) + c₃ • W₃ (γ s)) (e (γ s)) * A (γ s)) =
        ∫ s in u₁..u₂, ((c₁ * (inner ℝ (W₁ (γ s)) (e (γ s)) * A (γ s)) +
          c₂ * (inner ℝ (W₂ (γ s)) (e (γ s)) * A (γ s))) +
          c₃ * (inner ℝ (W₃ (γ s)) (e (γ s)) * A (γ s))) :=
      intervalIntegral.integral_congr fun s _ ↦ by
        simp only [inner_add_left, real_inner_smul_left]; ring
    rw [hcongr, intervalIntegral.integral_add hi12 hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hγv : ∀ x ∈ Set.Icc a₁ b₁, Continuous (fun β : ℝ ↦ (toLp 2 ![x, β] : ℝ²)) ∧
      ∀ β ∈ Set.uIcc a₂ b₂, toLp 2 ![x, β] ∈ U := fun x hx ↦
    ⟨(contDiff_toLp_pair ∞).continuous.comp (continuous_const.prodMk continuous_id),
      fun β hβ ↦ hsub ⟨hx, by rwa [Set.uIcc_of_le ha₂] at hβ⟩⟩
  have hγh : ∀ y ∈ Set.Icc a₂ b₂, Continuous (fun α : ℝ ↦ (toLp 2 ![α, y] : ℝ²)) ∧
      ∀ α ∈ Set.uIcc a₁ b₁, toLp 2 ![α, y] ∈ U := fun y hy ↦
    ⟨(contDiff_toLp_pair ∞).continuous.comp (continuous_id.prodMk continuous_const),
      fun α hα ↦ hsub ⟨by rwa [Set.uIcc_of_le ha₁] at hα, hy⟩⟩
  rw [patchBoundaryFlux_def, patchBoundaryFlux_def, patchBoundaryFlux_def, patchBoundaryFlux_def,
    hedge (hγv b₁ ⟨ha₁, le_rfl⟩).1 (hγv b₁ ⟨ha₁, le_rfl⟩).2 he1 hA2,
    hedge (hγv a₁ ⟨le_rfl, ha₁⟩).1 (hγv a₁ ⟨le_rfl, ha₁⟩).2 he1 hA2,
    hedge (hγh b₂ ⟨ha₂, le_rfl⟩).1 (hγh b₂ ⟨ha₂, le_rfl⟩).2 he2 hA1,
    hedge (hγh a₂ ⟨le_rfl, ha₂⟩).1 (hγh a₂ ⟨le_rfl, ha₂⟩).2 he2 hA1]
  ring

private lemma continuousOn_deform_areaElement {R V : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hR : ContDiffOn ℝ 2 R U) (hV : ContDiffOn ℝ 2 V U) (t : ℝ) :
    ContinuousOn (areaElement (fun y ↦ R y + t • V y)) U := by
  have ht0 : ContinuousOn (fun q ↦ paramTangent R q 0 + t • paramTangent V q 0) U :=
    ((contDiffOn_paramTangent_of (m := 1) hU hR 0).continuousOn).add
      ((continuousOn_const (c := t)).smul
        (contDiffOn_paramTangent_of (m := 1) hU hV 0).continuousOn)
  have ht1 : ContinuousOn (fun q ↦ paramTangent R q 1 + t • paramTangent V q 1) U :=
    ((contDiffOn_paramTangent_of (m := 1) hU hR 1).continuousOn).add
      ((continuousOn_const (c := t)).smul
        (contDiffOn_paramTangent_of (m := 1) hU hV 1).continuousOn)
  have hcr : ContinuousOn (fun x : ℝ³ × ℝ³ ↦ (toLp 2 (ofLp x.1 ⨯₃ ofLp x.2) : ℝ³)) Set.univ :=
    (contDiff_cross3 contDiff_fst contDiff_snd).continuous.continuousOn
  refine ((hcr.comp (ht0.prodMk ht1) (mapsTo_univ _ _)).norm).congr fun q hq ↦ ?_
  dsimp only [Function.comp_apply]
  rw [areaElement_eq_norm_normalCross, normalCross_def,
    paramTangent_deform_eq hU hq hR hV t 0, paramTangent_deform_eq hU hq hR hV t 1]

/-- First variation of the linear Weingarten functional `E = ∬ (a H + b) dA + c V` on a compact
curvature-line coordinate rectangle `coordRect a₁ b₁ a₂ b₂ ⊆ U`:
`d/dt|_{t=0} patchWeingartenEnergy a b c (R + t • V) a₁ b₁ a₂ b₂ =
  -patchIntegral R a₁ b₁ a₂ b₂ (fun q ↦ (a K + 2 b H - c) vₙ) +
    patchBoundaryFlux R a₁ b₁ a₂ b₂ (weingartenFluxVec a b c R V)`. -/
theorem hasDerivAt_patchWeingartenEnergy (a b c : ℝ) {R V : ℝ² → ℝ³} {U : Set ℝ²}
    {a₁ b₁ a₂ b₂ : ℝ} (hU : IsOpen U) (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (hsub : coordRect a₁ b₁ a₂ b₂ ⊆ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) :
    HasDerivAt (fun t : ℝ ↦ patchWeingartenEnergy a b c (fun q ↦ R q + t • V q) a₁ b₁ a₂ b₂)
      (-patchIntegral R a₁ b₁ a₂ b₂
          (fun q ↦ (a * gaussCurvature R q + 2 * b * meanCurvature R q - c) * normalComp R V q) +
        patchBoundaryFlux R a₁ b₁ a₂ b₂ (weingartenFluxVec a b c R V)) 0 := by
  have hnc : ∀ p ∈ U, normalCross R p ≠ 0 := fun p hp ↦ (hcurv p hp).1
  have hR2 : ContDiffOn ℝ 2 R U := hR.of_le (by norm_num)
  obtain ⟨δ, _, _, hδ, hG_c, _, _, _⟩ := exists_hasDerivAt_meanCurvature_mul_areaElement_bound hU
    (isCompact_coordRect a₁ b₁ a₂ b₂) hsub hR2 hnc hV
  have hd_comb := (((hasDerivAt_patchMeanCurvature hU ha₁ ha₂ hsub hR hcurv hV).const_mul a).add
    ((hasDerivAt_patchArea hU ha₁ ha₂ hsub hR2 hcurv hV).const_mul b)).add
    ((hasDerivAt_patchVolume hU ha₁ ha₂ hsub hR2 hcurv hV).const_mul c)
  have hev : (fun t : ℝ ↦ patchWeingartenEnergy a b c (fun q ↦ R q + t • V q) a₁ b₁ a₂ b₂) =ᶠ[𝓝 0]
      (((fun t : ℝ ↦ a * patchMeanCurvature (fun q ↦ R q + t • V q) a₁ b₁ a₂ b₂) +
        fun t : ℝ ↦ b * patchArea (fun q ↦ R q + t • V q) a₁ b₁ a₂ b₂) +
        fun t : ℝ ↦ c * patchVolume (fun q ↦ R q + t • V q) a₁ b₁ a₂ b₂) := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hδ] with t ht
    rw [Pi.add_apply, Pi.add_apply]
    let emb : ℝ² → ℝ × ℝ² := fun q ↦ (t, q)
    have hemb : ContinuousOn emb (coordRect a₁ b₁ a₂ b₂) :=
      ((continuous_const (y := t)).prodMk continuous_id).continuousOn
    have hHA_t : ContinuousOn (fun q ↦ meanCurvature (fun y ↦ R y + t • V y) q *
        areaElement (fun y ↦ R y + t • V y) q) (coordRect a₁ b₁ a₂ b₂) :=
      (hG_c.comp hemb fun q hq ↦ ⟨ht, hq⟩).congr fun _ _ ↦ by rw [Function.comp_apply]
    exact patchWeingartenEnergy_eq_of_continuousOn a b c (fun q ↦ R q + t • V q) ha₁ ha₂ hHA_t
      ((continuousOn_deform_areaElement hU hR2 hV t).mono hsub)
  refine (hd_comb.congr_of_eventuallyEq hev).congr_deriv ?_
  have hN_c := (contDiffOn_unitNormal_of (m := 1) hU hR2 hnc).continuousOn
  have hvn_c : ContinuousOn (normalComp R V) U := by
    rw [funext (normalComp_def R V)]; exact hV.continuousOn.inner hN_c
  have hη_c := (contDiffOn_tangentialPart_c1 hU hR2 hnc (hV.of_le (by norm_num))).continuousOn
  have hKv_c : ContinuousOn (fun q ↦ gaussCurvature R q * normalComp R V q) U :=
    ((continuousOn_gaussCurvature hU hR2 hnc).mul hvn_c).congr fun _ _ ↦ by rw [Pi.mul_apply]
  have hHv_c : ContinuousOn (fun q ↦ meanCurvature R q * inner ℝ (V q) (unitNormal R q)) U :=
    ((continuousOn_meanCurvature hU hR2 hnc).mul (hV.continuousOn.inner hN_c)).congr
      fun _ _ ↦ by rw [Pi.mul_apply]
  let Z : ℝ² → ℝ³ := fun q ↦
    inner ℝ (R q) (unitNormal R q) • tangentialPart R V q - normalComp R V q • R q
  have hRN_c : ContinuousOn (fun q ↦ inner ℝ (R q) (unitNormal R q)) U :=
    hR2.continuousOn.inner hN_c
  have hZ_c : ContinuousOn Z U :=
    ((hRN_c.smul hη_c).sub (hvn_c.smul hR2.continuousOn)).congr
      fun _ _ ↦ by simp only [Z, Pi.sub_apply, Pi.smul_apply']
  have hfn : (fun q ↦
      (a * gaussCurvature R q + 2 * b * meanCurvature R q - c) * normalComp R V q) =
    fun q ↦ a * (gaussCurvature R q * normalComp R V q) +
      (2 * b) * (meanCurvature R q * inner ℝ (V q) (unitNormal R q)) +
      (-c) * normalComp R V q := by funext q; rw [normalComp_def]; ring
  have hint_eq := (congrArg (patchIntegral R a₁ b₁ a₂ b₂) hfn).trans
    (patchIntegral_linear3 a (2 * b) (-c) hU ha₁ ha₂ hsub hR2 hKv_c hHv_c hvn_c)
  have hflux_eq := (congrArg (patchBoundaryFlux R a₁ b₁ a₂ b₂)
      (funext (weingartenFluxVec_def a b c R V))).trans
    (patchBoundaryFlux_linear3 a b (c / 3) hU ha₁ ha₂ hsub hR2 hnc
      (contDiffOn_meanCurvatureFluxVec hU hR hcurv hV).continuousOn hη_c hZ_c)
  rw [hint_eq, hflux_eq]; ring

/-- Pointwise linear Weingarten condition `a * gaussCurvature R p + 2 * b * meanCurvature R p = c`
at `p : ℝ²`. -/
def IsLinearWeingartenAt (a b c : ℝ) (R : ℝ² → ℝ³) (p : ℝ²) : Prop :=
  a * gaussCurvature R p + 2 * b * meanCurvature R p = c

/-- Defining formula for `Papers.arxiv_2401_07486.IsLinearWeingartenAt`. -/
theorem isLinearWeingartenAt_def (a b c : ℝ) (R : ℝ² → ℝ³) (p : ℝ²) :
    IsLinearWeingartenAt a b c R p =
      (a * gaussCurvature R p + 2 * b * meanCurvature R p = c) := rfl

@[simp, grind =] theorem isLinearWeingartenAt_iff (a b c : ℝ) (R : ℝ² → ℝ³) (p : ℝ²) :
    IsLinearWeingartenAt a b c R p ↔
      a * gaussCurvature R p + 2 * b * meanCurvature R p = c := Iff.rfl

/-- `R : ℝ² → ℝ³` satisfies the linear Weingarten condition with constants `(a, b, c)` on
`S : Set ℝ²` if `IsLinearWeingartenAt a b c R p` holds at every `p ∈ S`. -/
def IsLinearWeingartenOn (a b c : ℝ) (R : ℝ² → ℝ³) (S : Set ℝ²) : Prop :=
  ∀ p ∈ S, IsLinearWeingartenAt a b c R p

/-- Defining formula for `Papers.arxiv_2401_07486.IsLinearWeingartenOn`. -/
theorem isLinearWeingartenOn_def (a b c : ℝ) (R : ℝ² → ℝ³) (S : Set ℝ²) :
    IsLinearWeingartenOn a b c R S = ∀ p ∈ S, IsLinearWeingartenAt a b c R p := rfl

@[simp, grind =] theorem isLinearWeingartenOn_iff (a b c : ℝ) (R : ℝ² → ℝ³) (S : Set ℝ²) :
    IsLinearWeingartenOn a b c R S ↔ ∀ p ∈ S, IsLinearWeingartenAt a b c R p := Iff.rfl

/-- Open coordinate rectangle `(a₁, b₁) × (a₂, b₂)` in `ℝ²`. -/
def rectInterior (a₁ b₁ a₂ b₂ : ℝ) : Set ℝ² :=
  {q : ℝ² | q 0 ∈ Set.Ioo a₁ b₁ ∧ q 1 ∈ Set.Ioo a₂ b₂}

/-- Defining formula for `Papers.arxiv_2401_07486.rectInterior`. -/
theorem rectInterior_def (a₁ b₁ a₂ b₂ : ℝ) :
    rectInterior a₁ b₁ a₂ b₂ = {q : ℝ² | q 0 ∈ Set.Ioo a₁ b₁ ∧ q 1 ∈ Set.Ioo a₂ b₂} := rfl

@[simp] theorem mem_rectInterior (a₁ b₁ a₂ b₂ : ℝ) (q : ℝ²) :
    q ∈ rectInterior a₁ b₁ a₂ b₂ ↔ q 0 ∈ Set.Ioo a₁ b₁ ∧ q 1 ∈ Set.Ioo a₂ b₂ := Iff.rfl

private lemma isOpen_rectInterior (a₁ b₁ a₂ b₂ : ℝ) : IsOpen (rectInterior a₁ b₁ a₂ b₂) := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  exact (isOpen_Ioo.preimage P0.continuous).inter (isOpen_Ioo.preimage P1.continuous)

private lemma rectInterior_subset_coordRect (a₁ b₁ a₂ b₂ : ℝ) :
    rectInterior a₁ b₁ a₂ b₂ ⊆ coordRect a₁ b₁ a₂ b₂ :=
  fun _ hq ↦ ⟨Set.Ioo_subset_Icc_self hq.1, Set.Ioo_subset_Icc_self hq.2⟩

private lemma weingartenFluxVec_eq_zero_of_not_mem_tsupport (a b c : ℝ) (R : ℝ² → ℝ³)
    {V : ℝ² → ℝ³} {q : ℝ²} (hq : q ∉ tsupport V) :
    weingartenFluxVec a b c R V q = 0 := by
  have hmem : (tsupport V)ᶜ ∈ 𝓝 q := (isClosed_tsupport V).isOpen_compl.mem_nhds hq
  have hV_ev : V =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ³) := Filter.Eventually.mono hmem fun y hy ↦ by
    by_contra hne; exact hy (subset_tsupport V hne)
  have hVq : V q = 0 := hV_ev.eq_of_nhds
  have hvn_ev : normalComp R V =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ) :=
    hV_ev.mono fun y hy ↦ by dsimp only; rw [normalComp_def, hy, inner_zero_left]
  have hd0 : Curvilinear.partialDeriv 0 (normalComp R V) q = 0 := by
    rw [Curvilinear.partialDeriv_congr_eventuallyEq hvn_ev 0, Curvilinear.partialDeriv_const]
  have hd1 : Curvilinear.partialDeriv 1 (normalComp R V) q = 0 := by
    rw [Curvilinear.partialDeriv_congr_eventuallyEq hvn_ev 1, Curvilinear.partialDeriv_const]
  rw [weingartenFluxVec_def, meanCurvatureFluxVec_def, curvatureLineGrad_def, tangentialPart_def,
    tangentialComp1_def, tangentialComp2_def, normalComp_def, hVq, hd0, hd1]
  simp

/-- When `V` has topological support inside `rectInterior a₁ b₁ a₂ b₂`, the boundary conormal flux
of `weingartenFluxVec a b c R V` around `[a₁, b₁] × [a₂, b₂]` vanishes. -/
theorem patchBoundaryFlux_weingartenFluxVec_eq_zero_of_tsupport_subset (a b c : ℝ)
    (R : ℝ² → ℝ³) {V : ℝ² → ℝ³} {a₁ b₁ a₂ b₂ : ℝ}
    (htsupp : tsupport V ⊆ rectInterior a₁ b₁ a₂ b₂) :
    patchBoundaryFlux R a₁ b₁ a₂ b₂ (weingartenFluxVec a b c R V) = 0 := by
  have hb₁ := fun β ↦ weingartenFluxVec_eq_zero_of_not_mem_tsupport a b c R
    (q := toLp 2 ![b₁, β]) fun h ↦ (htsupp h).1.2.ne rfl
  have ha₁' := fun β ↦ weingartenFluxVec_eq_zero_of_not_mem_tsupport a b c R
    (q := toLp 2 ![a₁, β]) fun h ↦ (htsupp h).1.1.ne' rfl
  have hb₂ := fun α ↦ weingartenFluxVec_eq_zero_of_not_mem_tsupport a b c R
    (q := toLp 2 ![α, b₂]) fun h ↦ (htsupp h).2.2.ne rfl
  have ha₂' := fun α ↦ weingartenFluxVec_eq_zero_of_not_mem_tsupport a b c R
    (q := toLp 2 ![α, a₂]) fun h ↦ (htsupp h).2.1.ne' rfl
  rw [patchBoundaryFlux_def]; simp [hb₁, ha₁', hb₂, ha₂']

/-- First variation of `patchWeingartenEnergy` for variations `V` whose topological support lies
inside `rectInterior a₁ b₁ a₂ b₂`: the boundary term vanishes and only the Euler–Lagrange bulk
integral `-∬ (a K + 2 b H - c) vₙ dA` remains. -/
theorem hasDerivAt_patchWeingartenEnergy_of_tsupport_subset (a b c : ℝ)
    {R V : ℝ² → ℝ³} {U : Set ℝ²} {a₁ b₁ a₂ b₂ : ℝ}
    (hU : IsOpen U) (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (hsub : coordRect a₁ b₁ a₂ b₂ ⊆ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) (htsupp : tsupport V ⊆ rectInterior a₁ b₁ a₂ b₂) :
    HasDerivAt
      (fun t : ℝ ↦ patchWeingartenEnergy a b c (fun q ↦ R q + t • V q) a₁ b₁ a₂ b₂)
      (-patchIntegral R a₁ b₁ a₂ b₂
        (fun q ↦ (a * gaussCurvature R q + 2 * b * meanCurvature R q - c) * normalComp R V q))
      0 := by
  simpa only [patchBoundaryFlux_weingartenFluxVec_eq_zero_of_tsupport_subset a b c R htsupp,
    add_zero] using hasDerivAt_patchWeingartenEnergy a b c hU ha₁ ha₂ hsub hR hcurv hV

private lemma intervalIntegral_pos_of_pos_at {f : ℝ → ℝ} {a b x₀ : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hx₀ : x₀ ∈ Set.Ioo a b) (hpos : 0 < f x₀) : 0 < ∫ x in a..b, f x := by
  have hnhds := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx₀) Set.Ioo_subset_Icc_self
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    ((hf x₀ (Set.Ioo_subset_Icc_self hx₀)).continuousAt hnhds) (f x₀ / 2) (half_pos hpos)
  let ε := min (δ / 2) (min ((x₀ - a) / 2) ((b - x₀) / 2))
  have hε : 0 < ε := lt_min (half_pos hδ)
    (lt_min (half_pos (sub_pos.mpr hx₀.1)) (half_pos (sub_pos.mpr hx₀.2)))
  have hε_δ : ε ≤ δ / 2 := min_le_left _ _
  have hε_a : ε ≤ (x₀ - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_b : ε ≤ (b - x₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hau : a ≤ x₀ - ε := by linarith
  have huv : x₀ - ε ≤ x₀ + ε := by linarith
  have hvb : x₀ + ε ≤ b := by linarith
  have hi_au : IntervalIntegrable f volume a (x₀ - ε) :=
    (hf.mono (Set.Icc_subset_Icc_right (huv.trans hvb))).intervalIntegrable_of_Icc hau
  have hi_uv : IntervalIntegrable f volume (x₀ - ε) (x₀ + ε) :=
    (hf.mono (Set.Icc_subset_Icc hau hvb)).intervalIntegrable_of_Icc huv
  have hi_vb : IntervalIntegrable f volume (x₀ + ε) b :=
    (hf.mono (Set.Icc_subset_Icc_left (hau.trans huv))).intervalIntegrable_of_Icc hvb
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi_au.trans hi_uv) hi_vb,
    ← intervalIntegral.integral_add_adjacent_intervals hi_au hi_uv]
  have h1 : 0 ≤ ∫ x in a..(x₀ - ε), f x :=
    intervalIntegral.integral_nonneg hau fun x hx ↦ hnn x ⟨hx.1, hx.2.trans (huv.trans hvb)⟩
  have h3 : 0 ≤ ∫ x in (x₀ + ε)..b, f x :=
    intervalIntegral.integral_nonneg hvb fun x hx ↦ hnn x ⟨(hau.trans huv).trans hx.1, hx.2⟩
  have h2 := intervalIntegral.intervalIntegral_pos_of_pos_on hi_uv (fun x hx ↦ by
    have hdist : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
    linarith [(abs_lt.mp (by simpa only [Real.dist_eq] using hball hdist)).1]) (by linarith)
  linarith

private lemma stationary_of_isLinearWeingartenOn (a b c : ℝ)
    {R V : ℝ² → ℝ³} {U : Set ℝ²} {a₁ b₁ a₂ b₂ : ℝ}
    (hU : IsOpen U) (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (hsub : coordRect a₁ b₁ a₂ b₂ ⊆ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hLW : IsLinearWeingartenOn a b c R (rectInterior a₁ b₁ a₂ b₂))
    (hV : ContDiffOn ℝ 2 V U) (htsupp : tsupport V ⊆ rectInterior a₁ b₁ a₂ b₂) :
    HasDerivAt
      (fun t : ℝ ↦ patchWeingartenEnergy a b c (fun q ↦ R q + t • V q) a₁ b₁ a₂ b₂) 0 0 := by
  have hd := hasDerivAt_patchWeingartenEnergy_of_tsupport_subset a b c hU ha₁ ha₂ hsub hR hcurv
    hV htsupp
  have hzero : ∀ α β : ℝ,
      (a * gaussCurvature R (toLp 2 ![α, β]) +
          2 * b * meanCurvature R (toLp 2 ![α, β]) - c) *
        normalComp R V (toLp 2 ![α, β]) * areaElement R (toLp 2 ![α, β]) = 0 := by
    intro α β; let q := (toLp 2 ![α, β] : ℝ²)
    by_cases hq : q ∈ rectInterior a₁ b₁ a₂ b₂
    · have heq := (isLinearWeingartenAt_iff a b c R q).mp (hLW q hq)
      change (a * gaussCurvature R q + 2 * b * meanCurvature R q - c) *
        normalComp R V q * areaElement R q = 0
      rw [heq, sub_self, zero_mul, zero_mul]
    · have hVq : V q = 0 := by by_contra hne; exact hq (htsupp (subset_tsupport V hne))
      change (a * gaussCurvature R q + 2 * b * meanCurvature R q - c) *
        normalComp R V q * areaElement R q = 0
      rw [normalComp_def, hVq, inner_zero_left, mul_zero, zero_mul]
  have hint0 : patchIntegral R a₁ b₁ a₂ b₂
      (fun q ↦ (a * gaussCurvature R q + 2 * b * meanCurvature R q - c) * normalComp R V q) =
      0 := by rw [patchIntegral_def]; simp [hzero]
  simpa only [hint0, neg_zero] using hd

/-- **Linear Weingarten Equilibrium Theorem** (`C^∞` interior variations):
On an open curvature-line domain `U` containing `coordRect a₁ b₁ a₂ b₂` with `R` of class `C³`,
`patchWeingartenEnergy a b c` is stationary at `R` under all `C^∞` variations compactly supported
in `rectInterior a₁ b₁ a₂ b₂` if and only if `a K + 2 b H = c` holds throughout
`rectInterior a₁ b₁ a₂ b₂`. -/
theorem isLinearWeingartenOn_rectInterior_iff_stationary (a b c : ℝ)
    {R : ℝ² → ℝ³} {U : Set ℝ²} {a₁ b₁ a₂ b₂ : ℝ}
    (hU : IsOpen U) (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (hsub : coordRect a₁ b₁ a₂ b₂ ⊆ U) (hR : ContDiffOn ℝ 3 R U)
    (hcurv : IsCurvatureLineOn R U) :
    (∀ V : ℝ² → ℝ³, ContDiff ℝ ∞ V → tsupport V ⊆ rectInterior a₁ b₁ a₂ b₂ →
      HasDerivAt (fun t : ℝ ↦
        patchWeingartenEnergy a b c (fun q ↦ R q + t • V q) a₁ b₁ a₂ b₂) 0 0) ↔
      IsLinearWeingartenOn a b c R (rectInterior a₁ b₁ a₂ b₂) := by
  refine ⟨fun hstat p₀ hp₀ ↦ ?_, fun hLW V hV htsupp ↦
    stationary_of_isLinearWeingartenOn a b c hU ha₁ ha₂ hsub hR hcurv hLW
      ((hV.of_le (by simp)).contDiffOn) htsupp⟩
  rw [isLinearWeingartenAt_iff]
  let Φ : ℝ² → ℝ := fun q ↦ a * gaussCurvature R q + 2 * b * meanCurvature R q - c
  suffices hΦ₀ : Φ p₀ = 0 by dsimp [Φ] at hΦ₀; linarith
  by_contra hΦ₀
  have hnc : ∀ p ∈ U, normalCross R p ≠ 0 := fun p hp ↦ (hcurv p hp).1
  have hR2 : ContDiffOn ℝ 2 R U := hR.of_le (by norm_num)
  have hp₀U : p₀ ∈ U := hsub (rectInterior_subset_coordRect a₁ b₁ a₂ b₂ hp₀)
  let Ψ : ℝ² → ℝ := fun q ↦ (Φ q * Φ p₀) * inner ℝ (unitNormal R p₀) (unitNormal R q)
  have hΦ_c : ContinuousOn Φ U :=
    (((continuousOn_const (c := a)).mul (continuousOn_gaussCurvature hU hR2 hnc)).add
      ((continuousOn_const (c := 2 * b)).mul (continuousOn_meanCurvature hU hR2 hnc))).sub
      (continuousOn_const (c := c))
  have hN_c := (contDiffOn_unitNormal_of (m := 1) hU hR2 hnc).continuousOn
  have hΨ_c : ContinuousOn Ψ U :=
    (hΦ_c.mul (continuousOn_const (c := Φ p₀))).mul
      ((continuousOn_const (c := unitNormal R p₀)).inner hN_c)
  have hΨ₀_pos : 0 < Ψ p₀ := by
    dsimp only [Ψ]; rw [inner_self_unitNormal_of_ne_zero (hnc p₀ hp₀U), mul_one, ← sq]
    exact sq_pos_of_ne_zero hΦ₀
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_rectInterior a₁ b₁ a₂ b₂).mem_nhds hp₀)
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousAt_iff.mp
    ((hΨ_c p₀ hp₀U).continuousAt (hU.mem_nhds hp₀U)) (Ψ p₀ / 2) (half_pos hΨ₀_pos)
  let r := min r₁ r₂ / 2
  have hr : 0 < r := half_pos (lt_min hr₁ hr₂)
  have hr_sub_int : Metric.closedBall p₀ r ⊆ rectInterior a₁ b₁ a₂ b₂ := fun q hq ↦
    hball₁ (lt_of_le_of_lt (Metric.mem_closedBall.mp hq)
      ((half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_left _ _)))
  have hΨ_ball : ∀ q ∈ Metric.closedBall p₀ r, 0 < Ψ q := fun q hq ↦ by
    have hlt : dist q p₀ < r₂ := lt_of_le_of_lt (Metric.mem_closedBall.mp hq)
      ((half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_right _ _))
    linarith [(abs_lt.mp (by simpa only [Real.dist_eq] using hball₂ hlt)).1]
  let χ : ContDiffBump p₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hχ_cd : ContDiff ℝ ∞ χ := χ.contDiff
  let V : ℝ² → ℝ³ := fun q ↦ (χ q : ℝ) • (Φ p₀ • unitNormal R p₀)
  have hV_cd : ContDiff ℝ ∞ V := hχ_cd.smul contDiff_const
  have hsupp_sub : Function.support V ⊆ Function.support χ :=
    fun q hq hχ0 ↦ hq (by dsimp only [V]; rw [hχ0, zero_smul])
  have htsupp_V : tsupport V ⊆ rectInterior a₁ b₁ a₂ b₂ :=
    (closure_mono hsupp_sub).trans (χ.tsupport_eq.trans_subset hr_sub_int)
  have hint_zero : patchIntegral R a₁ b₁ a₂ b₂ (fun q ↦ Φ q * normalComp R V q) = 0 := by
    have hu := (hstat V hV_cd htsupp_V).unique
      (hasDerivAt_patchWeingartenEnergy_of_tsupport_subset a b c hU ha₁ ha₂ hsub hR hcurv
        ((hV_cd.of_le (by simp)).contDiffOn) htsupp_V)
    linarith
  let g : ℝ × ℝ → ℝ := fun z ↦
    Φ (toLp 2 ![z.1, z.2]) * normalComp R V (toLp 2 ![z.1, z.2]) *
      areaElement R (toLp 2 ![z.1, z.2])
  have hg_eq : ∀ q : ℝ², Φ q * normalComp R V q * areaElement R q =
      χ q * Ψ q * areaElement R q := fun q ↦ by
    dsimp only [V, Ψ]; rw [normalComp_def, real_inner_smul_left, real_inner_smul_left]; ring
  have hg_c : ContinuousOn g (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) :=
    continuousOn_rect_comp hsub
      ((hΦ_c.mul (hV_cd.continuous.continuousOn.inner hN_c)).mul
        (continuousOn_areaElement_of hU hR2))
  have hg_nn : ∀ z ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂, 0 ≤ g z := by
    intro z _; let q := (toLp 2 ![z.1, z.2] : ℝ²)
    change 0 ≤ Φ q * normalComp R V q * areaElement R q; rw [hg_eq q]
    by_cases hq_ball : q ∈ Metric.closedBall p₀ r
    · exact mul_nonneg (mul_nonneg χ.nonneg (hΨ_ball q hq_ball).le) (areaElement_nonneg R q)
    · have hχ0 : χ q = 0 := by
        by_contra hne; exact hq_ball (χ.tsupport_eq ▸ subset_tsupport χ hne)
      rw [hχ0]; simp
  have hp₀_eq : (toLp 2 ![p₀ 0, p₀ 1] : ℝ²) = p₀ := by ext k; fin_cases k <;> rfl
  have hg_pos_p₀ : 0 < g (p₀ 0, p₀ 1) := by
    change 0 < Φ (toLp 2 ![p₀ 0, p₀ 1]) * normalComp R V (toLp 2 ![p₀ 0, p₀ 1]) *
      areaElement R (toLp 2 ![p₀ 0, p₀ 1])
    rw [hp₀_eq, hg_eq p₀, χ.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le),
      one_mul]
    exact mul_pos hΨ₀_pos ((areaElement_pos_iff R p₀).mpr (hnc p₀ hp₀U))
  have dinner_pos : 0 < ∫ β in a₂..b₂, g (p₀ 0, β) :=
    intervalIntegral_pos_of_pos_at
      (hg_c.comp (continuous_const.prodMk continuous_id).continuousOn
        fun β hβ ↦ ⟨Set.Ioo_subset_Icc_self hp₀.1, hβ⟩)
      (fun β hβ ↦ hg_nn (p₀ 0, β) ⟨Set.Ioo_subset_Icc_self hp₀.1, hβ⟩) hp₀.2 hg_pos_p₀
  have hint_pos : 0 < ∫ α in a₁..b₁, ∫ β in a₂..b₂, g (α, β) :=
    intervalIntegral_pos_of_pos_at (continuousOn_intervalIntegral_fst ha₂ hg_c)
      (fun α hα ↦ intervalIntegral.integral_nonneg ha₂ fun β hβ ↦ hg_nn (α, β) ⟨hα, hβ⟩)
      hp₀.1 dinner_pos
  rw [patchIntegral_def] at hint_zero
  exact hint_pos.ne' hint_zero

/-- **Linear Weingarten Equilibrium Theorem** (`C²` interior variations):
Stationarity of `patchWeingartenEnergy a b c` under all `C²` variations on `U` with topological
support inside `rectInterior a₁ b₁ a₂ b₂` is equivalent to `IsLinearWeingartenOn a b c R
(rectInterior a₁ b₁ a₂ b₂)`. -/
theorem isLinearWeingartenOn_rectInterior_iff_stationary_c2 (a b c : ℝ)
    {R : ℝ² → ℝ³} {U : Set ℝ²} {a₁ b₁ a₂ b₂ : ℝ}
    (hU : IsOpen U) (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (hsub : coordRect a₁ b₁ a₂ b₂ ⊆ U) (hR : ContDiffOn ℝ 3 R U)
    (hcurv : IsCurvatureLineOn R U) :
    (∀ V : ℝ² → ℝ³, ContDiffOn ℝ 2 V U → tsupport V ⊆ rectInterior a₁ b₁ a₂ b₂ →
      HasDerivAt (fun t : ℝ ↦
        patchWeingartenEnergy a b c (fun q ↦ R q + t • V q) a₁ b₁ a₂ b₂) 0 0) ↔
      IsLinearWeingartenOn a b c R (rectInterior a₁ b₁ a₂ b₂) :=
  ⟨fun hstat ↦ (isLinearWeingartenOn_rectInterior_iff_stationary a b c hU ha₁ ha₂ hsub hR
      hcurv).mp fun V hV htsupp ↦ hstat V ((hV.of_le (by simp)).contDiffOn) htsupp,
    fun hLW V hV htsupp ↦
      stationary_of_isLinearWeingartenOn a b c hU ha₁ ha₂ hsub hR hcurv hLW hV htsupp⟩

end LinearWeingartenEquilibrium

/-! ### Non-degenerate curvature-line linear Weingarten witnesses -/

section LinearWeingartenWitnesses

private lemma inner_toLp3 (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    inner ℝ (toLp 2 ![a₀, a₁, a₂] : ℝ³) (toLp 2 ![b₀, b₁, b₂] : ℝ³) =
      a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; ring

private lemma hasFDerivAt_coord2 {f g : ℝ → ℝ} {f' g' : ℝ} (q : ℝ²)
    (hf : HasDerivAt f f' (q 0)) (hg : HasDerivAt g g' (q 1)) :
    HasFDerivAt (fun y : ℝ² ↦ f (y 0) * g (y 1))
      ((f' * g (q 1)) • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 +
        (f (q 0) * g') • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1) q := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  refine ((hf.comp_hasFDerivAt q (P0.hasFDerivAt (x := q))).mul
    (hg.comp_hasFDerivAt q (P1.hasFDerivAt (x := q)))).congr_fderiv ?_
  ext v; simp [P0, P1]; ring

private def swapCoords : ℝ² →L[ℝ] ℝ² :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight (EuclideanSpace.single 0 1) +
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight (EuclideanSpace.single 1 1)

/-- Scalar mean curvature of the circular cylinder `cylinderParam r₀` (`0 < r₀`) equals
`-(2 * r₀)⁻¹` at every point `p : ℝ²`. -/
theorem meanCurvature_cylinderParam {r₀ : ℝ} (hr : 0 < r₀) (p : ℝ²) :
    meanCurvature (cylinderParam r₀) p = -(2 * r₀)⁻¹ := by
  let vc : ℝ² → ℝ³ := fun q ↦ toLp 2 ![r₀ * Real.cos (q 1), r₀ * Real.sin (q 1), q 0]
  have hcomp : cylinderParam r₀ = vc ∘ swapCoords := by
    funext q; ext k; fin_cases k <;> simp [cylinderParam_def, vc, swapCoords]
  have hvc_cd : ContDiff ℝ ∞ vc := by
    have heq : vc = cylinderParam r₀ ∘ swapCoords := by
      funext q; ext k; fin_cases k <;> simp [cylinderParam_def, vc, swapCoords]
    rw [heq]; exact (contDiff_cylinderParam r₀).comp swapCoords.contDiff
  let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hdet : (LinearMap.toMatrix b2 b2 (fderiv ℝ swapCoords p)).det < 0 := by
    rw [swapCoords.fderiv, Matrix.det_fin_two]
    simp [b2, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, swapCoords]
  rw [hcomp, meanCurvature_comp_of_det_neg ((hvc_cd.of_le (by simp)).contDiffAt)
    ((swapCoords.contDiff (n := 2)).contDiffAt) hdet,
    meanCurvature_verticalCylinder hr (swapCoords p)]; ring

/-- Gaussian curvature of the circular cylinder `cylinderParam r₀` (`0 < r₀`) vanishes at every
point `p : ℝ²`. -/
theorem gaussCurvature_cylinderParam {r₀ : ℝ} (hr : 0 < r₀) (p : ℝ²) :
    gaussCurvature (cylinderParam r₀) p = 0 := by
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hfn : ∀ y : ℝ², ((r₀ * Real.cos (y 0)) * 1) • e0 +
      ((r₀ * Real.sin (y 0)) * 1) • e1 + (1 * y 1) • e2 = cylinderParam r₀ y := fun y ↦ by
    ext k; fin_cases k <;> simp [cylinderParam_def, e0, e1, e2]
  have ht1 : ∀ q : ℝ², paramTangent (cylinderParam r₀) q 1 = e2 := fun q ↦ by
    have hfd := (((((hasFDerivAt_coord2 q ((Real.hasDerivAt_cos (q 0)).const_mul r₀)
          (hasDerivAt_const (q 1) 1)).smul_const e0).fun_add
        ((hasFDerivAt_coord2 q ((Real.hasDerivAt_sin (q 0)).const_mul r₀)
          (hasDerivAt_const (q 1) 1)).smul_const e1)).fun_add
        ((hasFDerivAt_coord2 q (hasDerivAt_const (q 0) 1)
          (hasDerivAt_id (q 1))).smul_const e2)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ (hfn y).symm)).fderiv
    rw [paramTangent_def, hfd]; ext k; fin_cases k <;> simp [e0, e1, e2]
  have hs_i1 : ∀ i : Fin 2, paramSecondDeriv (cylinderParam r₀) p i 1 = 0 := fun i ↦ by
    rw [paramSecondDeriv_def, funext ht1, fderiv_const_apply]; rfl
  have hnc := (isCurvatureLineOn_cylinderParam hr p (Set.mem_univ p)).1
  rw [gaussCurvature_eq_det_div hnc, Matrix.det_fin_two]
  simp_rw [secondFundFormMat_apply]
  rw [hs_i1 0, hs_i1 1]
  simp

/-- The circular cylinder `cylinderParam r₀` (`0 < r₀`) satisfies the linear Weingarten condition
`a K + 2 b H = -b / r₀` on all of `ℝ²`. -/
theorem isLinearWeingartenOn_cylinderParam (a b : ℝ) {r₀ : ℝ} (hr : 0 < r₀) :
    IsLinearWeingartenOn a b (-b / r₀) (cylinderParam r₀) Set.univ := by
  intro p _
  rw [isLinearWeingartenAt_iff, gaussCurvature_cylinderParam hr, meanCurvature_cylinderParam hr]
  field_simp [hr.ne']; ring

/-- For `0 < r₀` and `b ≠ 0`, `cylinderParam r₀` does not satisfy the homogeneous linear Weingarten
condition `a K + 2 b H = 0` at any point `p : ℝ²`. -/
theorem not_isLinearWeingartenAt_cylinderParam_zero {r₀ : ℝ} (hr : 0 < r₀) (a : ℝ) {b : ℝ}
    (hb : b ≠ 0) (p : ℝ²) : ¬ IsLinearWeingartenAt a b 0 (cylinderParam r₀) p := by
  rw [isLinearWeingartenAt_iff, gaussCurvature_cylinderParam hr, meanCurvature_cylinderParam hr]
  intro h; have hr_ne := hr.ne'; field_simp [hr_ne] at h; exact hb (by linarith)

/-- Open spherical-coordinate chart domain `(0, π) × ℝ` in `ℝ²` excluding the north and south
poles. -/
def sphereChartDomain : Set ℝ² := {p : ℝ² | p 0 ∈ Set.Ioo 0 Real.pi}

/-- Defining formula for `Papers.arxiv_2401_07486.sphereChartDomain`. -/
theorem sphereChartDomain_def : sphereChartDomain = {p : ℝ² | p 0 ∈ Set.Ioo 0 Real.pi} := rfl

@[simp] theorem mem_sphereChartDomain (p : ℝ²) :
    p ∈ sphereChartDomain ↔ p 0 ∈ Set.Ioo 0 Real.pi := Iff.rfl

/-- `sphereChartDomain` is open in `ℝ²`. -/
theorem isOpen_sphereChartDomain : IsOpen sphereChartDomain :=
  isOpen_Ioo.preimage (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).continuous

/-- Spherical curvature-line parametrization
`(θ, φ) ↦ (r₀ sin θ cos φ, r₀ sin θ sin φ, r₀ cos θ)` of the sphere of radius `r₀` in `ℝ³`. -/
def sphereCurvParam (r₀ : ℝ) (p : ℝ²) : ℝ³ :=
  toLp 2 ![r₀ * Real.sin (p 0) * Real.cos (p 1),
    r₀ * Real.sin (p 0) * Real.sin (p 1), r₀ * Real.cos (p 0)]

/-- Defining formula for `Papers.arxiv_2401_07486.sphereCurvParam`. -/
theorem sphereCurvParam_def (r₀ : ℝ) (p : ℝ²) : sphereCurvParam r₀ p =
    toLp 2 ![r₀ * Real.sin (p 0) * Real.cos (p 1),
      r₀ * Real.sin (p 0) * Real.sin (p 1), r₀ * Real.cos (p 0)] := rfl

/-- `sphereCurvParam r₀` is `C^∞` on `ℝ²`. -/
theorem contDiff_sphereCurvParam (r₀ : ℝ) : ContDiff ℝ ∞ (sphereCurvParam r₀) := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  rw [show sphereCurvParam r₀ = fun p : ℝ² ↦
      (r₀ * Real.sin (P0 p) * Real.cos (P1 p)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (r₀ * Real.sin (P0 p) * Real.sin (P1 p)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      (r₀ * Real.cos (P0 p)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) by
    funext p; ext k; fin_cases k <;> simp [sphereCurvParam_def, P0, P1] ]
  exact (((((contDiff_const.mul (Real.contDiff_sin.comp P0.contDiff)).mul
      (Real.contDiff_cos.comp P1.contDiff)).smul contDiff_const).add
    (((contDiff_const.mul (Real.contDiff_sin.comp P0.contDiff)).mul
      (Real.contDiff_sin.comp P1.contDiff)).smul contDiff_const)).add
    ((contDiff_const.mul (Real.contDiff_cos.comp P0.contDiff)).smul contDiff_const))

private lemma sphereCurvParam_smul (r₀ : ℝ) :
    sphereCurvParam r₀ = fun p ↦ r₀ • sphereCurvParam 1 p := by
  funext p; ext k; fin_cases k <;> simp [sphereCurvParam_def, mul_assoc]

private lemma unitSphere_fundForms {p : ℝ²} (hp : p ∈ sphereChartDomain) :
    ‖normalCross (sphereCurvParam 1) p‖ = Real.sin (p 0) ∧
    firstFundForm (sphereCurvParam 1) p 0 0 = 1 ∧
    firstFundForm (sphereCurvParam 1) p 0 1 = 0 ∧
    firstFundForm (sphereCurvParam 1) p 1 1 = Real.sin (p 0) ^ 2 ∧
    secondFundFormMat (sphereCurvParam 1) p 0 0 = -1 ∧
    secondFundFormMat (sphereCurvParam 1) p 0 1 = 0 ∧
    secondFundFormMat (sphereCurvParam 1) p 1 1 = -Real.sin (p 0) ^ 2 := by
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hfn_s : ∀ y : ℝ², (Real.sin (y 0) * Real.cos (y 1)) • e0 +
      (Real.sin (y 0) * Real.sin (y 1)) • e1 + (Real.cos (y 0) * 1) • e2 =
        sphereCurvParam 1 y := fun y ↦ by
    ext k; fin_cases k <;> simp [sphereCurvParam_def, e0, e1, e2]
  have hfd_s := fun q : ℝ² ↦
    (((((hasFDerivAt_coord2 q (Real.hasDerivAt_sin (q 0))
        (Real.hasDerivAt_cos (q 1))).smul_const e0).fun_add
      ((hasFDerivAt_coord2 q (Real.hasDerivAt_sin (q 0))
        (Real.hasDerivAt_sin (q 1))).smul_const e1)).fun_add
      ((hasFDerivAt_coord2 q (Real.hasDerivAt_cos (q 0))
        (hasDerivAt_const (q 1) 1)).smul_const e2)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (hfn_s y).symm)).fderiv
  have ht0 : ∀ q : ℝ², paramTangent (sphereCurvParam 1) q 0 =
      toLp 2 ![Real.cos (q 0) * Real.cos (q 1),
        Real.cos (q 0) * Real.sin (q 1), -Real.sin (q 0)] := fun q ↦ by
    rw [paramTangent_def, hfd_s q]; ext k; fin_cases k <;> simp [e0, e1, e2]
  have ht1 : ∀ q : ℝ², paramTangent (sphereCurvParam 1) q 1 =
      toLp 2 ![-Real.sin (q 0) * Real.sin (q 1), Real.sin (q 0) * Real.cos (q 1), 0] := fun q ↦ by
    rw [paramTangent_def, hfd_s q]; ext k; fin_cases k <;> simp [e0, e1, e2]
  have hnc : normalCross (sphereCurvParam 1) p =
      toLp 2 ![Real.sin (p 0) ^ 2 * Real.cos (p 1), Real.sin (p 0) ^ 2 * Real.sin (p 1),
        Real.sin (p 0) * Real.cos (p 0)] := by
    rw [normalCross_def, ht0 p, ht1 p]; ext k; fin_cases k
    · simp [cross_apply]; ring
    · simp [cross_apply]; ring
    · simp [cross_apply]
      linear_combination Real.sin (p 0) * Real.cos (p 0) * Real.cos_sq_add_sin_sq (p 1)
  have hfn_t0 : ∀ y : ℝ², (Real.cos (y 0) * Real.cos (y 1)) • e0 +
      (Real.cos (y 0) * Real.sin (y 1)) • e1 + (-Real.sin (y 0) * 1) • e2 =
        paramTangent (sphereCurvParam 1) y 0 := fun y ↦ by
    rw [ht0 y]; ext k; fin_cases k <;> simp [e0, e1, e2]
  have hfd_t0 := ((((hasFDerivAt_coord2 p (Real.hasDerivAt_cos (p 0))
      (Real.hasDerivAt_cos (p 1))).smul_const e0).fun_add
    ((hasFDerivAt_coord2 p (Real.hasDerivAt_cos (p 0))
      (Real.hasDerivAt_sin (p 1))).smul_const e1)).fun_add
    ((hasFDerivAt_coord2 p (Real.hasDerivAt_sin (p 0)).neg
      (hasDerivAt_const (p 1) 1)).smul_const e2) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (hfn_t0 y).symm)).fderiv
  have hfn_t1 : ∀ y : ℝ², (-Real.sin (y 0) * Real.sin (y 1)) • e0 +
      (Real.sin (y 0) * Real.cos (y 1)) • e1 =
        paramTangent (sphereCurvParam 1) y 1 := fun y ↦ by
    rw [ht1 y]; ext k; fin_cases k <;> simp [e0, e1]
  have hfd_t1 := (((hasFDerivAt_coord2 p (Real.hasDerivAt_sin (p 0)).neg
      (Real.hasDerivAt_sin (p 1))).smul_const e0).fun_add
    ((hasFDerivAt_coord2 p (Real.hasDerivAt_sin (p 0))
      (Real.hasDerivAt_cos (p 1))).smul_const e1) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (hfn_t1 y).symm)).fderiv
  have hs00 : paramSecondDeriv (sphereCurvParam 1) p 0 0 = toLp 2 ![-Real.sin (p 0) *
      Real.cos (p 1), -Real.sin (p 0) * Real.sin (p 1), -Real.cos (p 0)] := by
    rw [paramSecondDeriv_def, hfd_t0]; ext k; fin_cases k <;> simp [e0, e1, e2]
  have hs01 : paramSecondDeriv (sphereCurvParam 1) p 0 1 =
      toLp 2 ![-Real.cos (p 0) * Real.sin (p 1), Real.cos (p 0) * Real.cos (p 1), 0] := by
    rw [paramSecondDeriv_def, hfd_t1]; ext k; fin_cases k <;> simp [e0, e1]
  have hs11 : paramSecondDeriv (sphereCurvParam 1) p 1 1 =
      toLp 2 ![-Real.sin (p 0) * Real.cos (p 1), -Real.sin (p 0) * Real.sin (p 1), 0] := by
    rw [paramSecondDeriv_def, hfd_t1]; ext k; fin_cases k <;> simp [e0, e1]
  have hsin : 0 < Real.sin (p 0) := Real.sin_pos_of_pos_of_lt_pi hp.1 hp.2
  have hnorm : ‖normalCross (sphereCurvParam 1) p‖ = Real.sin (p 0) := by
    rw [hnc]; refine sq_eq_sq₀ (norm_nonneg _) hsin.le |>.mp ?_
    rw [← real_inner_self_eq_norm_sq, inner_toLp3]
    linear_combination Real.sin (p 0) ^ 4 * Real.cos_sq_add_sin_sq (p 1) +
      Real.sin (p 0) ^ 2 * Real.cos_sq_add_sin_sq (p 0)
  have hN : unitNormal (sphereCurvParam 1) p = toLp 2 ![Real.sin (p 0) * Real.cos (p 1),
      Real.sin (p 0) * Real.sin (p 1), Real.cos (p 0)] := by
    rw [unitNormal_def, hnorm, hnc]; ext k; fin_cases k <;> dsimp <;> field_simp [hsin.ne']
  refine ⟨hnorm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [firstFundForm_apply, ht0 p, inner_toLp3]
    linear_combination Real.cos (p 0) ^ 2 * Real.cos_sq_add_sin_sq (p 1) +
      Real.cos_sq_add_sin_sq (p 0)
  · rw [firstFundForm_apply, ht0 p, ht1 p, inner_toLp3]; ring
  · rw [firstFundForm_apply, ht1 p, inner_toLp3]
    linear_combination Real.sin (p 0) ^ 2 * Real.cos_sq_add_sin_sq (p 1)
  · rw [secondFundFormMat_apply, hs00, hN, inner_toLp3]
    linear_combination -Real.sin (p 0) ^ 2 * Real.cos_sq_add_sin_sq (p 1) -
      Real.cos_sq_add_sin_sq (p 0)
  · rw [secondFundFormMat_apply, hs01, hN, inner_toLp3]; ring
  · rw [secondFundFormMat_apply, hs11, hN, inner_toLp3]
    linear_combination -Real.sin (p 0) ^ 2 * Real.cos_sq_add_sin_sq (p 1)

/-- For `0 < r₀`, `sphereCurvParam r₀` has curvature-line coordinates on `sphereChartDomain`. -/
theorem isCurvatureLineOn_sphereCurvParam {r₀ : ℝ} (hr : 0 < r₀) :
    IsCurvatureLineOn (sphereCurvParam r₀) sphereChartDomain := by
  intro p hp
  obtain ⟨hnorm, _, hI01, _, _, hII01, _⟩ := unitSphere_fundForms hp
  have hsin : 0 < Real.sin (p 0) := Real.sin_pos_of_pos_of_lt_pi hp.1 hp.2
  have hnc1 : normalCross (sphereCurvParam 1) p ≠ 0 := by
    rw [← norm_ne_zero_iff, hnorm]; exact hsin.ne'
  rw [isCurvatureLineAt_iff, sphereCurvParam_smul r₀, normalCross_const_smul hr.ne',
    firstFundForm_const_smul hr.ne', secondFundFormMat_const_smul hr.ne']
  refine ⟨smul_ne_zero (pow_ne_zero 2 hr.ne') hnc1, ?_, ?_⟩
  · rw [Matrix.smul_apply, hI01, smul_zero]
  · rw [Matrix.smul_apply, hII01, smul_zero]

/-- Scalar mean curvature of `sphereCurvParam r₀` (`0 < r₀`) equals `-r₀⁻¹` on
`sphereChartDomain`. -/
theorem meanCurvature_sphereCurvParam {r₀ : ℝ} (hr : 0 < r₀) {p : ℝ²}
    (hp : p ∈ sphereChartDomain) : meanCurvature (sphereCurvParam r₀) p = -r₀⁻¹ := by
  obtain ⟨hnorm, hI00, hI01, hI11, hII00, hII01, hII11⟩ := unitSphere_fundForms hp
  have hsin : 0 < Real.sin (p 0) := Real.sin_pos_of_pos_of_lt_pi hp.1 hp.2
  have hnc1 : normalCross (sphereCurvParam 1) p ≠ 0 := by
    rw [← norm_ne_zero_iff, hnorm]; exact hsin.ne'
  have hRp2 : ContDiffAt ℝ 2 (sphereCurvParam 1) p :=
    ((contDiff_sphereCurvParam 1).of_le (by simp)).contDiffAt
  have hH1 : meanCurvature (sphereCurvParam 1) p = -1 := by
    rw [meanCurvature_eq_div_symm hRp2 hnc1, hI00, hI01, hI11, hII00, hII01, hII11]
    field_simp [hsin.ne']; ring
  rw [sphereCurvParam_smul r₀, meanCurvature_const_smul hr.ne', hH1, mul_neg_one]

/-- Gaussian curvature of `sphereCurvParam r₀` (`0 < r₀`) equals `(r₀ ^ 2)⁻¹` on
`sphereChartDomain`. -/
theorem gaussCurvature_sphereCurvParam {r₀ : ℝ} (hr : 0 < r₀) {p : ℝ²}
    (hp : p ∈ sphereChartDomain) : gaussCurvature (sphereCurvParam r₀) p = (r₀ ^ 2)⁻¹ := by
  obtain ⟨_, hI00, hI01, hI11, hII00, hII01, hII11⟩ := unitSphere_fundForms hp
  have hcurv := isCurvatureLineOn_sphereCurvParam hr p hp
  have hRp2 : ContDiffAt ℝ 2 (sphereCurvParam 1) p :=
    ((contDiff_sphereCurvParam 1).of_le (by simp)).contDiffAt
  have hI10 : firstFundForm (sphereCurvParam 1) p 1 0 = 0 := by
    rw [(firstFundForm_isSymm _ p).apply 0 1, hI01]
  have hII10 : secondFundFormMat (sphereCurvParam 1) p 1 0 = 0 := by
    rw [(secondFundFormMat_isSymm hRp2).apply 0 1, hII01]
  have hsin_ne : Real.sin (p 0) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne'
  rw [gaussCurvature_eq_det_div hcurv.1, sphereCurvParam_smul r₀,
    firstFundForm_const_smul hr.ne', secondFundFormMat_const_smul hr.ne',
    Matrix.det_smul, Matrix.det_smul, Fintype.card_fin,
    Matrix.det_fin_two, Matrix.det_fin_two, hI00, hI01, hI10, hI11, hII00, hII01, hII10, hII11]
  field_simp [hr.ne', hsin_ne]

/-- The spherical curvature-line chart `sphereCurvParam r₀` (`0 < r₀`) satisfies the linear
Weingarten condition `a K + 2 b H = a / r₀ ^ 2 - 2 * b / r₀` on `sphereChartDomain`, witnessing
simultaneously `gaussCurvature ≠ 0` and `meanCurvature ≠ 0`. -/
theorem isLinearWeingartenOn_sphereCurvParam (a b : ℝ) {r₀ : ℝ} (hr : 0 < r₀) :
    IsLinearWeingartenOn a b (a / r₀ ^ 2 - 2 * b / r₀) (sphereCurvParam r₀) sphereChartDomain := by
  intro p hp
  rw [isLinearWeingartenAt_iff, gaussCurvature_sphereCurvParam hr hp,
    meanCurvature_sphereCurvParam hr hp]
  field_simp [hr.ne']; ring

end LinearWeingartenWitnesses

end Papers.arxiv_2401_07486

end
