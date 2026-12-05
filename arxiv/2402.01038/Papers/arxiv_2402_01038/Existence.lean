/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Ambrose, Milton C. Lopes Filho,
   Helena J. Nussenzveig Lopes, "Improved regularity and analyticity of Cannone-Karch solutions
   of the three-dimensional Navier-Stokes equations on the torus", arXiv:2402.01038,
   https://arxiv.org/abs/2402.01038, DOI: https://doi.org/10.1007/s00605-024-02012-7. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01038.Preliminaries

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Global Existence and Parabolic Regularity Gain for Three-Dimensional Navier--Stokes

Formalization under standard Lean axioms of Section 3 of David M. Ambrose,
Milton C. Lopes Filho, and Helena J. Nussenzveig Lopes, *Improved regularity and analyticity of
Cannone-Karch solutions of the three-dimensional Navier-Stokes equations on the torus*
(`arXiv:2402.01038v1`, `improved-regularity-ns-pm_-_Lopes2.tex`).

This module establishes the common space-time convolution integral bound on
$X = \mathcal{PM}^2 \cap \mathcal{Z}^4$, specializes the periodic heat semigroup to
`ZeroMeanVecPM3 2 →L[ℂ] SolutionSpaceX` with exact $\mathcal{PM}^2$ and $\mathcal{Z}^4$ norm
identities, constructs the Duhamel convective Leray bilinear operator
`navierStokesBilinear : SolutionSpaceX →L[ℂ] SolutionSpaceX →L[ℂ] SolutionSpaceX` and proves its
$\mathcal{PM}^2$, $\mathcal{Z}^4$, and combined $X$-norm estimates, and proves global existence,
ball uniqueness, initial-data attainment, divergence-freeness, and reality preservation of small
mild Navier--Stokes solutions in $X = \mathcal{PM}^2 \cap \mathcal{Z}^4$.

## Main declarations

* `Papers.arxiv_2402_01038.convectiveModeSum`,
  `Papers.arxiv_2402_01038.convectiveModeSum_def`,
  `Papers.arxiv_2402_01038.integrableOn_convectiveModeSum`,
  `Papers.arxiv_2402_01038.integral_norm_cubed_mul_convectiveModeSum_le`,
  `Papers.arxiv_2402_01038.integral_norm_cubed_mul_convectiveModeSum_le_mul_norm`: punctured
  coordinatewise discrete convolution mode sum on `SolutionSpaceX`, $(0, \infty)$-integrability for
  $k \neq 0$, and quantitative $O(\vertiii{F}\vertiii{G})$ time-integral bound.
* `Papers.arxiv_2402_01038.heatSemigroupX`, `Papers.arxiv_2402_01038.norm_heat_pm2`,
  `Papers.arxiv_2402_01038.norm_heat_z4`, `Papers.arxiv_2402_01038.norm_heat_solutionSpaceX`,
  `Papers.arxiv_2402_01038.norm_heat_solutionSpaceX_le`,
  `Papers.arxiv_2402_01038.exists_norm_heat_gt_max_mul`: periodic heat semigroup into
  `SolutionSpaceX`, exact norm formulas $\|e^{\mu t \Delta} v_0\|_{\mathcal{PM}^2} =
  \|v_0\|_{PM^2}$, $\|e^{\mu t \Delta} v_0\|_{\mathcal{Z}^4} = \|v_0\|_{PM^2} / \mu$, and
  $\vertiii{e^{\mu t \Delta} v_0} = (1 + \mu^{-1}) \|v_0\|_{PM^2} \le
  2 \max(1, \mu^{-1}) \|v_0\|_{PM^2}$.
* `Papers.arxiv_2402_01038.navierStokesBilinear`,
  `Papers.arxiv_2402_01038.fourierCoeffDist_navierStokesBilinear`,
  `Papers.arxiv_2402_01038.fourierCoeffDist_navierStokesBilinear_apply_of_ne_zero`,
  `Papers.arxiv_2402_01038.navierStokesBilinear_zero_time`,
  `Papers.arxiv_2402_01038.continuous_fourierCoeffDist_navierStokesBilinear`,
  `Papers.arxiv_2402_01038.isDivergenceFree_navierStokesBilinear`,
  `Papers.arxiv_2402_01038.isRealVecDist_navierStokesBilinear`,
  `Papers.arxiv_2402_01038.norm_toSpaceTimePM_navierStokesBilinear_le`,
  `Papers.arxiv_2402_01038.norm_toSpaceTimeZ_navierStokesBilinear_le`,
  `Papers.arxiv_2402_01038.navierStokesBilinearConst`,
  `Papers.arxiv_2402_01038.norm_navierStokesBilinear_le`,
  `Papers.arxiv_2402_01038.opNorm_navierStokesBilinear_le`: Duhamel convective Leray bilinear
  form $B(F, G)$, exact Fourier mode formula, divergence-free and reality invariance, and
  continuity bounds on $\mathcal{PM}^2$, $\mathcal{Z}^4$, and $X$.
* `Papers.arxiv_2402_01038.IsMildNavierStokesSolution`,
  `Papers.arxiv_2402_01038.existenceSmallDataRadius`,
  `Papers.arxiv_2402_01038.cannoneKarchSolution`,
  `Papers.arxiv_2402_01038.isMildNavierStokesSolution_cannoneKarchSolution`,
  `Papers.arxiv_2402_01038.norm_cannoneKarchSolution_lt`,
  `Papers.arxiv_2402_01038.norm_cannoneKarchSolution_le`,
  `Papers.arxiv_2402_01038.eq_cannoneKarchSolution_of_isMild`,
  `Papers.arxiv_2402_01038.cannoneKarchSolution_zero`,
  `Papers.arxiv_2402_01038.isDivergenceFree_cannoneKarchSolution`,
  `Papers.arxiv_2402_01038.isRealVecDist_cannoneKarchSolution`,
  `Papers.arxiv_2402_01038.existence_theorem`: mild Duhamel Navier--Stokes formulation,
  canonical small-data Cannone--Karch solution with full regularity/uniqueness API, and global
  existence in $\mathcal{PM}^2 \cap \mathcal{Z}^4$.

## Source correspondence

Anchored to `improved-regularity-ns-pm_-_Lopes2.tex`
(`arXiv:2402.01038v1`):
* Equations (`\label{commonForm}`, lines 307–310) & Remark 2 (`\label{rhsimportantbd}`,
  lines 345–347): `convectiveModeSum`, `integrableOn_convectiveModeSum`,
  `integral_norm_cubed_mul_convectiveModeSum_le`,
  `integral_norm_cubed_mul_convectiveModeSum_le_mul_norm`.
* Subsection 3.1 (`\label{linpartexist}`, lines 264–286): `heatSemigroupX`, `norm_heat_pm2`,
  `norm_heat_z4`, `norm_heat_solutionSpaceX`, `norm_heat_solutionSpaceX_le`,
  `exists_norm_heat_gt_max_mul`.
* Equations (`\label{bilinform}`, lines 247–249; `\label{BHat}`, lines 251–258;
  `\label{nonlincpmtwoexist}`, lines 341–343; `\label{nonlinczfourexist}`, lines 384–386;
  `\label{nonlinpartexist}`, lines 389–391): `navierStokesBilinear`,
  `fourierCoeffDist_navierStokesBilinear`,
  `fourierCoeffDist_navierStokesBilinear_apply_of_ne_zero`,
  `norm_toSpaceTimePM_navierStokesBilinear_le`, `norm_toSpaceTimeZ_navierStokesBilinear_le`,
  `navierStokesBilinearConst`, `norm_navierStokesBilinear_le`, `opNorm_navierStokesBilinear_le`.
* Equations (`\label{NS}`, lines 54–61; `\label{Duhamel}`, lines 243–245) & Theorem 1
  (`\label{existenceTheorem}`, lines 225–229): `IsMildNavierStokesSolution`,
  `existenceSmallDataRadius`, `cannoneKarchSolution`,
  `isMildNavierStokesSolution_cannoneKarchSolution`, `eq_cannoneKarchSolution_of_isMild`,
  `isDivergenceFree_cannoneKarchSolution`, `isRealVecDist_cannoneKarchSolution`,
  `existence_theorem`.

## Formalization Notes

* Equation (5) (`\label{BHat}`, lines 251–258 of `arXiv:2402.01038v1`) omits the imaginary factor
  $i$ coming from the spatial Fourier symbol $\widehat{\partial_j g}(k) = i k_j \hat{g}(k)$ under
  the Fourier series convention of Equation (2). Because $|i| = 1$, all
  subsequent norm estimates in Subsection 3.2 are unaffected; the exact Fourier coefficient formula
  including `Complex.I` is proved in
  `Papers.arxiv_2402_01038.fourierCoeffDist_navierStokesBilinear_apply_of_ne_zero`.
* Equation (6) (`\label{linpartexist}`, lines 283–286 of `arXiv:2402.01038v1`) states
  $\vertiii{e^{\mu t \Delta} v_0} \le c \|v_0\|_{PM^2}$ with $c = \max\{1, \mu^{-1}\}$, after
  computing $\|e^{\mu t \Delta} v_0\|_{\mathcal{PM}^2} = \|v_0\|_{PM^2}$ and
  $\|e^{\mu t \Delta} v_0\|_{\mathcal{Z}^4} = \mu^{-1} \|v_0\|_{PM^2}$. Under the sum norm
  $\vertiii{f} = \|f\|_{\mathcal{PM}^2} + \|f\|_{\mathcal{Z}^4}$, the exact value is
  $(1 + \mu^{-1}) \|v_0\|_{PM^2}$ (`Papers.arxiv_2402_01038.norm_heat_solutionSpaceX`), which
  exceeds $\max\{1, \mu^{-1}\} \|v_0\|_{PM^2}$ for every nonzero $v_0$ and $\mu > 0$
  (`Papers.arxiv_2402_01038.exists_norm_heat_gt_max_mul`) and satisfies the repaired bound with
  $c = 2 \max\{1, \mu^{-1}\}$ (`Papers.arxiv_2402_01038.norm_heat_solutionSpaceX_le`).
-/

public section
noncomputable section
open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal NNReal

namespace Papers.arxiv_2402_01038

/-! ### 1. Common Space-Time Convolution Mode Sum and Time-Integral Bound -/
/-- Punctured coordinatewise discrete Fourier convolution mode sum
$\sum_{i,j=1}^3 \sum_{\ell \in \mathbb{Z}^3_* \setminus \{k\}}
|\hat{F}_i(s, \ell)| |\hat{G}_j(s, k - \ell)|$ for $F, G \in X$. -/
@[expose] def convectiveModeSum (F G : SolutionSpaceX) (s : ℝ) (k : Fin 3 → ℤ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑' ℓ : {ℓ : Fin 3 → ℤ // ℓ ≠ 0 ∧ ℓ ≠ k},
    ‖(Fourier.fourierCoeffDist (F (Real.toNNReal s)) ℓ.1).ofLp i‖ *
      ‖(Fourier.fourierCoeffDist (G (Real.toNNReal s)) (k - ℓ.1)).ofLp j‖
/-- Unfolding formula for `convectiveModeSum`. -/
theorem convectiveModeSum_def (F G : SolutionSpaceX) (s : ℝ) (k : Fin 3 → ℤ) :
    convectiveModeSum F G s k =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑' ℓ : {ℓ : Fin 3 → ℤ // ℓ ≠ 0 ∧ ℓ ≠ k},
        ‖(Fourier.fourierCoeffDist (F (Real.toNNReal s)) ℓ.1).ofLp i‖ *
          ‖(Fourier.fourierCoeffDist (G (Real.toNNReal s)) (k - ℓ.1)).ofLp j‖ := rfl
/-- Nonnegativity of `convectiveModeSum`. -/
theorem convectiveModeSum_nonneg (F G : SolutionSpaceX) (s : ℝ) (k : Fin 3 → ℤ) :
    0 ≤ convectiveModeSum F G s k :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ by positivity
/-- Summability of each coordinatewise punctured discrete convolution series in
`convectiveModeSum`. -/
theorem summable_convectiveModeTerm (F G : SolutionSpaceX) (s : ℝ) (i j : Fin 3) (k : Fin 3 → ℤ) :
    Summable fun ℓ : {ℓ : Fin 3 → ℤ // ℓ ≠ 0 ∧ ℓ ≠ k} ↦
      ‖(Fourier.fourierCoeffDist (F (Real.toNNReal s)) ℓ.1).ofLp i‖ *
        ‖(Fourier.fourierCoeffDist (G (Real.toNNReal s)) (k - ℓ.1)).ofLp j‖ := by
  simpa only [Fourier.SpaceTimePM.toDist_slice, Fourier.SpaceTimePMZ.coe_toSpaceTimePM] using
    Fourier.summable_norm_ofLp_fourierCoeffDist_mul_sub
      (F.toSpaceTimePM.slice (Real.toNNReal s)) (G.toSpaceTimePM.slice (Real.toNNReal s)) i j k
private theorem aemeasurable_coord_norm_fourierCoeff (F : SolutionSpaceX) (i : Fin 3)
    (m : Fin 3 → ℤ) :
    AEMeasurable (fun s : ℝ ↦ ‖(Fourier.fourierCoeffDist (F (Real.toNNReal s)) m).ofLp i‖)
      (volume.restrict (Ioi 0)) :=
  (((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable
    (F.toSpaceTimePM.aestronglyMeasurable_fourierCoeffDist m)).norm).aemeasurable
/-- Almost-everywhere strong measurability of `s ↦ convectiveModeSum F G s k` on $(0, \infty)$. -/
theorem aestronglyMeasurable_convectiveModeSum (F G : SolutionSpaceX) (k : Fin 3 → ℤ) :
    AEStronglyMeasurable (convectiveModeSum F G · k) (volume.restrict (Ioi 0)) := by
  rw [funext fun s ↦ convectiveModeSum_def F G s k]
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
  have hterm (ℓ : {ℓ : Fin 3 → ℤ // ℓ ≠ 0 ∧ ℓ ≠ k}) :
      AEMeasurable (fun s : ℝ ↦ ENNReal.ofReal
        (‖(Fourier.fourierCoeffDist (F (Real.toNNReal s)) ℓ.1).ofLp i‖ *
          ‖(Fourier.fourierCoeffDist (G (Real.toNNReal s)) (k - ℓ.1)).ofLp j‖))
        (volume.restrict (Ioi 0)) :=
    ((aemeasurable_coord_norm_fourierCoeff F i ℓ.1).mul
      (aemeasurable_coord_norm_fourierCoeff G j (k - ℓ.1))).ennreal_ofReal
  have heq (s : ℝ) :
      (∑' ℓ : {ℓ : Fin 3 → ℤ // ℓ ≠ 0 ∧ ℓ ≠ k},
        ‖(Fourier.fourierCoeffDist (F (Real.toNNReal s)) ℓ.1).ofLp i‖ *
          ‖(Fourier.fourierCoeffDist (G (Real.toNNReal s)) (k - ℓ.1)).ofLp j‖) =
      (∑' ℓ : {ℓ : Fin 3 → ℤ // ℓ ≠ 0 ∧ ℓ ≠ k}, ENNReal.ofReal
        (‖(Fourier.fourierCoeffDist (F (Real.toNNReal s)) ℓ.1).ofLp i‖ *
          ‖(Fourier.fourierCoeffDist (G (Real.toNNReal s)) (k - ℓ.1)).ofLp j‖)).toReal := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (summable_convectiveModeTerm F G s i j k),
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ by positivity)]
  simp_rw [heq]
  exact (ENNReal.measurable_toReal.comp_aemeasurable
    (AEMeasurable.tsum hterm)).aestronglyMeasurable
private theorem norm_intVec_sq_le_two_mul_add_sub_sq (k m : Fin 3 → ℤ) :
    ‖Fourier.intVec k‖ ^ 2 ≤ 2 * (‖Fourier.intVec (k - m)‖ ^ 2 + ‖Fourier.intVec m‖ ^ 2) := by
  have htri : ‖Fourier.intVec k‖ ≤ ‖Fourier.intVec (k - m)‖ + ‖Fourier.intVec m‖ := by
    simpa [Fourier.intVec_sub] using norm_le_norm_sub_add (Fourier.intVec k) (Fourier.intVec m)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
    sq_nonneg (‖Fourier.intVec (k - m)‖ - ‖Fourier.intVec m‖)]
private theorem lintegral_mode_pair_le (F G : SolutionSpaceX) (i j : Fin 3) {k m : Fin 3 → ℤ}
    (hm : m ≠ 0) (hkm : k - m ≠ 0) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal
      (‖Fourier.intVec k‖ ^ 3 *
        (‖(Fourier.fourierCoeffDist (F (Real.toNNReal s)) m).ofLp i‖ *
          ‖(Fourier.fourierCoeffDist (G (Real.toNNReal s)) (k - m)).ofLp j‖)) ≤
      ENNReal.ofReal (2 * ‖Fourier.intVec k‖ /
          (‖Fourier.intVec m‖ ^ 2 * ‖Fourier.intVec (k - m)‖ ^ 2)) *
        ENNReal.ofReal (‖F.toSpaceTimeZ‖ * ‖G.toSpaceTimePM‖ +
          ‖F.toSpaceTimePM‖ * ‖G.toSpaceTimeZ‖) := by
  have hm_sq : 0 < ‖Fourier.intVec m‖ ^ 2 := sq_pos_of_pos (Fourier.norm_intVec_pos_of_ne_zero hm)
  have hkm_sq : 0 < ‖Fourier.intVec (k - m)‖ ^ 2 :=
    sq_pos_of_pos (Fourier.norm_intVec_pos_of_ne_zero hkm)
  set w : ℝ := 2 * ‖Fourier.intVec k‖ / (‖Fourier.intVec m‖ ^ 2 * ‖Fourier.intVec (k - m)‖ ^ 2)
  have hw_nn : 0 ≤ w := by positivity
  let g₁ (s : ℝ) : ℝ := ‖G.toSpaceTimePM‖ *
    (‖Fourier.intVec m‖ ^ (4 : ℝ) * ‖Fourier.fourierCoeffDist (F (Real.toNNReal s)) m‖)
  let g₂ (s : ℝ) : ℝ := ‖F.toSpaceTimePM‖ *
    (‖Fourier.intVec (k - m)‖ ^ (4 : ℝ) *
      ‖Fourier.fourierCoeffDist (G (Real.toNNReal s)) (k - m)‖)
  have hg₁_int : IntegrableOn g₁ (Ioi 0) volume :=
    (((F.toSpaceTimeZ.integrableOn_fourierCoeffDist hm).norm).const_mul _).const_mul _
  have hg₂_int : IntegrableOn g₂ (Ioi 0) volume :=
    (((G.toSpaceTimeZ.integrableOn_fourierCoeffDist hkm).norm).const_mul _).const_mul _
  have hpt (s : ℝ) :
      ‖Fourier.intVec k‖ ^ 3 * (‖(Fourier.fourierCoeffDist (F (Real.toNNReal s)) m).ofLp i‖ *
        ‖(Fourier.fourierCoeffDist (G (Real.toNNReal s)) (k - m)).ofLp j‖) ≤ w * (g₁ s + g₂ s) := by
    set aF := ‖(Fourier.fourierCoeffDist (F (Real.toNNReal s)) m).ofLp i‖
    set bG := ‖(Fourier.fourierCoeffDist (G (Real.toNNReal s)) (k - m)).ofLp j‖
    have haF_le : aF ≤ ‖Fourier.fourierCoeffDist (F (Real.toNNReal s)) m‖ := PiLp.norm_apply_le _ i
    have hbG_le : bG ≤ ‖Fourier.fourierCoeffDist (G (Real.toNNReal s)) (k - m)‖ :=
      PiLp.norm_apply_le _ j
    have hG_pm : ‖Fourier.intVec (k - m)‖ ^ 2 * bG ≤ ‖G.toSpaceTimePM‖ := by
      have h1 := mul_le_mul_of_nonneg_left hbG_le (sq_nonneg ‖Fourier.intVec (k - m)‖)
      have h2 := G.toSpaceTimePM.mul_norm_fourierCoeff_le_norm hkm (Real.toNNReal s)
      rw [Real.rpow_two] at h2
      exact h1.trans h2
    have hF_pm : ‖Fourier.intVec m‖ ^ 2 * aF ≤ ‖F.toSpaceTimePM‖ := by
      have h1 := mul_le_mul_of_nonneg_left haF_le (sq_nonneg ‖Fourier.intVec m‖)
      have h2 := F.toSpaceTimePM.mul_norm_fourierCoeff_le_norm hm (Real.toNNReal s)
      rw [Real.rpow_two] at h2
      exact h1.trans h2
    have ht₁ : ‖Fourier.intVec m‖ ^ 4 * aF * (‖Fourier.intVec (k - m)‖ ^ 2 * bG) ≤ g₁ s := by
      dsimp [g₁]
      have hr4 : ‖Fourier.intVec m‖ ^ (4 : ℝ) = ‖Fourier.intVec m‖ ^ 4 := by
        rw [← Real.rpow_natCast]; norm_num
      rw [hr4, mul_comm ‖G.toSpaceTimePM‖]
      exact mul_le_mul (mul_le_mul_of_nonneg_left haF_le (by positivity)) hG_pm
        (by positivity) (by positivity)
    have ht₂ : (‖Fourier.intVec m‖ ^ 2 * aF) * (‖Fourier.intVec (k - m)‖ ^ 4 * bG) ≤ g₂ s := by
      dsimp [g₂]
      have hr4 : ‖Fourier.intVec (k - m)‖ ^ (4 : ℝ) = ‖Fourier.intVec (k - m)‖ ^ 4 := by
        rw [← Real.rpow_natCast]; norm_num
      rw [hr4]
      exact mul_le_mul hF_pm (mul_le_mul_of_nonneg_left hbG_le (by positivity))
        (by positivity) (norm_nonneg _)
    calc ‖Fourier.intVec k‖ ^ 3 * (aF * bG)
        ≤ ‖Fourier.intVec k‖ * (2 * (‖Fourier.intVec (k - m)‖ ^ 2 + ‖Fourier.intVec m‖ ^ 2)) *
            (aF * bG) := by
          rw [show ‖Fourier.intVec k‖ ^ 3 = ‖Fourier.intVec k‖ * ‖Fourier.intVec k‖ ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (norm_intVec_sq_le_two_mul_add_sub_sq k m) (norm_nonneg _))
            (by positivity)
      _ = w * (‖Fourier.intVec m‖ ^ 4 * aF * (‖Fourier.intVec (k - m)‖ ^ 2 * bG) +
            (‖Fourier.intVec m‖ ^ 2 * aF) * (‖Fourier.intVec (k - m)‖ ^ 4 * bG)) := by
          dsimp [w]
          rw [div_mul_eq_mul_div, eq_div_iff (mul_pos hm_sq hkm_sq).ne']
          ring
      _ ≤ w * (g₁ s + g₂ s) := mul_le_mul_of_nonneg_left (add_le_add ht₁ ht₂) hw_nn
  have hint_sum : ∫ s in Ioi (0 : ℝ), (g₁ s + g₂ s) ≤
      ‖F.toSpaceTimeZ‖ * ‖G.toSpaceTimePM‖ + ‖F.toSpaceTimePM‖ * ‖G.toSpaceTimeZ‖ := by
    rw [integral_add hg₁_int hg₂_int]
    refine add_le_add ?_ ?_
    · dsimp [g₁]; rw [integral_const_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Fourier.integral_mul_norm_fourierCoeff_le_norm F.toSpaceTimeZ hm) (norm_nonneg _)
    · dsimp [g₂]; rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (Fourier.integral_mul_norm_fourierCoeff_le_norm G.toSpaceTimeZ hkm) (norm_nonneg _)
  refine (lintegral_mono fun s ↦ ENNReal.ofReal_le_ofReal (hpt s)).trans ?_
  simp_rw [ENNReal.ofReal_mul hw_nn]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hof := ofReal_integral_eq_lintegral_ofReal (hg₁_int.add hg₂_int)
    (Eventually.of_forall fun s ↦ add_nonneg (by dsimp [g₁]; positivity)
      (by dsimp [g₂]; positivity))
  simp only [Pi.add_apply] at hof
  rw [← hof]
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hint_sum) (by positivity)
private theorem lintegral_norm_cubed_mul_convectiveModeSum_le (F G : SolutionSpaceX)
    {k : Fin 3 → ℤ} (hk : k ≠ 0) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (‖Fourier.intVec k‖ ^ 3 * convectiveModeSum F G s k) ≤
      ENNReal.ofReal (18 * Fourier.latticeConvThreeConst *
        (‖F.toSpaceTimeZ‖ * ‖G.toSpaceTimePM‖ + ‖F.toSpaceTimePM‖ * ‖G.toSpaceTimeZ‖)) := by
  set μ₀ : Measure ℝ := volume.restrict (Ioi 0)
  set C_FG : ℝ := ‖F.toSpaceTimeZ‖ * ‖G.toSpaceTimePM‖ + ‖F.toSpaceTimePM‖ * ‖G.toSpaceTimeZ‖
  have hk_pos : 0 < ‖Fourier.intVec k‖ := Fourier.norm_intVec_pos_of_ne_zero hk
  have hij (i j : Fin 3) :
      ∫⁻ s, ENNReal.ofReal (‖Fourier.intVec k‖ ^ 3 *
        ∑' ℓ : {ℓ : Fin 3 → ℤ // ℓ ≠ 0 ∧ ℓ ≠ k},
          ‖(Fourier.fourierCoeffDist (F (Real.toNNReal s)) ℓ.1).ofLp i‖ *
            ‖(Fourier.fourierCoeffDist (G (Real.toNNReal s)) (k - ℓ.1)).ofLp j‖) ∂μ₀ ≤
        ENNReal.ofReal (2 * Fourier.latticeConvThreeConst * C_FG) := by
    let term (ℓ : {ℓ : Fin 3 → ℤ // ℓ ≠ 0 ∧ ℓ ≠ k}) (s : ℝ) : ℝ≥0∞ :=
      ENNReal.ofReal (‖Fourier.intVec k‖ ^ 3 *
        (‖(Fourier.fourierCoeffDist (F (Real.toNNReal s)) ℓ.1).ofLp i‖ *
          ‖(Fourier.fourierCoeffDist (G (Real.toNNReal s)) (k - ℓ.1)).ofLp j‖))
    have hterm_meas (ℓ : {ℓ : Fin 3 → ℤ // ℓ ≠ 0 ∧ ℓ ≠ k}) : AEMeasurable (term ℓ) μ₀ :=
      (((aemeasurable_coord_norm_fourierCoeff F i ℓ.1).mul
        (aemeasurable_coord_norm_fourierCoeff G j (k - ℓ.1))).const_mul _).ennreal_ofReal
    have hpt_tsum (s : ℝ) :
        ENNReal.ofReal (‖Fourier.intVec k‖ ^ 3 *
          ∑' ℓ : {ℓ : Fin 3 → ℤ // ℓ ≠ 0 ∧ ℓ ≠ k},
            ‖(Fourier.fourierCoeffDist (F (Real.toNNReal s)) ℓ.1).ofLp i‖ *
              ‖(Fourier.fourierCoeffDist (G (Real.toNNReal s)) (k - ℓ.1)).ofLp j‖) =
          ∑' ℓ, term ℓ s := by
      rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        ((summable_convectiveModeTerm F G s i j k).mul_left _)]
    simp_rw [hpt_tsum]; rw [lintegral_tsum hterm_meas]
    calc (∑' ℓ : {ℓ : Fin 3 → ℤ // ℓ ≠ 0 ∧ ℓ ≠ k}, ∫⁻ s, term ℓ s ∂μ₀)
        ≤ ∑' ℓ : {ℓ : Fin 3 → ℤ // ℓ ≠ 0 ∧ ℓ ≠ k},
            ENNReal.ofReal (2 * ‖Fourier.intVec k‖ *
              (1 / (‖Fourier.intVec ℓ.1‖ ^ 2 * ‖Fourier.intVec (k - ℓ.1)‖ ^ 2))) *
            ENNReal.ofReal C_FG :=
          Summable.tsum_le_tsum (fun ℓ ↦ by
            simpa only [mul_one_div] using
              lintegral_mode_pair_le F G i j ℓ.2.1 (sub_ne_zero.2 ℓ.2.2.symm))
            CompleteLattice.summable CompleteLattice.summable
      _ = ENNReal.ofReal (2 * ‖Fourier.intVec k‖ *
            ∑' ℓ : {ℓ : Fin 3 → ℤ // ℓ ≠ 0 ∧ ℓ ≠ k},
              1 / (‖Fourier.intVec ℓ.1‖ ^ 2 * ‖Fourier.intVec (k - ℓ.1)‖ ^ 2)) *
            ENNReal.ofReal C_FG := by
          rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
            ((Fourier.summable_inv_norm_intVec_sq_mul_sub_sq k).mul_left _), tsum_mul_left]
      _ ≤ ENNReal.ofReal (2 * Fourier.latticeConvThreeConst) * ENNReal.ofReal C_FG :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal <|
            (mul_le_mul_of_nonneg_left (Fourier.tsum_inv_norm_intVec_sq_mul_sub_sq_le hk)
              (by positivity)).trans_eq (by field_simp [hk_pos.ne'])) (by positivity)
      _ = ENNReal.ofReal (2 * Fourier.latticeConvThreeConst * C_FG) := by
          rw [← ENNReal.ofReal_mul
            (mul_nonneg (by positivity) Fourier.latticeConvThreeConst_pos.le)]
  have hsum_eq (s : ℝ) :
      ENNReal.ofReal (‖Fourier.intVec k‖ ^ 3 * convectiveModeSum F G s k) =
        ∑ i : Fin 3, ∑ j : Fin 3, ENNReal.ofReal (‖Fourier.intVec k‖ ^ 3 *
          ∑' ℓ : {ℓ : Fin 3 → ℤ // ℓ ≠ 0 ∧ ℓ ≠ k},
            ‖(Fourier.fourierCoeffDist (F (Real.toNNReal s)) ℓ.1).ofLp i‖ *
              ‖(Fourier.fourierCoeffDist (G (Real.toNNReal s)) (k - ℓ.1)).ofLp j‖) := by
    rw [convectiveModeSum_def, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
      (fun _ _ ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
        tsum_nonneg fun _ ↦ by positivity))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
      (fun _ _ ↦ mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity))]
  have hmeas_ij (i j : Fin 3) :
      AEMeasurable (fun s : ℝ ↦ ENNReal.ofReal (‖Fourier.intVec k‖ ^ 3 *
        ∑' ℓ : {ℓ : Fin 3 → ℤ // ℓ ≠ 0 ∧ ℓ ≠ k},
          ‖(Fourier.fourierCoeffDist (F (Real.toNNReal s)) ℓ.1).ofLp i‖ *
            ‖(Fourier.fourierCoeffDist (G (Real.toNNReal s)) (k - ℓ.1)).ofLp j‖)) μ₀ := by
    let g_ij (ℓ : {ℓ : Fin 3 → ℤ // ℓ ≠ 0 ∧ ℓ ≠ k}) (s : ℝ) : ℝ≥0∞ :=
      ENNReal.ofReal (‖Fourier.intVec k‖ ^ 3 *
        (‖(Fourier.fourierCoeffDist (F (Real.toNNReal s)) ℓ.1).ofLp i‖ *
          ‖(Fourier.fourierCoeffDist (G (Real.toNNReal s)) (k - ℓ.1)).ofLp j‖))
    have hg_meas (ℓ : {ℓ : Fin 3 → ℤ // ℓ ≠ 0 ∧ ℓ ≠ k}) : AEMeasurable (g_ij ℓ) μ₀ :=
      (((aemeasurable_coord_norm_fourierCoeff F i ℓ.1).mul
        (aemeasurable_coord_norm_fourierCoeff G j (k - ℓ.1))).const_mul _).ennreal_ofReal
    have htsum_meas : AEMeasurable (fun s ↦ ∑' ℓ, g_ij ℓ s) μ₀ := by
      simp_rw [tsum_eq_iSup_sum]
      exact .iSup fun s ↦ Finset.aemeasurable_fun_sum s fun ℓ _ ↦ hg_meas ℓ
    refine htsum_meas.congr (Eventually.of_forall fun s ↦ ?_)
    dsimp only [g_ij]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      ((summable_convectiveModeTerm F G s i j k).mul_left _), tsum_mul_left]
  simp_rw [hsum_eq]
  rw [lintegral_finsetSum' Finset.univ fun i _ ↦
    Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ hmeas_ij i j]
  calc
    (∑ i : Fin 3, ∫⁻ s, (∑ j : Fin 3, ENNReal.ofReal (‖Fourier.intVec k‖ ^ 3 *
        ∑' ℓ : {ℓ : Fin 3 → ℤ // ℓ ≠ 0 ∧ ℓ ≠ k},
          ‖(Fourier.fourierCoeffDist (F (Real.toNNReal s)) ℓ.1).ofLp i‖ *
            ‖(Fourier.fourierCoeffDist (G (Real.toNNReal s)) (k - ℓ.1)).ofLp j‖)) ∂μ₀)
        = ∑ i : Fin 3, ∑ j : Fin 3, ∫⁻ s, ENNReal.ofReal (‖Fourier.intVec k‖ ^ 3 *
            ∑' ℓ : {ℓ : Fin 3 → ℤ // ℓ ≠ 0 ∧ ℓ ≠ k},
              ‖(Fourier.fourierCoeffDist (F (Real.toNNReal s)) ℓ.1).ofLp i‖ *
                ‖(Fourier.fourierCoeffDist (G (Real.toNNReal s)) (k - ℓ.1)).ofLp j‖) ∂μ₀ :=
          Finset.sum_congr rfl fun i _ ↦
            lintegral_finsetSum' Finset.univ fun j _ ↦ hmeas_ij i j
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3,
          ENNReal.ofReal (2 * Fourier.latticeConvThreeConst * C_FG) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hij i j
    _ = ENNReal.ofReal (18 * Fourier.latticeConvThreeConst * C_FG) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          rw [← ENNReal.ofReal_nsmul, ← ENNReal.ofReal_nsmul]
          congr 1; norm_num; ring
/-- For every nonzero lattice frequency $k \neq 0$ and $F, G \in X$, the punctured convolution mode
sum $s \mapsto \mathrm{convectiveModeSum}(F, G, s, k)$ is integrable on $(0, \infty)$. -/
theorem integrableOn_convectiveModeSum (F G : SolutionSpaceX) {k : Fin 3 → ℤ} (hk : k ≠ 0) :
    IntegrableOn (convectiveModeSum F G · k) (Ioi 0) volume := by
  refine ⟨aestronglyMeasurable_convectiveModeSum F G k, ?_⟩
  have hk_cube : 0 < ‖Fourier.intVec k‖ ^ 3 := pow_pos (Fourier.norm_intVec_pos_of_ne_zero hk) 3
  have heq (s : ℝ) : (‖convectiveModeSum F G s k‖₊ : ℝ≥0∞) =
      ENNReal.ofReal (‖Fourier.intVec k‖ ^ 3)⁻¹ *
        ENNReal.ofReal (‖Fourier.intVec k‖ ^ 3 * convectiveModeSum F G s k) := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
      Real.norm_of_nonneg (convectiveModeSum_nonneg F G s k),
      ← ENNReal.ofReal_mul (inv_nonneg.2 hk_cube.le), inv_mul_cancel_left₀ hk_cube.ne']
  rw [hasFiniteIntegral_def]; simp_rw [eNorm_eq_nnNorm, heq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((lintegral_norm_cubed_mul_convectiveModeSum_le F G hk).trans_lt ENNReal.ofReal_lt_top)
/-- Integrability on $(0, \infty)$ of $s \mapsto |k|^3 \mathrm{convectiveModeSum}(F, G, s, k)$ for
every $k \in \mathbb{Z}^3$ and $F, G \in X$. -/
theorem integrableOn_norm_cubed_mul_convectiveModeSum (F G : SolutionSpaceX) (k : Fin 3 → ℤ) :
    IntegrableOn (fun s ↦ ‖Fourier.intVec k‖ ^ 3 * convectiveModeSum F G s k) (Ioi 0) volume := by
  by_cases hk : k = 0
  · subst hk
    simp only [Fourier.intVec_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul]
    exact integrableOn_zero
  · exact (integrableOn_convectiveModeSum F G hk).const_mul _
/-- Quantitative cross-norm space-time convolution bound: for all $F, G \in X$ and
$k \in \mathbb{Z}^3$,
$\int_0^\infty |k|^3 \mathrm{convectiveModeSum}(F, G, s, k)\,\mathrm{d}s \le
18\,c_{\mathrm{conv}}\,(\|F\|_{\mathcal{Z}^4}\|G\|_{\mathcal{PM}^2} +
\|F\|_{\mathcal{PM}^2}\|G\|_{\mathcal{Z}^4})$. -/
theorem integral_norm_cubed_mul_convectiveModeSum_le (F G : SolutionSpaceX) (k : Fin 3 → ℤ) :
    ∫ s in Ioi (0 : ℝ), ‖Fourier.intVec k‖ ^ 3 * convectiveModeSum F G s k ≤
      18 * Fourier.latticeConvThreeConst *
        (‖F.toSpaceTimeZ‖ * ‖G.toSpaceTimePM‖ + ‖F.toSpaceTimePM‖ * ‖G.toSpaceTimeZ‖) := by
  have hRHS_nn : 0 ≤ 18 * Fourier.latticeConvThreeConst *
      (‖F.toSpaceTimeZ‖ * ‖G.toSpaceTimePM‖ + ‖F.toSpaceTimePM‖ * ‖G.toSpaceTimeZ‖) :=
    mul_nonneg (mul_nonneg (by positivity) Fourier.latticeConvThreeConst_pos.le) (by positivity)
  by_cases hk : k = 0
  · subst hk; simpa using hRHS_nn
  · rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun s ↦ mul_nonneg (by positivity) (convectiveModeSum_nonneg F G s k))
      (integrableOn_norm_cubed_mul_convectiveModeSum F G k).aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (lintegral_norm_cubed_mul_convectiveModeSum_le F G hk)).trans_eq
      (ENNReal.toReal_ofReal hRHS_nn)
/-- Combined $X$-norm space-time convolution bound: for all $F, G \in X$ and $k \in \mathbb{Z}^3$,
$\int_0^\infty |k|^3 \mathrm{convectiveModeSum}(F, G, s, k)\,\mathrm{d}s \le
18\,c_{\mathrm{conv}}\,\vertiii{F}\,\vertiii{G}$. -/
theorem integral_norm_cubed_mul_convectiveModeSum_le_mul_norm (F G : SolutionSpaceX)
    (k : Fin 3 → ℤ) :
    ∫ s in Ioi (0 : ℝ), ‖Fourier.intVec k‖ ^ 3 * convectiveModeSum F G s k ≤
      18 * Fourier.latticeConvThreeConst * ‖F‖ * ‖G‖ := by
  refine (integral_norm_cubed_mul_convectiveModeSum_le F G k).trans ?_
  rw [mul_assoc (18 * Fourier.latticeConvThreeConst)]
  exact mul_le_mul_of_nonneg_left (cross_norm_mul_le_solutionSpaceX F G)
    (mul_nonneg (by positivity) Fourier.latticeConvThreeConst_pos.le)

/-! ### 2. Linear Parabolic Semigroup Estimates on $X = \mathcal{PM}^2 \cap \mathcal{Z}^4$ -/
private theorem norm_toSpaceTimeZ_heatSemigroupXRaw {μ : ℝ} (hμ : 0 < μ)
    (v₀ : ZeroMeanVecPM3 2) :
    ‖(⟨Fourier.heatSemigroupCLM hμ v₀, (Fourier.heatSemigroupCLM hμ v₀).mem_pm,
      (by norm_num : (2 : ℝ) + 2 = 4) ▸ (Fourier.heatSemigroupCLM hμ v₀).mem_z⟩ :
        SolutionSpaceX).toSpaceTimeZ‖ =
      ‖(Fourier.heatSemigroupCLM hμ v₀).toSpaceTimeZ‖ := by
  rw [Fourier.SpaceTimeZ.norm_def, Fourier.SpaceTimeZ.norm_def]
  congr 1; ext r; simp only [Set.mem_ofPred_eq, Fourier.SpaceTimePMZ.coe_toSpaceTimeZ]
  have hr4 : ∀ k : Fin 3 → ℤ, ‖Fourier.intVec k‖ ^ (4 : ℝ) = ‖Fourier.intVec k‖ ^ (2 + 2 : ℝ) :=
    fun k ↦ by rw [show (4 : ℝ) = 2 + 2 by norm_num]
  simp_rw [hr4]; rfl
private def heatSemigroupXRaw {μ : ℝ} (hμ : 0 < μ) (v₀ : ZeroMeanVecPM3 2) :
    SolutionSpaceX :=
  ⟨Fourier.heatSemigroupCLM hμ v₀, (Fourier.heatSemigroupCLM hμ v₀).mem_pm,
    (by norm_num : (2 : ℝ) + 2 = 4) ▸ (Fourier.heatSemigroupCLM hμ v₀).mem_z⟩
private theorem norm_heatSemigroupXRaw {μ : ℝ} (hμ : 0 < μ) (v₀ : ZeroMeanVecPM3 2) :
    ‖heatSemigroupXRaw hμ v₀‖ = (1 + μ⁻¹) * ‖v₀‖ := by
  have hz : ‖(heatSemigroupXRaw hμ v₀).toSpaceTimeZ‖ =
      ‖(Fourier.heatSemigroupCLM hμ v₀).toSpaceTimeZ‖ :=
    norm_toSpaceTimeZ_heatSemigroupXRaw hμ v₀
  have hpm : ‖(heatSemigroupXRaw hμ v₀).toSpaceTimePM‖ =
      ‖(Fourier.heatSemigroupCLM hμ v₀).toSpaceTimePM‖ := rfl
  rw [norm_solutionSpaceX_eq, hpm, hz, ← Fourier.SpaceTimePMZ.norm_def,
    Fourier.heatSemigroupCLM_apply, Fourier.norm_heatSemigroupTraj]
/-- The periodic heat semigroup $v_0 \mapsto (t \mapsto e^{\mu t \Delta} v_0)$ as a continuous
$\mathbb{C}$-linear operator `ZeroMeanVecPM3 2 →L[ℂ] SolutionSpaceX` for $\mu > 0$. -/
def heatSemigroupX {μ : ℝ} (hμ : 0 < μ) : ZeroMeanVecPM3 2 →L[ℂ] SolutionSpaceX :=
  LinearMap.mkContinuous
    { toFun := heatSemigroupXRaw hμ
      map_add' := fun u v ↦ by
        ext1; change (Fourier.heatSemigroupCLM hμ (u + v) : NNReal → PeriodicDist3 Vec3C) = _
        rw [map_add]; rfl
      map_smul' := fun c u ↦ by
        ext1; change (Fourier.heatSemigroupCLM hμ (c • u) : NNReal → PeriodicDist3 Vec3C) = _
        rw [map_smul]; rfl }
    (1 + μ⁻¹) fun v₀ ↦ (norm_heatSemigroupXRaw hμ v₀).le
private theorem heatSemigroupX_eq_raw {μ : ℝ} (hμ : 0 < μ) (v₀ : ZeroMeanVecPM3 2) :
    heatSemigroupX hμ v₀ = heatSemigroupXRaw hμ v₀ := rfl
/-- Pointwise time evaluation of `heatSemigroupX` agrees with `Fourier.heatSemigroupCLM`. -/
theorem heatSemigroupX_def {μ : ℝ} (hμ : 0 < μ) (v₀ : ZeroMeanVecPM3 2) (t : NNReal) :
    heatSemigroupX hμ v₀ t = Fourier.heatSemigroupCLM hμ v₀ t := by
  rw [heatSemigroupX_eq_raw]; rfl
@[simp, grind =]
theorem heatSemigroupX_apply_time {μ : ℝ} (hμ : 0 < μ) (v₀ : ZeroMeanVecPM3 2) (t : NNReal) :
    heatSemigroupX hμ v₀ t = Fourier.heatSemigroupCLM hμ v₀ t :=
  heatSemigroupX_def hμ v₀ t
@[simp]
theorem toSpaceTimePM_heatSemigroupX {μ : ℝ} (hμ : 0 < μ) (v₀ : ZeroMeanVecPM3 2) :
    (heatSemigroupX hμ v₀).toSpaceTimePM = (Fourier.heatSemigroupCLM hμ v₀).toSpaceTimePM := by
  ext1; funext t; exact heatSemigroupX_def hμ v₀ t
theorem fourierCoeffDist_heatSemigroupX {μ : ℝ} (hμ : 0 < μ) (v₀ : ZeroMeanVecPM3 2)
    (t : NNReal) (k : Fin 3 → ℤ) :
    Fourier.fourierCoeffDist (heatSemigroupX hμ v₀ t) k =
      Real.exp (-μ * (t : ℝ) * ‖Fourier.intVec k‖ ^ 2) • Fourier.fourierCoeffDist v₀.toDist k := by
  simp
theorem heatSemigroupX_zero_time {μ : ℝ} (hμ : 0 < μ) (v₀ : ZeroMeanVecPM3 2) :
    heatSemigroupX hμ v₀ 0 = v₀.toDist := by simp
/-- Exact $\mathcal{PM}^2$ norm of the linear heat semigroup trajectory:
$\|e^{\mu t \Delta} v_0\|_{\mathcal{PM}^2} = \|v_0\|_{PM^2}$. -/
theorem norm_heat_pm2 {μ : ℝ} (hμ : 0 < μ) (v₀ : ZeroMeanVecPM3 2) :
    ‖(Fourier.heatSemigroupCLM hμ v₀).toSpaceTimePM‖ = ‖v₀‖ := by
  simpa using Fourier.norm_toSpaceTimePM_heatSemigroupTraj hμ v₀
/-- Exact $\mathcal{PM}^2$ norm of `heatSemigroupX hμ v₀`. -/
theorem norm_heatSemigroupX_pm2 {μ : ℝ} (hμ : 0 < μ) (v₀ : ZeroMeanVecPM3 2) :
    ‖(heatSemigroupX hμ v₀).toSpaceTimePM‖ = ‖v₀‖ := by
  rw [toSpaceTimePM_heatSemigroupX]; exact norm_heat_pm2 hμ v₀
/-- Exact $\mathcal{Z}^4$ norm of the linear heat semigroup trajectory:
$\|e^{\mu t \Delta} v_0\|_{\mathcal{Z}^4} = \|v_0\|_{PM^2} / \mu$. -/
theorem norm_heat_z4 {μ : ℝ} (hμ : 0 < μ) (v₀ : ZeroMeanVecPM3 2) :
    ‖(Fourier.heatSemigroupCLM hμ v₀).toSpaceTimeZ‖ = ‖v₀‖ / μ := by
  simpa using Fourier.norm_toSpaceTimeZ_heatSemigroupTraj hμ v₀
/-- Exact $\mathcal{Z}^4$ norm of `heatSemigroupX hμ v₀`. -/
theorem norm_heatSemigroupX_z4 {μ : ℝ} (hμ : 0 < μ) (v₀ : ZeroMeanVecPM3 2) :
    ‖(heatSemigroupX hμ v₀).toSpaceTimeZ‖ = ‖v₀‖ / μ := by
  rw [heatSemigroupX_eq_raw]
  exact (norm_toSpaceTimeZ_heatSemigroupXRaw hμ v₀).trans (norm_heat_z4 hμ v₀)
/-- Exact combined $X$-norm of the linear heat semigroup trajectory:
$\vertiii{e^{\mu t \Delta} v_0} = (1 + \mu^{-1}) \|v_0\|_{PM^2}$. -/
theorem norm_heat_solutionSpaceX {μ : ℝ} (hμ : 0 < μ) (v₀ : ZeroMeanVecPM3 2) :
    ‖heatSemigroupX hμ v₀‖ = (1 + μ⁻¹) * ‖v₀‖ := by
  rw [heatSemigroupX_eq_raw]; exact norm_heatSemigroupXRaw hμ v₀
/-- Repaired linear estimate on `SolutionSpaceX` in terms of $\max(1, \mu^{-1})$:
$\vertiii{e^{\mu t \Delta} v_0} \le 2 \max(1, \mu^{-1}) \|v_0\|_{PM^2}$. -/
theorem norm_heat_solutionSpaceX_le {μ : ℝ} (hμ : 0 < μ) (v₀ : ZeroMeanVecPM3 2) :
    ‖heatSemigroupX hμ v₀‖ ≤ 2 * max 1 μ⁻¹ * ‖v₀‖ := by
  rw [norm_heat_solutionSpaceX]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v₀)
  linarith [le_max_left (1 : ℝ) μ⁻¹, le_max_right (1 : ℝ) μ⁻¹]
/-- Concrete witness on `ZeroMeanVecPM3 2` at $\mu = 1$ showing that the unscaled constant
$\max(1, \mu^{-1}) = 1$ is strictly exceeded by $\vertiii{e^{\mu t \Delta} v_0} = 2 \|v_0\|_{PM^2}$
for nonzero divergence-free real initial data. -/
theorem exists_norm_heat_gt_max_mul :
    ∃ v₀ : ZeroMeanVecPM3 2,
      Fourier.IsDivergenceFree v₀.toDist ∧
      Fourier.IsRealVecDist v₀.toDist ∧
      v₀ ≠ 0 ∧
      max 1 (1 : ℝ)⁻¹ * ‖v₀‖ < ‖heatSemigroupX zero_lt_one v₀‖ := by
  let k₁ : Fin 3 → ℤ := fun i ↦ if i = 0 then 1 else 0
  have hk₁ : k₁ ≠ 0 := fun h ↦ by simpa [k₁] using congrFun h 0
  let e₂ : Vec3C := EuclideanSpace.single 1 1
  let c : (Fin 3 → ℤ) → Vec3C := fun k ↦ if k = k₁ ∨ k = -k₁ then e₂ else 0
  have hc0 : c 0 = 0 := by simp [c, hk₁, hk₁.symm]
  have hk₁_sq : ‖Fourier.intVec k₁‖ ^ 2 = 1 := by
    simp [Fourier.norm_intVec_sq, k₁]
  have hc_bdd : ∀ k : Fin 3 → ℤ, k ≠ 0 → ‖Fourier.intVec k‖ ^ (2 : ℝ) * ‖c k‖ ≤ 1 := by
    intro k _; dsimp [c]; split_ifs with h
    · have hsq : ‖Fourier.intVec k‖ ^ 2 = 1 := by rcases h with rfl | rfl <;> simp [hk₁_sq]
      rw [Real.rpow_two, hsq, one_mul]; simp [e₂]
    · simp
  let w₀ : ZeroMeanVecPM3 2 := Fourier.ZeroMeanPM.ofBoundedCoeffs (by positivity) c hc0 hc_bdd
  have hw₀_pos : 0 < ‖w₀‖ := by
    have hle := Fourier.mul_norm_fourierCoeff_le_norm w₀ hk₁
    have hcoeff : ‖Fourier.fourierCoeffDist w₀.toDist k₁‖ = 1 := by simp [w₀, c, e₂]
    rw [Real.rpow_two, hk₁_sq, hcoeff, one_mul] at hle
    exact zero_lt_one.trans_le hle
  refine ⟨w₀, ?_, ?_, norm_pos_iff.mp hw₀_pos, ?_⟩
  · rw [Fourier.isDivergenceFree_iff_fourierCoeff]; intro k
    simp only [w₀, Fourier.ZeroMeanPM.fourierCoeffDist_ofBoundedCoeffs]; dsimp [c]
    split_ifs with h
    · rcases h with rfl | rfl <;> (rw [Fin.sum_univ_three]; simp [k₁, e₂])
    · simp
  · rw [Fourier.isRealVecDist_def]; intro k j
    simp only [w₀, Fourier.ZeroMeanPM.fourierCoeffDist_ofBoundedCoeffs]
    have hsym : (-k = k₁ ∨ -k = -k₁) ↔ (k = k₁ ∨ k = -k₁) :=
      ⟨fun h ↦ h.elim (fun h1 ↦ .inr (neg_eq_iff_eq_neg.mp h1)) (fun h2 ↦ .inl (neg_inj.mp h2)),
        fun h ↦ h.elim (fun h1 ↦ .inr (congrArg Neg.neg h1)) (fun h2 ↦ .inl (by rw [h2, neg_neg]))⟩
    dsimp [c]; rw [if_congr hsym rfl rfl]
    split_ifs
    · by_cases hj : j = 1 <;> simp [e₂, hj]
    · simp
  · rw [norm_heat_solutionSpaceX]; norm_num; linarith
/-- Continuity on $(0, \infty)$ of the spatial slice trajectory of `heatSemigroupX hμ v₀`. -/
theorem continuousOn_slice_heatSemigroupX_Ioi {μ : ℝ} (hμ : 0 < μ) (v₀ : ZeroMeanVecPM3 2) :
    ContinuousOn (fun t : NNReal ↦ (heatSemigroupX hμ v₀).toSpaceTimePM.slice t) (Ioi 0) := by
  have heq : (fun t : NNReal ↦ (heatSemigroupX hμ v₀).toSpaceTimePM.slice t) =
      fun t : NNReal ↦ (Fourier.heatSemigroupTraj hμ v₀).toSpaceTimePM.slice t := by
    funext t; ext1; exact heatSemigroupX_def hμ v₀ t
  rw [heq]
  exact Fourier.continuousOn_slice_heatSemigroupTraj_Ioi hμ v₀
/-- Divergence-freeness of `heatSemigroupX hμ v₀ t` at all times $t \ge 0$ when $v_0$ is
divergence-free. -/
theorem isDivergenceFree_heatSemigroupX {μ : ℝ} (hμ : 0 < μ) {v₀ : ZeroMeanVecPM3 2}
    (hv₀ : Fourier.IsDivergenceFree v₀.toDist) (t : NNReal) :
    Fourier.IsDivergenceFree (heatSemigroupX hμ v₀ t) := by
  rw [Fourier.isDivergenceFree_iff_fourierCoeff] at hv₀ ⊢
  intro k
  have hsum :
      (∑ j : Fin 3, (k j : ℂ) * (Fourier.fourierCoeffDist (heatSemigroupX hμ v₀ t) k).ofLp j) =
        ((Real.exp (-μ * (t : ℝ) * ‖Fourier.intVec k‖ ^ 2) : ℝ) : ℂ) *
          ∑ j : Fin 3, (k j : ℂ) * (Fourier.fourierCoeffDist v₀.toDist k).ofLp j := by
    rw [fourierCoeffDist_heatSemigroupX, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Complex.real_smul]; ring
  rw [hsum, hv₀ k, mul_zero]
/-- Reality preservation of `heatSemigroupX hμ v₀ t` at all times $t \ge 0$ when $v_0$ satisfies
`Fourier.IsRealVecDist`. -/
theorem isRealVecDist_heatSemigroupX {μ : ℝ} (hμ : 0 < μ) {v₀ : ZeroMeanVecPM3 2}
    (hv₀ : Fourier.IsRealVecDist v₀.toDist) (t : NNReal) :
    Fourier.IsRealVecDist (heatSemigroupX hμ v₀ t) := by
  rw [Fourier.isRealVecDist_def] at hv₀ ⊢
  intro k j
  simp only [fourierCoeffDist_heatSemigroupX, Fourier.intVec_neg, norm_neg, PiLp.smul_apply,
    Complex.real_smul, map_mul, Complex.conj_ofReal, hv₀ k j]

/-! ### 3. Duhamel Convective Leray Bilinear Form and Space-Time Estimates -/
private theorem tendsto_intCubeThree_atTop : Tendsto Fourier.intCubeThree atTop atTop :=
  tendsto_atTop_atTop.2 fun A ↦ ⟨A.sup fun m ↦ ⌈‖m‖⌉₊, fun _ hn m hm ↦ Fourier.mem_intCubeThree.2 <|
    (Nat.le_ceil ‖m‖).trans (Nat.cast_le.2 ((Finset.le_sup (f := fun r ↦ ⌈‖r‖⌉₊) hm).trans hn))⟩
private theorem aestronglyMeasurable_fourierCoeff_pmTwoProduct (F G : SolutionSpaceX)
    (i j : Fin 3) (k : Fin 3 → ℤ) :
    AEStronglyMeasurable
      (fun s : ℝ ↦ Fourier.fourierCoeffDist
        (Fourier.pmTwoProductDist
          (Fourier.zeroMeanPMCoord i (F.toSpaceTimePM.slice (Real.toNNReal s)))
          (Fourier.zeroMeanPMCoord j (G.toSpaceTimePM.slice (Real.toNNReal s)))) k)
      (volume.restrict (Ioi 0)) := by
  have hmeas_n (n : ℕ) :
      AEStronglyMeasurable
        (fun s : ℝ ↦ ∑ ℓ ∈ Fourier.intCubeThree n,
          (Fourier.fourierCoeffDist (F (Real.toNNReal s)) ℓ).ofLp i *
            (Fourier.fourierCoeffDist (G (Real.toNNReal s)) (k - ℓ)).ofLp j)
        (volume.restrict (Ioi 0)) :=
    Finset.aestronglyMeasurable_fun_sum (Fourier.intCubeThree n) fun ℓ _ ↦
      ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable
        (F.toSpaceTimePM.aestronglyMeasurable_fourierCoeffDist ℓ)).mul
        ((EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable
          (G.toSpaceTimePM.aestronglyMeasurable_fourierCoeffDist (k - ℓ)))
  refine aestronglyMeasurable_of_tendsto_ae atTop hmeas_n (Eventually.of_forall fun s ↦ ?_)
  rw [Fourier.fourierCoeffDist_pmTwoProductDist]
  have hsum := ((Fourier.zeroMeanPMCoord i
    (F.toSpaceTimePM.slice (Real.toNNReal s))).toPseudomeasure.summable_fourierCoeffDist_mul_sub
    (Fourier.zeroMeanPMCoord j (G.toSpaceTimePM.slice (Real.toNNReal s))).toPseudomeasure k).hasSum
  exact (hsum.comp tendsto_intCubeThree_atTop).congr fun n ↦
    Finset.sum_congr rfl fun ℓ _ ↦ by
      simp [Fourier.ZeroMeanPM.toDist_toPseudomeasure, Fourier.SpaceTimePM.toDist_slice]
private theorem aestronglyMeasurable_convectiveLeray_mode (F G : SolutionSpaceX)
    (k : Fin 3 → ℤ) :
    AEStronglyMeasurable
      (fun s : ℝ ↦ Fourier.fourierCoeffDist
        (Fourier.pmTwoConvectiveLeray (F.toSpaceTimePM.slice (Real.toNNReal s))
          (G.toSpaceTimePM.slice (Real.toNNReal s))) k)
      (volume.restrict (Ioi 0)) := by
  by_cases hk : k = 0
  · subst hk
    simpa using (aestronglyMeasurable_const :
      AEStronglyMeasurable (fun _ : ℝ ↦ (0 : Vec3C)) (volume.restrict (Ioi 0)))
  · have hvec_eq (s : ℝ) :
        Fourier.fourierCoeffDist
          (Fourier.pmTwoConvectiveLeray (F.toSpaceTimePM.slice (Real.toNNReal s))
            (G.toSpaceTimePM.slice (Real.toNNReal s))) k =
          ∑ m : Fin 3,
            ((Fourier.fourierCoeffDist
              (Fourier.pmTwoConvectiveLeray (F.toSpaceTimePM.slice (Real.toNNReal s))
                (G.toSpaceTimePM.slice (Real.toNNReal s))) k).ofLp m) •
              (EuclideanSpace.single m (1 : ℂ) : Vec3C) := by
      ext r
      let v : Vec3C := Fourier.fourierCoeffDist (Fourier.pmTwoConvectiveLeray
        (F.toSpaceTimePM.slice (Real.toNNReal s)) (G.toSpaceTimePM.slice (Real.toNNReal s))) k
      change v.ofLp r = (∑ m : Fin 3, v.ofLp m • (EuclideanSpace.single m (1 : ℂ) : Vec3C)).ofLp r
      rw [show (∑ m : Fin 3, v.ofLp m • (EuclideanSpace.single m (1 : ℂ) : Vec3C)).ofLp r =
          (EuclideanSpace.proj r) (∑ m : Fin 3, v.ofLp m •
            (EuclideanSpace.single m (1 : ℂ) : Vec3C)) from rfl,
        map_sum, Fin.sum_univ_three]
      fin_cases r <;> simp
    have hfun_eq :
        (fun s : ℝ ↦ Fourier.fourierCoeffDist
          (Fourier.pmTwoConvectiveLeray (F.toSpaceTimePM.slice (Real.toNNReal s))
            (G.toSpaceTimePM.slice (Real.toNNReal s))) k) =
          fun s : ℝ ↦ ∑ m : Fin 3,
            (I * ((∑ j : Fin 3, (k j : ℂ) * Fourier.fourierCoeffDist
                (Fourier.pmTwoProductDist (Fourier.zeroMeanPMCoord m
                    (F.toSpaceTimePM.slice (Real.toNNReal s)))
                  (Fourier.zeroMeanPMCoord j (G.toSpaceTimePM.slice (Real.toNNReal s)))) k) -
              ∑ i : Fin 3, ∑ j : Fin 3,
                ((k m : ℂ) * (k i : ℂ) * (k j : ℂ) / (‖Fourier.intVec k‖ ^ 2 : ℂ)) *
                  Fourier.fourierCoeffDist (Fourier.pmTwoProductDist
                    (Fourier.zeroMeanPMCoord i (F.toSpaceTimePM.slice (Real.toNNReal s)))
                    (Fourier.zeroMeanPMCoord j (G.toSpaceTimePM.slice (Real.toNNReal s)))) k)) •
              (EuclideanSpace.single m (1 : ℂ) : Vec3C) := by
      funext s; rw [hvec_eq s]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Fourier.fourierCoeffDist_pmTwoConvectiveLeray_apply_of_ne_zero _ _ hk]
    rw [hfun_eq]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun m _ ↦ ?_
    let emb : ℂ →L[ℂ] Vec3C :=
      (ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single m (1 : ℂ))
    change AEStronglyMeasurable (fun s : ℝ ↦ emb _) (volume.restrict (Ioi 0))
    refine emb.continuous.comp_aestronglyMeasurable (AEStronglyMeasurable.const_mul ?_ I)
    refine (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      (aestronglyMeasurable_fourierCoeff_pmTwoProduct F G m j k).const_mul _).sub ?_
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        (aestronglyMeasurable_fourierCoeff_pmTwoProduct F G i j k).const_mul _
private def duhamelIntegrand (μ : ℝ) (F G : SolutionSpaceX) (t s : ℝ) (k : Fin 3 → ℤ) : Vec3C :=
  Real.exp (-μ * (t - s) * ‖Fourier.intVec k‖ ^ 2) •
    Fourier.fourierCoeffDist
      (Fourier.pmTwoConvectiveLeray (F.toSpaceTimePM.slice (Real.toNNReal s))
        (G.toSpaceTimePM.slice (Real.toNNReal s))) k
private def duhamelModeHat (μ : ℝ) (F G : SolutionSpaceX) (t : NNReal) (k : Fin 3 → ℤ) : Vec3C :=
  - ∫ s in Ioc (0 : ℝ) (t : ℝ), duhamelIntegrand μ F G (t : ℝ) s k
private theorem norm_duhamelIntegrand_le {μ : ℝ} (hμ : 0 ≤ μ) (F G : SolutionSpaceX)
    {t s : ℝ} (hst : s ≤ t) (k : Fin 3 → ℤ) :
    ‖duhamelIntegrand μ F G t s k‖ ≤ 2 * ‖Fourier.intVec k‖ * convectiveModeSum F G s k := by
  dsimp [duhamelIntegrand]
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hnonpos : -μ * (t - s) * ‖Fourier.intVec k‖ ^ 2 ≤ 0 := by
    have hmul : 0 ≤ μ * (t - s) * ‖Fourier.intVec k‖ ^ 2 :=
      mul_nonneg (mul_nonneg hμ (sub_nonneg.2 hst)) (sq_nonneg _)
    linarith
  have hexp : Real.exp (-μ * (t - s) * ‖Fourier.intVec k‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.2 hnonpos
  have hleray := Fourier.norm_fourierCoeffDist_pmTwoConvectiveLeray_le
    (F.toSpaceTimePM.slice (Real.toNNReal s)) (G.toSpaceTimePM.slice (Real.toNNReal s)) k
  simp_rw [Fourier.SpaceTimePM.toDist_slice, Fourier.SpaceTimePMZ.coe_toSpaceTimePM] at hleray
  exact (mul_le_of_le_one_left (norm_nonneg _) hexp).trans (convectiveModeSum_def F G s k ▸ hleray)
private theorem integrableOn_duhamelIntegrand {μ : ℝ} (hμ : 0 ≤ μ) (F G : SolutionSpaceX)
    (t : ℝ) (k : Fin 3 → ℤ) :
    IntegrableOn (fun s ↦ duhamelIntegrand μ F G t s k) (Ioc 0 t) volume := by
  by_cases hk : k = 0
  · subst hk
    have hzero : (fun s ↦ duhamelIntegrand μ F G t s 0) = 0 := funext fun s ↦ by
      simp [duhamelIntegrand]
    rw [hzero]; exact integrableOn_zero
  · have hexp : Continuous fun s : ℝ ↦ Real.exp (-μ * (t - s) * ‖Fourier.intVec k‖ ^ 2) := by
      fun_prop
    have hmeas : AEStronglyMeasurable (fun s ↦ duhamelIntegrand μ F G t s k)
        (volume.restrict (Ioc 0 t)) :=
      (hexp.aestronglyMeasurable.smul
        (aestronglyMeasurable_convectiveLeray_mode F G k)).mono_measure
        (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
    refine Integrable.mono' (g := fun s ↦ 2 * ‖Fourier.intVec k‖ * convectiveModeSum F G s k)
      (((integrableOn_convectiveModeSum F G hk).const_mul (2 * ‖Fourier.intVec k‖)).mono_measure
        (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact norm_duhamelIntegrand_le hμ F G hs.2 k
private theorem continuous_duhamelModeHat_real {μ : ℝ} (hμ : 0 ≤ μ) (F G : SolutionSpaceX)
    (k : Fin 3 → ℤ) :
    Continuous fun t : ℝ ↦ - ∫ s in Ioc (0 : ℝ) t, duhamelIntegrand μ F G t s k := by
  by_cases hk : k = 0
  · subst hk
    have hzero : (fun t : ℝ ↦ - ∫ s in Ioc (0 : ℝ) t, duhamelIntegrand μ F G t s 0) = 0 :=
      funext fun t ↦ by simp [duhamelIntegrand]
    rw [hzero]; exact continuous_const
  · set μ₀ : Measure ℝ := volume.restrict (Ioi 0)
    let Φ (t s : ℝ) : Vec3C := (Iic t).indicator (fun r ↦ duhamelIntegrand μ F G t r k) s
    have h_eq (t : ℝ) :
        (∫ s in Ioc (0 : ℝ) t, duhamelIntegrand μ F G t s k) = ∫ s, Φ t s ∂μ₀ := by
      have hset : Ioc (0 : ℝ) t = Iic t ∩ Ioi 0 := by ext s; simp [and_comm]
      rw [hset, ← Measure.restrict_restrict measurableSet_Iic,
        ← integral_indicator measurableSet_Iic]
    simp_rw [h_eq]
    refine Continuous.neg (continuous_iff_continuousAt.2 fun t₀ ↦ ?_)
    have hΦ_meas (t : ℝ) : AEStronglyMeasurable (Φ t) μ₀ := by
      have hexp : Continuous fun r : ℝ ↦
          Real.exp (-μ * (t - r) * ‖Fourier.intVec k‖ ^ 2) := by
        fun_prop
      exact (hexp.aestronglyMeasurable.smul
        (aestronglyMeasurable_convectiveLeray_mode F G k)).indicator measurableSet_Iic
    have hΦ_bound (t s : ℝ) : ‖Φ t s‖ ≤ 2 * ‖Fourier.intVec k‖ * convectiveModeSum F G s k := by
      dsimp [Φ]
      by_cases hst : s ≤ t
      · rw [indicator_of_mem (mem_Iic.2 hst)]; exact norm_duhamelIntegrand_le hμ F G hst k
      · rw [indicator_of_notMem (by simpa using hst), norm_zero]
        exact mul_nonneg (by positivity) (convectiveModeSum_nonneg F G s k)
    have hne : ∀ᵐ s ∂μ₀, s ≠ t₀ :=
      ae_restrict_of_ae (compl_mem_ae_iff.2 (MeasureTheory.measure_singleton t₀))
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall hΦ_meas)
      (Eventually.of_forall fun t ↦ Eventually.of_forall (hΦ_bound t))
      ((integrableOn_convectiveModeSum F G hk).const_mul _) (hne.mono fun s hs ↦ ?_)
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · have hcont : Continuous fun t : ℝ ↦ duhamelIntegrand μ F G t s k := by
        dsimp [duhamelIntegrand]; fun_prop
      have h_ev : ∀ᶠ t in 𝓝 t₀, Φ t s = duhamelIntegrand μ F G t s k := by
        filter_upwards [Ioi_mem_nhds hlt] with t ht
        dsimp [Φ]; rw [indicator_of_mem (mem_Iic.2 (mem_Ioi.1 ht).le)]
      have h_at : Φ t₀ s = duhamelIntegrand μ F G t₀ s k := by
        dsimp [Φ]; rw [indicator_of_mem (mem_Iic.2 hlt.le)]
      rw [h_at]
      exact (hcont.tendsto t₀).congr' (h_ev.mono fun _ h ↦ h.symm)
    · have hnot : s ∉ Iic t₀ := by simpa using hgt
      have h_at : Φ t₀ s = 0 := by
        dsimp [Φ]; rw [indicator_of_notMem hnot]
      rw [h_at]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Iio_mem_nhds hgt] with t ht
      have hnot_t : s ∉ Iic t := by simpa using mem_Iio.1 ht
      dsimp [Φ]; rw [indicator_of_notMem hnot_t]
private theorem duhamelModeHat_pm_bound {μ : ℝ} (hμ : 0 ≤ μ) (F G : SolutionSpaceX)
    {k : Fin 3 → ℤ} (hk : k ≠ 0) (t : NNReal) :
    ‖Fourier.intVec k‖ ^ (2 : ℝ) * ‖duhamelModeHat μ F G t k‖ ≤
      36 * Fourier.latticeConvThreeConst *
        (‖F.toSpaceTimeZ‖ * ‖G.toSpaceTimePM‖ + ‖F.toSpaceTimePM‖ * ‖G.toSpaceTimeZ‖) := by
  rw [Real.rpow_two]; dsimp [duhamelModeHat]; rw [norm_neg]
  have hint_dom : IntegrableOn (fun s ↦ 2 * ‖Fourier.intVec k‖ * convectiveModeSum F G s k)
      (Ioc 0 (t : ℝ)) volume :=
    ((integrableOn_convectiveModeSum F G hk).const_mul _).mono_measure
      (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
  have h1 : ‖∫ s in Ioc (0 : ℝ) (t : ℝ), duhamelIntegrand μ F G (t : ℝ) s k‖ ≤
      ∫ s in Ioc (0 : ℝ) (t : ℝ), (2 * ‖Fourier.intVec k‖ * convectiveModeSum F G s k) :=
    (norm_integral_le_integral_norm _).trans <|
      integral_mono_ae (integrableOn_duhamelIntegrand hμ F G (t : ℝ) k).norm hint_dom <| by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact norm_duhamelIntegrand_le hμ F G hs.2 k
  calc ‖Fourier.intVec k‖ ^ 2 * ‖∫ s in Ioc (0 : ℝ) (t : ℝ), duhamelIntegrand μ F G (t : ℝ) s k‖
      ≤ ‖Fourier.intVec k‖ ^ 2 *
          ∫ s in Ioc (0 : ℝ) (t : ℝ), (2 * ‖Fourier.intVec k‖ * convectiveModeSum F G s k) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = 2 * ∫ s in Ioc (0 : ℝ) (t : ℝ), ‖Fourier.intVec k‖ ^ 3 * convectiveModeSum F G s k := by
        rw [← integral_const_mul, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
        ring
    _ ≤ 2 * ∫ s in Ioi (0 : ℝ), ‖Fourier.intVec k‖ ^ 3 * convectiveModeSum F G s k :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_set (integrableOn_norm_cubed_mul_convectiveModeSum F G k)
            (Eventually.of_forall fun s ↦ mul_nonneg (by positivity)
              (convectiveModeSum_nonneg F G s k))
            (Eventually.of_forall fun _ hs ↦ Ioc_subset_Ioi_self hs)) zero_le_two
    _ ≤ _ := by linarith [integral_norm_cubed_mul_convectiveModeSum_le F G k]
private theorem lintegral_heat_kernel_Ioi {μ : ℝ} (hμ : 0 < μ) {k : Fin 3 → ℤ} (hk : k ≠ 0)
    {s : ℝ} (hs : 0 < s) :
    (∫⁻ t in Ioi (0 : ℝ),
      ({p : ℝ × ℝ | p.2 ≤ p.1}.indicator
        (fun p ↦ ENNReal.ofReal
          (2 * ‖Fourier.intVec k‖ ^ 2 * Real.exp (-μ * (p.1 - p.2) * ‖Fourier.intVec k‖ ^ 2)))
        (t, s))) = ENNReal.ofReal (2 / μ) := by
  set lam : ℝ := μ * ‖Fourier.intVec k‖ ^ 2
  have hk_pos : 0 < ‖Fourier.intVec k‖ := Fourier.norm_intVec_pos_of_ne_zero hk
  have hk_sq : 0 < ‖Fourier.intVec k‖ ^ 2 := sq_pos_of_pos hk_pos
  have hneg : -lam < 0 := neg_neg_of_pos (mul_pos hμ hk_sq)
  have hind_eq :
      (fun t : ℝ ↦ {p : ℝ × ℝ | p.2 ≤ p.1}.indicator
        (fun p ↦ ENNReal.ofReal
          (2 * ‖Fourier.intVec k‖ ^ 2 * Real.exp (-μ * (p.1 - p.2) * ‖Fourier.intVec k‖ ^ 2)))
        (t, s)) =
      (Ici s).indicator (fun t ↦ ENNReal.ofReal
        ((2 * ‖Fourier.intVec k‖ ^ 2 * Real.exp (lam * s)) * Real.exp (-lam * t))) := by
    funext t; by_cases hst : s ≤ t
    · simp only [Set.indicator_of_mem (show (t, s) ∈ {p : ℝ × ℝ | p.2 ≤ p.1} from hst),
        Set.indicator_of_mem (mem_Ici.2 hst)]
      congr 1
      rw [mul_assoc (2 * ‖Fourier.intVec k‖ ^ 2), ← Real.exp_add]
      congr 2; dsimp [lam]; ring
    · simp [Set.indicator_of_notMem (show (t, s) ∉ {p : ℝ × ℝ | p.2 ≤ p.1} from hst),
        Set.indicator_of_notMem (show t ∉ Ici s from hst)]
  rw [hind_eq, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    show Ici s ∩ Ioi (0 : ℝ) = Ici s from inter_eq_left.2 (Ici_subset_Ioi.2 hs),
    ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  have hint_exp : IntegrableOn
      (fun t : ℝ ↦ (2 * ‖Fourier.intVec k‖ ^ 2 * Real.exp (lam * s)) * Real.exp (-lam * t))
      (Ioi s) volume := (integrableOn_exp_mul_Ioi hneg s).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint_exp (Eventually.of_forall fun _ ↦ by positivity),
    integral_const_mul, integral_exp_mul_Ioi hneg s]
  congr 1; dsimp [lam]
  have hexp_ne : Real.exp (μ * ‖Fourier.intVec k‖ ^ 2 * s) ≠ 0 := (Real.exp_pos _).ne'
  rw [show -(μ * ‖Fourier.intVec k‖ ^ 2) * s = -(μ * ‖Fourier.intVec k‖ ^ 2 * s) by ring,
    Real.exp_neg, neg_div_neg_eq, mul_div_assoc', mul_assoc (2 * ‖Fourier.intVec k‖ ^ 2),
    mul_inv_cancel₀ hexp_ne, mul_one, mul_div_mul_right _ _ hk_sq.ne']
private theorem duhamelModeHat_z4_lintegral_bound {μ : ℝ} (hμ : 0 < μ) (F G : SolutionSpaceX)
    {k : Fin 3 → ℤ} (hk : k ≠ 0) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal
      (‖Fourier.intVec k‖ ^ (4 : ℝ) * ‖duhamelModeHat μ F G (Real.toNNReal t) k‖) ≤
      ENNReal.ofReal ((36 * Fourier.latticeConvThreeConst / μ) *
        (‖F.toSpaceTimeZ‖ * ‖G.toSpaceTimePM‖ + ‖F.toSpaceTimePM‖ * ‖G.toSpaceTimeZ‖)) := by
  set μ₀ : Measure ℝ := volume.restrict (Ioi 0)
  let K : ℝ × ℝ → ℝ≥0∞ := {p : ℝ × ℝ | p.2 ≤ p.1}.indicator fun p ↦
    ENNReal.ofReal
      (2 * ‖Fourier.intVec k‖ ^ 2 * Real.exp (-μ * (p.1 - p.2) * ‖Fourier.intVec k‖ ^ 2))
  let H : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (‖Fourier.intVec k‖ ^ 3 * convectiveModeSum F G p.2 k)
  have hK_meas : Measurable K :=
    Measurable.indicator ((Continuous.measurable (by fun_prop)).ennreal_ofReal)
      (isClosed_le continuous_snd continuous_fst).measurableSet
  have hH_s_meas : AEMeasurable
      (fun s : ℝ ↦ ENNReal.ofReal (‖Fourier.intVec k‖ ^ 3 * convectiveModeSum F G s k)) μ₀ :=
    ((integrableOn_norm_cubed_mul_convectiveModeSum F G k).aestronglyMeasurable.aemeasurable
      ).ennreal_ofReal
  have hKH_meas : AEMeasurable (fun p ↦ K p * H p) (μ₀.prod μ₀) :=
    hK_meas.aemeasurable.mul
      (hH_s_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hpt_t : ∀ᵐ t ∂μ₀, ENNReal.ofReal
      (‖Fourier.intVec k‖ ^ (4 : ℝ) * ‖duhamelModeHat μ F G (Real.toNNReal t) k‖) ≤
      ∫⁻ s, K (t, s) * H (t, s) ∂μ₀ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := mem_Ioi.1 ht
    have hr4 : ‖Fourier.intVec k‖ ^ (4 : ℝ) = ‖Fourier.intVec k‖ ^ 4 := by
      rw [← Real.rpow_natCast]; norm_num
    rw [hr4]; dsimp [duhamelModeHat]; rw [norm_neg, max_eq_left ht_pos.le]
    let g (s : ℝ) : ℝ :=
      (2 * ‖Fourier.intVec k‖ ^ 2 * Real.exp (-μ * (t - s) * ‖Fourier.intVec k‖ ^ 2)) *
        (‖Fourier.intVec k‖ ^ 3 * convectiveModeSum F G s k)
    have hg_cont : Continuous fun s : ℝ ↦
        2 * ‖Fourier.intVec k‖ ^ 2 * Real.exp (-μ * (t - s) * ‖Fourier.intVec k‖ ^ 2) := by
      fun_prop
    have hg_bdd : ∀ s ∈ Ioc 0 t,
        ‖2 * ‖Fourier.intVec k‖ ^ 2 * Real.exp (-μ * (t - s) * ‖Fourier.intVec k‖ ^ 2)‖ ≤
          2 * ‖Fourier.intVec k‖ ^ 2 := fun s hs ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      have hnonpos : -μ * (t - s) * ‖Fourier.intVec k‖ ^ 2 ≤ 0 := by
        have hmul : 0 ≤ μ * (t - s) * ‖Fourier.intVec k‖ ^ 2 :=
          mul_nonneg (mul_nonneg hμ.le (sub_nonneg.2 hs.2)) (sq_nonneg _)
        linarith
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 hnonpos)
    have hg_int : IntegrableOn g (Ioc 0 t) volume := by
      refine Integrable.bdd_mul (c := 2 * ‖Fourier.intVec k‖ ^ 2)
        ((integrableOn_norm_cubed_mul_convectiveModeSum F G k).mono_set Ioc_subset_Ioi_self)
        hg_cont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hg_bdd s hs
    have hle_int :
        ‖Fourier.intVec k‖ ^ 4 * ‖∫ s in Ioc (0 : ℝ) t, duhamelIntegrand μ F G t s k‖ ≤
          ∫ s in Ioc (0 : ℝ) t, g s := by
      refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)).trans ?_
      rw [← integral_const_mul]
      refine integral_mono_ae
        (((integrableOn_duhamelIntegrand hμ.le F G t k).norm).const_mul _) hg_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
      dsimp [duhamelIntegrand, g]; rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hleray := Fourier.norm_fourierCoeffDist_pmTwoConvectiveLeray_le
        (F.toSpaceTimePM.slice (Real.toNNReal s)) (G.toSpaceTimePM.slice (Real.toNNReal s)) k
      simp_rw [Fourier.SpaceTimePM.toDist_slice, Fourier.SpaceTimePMZ.coe_toSpaceTimePM,
        ← convectiveModeSum_def] at hleray
      calc ‖Fourier.intVec k‖ ^ 4 * (Real.exp (-μ * (t - s) * ‖Fourier.intVec k‖ ^ 2) *
            ‖Fourier.fourierCoeffDist (Fourier.pmTwoConvectiveLeray
              (F.toSpaceTimePM.slice (Real.toNNReal s))
              (G.toSpaceTimePM.slice (Real.toNNReal s))) k‖)
          ≤ ‖Fourier.intVec k‖ ^ 4 * (Real.exp (-μ * (t - s) * ‖Fourier.intVec k‖ ^ 2) *
              (2 * ‖Fourier.intVec k‖ * convectiveModeSum F G s k)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hleray (Real.exp_pos _).le) (by positivity)
        _ = _ := by ring
    refine (ENNReal.ofReal_le_ofReal hle_int).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall fun s ↦
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (convectiveModeSum_nonneg F G s k)))]
    have hset : Ioc (0 : ℝ) t = Iic t ∩ Ioi 0 := by ext s; simp [and_comm]
    rw [hset, ← Measure.restrict_restrict measurableSet_Iic,
      ← lintegral_indicator measurableSet_Iic]
    refine le_of_eq (lintegral_congr fun s ↦ ?_)
    by_cases hst : s ≤ t
    · rw [indicator_of_mem (mem_Iic.2 hst)]; dsimp [K, H, g]
      rw [indicator_of_mem (show (t, s) ∈ {p : ℝ × ℝ | p.2 ≤ p.1} from hst),
        ENNReal.ofReal_mul (by positivity)]
    · rw [indicator_of_notMem (by simpa using hst)]; dsimp [K, H]
      rw [indicator_of_notMem (show (t, s) ∉ {p : ℝ × ℝ | p.2 ≤ p.1} from hst), zero_mul]
  calc ∫⁻ t, ENNReal.ofReal
        (‖Fourier.intVec k‖ ^ (4 : ℝ) * ‖duhamelModeHat μ F G (Real.toNNReal t) k‖) ∂μ₀
      ≤ ∫⁻ t, ∫⁻ s, K (t, s) * H (t, s) ∂μ₀ ∂μ₀ := lintegral_mono_ae hpt_t
    _ = ∫⁻ s, ∫⁻ t, K (t, s) * H (t, s) ∂μ₀ ∂μ₀ :=
        (lintegral_prod _ hKH_meas).symm.trans (lintegral_prod_symm _ hKH_meas)
    _ = ENNReal.ofReal (2 / μ) *
          ∫⁻ s, ENNReal.ofReal (‖Fourier.intVec k‖ ^ 3 * convectiveModeSum F G s k) ∂μ₀ := by
        rw [← lintegral_const_mul'' _ hH_s_meas]; refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        dsimp [H]
        rw [show (fun t ↦ K (t, s) * ENNReal.ofReal (‖Fourier.intVec k‖ ^ 3 *
            convectiveModeSum F G s k)) =
            (fun t ↦ (K ∘ fun x ↦ (x, s)) t *
              ENNReal.ofReal (‖Fourier.intVec k‖ ^ 3 * convectiveModeSum F G s k)) from rfl,
          lintegral_mul_const (ENNReal.ofReal (‖Fourier.intVec k‖ ^ 3 * convectiveModeSum F G s k))
            (hK_meas.comp measurable_prodMk_right)]
        exact congrArg (· * _) (lintegral_heat_kernel_Ioi hμ hk (mem_Ioi.1 hs))
    _ ≤ ENNReal.ofReal (2 / μ) * ENNReal.ofReal (18 * Fourier.latticeConvThreeConst *
          (‖F.toSpaceTimeZ‖ * ‖G.toSpaceTimePM‖ + ‖F.toSpaceTimePM‖ * ‖G.toSpaceTimeZ‖)) :=
        mul_le_mul_of_nonneg_left (lintegral_norm_cubed_mul_convectiveModeSum_le F G hk)
          (by positivity)
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
private def navierStokesBilinearRaw {μ : ℝ} (hμ : 0 < μ) (F G : SolutionSpaceX) : SolutionSpaceX :=
  Fourier.SpaceTimePMZ.ofModeTraj (by positivity : (0 : ℝ) ≤ 2) (duhamelModeHat μ F G)
    (fun t ↦ by simp [duhamelModeHat, duhamelIntegrand])
    (fun k ↦ ((continuous_duhamelModeHat_real hμ.le F G k).comp
      (NNReal.continuous_coe.comp continuous_real_toNNReal)).aestronglyMeasurable)
    ⟨36 * Fourier.latticeConvThreeConst *
        (‖F.toSpaceTimeZ‖ * ‖G.toSpaceTimePM‖ + ‖F.toSpaceTimePM‖ * ‖G.toSpaceTimeZ‖),
      fun _ hk t ↦ duhamelModeHat_pm_bound hμ.le F G hk t⟩
    ⟨Real.toNNReal ((36 * Fourier.latticeConvThreeConst / μ) *
        (‖F.toSpaceTimeZ‖ * ‖G.toSpaceTimePM‖ + ‖F.toSpaceTimePM‖ * ‖G.toSpaceTimeZ‖)),
      fun _ hk ↦ (duhamelModeHat_z4_lintegral_bound hμ F G hk).trans
        (ENNReal.ofReal_coe_nnreal ▸ ENNReal.ofReal_le_ofReal (Real.le_coe_toNNReal _))⟩
private theorem fourierCoeffDist_navierStokesBilinearRaw {μ : ℝ} (hμ : 0 < μ)
    (F G : SolutionSpaceX) (t : NNReal) (k : Fin 3 → ℤ) :
    Fourier.fourierCoeffDist (navierStokesBilinearRaw hμ F G t) k = duhamelModeHat μ F G t k :=
  Fourier.SpaceTimePMZ.fourierCoeffDist_ofModeTraj _ _ _ _ _ _ t k
private theorem fourierCoeffDist_pmTwoConvectiveLeray_smul_left (c : ℂ)
    (u v : ZeroMeanVecPM3 2) (k : Fin 3 → ℤ) :
    Fourier.fourierCoeffDist (Fourier.pmTwoConvectiveLeray (c • u) v) k =
      c • Fourier.fourierCoeffDist (Fourier.pmTwoConvectiveLeray u v) k := by
  by_cases hk : k = 0
  · subst hk; simp
  · ext m
    rw [PiLp.smul_apply, smul_eq_mul,
      Fourier.fourierCoeffDist_pmTwoConvectiveLeray_apply_of_ne_zero _ _ hk,
      Fourier.fourierCoeffDist_pmTwoConvectiveLeray_apply_of_ne_zero _ _ hk]
    have hprod (i j : Fin 3) :
        Fourier.fourierCoeffDist (Fourier.pmTwoProductDist (Fourier.zeroMeanPMCoord i (c • u))
          (Fourier.zeroMeanPMCoord j v)) k =
          c * Fourier.fourierCoeffDist (Fourier.pmTwoProductDist (Fourier.zeroMeanPMCoord i u)
            (Fourier.zeroMeanPMCoord j v)) k := by
      simp only [Fourier.fourierCoeffDist_pmTwoProductDist,
        Fourier.fourierCoeffDist_zeroMeanPMCoord, Fourier.ZeroMeanPM.toDist_smul,
        Fourier.fourierCoeffDist_smul, PiLp.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]
    simp only [hprod, Fin.sum_univ_three]
    ring
private theorem fourierCoeffDist_pmTwoConvectiveLeray_smul_right (c : ℂ)
    (u v : ZeroMeanVecPM3 2) (k : Fin 3 → ℤ) :
    Fourier.fourierCoeffDist (Fourier.pmTwoConvectiveLeray u (c • v)) k =
      c • Fourier.fourierCoeffDist (Fourier.pmTwoConvectiveLeray u v) k := by
  by_cases hk : k = 0
  · subst hk; simp
  · ext m
    rw [PiLp.smul_apply, smul_eq_mul,
      Fourier.fourierCoeffDist_pmTwoConvectiveLeray_apply_of_ne_zero _ _ hk,
      Fourier.fourierCoeffDist_pmTwoConvectiveLeray_apply_of_ne_zero _ _ hk]
    have hprod (i j : Fin 3) :
        Fourier.fourierCoeffDist (Fourier.pmTwoProductDist (Fourier.zeroMeanPMCoord i u)
          (Fourier.zeroMeanPMCoord j (c • v))) k =
          c * Fourier.fourierCoeffDist (Fourier.pmTwoProductDist (Fourier.zeroMeanPMCoord i u)
            (Fourier.zeroMeanPMCoord j v)) k := by
      simp only [Fourier.fourierCoeffDist_pmTwoProductDist,
        Fourier.fourierCoeffDist_zeroMeanPMCoord, Fourier.ZeroMeanPM.toDist_smul,
        Fourier.fourierCoeffDist_smul, PiLp.smul_apply, smul_eq_mul, mul_left_comm _ c,
        tsum_mul_left]
    simp only [hprod, Fin.sum_univ_three]
    ring
private theorem norm_toSpaceTimePM_navierStokesBilinearRaw_le {μ : ℝ} (hμ : 0 < μ)
    (F G : SolutionSpaceX) :
    ‖(navierStokesBilinearRaw hμ F G).toSpaceTimePM‖ ≤
      36 * Fourier.latticeConvThreeConst *
        (‖F.toSpaceTimeZ‖ * ‖G.toSpaceTimePM‖ + ‖F.toSpaceTimePM‖ * ‖G.toSpaceTimeZ‖) := by
  have hM_nn : 0 ≤ 36 * Fourier.latticeConvThreeConst *
      (‖F.toSpaceTimeZ‖ * ‖G.toSpaceTimePM‖ + ‖F.toSpaceTimePM‖ * ‖G.toSpaceTimeZ‖) :=
    mul_nonneg (mul_nonneg (by positivity) Fourier.latticeConvThreeConst_pos.le) (by positivity)
  exact (Fourier.SpaceTimePMZ.norm_toSpaceTimePM_ofModeTraj_le
    fun _ hk t ↦ duhamelModeHat_pm_bound hμ.le F G hk t).trans_eq (max_eq_right hM_nn)
private theorem norm_toSpaceTimeZ_navierStokesBilinearRaw_le {μ : ℝ} (hμ : 0 < μ)
    (F G : SolutionSpaceX) :
    ‖(navierStokesBilinearRaw hμ F G).toSpaceTimeZ‖ ≤
      (36 * Fourier.latticeConvThreeConst / μ) *
        (‖F.toSpaceTimeZ‖ * ‖G.toSpaceTimePM‖ + ‖F.toSpaceTimePM‖ * ‖G.toSpaceTimeZ‖) := by
  set M : ℝ := (36 * Fourier.latticeConvThreeConst / μ) *
    (‖F.toSpaceTimeZ‖ * ‖G.toSpaceTimePM‖ + ‖F.toSpaceTimePM‖ * ‖G.toSpaceTimeZ‖)
  have hM_nn : 0 ≤ M :=
    mul_nonneg (div_nonneg (mul_nonneg (by positivity) Fourier.latticeConvThreeConst_pos.le) hμ.le)
      (by positivity)
  refine (Fourier.SpaceTimePMZ.norm_toSpaceTimeZ_ofModeTraj_le (M₂ := Real.toNNReal M)
    fun _ hk ↦ (duhamelModeHat_z4_lintegral_bound hμ F G hk).trans ?_).trans_eq
    (Real.coe_toNNReal M hM_nn)
  exact ENNReal.ofReal_coe_nnreal ▸ ENNReal.ofReal_le_ofReal (Real.le_coe_toNNReal M)
/-- Operator-norm bound constant $36\,c_{\mathrm{conv}}\,(1 + \mu^{-1})$ for the Navier--Stokes
Duhamel bilinear form on `SolutionSpaceX`. -/
@[expose] def navierStokesBilinearConst (μ : ℝ) : ℝ :=
  36 * Fourier.latticeConvThreeConst * (1 + μ⁻¹)
/-- Unfolding formula for `navierStokesBilinearConst`. -/
theorem navierStokesBilinearConst_def (μ : ℝ) :
    navierStokesBilinearConst μ = 36 * Fourier.latticeConvThreeConst * (1 + μ⁻¹) := rfl
/-- Positivity of `navierStokesBilinearConst μ` for $\mu > 0$. -/
theorem navierStokesBilinearConst_pos {μ : ℝ} (hμ : 0 < μ) :
    0 < navierStokesBilinearConst μ :=
  navierStokesBilinearConst_def μ ▸
    mul_pos (mul_pos (by positivity) Fourier.latticeConvThreeConst_pos) (by positivity)
private def navierStokesBilinearLM {μ : ℝ} (hμ : 0 < μ) :
    SolutionSpaceX →ₗ[ℂ] SolutionSpaceX →ₗ[ℂ] SolutionSpaceX where
  toFun F :=
    { toFun := fun G ↦ navierStokesBilinearRaw hμ F G
      map_add' := fun G₁ G₂ ↦ by
        ext1; funext t; refine Fourier.PeriodicDist.ext_fourierCoeff fun k ↦ ?_
        change Fourier.fourierCoeffDist (navierStokesBilinearRaw hμ F (G₁ + G₂) t) k =
          Fourier.fourierCoeffDist ((navierStokesBilinearRaw hμ F G₁ +
            navierStokesBilinearRaw hμ F G₂) t) k
        rw [Fourier.SpaceTimePMZ.add_apply, Fourier.fourierCoeffDist_add,
          fourierCoeffDist_navierStokesBilinearRaw, fourierCoeffDist_navierStokesBilinearRaw,
          fourierCoeffDist_navierStokesBilinearRaw]
        dsimp [duhamelModeHat]; rw [← neg_add, ← integral_add
          (integrableOn_duhamelIntegrand hμ.le F G₁ (t : ℝ) k)
          (integrableOn_duhamelIntegrand hμ.le F G₂ (t : ℝ) k)]
        exact congrArg Neg.neg (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
          simp [duhamelIntegrand, Fourier.pmTwoConvectiveLeray_add_right, smul_add])
      map_smul' := fun c G ↦ by
        ext1; funext t; refine Fourier.PeriodicDist.ext_fourierCoeff fun k ↦ ?_
        change Fourier.fourierCoeffDist (navierStokesBilinearRaw hμ F (c • G) t) k =
          Fourier.fourierCoeffDist ((c • navierStokesBilinearRaw hμ F G) t) k
        rw [Fourier.SpaceTimePMZ.smul_apply, Fourier.fourierCoeffDist_smul,
          fourierCoeffDist_navierStokesBilinearRaw, fourierCoeffDist_navierStokesBilinearRaw]
        dsimp [duhamelModeHat]
        have hint : (∫ s in Ioc (0 : ℝ) (t : ℝ), duhamelIntegrand μ F (c • G) (t : ℝ) s k) =
            c • ∫ s in Ioc (0 : ℝ) (t : ℝ), duhamelIntegrand μ F G (t : ℝ) s k := by
          rw [← integral_smul]
          refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
          dsimp [duhamelIntegrand]
          rw [Fourier.SpaceTimePM.slice_smul, fourierCoeffDist_pmTwoConvectiveLeray_smul_right,
            smul_comm]
        rw [hint, smul_neg] }
  map_add' F₁ F₂ := by
    ext G : 1; ext1; funext t; refine Fourier.PeriodicDist.ext_fourierCoeff fun k ↦ ?_
    change Fourier.fourierCoeffDist (navierStokesBilinearRaw hμ (F₁ + F₂) G t) k =
      Fourier.fourierCoeffDist ((navierStokesBilinearRaw hμ F₁ G +
        navierStokesBilinearRaw hμ F₂ G) t) k
    rw [Fourier.SpaceTimePMZ.add_apply, Fourier.fourierCoeffDist_add,
      fourierCoeffDist_navierStokesBilinearRaw, fourierCoeffDist_navierStokesBilinearRaw,
      fourierCoeffDist_navierStokesBilinearRaw]
    dsimp [duhamelModeHat]; rw [← neg_add, ← integral_add
      (integrableOn_duhamelIntegrand hμ.le F₁ G (t : ℝ) k)
      (integrableOn_duhamelIntegrand hμ.le F₂ G (t : ℝ) k)]
    exact congrArg Neg.neg (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
      simp [duhamelIntegrand, Fourier.pmTwoConvectiveLeray_add_left, smul_add])
  map_smul' c F := by
    ext G : 1; ext1; funext t; refine Fourier.PeriodicDist.ext_fourierCoeff fun k ↦ ?_
    change Fourier.fourierCoeffDist (navierStokesBilinearRaw hμ (c • F) G t) k =
      Fourier.fourierCoeffDist ((c • navierStokesBilinearRaw hμ F G) t) k
    rw [Fourier.SpaceTimePMZ.smul_apply, Fourier.fourierCoeffDist_smul,
      fourierCoeffDist_navierStokesBilinearRaw, fourierCoeffDist_navierStokesBilinearRaw]
    dsimp [duhamelModeHat]
    have hint : (∫ s in Ioc (0 : ℝ) (t : ℝ), duhamelIntegrand μ (c • F) G (t : ℝ) s k) =
        c • ∫ s in Ioc (0 : ℝ) (t : ℝ), duhamelIntegrand μ F G (t : ℝ) s k := by
      rw [← integral_smul]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      dsimp [duhamelIntegrand]
      rw [Fourier.SpaceTimePM.slice_smul, fourierCoeffDist_pmTwoConvectiveLeray_smul_left,
        smul_comm]
    rw [hint, smul_neg]
private theorem norm_navierStokesBilinearRaw_le {μ : ℝ} (hμ : 0 < μ) (F G : SolutionSpaceX) :
    ‖navierStokesBilinearRaw hμ F G‖ ≤ navierStokesBilinearConst μ * ‖F‖ * ‖G‖ := by
  rw [norm_solutionSpaceX_eq, navierStokesBilinearConst_def]
  have h1 := norm_toSpaceTimePM_navierStokesBilinearRaw_le hμ F G
  have h2 := norm_toSpaceTimeZ_navierStokesBilinearRaw_le hμ F G
  have hcross := cross_norm_mul_le_solutionSpaceX F G
  have hconst_nn : 0 ≤ 36 * Fourier.latticeConvThreeConst * (1 + μ⁻¹) :=
    mul_nonneg (mul_nonneg (by positivity) Fourier.latticeConvThreeConst_pos.le) (by positivity)
  have hsum : 36 * Fourier.latticeConvThreeConst *
        (‖F.toSpaceTimeZ‖ * ‖G.toSpaceTimePM‖ + ‖F.toSpaceTimePM‖ * ‖G.toSpaceTimeZ‖) +
      (36 * Fourier.latticeConvThreeConst / μ) *
        (‖F.toSpaceTimeZ‖ * ‖G.toSpaceTimePM‖ + ‖F.toSpaceTimePM‖ * ‖G.toSpaceTimeZ‖) =
      36 * Fourier.latticeConvThreeConst * (1 + μ⁻¹) *
        (‖F.toSpaceTimeZ‖ * ‖G.toSpaceTimePM‖ + ‖F.toSpaceTimePM‖ * ‖G.toSpaceTimeZ‖) := by
    rw [div_eq_mul_inv]; ring
  exact (by linarith : _ ≤ 36 * Fourier.latticeConvThreeConst * (1 + μ⁻¹) *
    (‖F.toSpaceTimeZ‖ * ‖G.toSpaceTimePM‖ + ‖F.toSpaceTimePM‖ * ‖G.toSpaceTimeZ‖)).trans
    ((mul_le_mul_of_nonneg_left hcross hconst_nn).trans_eq (by ring))
/-- The Navier--Stokes Duhamel convective Leray bilinear operator
$B(F, G)(t) = -\int_0^t e^{\mu(t - s)\Delta}
\mathbb{P}\,\mathrm{div}(F(s) \otimes G(s))\,\mathrm{d}s$
as a bounded $\mathbb{C}$-bilinear operator on `SolutionSpaceX`. -/
def navierStokesBilinear {μ : ℝ} (hμ : 0 < μ) :
    SolutionSpaceX →L[ℂ] SolutionSpaceX →L[ℂ] SolutionSpaceX :=
  LinearMap.mkContinuous₂ (navierStokesBilinearLM hμ) (navierStokesBilinearConst μ)
    fun F G ↦ norm_navierStokesBilinearRaw_le hμ F G
private theorem navierStokesBilinear_eq_raw {μ : ℝ} (hμ : 0 < μ) (F G : SolutionSpaceX) :
    navierStokesBilinear hμ F G = navierStokesBilinearRaw hμ F G :=
  rfl
private theorem fourierCoeffDist_navierStokesBilinear_eq_duhamel {μ : ℝ} (hμ : 0 < μ)
    (F G : SolutionSpaceX) (t : NNReal) (k : Fin 3 → ℤ) :
    Fourier.fourierCoeffDist (navierStokesBilinear hμ F G t) k =
      - ∫ s in Ioc (0 : ℝ) (t : ℝ), duhamelIntegrand μ F G (t : ℝ) s k := by
  rw [navierStokesBilinear_eq_raw, fourierCoeffDist_navierStokesBilinearRaw]; rfl
/-- Fourier coefficients of `navierStokesBilinear hμ F G` at time $t \ge 0$ and mode
$k \in \mathbb{Z}^3$ equal the Duhamel time integral of `Fourier.pmTwoConvectiveLeray`. -/
@[simp, grind =]
theorem fourierCoeffDist_navierStokesBilinear {μ : ℝ} (hμ : 0 < μ) (F G : SolutionSpaceX)
    (t : NNReal) (k : Fin 3 → ℤ) :
    Fourier.fourierCoeffDist (navierStokesBilinear hμ F G t) k =
      - ∫ s in Ioc (0 : ℝ) (t : ℝ),
        Real.exp (-μ * ((t : ℝ) - s) * ‖Fourier.intVec k‖ ^ 2) •
          Fourier.fourierCoeffDist
            (Fourier.pmTwoConvectiveLeray
              (F.toSpaceTimePM.slice (Real.toNNReal s))
              (G.toSpaceTimePM.slice (Real.toNNReal s))) k :=
  fourierCoeffDist_navierStokesBilinear_eq_duhamel hμ F G t k
/-- Coordinatewise nonzero-mode Fourier formula for `navierStokesBilinear hμ F G`, showing the
prefactor `Complex.I` multiplying the Leray-projected discrete Fourier convolutions of $F$ & $G$. -/
theorem fourierCoeffDist_navierStokesBilinear_apply_of_ne_zero {μ : ℝ} (hμ : 0 < μ)
    (F G : SolutionSpaceX) (t : NNReal) {k : Fin 3 → ℤ} (hk : k ≠ 0) (m : Fin 3) :
    (Fourier.fourierCoeffDist (navierStokesBilinear hμ F G t) k).ofLp m =
      - ∫ s in Ioc (0 : ℝ) (t : ℝ),
        Real.exp (-μ * ((t : ℝ) - s) * ‖Fourier.intVec k‖ ^ 2) •
          (I * ((∑ j : Fin 3, (k j : ℂ) *
              ∑' ℓ : Fin 3 → ℤ,
                (Fourier.fourierCoeffDist (F (Real.toNNReal s)) ℓ).ofLp m *
                  (Fourier.fourierCoeffDist (G (Real.toNNReal s)) (k - ℓ)).ofLp j) -
            ∑ i : Fin 3, ∑ j : Fin 3,
              ((k m : ℂ) * (k i : ℂ) * (k j : ℂ) / (‖Fourier.intVec k‖ ^ 2 : ℂ)) *
                ∑' ℓ : Fin 3 → ℤ,
                  (Fourier.fourierCoeffDist (F (Real.toNNReal s)) ℓ).ofLp i *
                    (Fourier.fourierCoeffDist (G (Real.toNNReal s)) (k - ℓ)).ofLp j)) := by
  change EuclideanSpace.proj m (Fourier.fourierCoeffDist (navierStokesBilinear hμ F G t) k) = _
  rw [fourierCoeffDist_navierStokesBilinear_eq_duhamel, map_neg,
    ← (EuclideanSpace.proj m).integral_comp_comm
      (integrableOn_duhamelIntegrand hμ.le F G (t : ℝ) k)]
  refine congrArg Neg.neg (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_)
  dsimp [duhamelIntegrand]
  change (Real.exp (-μ * ((t : ℝ) - s) * ‖Fourier.intVec k‖ ^ 2) •
    Fourier.fourierCoeffDist (Fourier.pmTwoConvectiveLeray
      (F.toSpaceTimePM.slice (Real.toNNReal s))
      (G.toSpaceTimePM.slice (Real.toNNReal s))) k).ofLp m = _
  rw [PiLp.smul_apply, Complex.real_smul,
    Fourier.fourierCoeffDist_pmTwoConvectiveLeray_apply_of_ne_zero _ _ hk]
  simp only [Fourier.fourierCoeffDist_pmTwoProductDist, Fourier.fourierCoeffDist_zeroMeanPMCoord,
    Fourier.SpaceTimePM.toDist_slice, Fourier.SpaceTimePMZ.coe_toSpaceTimePM]
/-- At initial time $t = 0$, the Duhamel bilinear term vanishes. -/
@[simp]
theorem navierStokesBilinear_zero_time {μ : ℝ} (hμ : 0 < μ) (F G : SolutionSpaceX) :
    navierStokesBilinear hμ F G 0 = 0 :=
  Fourier.PeriodicDist.ext_fourierCoeff fun k ↦ by simp
/-- Continuity in $t \ge 0$ of every Fourier mode of `navierStokesBilinear hμ F G`. -/
theorem continuous_fourierCoeffDist_navierStokesBilinear {μ : ℝ} (hμ : 0 < μ)
    (F G : SolutionSpaceX) (k : Fin 3 → ℤ) :
    Continuous fun t : NNReal ↦ Fourier.fourierCoeffDist (navierStokesBilinear hμ F G t) k := by
  simp_rw [fourierCoeffDist_navierStokesBilinear_eq_duhamel]
  exact (continuous_duhamelModeHat_real hμ.le F G k).comp NNReal.continuous_coe
/-- Every time-slice of `navierStokesBilinear hμ F G` is divergence-free. -/
theorem isDivergenceFree_navierStokesBilinear {μ : ℝ} (hμ : 0 < μ) (F G : SolutionSpaceX)
    (t : NNReal) :
    Fourier.IsDivergenceFree (navierStokesBilinear hμ F G t) := by
  rw [Fourier.isDivergenceFree_iff_fourierCoeff]; intro k
  let divCLM : Vec3C →L[ℂ] ℂ := ∑ j : Fin 3, (k j : ℂ) • EuclideanSpace.proj j
  have hdiv_apply (w : Vec3C) : divCLM w = ∑ j : Fin 3, (k j : ℂ) * w.ofLp j := by
    simp [divCLM, smul_eq_mul]
  rw [← hdiv_apply, fourierCoeffDist_navierStokesBilinear_eq_duhamel, map_neg,
    ← divCLM.integral_comp_comm (integrableOn_duhamelIntegrand hμ.le F G (t : ℝ) k)]
  have hzero_int : (fun s : ℝ ↦ divCLM (duhamelIntegrand μ F G (t : ℝ) s k)) = 0 :=
    funext fun s ↦ by
      dsimp [duhamelIntegrand]
      rw [ContinuousLinearMap.map_smul_of_tower, hdiv_apply,
        Fourier.isDivergenceFree_iff_fourierCoeff.mp
          (Fourier.isDivergenceFree_pmTwoConvectiveLeray
            (F.toSpaceTimePM.slice (Real.toNNReal s))
            (G.toSpaceTimePM.slice (Real.toNNReal s))) k,
        smul_zero]
  simp [hzero_int]
/-- Reality preservation for `navierStokesBilinear`: if $F$ and $G$ satisfy
`Fourier.IsRealVecDist` at every time $t \ge 0$, then so does `navierStokesBilinear hμ F G`. -/
theorem isRealVecDist_navierStokesBilinear {μ : ℝ} (hμ : 0 < μ) {F G : SolutionSpaceX}
    (hF : ∀ t : NNReal, Fourier.IsRealVecDist (F t))
    (hG : ∀ t : NNReal, Fourier.IsRealVecDist (G t)) (t : NNReal) :
    Fourier.IsRealVecDist (navierStokesBilinear hμ F G t) := by
  rw [Fourier.isRealVecDist_def]; intro k m
  let projR : Vec3C →L[ℝ] ℂ := (EuclideanSpace.proj m).restrictScalars ℝ
  change projR (Fourier.fourierCoeffDist (navierStokesBilinear hμ F G t) (-k)) =
    Complex.conjCLE (projR (Fourier.fourierCoeffDist (navierStokesBilinear hμ F G t) k))
  rw [fourierCoeffDist_navierStokesBilinear_eq_duhamel,
    fourierCoeffDist_navierStokesBilinear_eq_duhamel, map_neg, map_neg, map_neg, neg_inj,
    ← projR.integral_comp_comm (integrableOn_duhamelIntegrand hμ.le F G (t : ℝ) (-k)),
    ← projR.integral_comp_comm (integrableOn_duhamelIntegrand hμ.le F G (t : ℝ) k),
    ← Complex.conjCLE.integral_comp_comm]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  dsimp [duhamelIntegrand, projR]
  have hreal_s := Fourier.isRealVecDist_pmTwoConvectiveLeray
    (F := F.toSpaceTimePM.slice (Real.toNNReal s))
    (G := G.toSpaceTimePM.slice (Real.toNNReal s))
    (hF (Real.toNNReal s)) (hG (Real.toNNReal s)) k m
  change (Real.exp (-μ * ((t : ℝ) - s) * ‖Fourier.intVec (-k)‖ ^ 2) •
    Fourier.fourierCoeffDist (Fourier.pmTwoConvectiveLeray
      (F.toSpaceTimePM.slice (Real.toNNReal s))
      (G.toSpaceTimePM.slice (Real.toNNReal s))) (-k)).ofLp m =
    conj ((Real.exp (-μ * ((t : ℝ) - s) * ‖Fourier.intVec k‖ ^ 2) •
      Fourier.fourierCoeffDist (Fourier.pmTwoConvectiveLeray
        (F.toSpaceTimePM.slice (Real.toNNReal s))
        (G.toSpaceTimePM.slice (Real.toNNReal s))) k).ofLp m)
  rw [PiLp.smul_apply, Complex.real_smul, PiLp.smul_apply, Complex.real_smul,
    map_mul, Complex.conj_ofReal, Fourier.intVec_neg, norm_neg, hreal_s]
/-- Space-time $\mathcal{PM}^2$ bilinear estimate:
$\|B(F, G)\|_{\mathcal{PM}^2} \le 36\,c_{\mathrm{conv}}\,\vertiii{F}\,\vertiii{G}$. -/
theorem norm_toSpaceTimePM_navierStokesBilinear_le {μ : ℝ} (hμ : 0 < μ)
    (F G : SolutionSpaceX) :
    ‖(navierStokesBilinear hμ F G).toSpaceTimePM‖ ≤
      36 * Fourier.latticeConvThreeConst * ‖F‖ * ‖G‖ := by
  rw [navierStokesBilinear_eq_raw]
  refine (norm_toSpaceTimePM_navierStokesBilinearRaw_le hμ F G).trans ?_
  rw [mul_assoc (36 * Fourier.latticeConvThreeConst)]
  exact mul_le_mul_of_nonneg_left (cross_norm_mul_le_solutionSpaceX F G)
    (mul_nonneg (by positivity) Fourier.latticeConvThreeConst_pos.le)
/-- Space-time $\mathcal{Z}^4$ bilinear estimate:
$\|B(F, G)\|_{\mathcal{Z}^4} \le \frac{36\,c_{\mathrm{conv}}}{\mu}\,\vertiii{F}\,\vertiii{G}$. -/
theorem norm_toSpaceTimeZ_navierStokesBilinear_le {μ : ℝ} (hμ : 0 < μ)
    (F G : SolutionSpaceX) :
    ‖(navierStokesBilinear hμ F G).toSpaceTimeZ‖ ≤
      (36 * Fourier.latticeConvThreeConst / μ) * ‖F‖ * ‖G‖ := by
  rw [navierStokesBilinear_eq_raw]
  refine (norm_toSpaceTimeZ_navierStokesBilinearRaw_le hμ F G).trans ?_
  rw [mul_assoc (36 * Fourier.latticeConvThreeConst / μ)]
  exact mul_le_mul_of_nonneg_left (cross_norm_mul_le_solutionSpaceX F G)
    (div_nonneg (mul_nonneg (by positivity) Fourier.latticeConvThreeConst_pos.le) hμ.le)
/-- Combined $X$-norm bilinear estimate:
$\vertiii{B(F, G)} \le \mathrm{navierStokesBilinearConst}(\mu)\,\vertiii{F}\,\vertiii{G}$. -/
theorem norm_navierStokesBilinear_le {μ : ℝ} (hμ : 0 < μ) (F G : SolutionSpaceX) :
    ‖navierStokesBilinear hμ F G‖ ≤ navierStokesBilinearConst μ * ‖F‖ * ‖G‖ := by
  rw [navierStokesBilinear_eq_raw]
  exact norm_navierStokesBilinearRaw_le hμ F G
/-- Iterated operator-norm bound $\|B\| \le \mathrm{navierStokesBilinearConst}(\mu)$ on
`SolutionSpaceX`. -/
theorem opNorm_navierStokesBilinear_le {μ : ℝ} (hμ : 0 < μ) :
    ‖navierStokesBilinear hμ‖ ≤ navierStokesBilinearConst μ :=
  (navierStokesBilinear hμ).opNorm_le_of_bilinear_bound
    (navierStokesBilinearConst_pos hμ).le (norm_navierStokesBilinear_le hμ)

/-! ### 4. Mild Navier--Stokes Solutions, Canonical Cannone--Karch Solution, and Global Existence -/
/-- Mild Duhamel formulation of the three-dimensional periodic incompressible Navier--Stokes
initial-value problem in $X = \mathcal{PM}^2 \cap \mathcal{Z}^4$:
$v = e^{\mu t \Delta} v_0 + B(v, v)$. -/
def IsMildNavierStokesSolution {μ : ℝ} (hμ : 0 < μ) (v₀ : ZeroMeanVecPM3 2)
    (v : SolutionSpaceX) : Prop :=
  v = heatSemigroupX hμ v₀ + navierStokesBilinear hμ v v
/-- Unfolding formula for `IsMildNavierStokesSolution`. -/
theorem isMildNavierStokesSolution_def {μ : ℝ} (hμ : 0 < μ) (v₀ : ZeroMeanVecPM3 2)
    (v : SolutionSpaceX) :
    IsMildNavierStokesSolution hμ v₀ v ↔
      v = heatSemigroupX hμ v₀ + navierStokesBilinear hμ v v := Iff.rfl
@[simp, grind =] theorem isMildNavierStokesSolution_iff {μ : ℝ} (hμ : 0 < μ)
    (v₀ : ZeroMeanVecPM3 2) (v : SolutionSpaceX) :
    IsMildNavierStokesSolution hμ v₀ v ↔
      v = heatSemigroupX hμ v₀ + navierStokesBilinear hμ v v := Iff.rfl
/-- Every mild Navier--Stokes solution attains the initial distribution $v_0$ at $t = 0$. -/
theorem IsMildNavierStokesSolution.initial_eq {μ : ℝ} {hμ : 0 < μ} {v₀ : ZeroMeanVecPM3 2}
    {v : SolutionSpaceX} (hv : IsMildNavierStokesSolution hμ v₀ v) :
    v 0 = v₀.toDist := by
  simpa using congrArg (fun w : SolutionSpaceX ↦ w 0) hv
/-- Every mild Navier--Stokes solution with divergence-free initial data $v_0$ remains
divergence-free at every time $t \ge 0$. -/
theorem IsMildNavierStokesSolution.isDivergenceFree {μ : ℝ} {hμ : 0 < μ} {v₀ : ZeroMeanVecPM3 2}
    {v : SolutionSpaceX} (hv : IsMildNavierStokesSolution hμ v₀ v)
    (hv₀ : Fourier.IsDivergenceFree v₀.toDist) (t : NNReal) :
    Fourier.IsDivergenceFree (v t) := by
  have ht := congrArg (fun w : SolutionSpaceX ↦ w t) hv
  rw [ht, Fourier.SpaceTimePMZ.add_apply, Fourier.isDivergenceFree_iff_fourierCoeff]; intro k
  simp only [Fourier.fourierCoeffDist_add, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  rw [Fourier.isDivergenceFree_iff_fourierCoeff.mp (isDivergenceFree_heatSemigroupX hμ hv₀ t) k,
    Fourier.isDivergenceFree_iff_fourierCoeff.mp
      (isDivergenceFree_navierStokesBilinear hμ v v t) k, add_zero]
/-- Explicit small-data radius $\varepsilon(\mu) = \big(8 (1 + \mu^{-1})
\,\mathrm{navierStokesBilinearConst}(\mu)\big)^{-1} > 0$ guaranteeing
$4\,\mathrm{navierStokesBilinearConst}(\mu)\,\vertiii{e^{\mu t \Delta} v_0} \le \frac{1}{2} < 1$
whenever $\|v_0\|_{PM^2} \le \varepsilon(\mu)$. -/
@[expose] def existenceSmallDataRadius (μ : ℝ) : ℝ :=
  1 / (8 * (1 + μ⁻¹) * navierStokesBilinearConst μ)
/-- Unfolding formula for `existenceSmallDataRadius`. -/
theorem existenceSmallDataRadius_def (μ : ℝ) :
    existenceSmallDataRadius μ = 1 / (8 * (1 + μ⁻¹) * navierStokesBilinearConst μ) := rfl
/-- Positivity of `existenceSmallDataRadius μ` for $\mu > 0$. -/
theorem existenceSmallDataRadius_pos {μ : ℝ} (hμ : 0 < μ) :
    0 < existenceSmallDataRadius μ := by
  rw [existenceSmallDataRadius_def]; have := navierStokesBilinearConst_pos hμ; positivity
/-- Subcritical contraction bound $4 \eta \vertiii{e^{\mu t \Delta} v_0} \le \frac{1}{2}$ for
initial data satisfying $\|v_0\|_{PM^2} \le \mathrm{existenceSmallDataRadius}(\mu)$. -/
theorem four_mul_navierStokesBilinearConst_mul_norm_heat_le_half {μ : ℝ} (hμ : 0 < μ)
    {v₀ : ZeroMeanVecPM3 2} (hv₀ : ‖v₀‖ ≤ existenceSmallDataRadius μ) :
    4 * navierStokesBilinearConst μ * ‖heatSemigroupX hμ v₀‖ ≤ 1 / 2 := by
  have hη := navierStokesBilinearConst_pos hμ; have h1μ : 0 < 1 + μ⁻¹ := by positivity
  rw [norm_heat_solutionSpaceX]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv₀ h1μ.le)
    (by positivity)).trans_eq ?_
  rw [existenceSmallDataRadius_def]; field_simp [hη.ne', h1μ.ne']; ring
/-- Strict subcriticality $4 \eta \vertiii{e^{\mu t \Delta} v_0} < 1$ for initial data satisfying
$\|v_0\|_{PM^2} \le \mathrm{existenceSmallDataRadius}(\mu)$. -/
theorem four_mul_navierStokesBilinearConst_mul_norm_heat_lt_one {μ : ℝ} (hμ : 0 < μ)
    {v₀ : ZeroMeanVecPM3 2} (hv₀ : ‖v₀‖ ≤ existenceSmallDataRadius μ) :
    4 * navierStokesBilinearConst μ * ‖heatSemigroupX hμ v₀‖ < 1 :=
  (four_mul_navierStokesBilinearConst_mul_norm_heat_le_half hμ hv₀).trans_lt (by norm_num)
/-- The canonical global mild Cannone--Karch Navier--Stokes solution in
$X = \mathcal{PM}^2 \cap \mathcal{Z}^4$ for small initial data
$\|v_0\|_{PM^2} \le \mathrm{existenceSmallDataRadius}(\mu)$. -/
@[expose] def cannoneKarchSolution {μ : ℝ} (hμ : 0 < μ) (v₀ : ZeroMeanVecPM3 2)
    (hv₀ : ‖v₀‖ ≤ existenceSmallDataRadius μ) : SolutionSpaceX :=
  (navierStokesBilinear hμ).bilinearFixedPoint (navierStokesBilinearConst_pos hμ)
    (opNorm_navierStokesBilinear_le hμ) (heatSemigroupX hμ v₀)
    (four_mul_navierStokesBilinearConst_mul_norm_heat_lt_one hμ hv₀)
/-- Unfolding formula for `cannoneKarchSolution`. -/
theorem cannoneKarchSolution_def {μ : ℝ} (hμ : 0 < μ) (v₀ : ZeroMeanVecPM3 2)
    (hv₀ : ‖v₀‖ ≤ existenceSmallDataRadius μ) :
    cannoneKarchSolution hμ v₀ hv₀ =
      (navierStokesBilinear hμ).bilinearFixedPoint (navierStokesBilinearConst_pos hμ)
        (opNorm_navierStokesBilinear_le hμ) (heatSemigroupX hμ v₀)
        (four_mul_navierStokesBilinearConst_mul_norm_heat_lt_one hμ hv₀) := rfl
/-- `cannoneKarchSolution hμ v₀ hv₀` is a mild Navier--Stokes solution in `SolutionSpaceX`. -/
theorem isMildNavierStokesSolution_cannoneKarchSolution {μ : ℝ} (hμ : 0 < μ)
    (v₀ : ZeroMeanVecPM3 2) (hv₀ : ‖v₀‖ ≤ existenceSmallDataRadius μ) :
    IsMildNavierStokesSolution hμ v₀ (cannoneKarchSolution hμ v₀ hv₀) := by
  rw [isMildNavierStokesSolution_iff, cannoneKarchSolution_def]
  exact (navierStokesBilinear hμ).bilinearFixedPoint_eq (navierStokesBilinearConst_pos hμ)
    (opNorm_navierStokesBilinear_le hμ) (heatSemigroupX hμ v₀)
    (four_mul_navierStokesBilinearConst_mul_norm_heat_lt_one hμ hv₀)
/-- `cannoneKarchSolution hμ v₀ hv₀` lies strictly inside the open uniqueness ball of radius
$(2\,\mathrm{navierStokesBilinearConst}(\mu))^{-1}$. -/
theorem norm_cannoneKarchSolution_lt {μ : ℝ} (hμ : 0 < μ) (v₀ : ZeroMeanVecPM3 2)
    (hv₀ : ‖v₀‖ ≤ existenceSmallDataRadius μ) :
    ‖cannoneKarchSolution hμ v₀ hv₀‖ < 1 / (2 * navierStokesBilinearConst μ) := by
  rw [cannoneKarchSolution_def]
  exact (navierStokesBilinear hμ).norm_bilinearFixedPoint_lt (navierStokesBilinearConst_pos hμ)
    (opNorm_navierStokesBilinear_le hμ) (heatSemigroupX hμ v₀)
    (four_mul_navierStokesBilinearConst_mul_norm_heat_lt_one hμ hv₀)
/-- Linear-scaling norm bound $\vertiii{v} \le 2 (1 + \mu^{-1}) \|v_0\|_{PM^2}$ for
`cannoneKarchSolution hμ v₀ hv₀`. -/
theorem norm_cannoneKarchSolution_le {μ : ℝ} (hμ : 0 < μ) (v₀ : ZeroMeanVecPM3 2)
    (hv₀ : ‖v₀‖ ≤ existenceSmallDataRadius μ) :
    ‖cannoneKarchSolution hμ v₀ hv₀‖ ≤ 2 * (1 + μ⁻¹) * ‖v₀‖ := by
  rw [cannoneKarchSolution_def]
  exact ((navierStokesBilinear hμ).norm_bilinearFixedPoint_le (navierStokesBilinearConst_pos hμ)
    (opNorm_navierStokesBilinear_le hμ) (heatSemigroupX hμ v₀)
    (four_mul_navierStokesBilinearConst_mul_norm_heat_lt_one hμ hv₀)).trans_eq
    (by rw [norm_heat_solutionSpaceX]; ring)
/-- Open-ball uniqueness for `cannoneKarchSolution`: any mild solution $w \in X$ with initial data
$v_0$ and norm strictly below $(2\,\mathrm{navierStokesBilinearConst}(\mu))^{-1}$ coincides with
`cannoneKarchSolution hμ v₀ hv₀`. -/
theorem eq_cannoneKarchSolution_of_isMild {μ : ℝ} (hμ : 0 < μ) (v₀ : ZeroMeanVecPM3 2)
    (hv₀ : ‖v₀‖ ≤ existenceSmallDataRadius μ) {w : SolutionSpaceX}
    (hw : IsMildNavierStokesSolution hμ v₀ w)
    (hnorm : ‖w‖ < 1 / (2 * navierStokesBilinearConst μ)) :
    w = cannoneKarchSolution hμ v₀ hv₀ := by
  rw [cannoneKarchSolution_def]
  exact (navierStokesBilinear hμ).eq_bilinearFixedPoint_of_norm_lt
    (navierStokesBilinearConst_pos hμ) (opNorm_navierStokesBilinear_le hμ)
    (four_mul_navierStokesBilinearConst_mul_norm_heat_lt_one hμ hv₀) hw hnorm
/-- At $t = 0$, `cannoneKarchSolution hμ v₀ hv₀` recovers the initial distribution $v_0$. -/
@[simp] theorem cannoneKarchSolution_zero {μ : ℝ} (hμ : 0 < μ) (v₀ : ZeroMeanVecPM3 2)
    (hv₀ : ‖v₀‖ ≤ existenceSmallDataRadius μ) :
    cannoneKarchSolution hμ v₀ hv₀ 0 = v₀.toDist :=
  (isMildNavierStokesSolution_cannoneKarchSolution hμ v₀ hv₀).initial_eq
/-- Divergence-freeness of `cannoneKarchSolution hμ v₀ hv₀` at every time $t \ge 0$ when $v_0$
is divergence-free. -/
theorem isDivergenceFree_cannoneKarchSolution {μ : ℝ} (hμ : 0 < μ) (v₀ : ZeroMeanVecPM3 2)
    (hv₀ : ‖v₀‖ ≤ existenceSmallDataRadius μ) (hdiv : Fourier.IsDivergenceFree v₀.toDist)
    (t : NNReal) :
    Fourier.IsDivergenceFree (cannoneKarchSolution hμ v₀ hv₀ t) :=
  (isMildNavierStokesSolution_cannoneKarchSolution hμ v₀ hv₀).isDivergenceFree hdiv t
private theorem continuous_fourierCoeffDist_eval_solutionSpaceX (t : NNReal) (k : Fin 3 → ℤ) :
    Continuous fun F : SolutionSpaceX ↦ Fourier.fourierCoeffDist (F t) k := by
  by_cases hk : k = 0
  · subst hk; simpa using (continuous_const : Continuous fun _ : SolutionSpaceX ↦ (0 : Vec3C))
  · have hw_pos : 0 < ‖Fourier.intVec k‖ ^ (2 : ℝ) :=
      Real.rpow_pos_of_pos (Fourier.norm_intVec_pos_of_ne_zero hk) 2
    let L : SolutionSpaceX →ₗ[ℂ] Vec3C :=
      { toFun := fun F ↦ Fourier.fourierCoeffDist (F t) k
        map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
    exact (L.mkContinuous (‖Fourier.intVec k‖ ^ (2 : ℝ))⁻¹ fun F ↦ by
      rw [le_inv_mul_iff₀ hw_pos]
      exact (F.toSpaceTimePM.mul_norm_fourierCoeff_le_norm hk t).trans
        (norm_toSpaceTimePM_le_solutionSpaceX F)).continuous
private theorem isClosed_isRealVecDist_solutionSpaceX :
    IsClosed {F : SolutionSpaceX | ∀ t : NNReal, Fourier.IsRealVecDist (F t)} := by
  have hset : {F : SolutionSpaceX | ∀ t : NNReal, Fourier.IsRealVecDist (F t)} =
      ⋂ (t : NNReal) (k : Fin 3 → ℤ) (j : Fin 3),
        {F : SolutionSpaceX | (Fourier.fourierCoeffDist (F t) (-k)).ofLp j =
          conj ((Fourier.fourierCoeffDist (F t) k).ofLp j)} := by
    ext F; simp [Fourier.isRealVecDist_def]
  rw [hset]
  exact isClosed_iInter fun t ↦ isClosed_iInter fun k ↦ isClosed_iInter fun j ↦
    isClosed_eq
      ((EuclideanSpace.proj j).continuous.comp
        (continuous_fourierCoeffDist_eval_solutionSpaceX t (-k)))
      (Complex.continuous_conj.comp ((EuclideanSpace.proj j).continuous.comp
        (continuous_fourierCoeffDist_eval_solutionSpaceX t k)))
/-- Reality preservation of `cannoneKarchSolution hμ v₀ hv₀` at every time $t \ge 0$ when $v_0$
satisfies `Fourier.IsRealVecDist`. -/
theorem isRealVecDist_cannoneKarchSolution {μ : ℝ} (hμ : 0 < μ) (v₀ : ZeroMeanVecPM3 2)
    (hv₀ : ‖v₀‖ ≤ existenceSmallDataRadius μ) (hreal : Fourier.IsRealVecDist v₀.toDist)
    (t : NNReal) :
    Fourier.IsRealVecDist (cannoneKarchSolution hμ v₀ hv₀ t) := by
  have hmem : cannoneKarchSolution hμ v₀ hv₀ ∈
      {F : SolutionSpaceX | ∀ s : NNReal, Fourier.IsRealVecDist (F s)} := by
    rw [cannoneKarchSolution_def]
    refine (navierStokesBilinear hμ).bilinearFixedPoint_mem_of_isClosed_univ
      (navierStokesBilinearConst_pos hμ) (opNorm_navierStokesBilinear_le hμ)
      (heatSemigroupX hμ v₀) (four_mul_navierStokesBilinearConst_mul_norm_heat_lt_one hμ hv₀)
      isClosed_isRealVecDist_solutionSpaceX (fun _ _ _ ↦ by simp) fun z hz s ↦ ?_
    rw [Fourier.isRealVecDist_def]; intro k j
    simp only [Fourier.SpaceTimePMZ.add_apply, Fourier.fourierCoeffDist_add, PiLp.add_apply,
      map_add]
    rw [isRealVecDist_heatSemigroupX hμ hreal s k j,
      isRealVecDist_navierStokesBilinear hμ hz hz s k j]
  exact hmem t
/-- Global existence of mild three-dimensional periodic Navier--Stokes solutions in
$X = \mathcal{PM}^2 \cap \mathcal{Z}^4$ for small $PM^2_0$ initial data: for every viscosity
$\mu > 0$, there exists $\varepsilon > 0$ such that every
$v_0 \in PM^2_0(\mathbb{T}^3; \mathbb{C}^3)$ satisfying $\|v_0\|_{PM^2} \le \varepsilon$ admits a
global mild solution $v \in \mathcal{PM}^2 \cap \mathcal{Z}^4$. -/
theorem existence_theorem {μ : ℝ} (hμ : 0 < μ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v₀ : ZeroMeanVecPM3 2, ‖v₀‖ ≤ ε →
      ∃ v : SolutionSpaceX, IsMildNavierStokesSolution hμ v₀ v :=
  ⟨existenceSmallDataRadius μ, existenceSmallDataRadius_pos hμ,
    fun v₀ hv₀ ↦ ⟨cannoneKarchSolution hμ v₀ hv₀,
      isMildNavierStokesSolution_cannoneKarchSolution hμ v₀ hv₀⟩⟩
end Papers.arxiv_2402_01038
