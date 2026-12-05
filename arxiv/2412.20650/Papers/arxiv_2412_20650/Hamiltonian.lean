module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wencan Wang and Huanjun Zhang,
   "Indefinite linear quadratic control of mean-field backward stochastic differential equation",
   arXiv:2412.20650 (v1), https://arxiv.org/abs/2412.20650. Dedicated to the public domain (2024)
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20650.LQCost

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Hamiltonian Mean-Field FBSDE, Maximum Principle (Theorem 2.1), and A3 Coercivity

This module formalizes Section 2 (`\label{necessary condition}`, `lines 269–341`) and the
uniform-convexity consequences (`R_{22} \gg 0`, `\widetilde{R}_{22} \gg 0`, and unique solvability
of Problem (BLQ) under Assumption `A3`, `lines 370–372`) of Wencan Wang and Huanjun Zhang,
*Indefinite linear quadratic control of mean-field backward stochastic differential equation*
(`arXiv:2412.20650v1`).

## Main declarations

- **Adjoint mean-field SDE & Hamiltonian FBSDE (`\label{eq: Hamiltonian}`, `lines 272–286`)**:
  `Papers.arxiv_2412_20650.adjointInit`,
  `Papers.arxiv_2412_20650.adjointInhomogDrift`,
  `Papers.arxiv_2412_20650.adjointInhomogDiff`,
  `Papers.arxiv_2412_20650.IsAdjointSDESol`,
  `Papers.arxiv_2412_20650.existsUnique_isAdjointSDESol`,
  `Papers.arxiv_2412_20650.stationarityExpr`,
  `Papers.arxiv_2412_20650.IsStationaryCondition`,
  `Papers.arxiv_2412_20650.IsHamiltonianFBSDESol`,
  `Papers.arxiv_2412_20650.existsUnique_isHamiltonianFBSDESol`,
  `Papers.arxiv_2412_20650.costFirstVariation_eq_integral_stationarity`.
- **Theorem 2.1 (`\label{necessary condition}`, `lines 269–341`)**:
  `Papers.arxiv_2412_20650.isOptimalControl_iff_hamiltonian`,
  `Papers.arxiv_2412_20650.isOptimalControl_of_hamiltonian_stationary`.
- **Uniqueness under Assumption `A3` (`lines 370–372`)**:
  `Papers.arxiv_2412_20650.ae_eq_of_isOptimalControl_of_isAssumptionA3`.

## Source correspondence

- `main.tex` (`arXiv:2412.20650v1`):
  - Section 2 (`\label{necessary condition}`, `lines 269–341`):
    maximum principle characterizing optimal controls via convexity of $J_0(0; \cdot)$ and the
    coupled mean-field Hamiltonian FBSDE.
  - Section 3 (`lines 370–372`): Assumption `A3` implies uniqueness of optimal controls
    (`R_{22} \gg 0` and `\widetilde{R}_{22} \gg 0` are proved in `ForwardRiccatiSolvability.lean`).

## Formalization Notes

- As noted in `LQCost.lean`, `lines 307, 337` of `main.tex` write `\frac{\varepsilon^2}{2}
  J_0(0; u)` where the exact quadratic variation term is `\varepsilon^2 J_0(0; u)`;
  `isOptimalControl_iff_hamiltonian` uses the exact identity from `costFunctional_add_smul`.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

section Hamiltonian

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-! ### 1. Adjoint Mean-Field SDE, Hamiltonian FBSDE, and First-Variation Duality -/

/-- Initial condition `-G Y(0) - \widehat{G} \mathbb{E}[Y(0)] - g` of the adjoint SDE
`\eqref{eq: Hamiltonian}` (`line 278` of `main.tex`). -/
def adjointInit (P : Measure Ω) (w : MeanFieldWeights n m) (nh : NonhomogTerms Ω n m)
    (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  -(matVecMul w.G (Y 0 ω) + matVecMul w.GHat (expectedProcess P Y 0) + nh.g ω)

/-- Definitional expansion of `adjointInit`. -/
theorem adjointInit_def (P : Measure Ω) (w : MeanFieldWeights n m) (nh : NonhomogTerms Ω n m)
    (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    adjointInit P w nh Y = fun ω ↦
      -(matVecMul w.G (Y 0 ω) + matVecMul w.GHat (expectedProcess P Y 0) + nh.g ω) := by rfl

/-- Pointwise evaluation of `adjointInit`. -/
@[simp, grind =] theorem adjointInit_apply (P : Measure Ω) (w : MeanFieldWeights n m)
    (nh : NonhomogTerms Ω n m) (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    adjointInit P w nh Y ω =
      -(matVecMul w.G (Y 0 ω) + matVecMul w.GHat (expectedProcess P Y 0) + nh.g ω) := by rfl

/-- Inhomogeneous drift term of the adjoint SDE `\eqref{eq: Hamiltonian}` (`line 275` of
`main.tex`). -/
def adjointInhomogDrift (P : Measure Ω) (w : MeanFieldWeights n m) (nh : NonhomogTerms Ω n m)
    (Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  -(matVecMul (w.Q (t : ℝ)) (Y t ω) + matVecMul (w.QHat (t : ℝ)) (expectedProcess P Y t) +
    matVecMul (w.S1 (t : ℝ)) (Z t ω) + matVecMul (w.S1Hat (t : ℝ)) (expectedProcess P Z t) +
    matVecMul (w.S2 (t : ℝ)) (u t ω) + matVecMul (w.S2Hat (t : ℝ)) (expectedProcess P u t) +
    nh.q t ω)

/-- Definitional expansion of `adjointInhomogDrift`. -/
theorem adjointInhomogDrift_def (P : Measure Ω) (w : MeanFieldWeights n m)
    (nh : NonhomogTerms Ω n m) (Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) :
    adjointInhomogDrift P w nh Y Z u = fun (t : ℝ≥0) (ω : Ω) ↦
      -(matVecMul (w.Q (t : ℝ)) (Y t ω) + matVecMul (w.QHat (t : ℝ)) (expectedProcess P Y t) +
        matVecMul (w.S1 (t : ℝ)) (Z t ω) + matVecMul (w.S1Hat (t : ℝ)) (expectedProcess P Z t) +
        matVecMul (w.S2 (t : ℝ)) (u t ω) + matVecMul (w.S2Hat (t : ℝ)) (expectedProcess P u t) +
        nh.q t ω) := by rfl

/-- Pointwise evaluation of `adjointInhomogDrift`. -/
@[simp, grind =] theorem adjointInhomogDrift_apply (P : Measure Ω) (w : MeanFieldWeights n m)
    (nh : NonhomogTerms Ω n m) (Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (t : ℝ≥0) (ω : Ω) :
    adjointInhomogDrift P w nh Y Z u t ω =
      -(matVecMul (w.Q (t : ℝ)) (Y t ω) + matVecMul (w.QHat (t : ℝ)) (expectedProcess P Y t) +
        matVecMul (w.S1 (t : ℝ)) (Z t ω) + matVecMul (w.S1Hat (t : ℝ)) (expectedProcess P Z t) +
        matVecMul (w.S2 (t : ℝ)) (u t ω) + matVecMul (w.S2Hat (t : ℝ)) (expectedProcess P u t) +
        nh.q t ω) := by rfl

/-- Inhomogeneous diffusion term of the adjoint SDE `\eqref{eq: Hamiltonian}` (`line 276` of
`main.tex`). -/
def adjointInhomogDiff (P : Measure Ω) (w : MeanFieldWeights n m) (nh : NonhomogTerms Ω n m)
    (Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  -(matVecMul (w.S1 (t : ℝ))ᵀ (Y t ω) + matVecMul (w.S1Hat (t : ℝ))ᵀ (expectedProcess P Y t) +
    matVecMul (w.R11 (t : ℝ)) (Z t ω) + matVecMul (w.R11Hat (t : ℝ)) (expectedProcess P Z t) +
    matVecMul (w.R12 (t : ℝ)) (u t ω) + matVecMul (w.R12Hat (t : ℝ)) (expectedProcess P u t) +
    nh.rho1 t ω)

/-- Definitional expansion of `adjointInhomogDiff`. -/
theorem adjointInhomogDiff_def (P : Measure Ω) (w : MeanFieldWeights n m)
    (nh : NonhomogTerms Ω n m) (Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) :
    adjointInhomogDiff P w nh Y Z u = fun (t : ℝ≥0) (ω : Ω) ↦
      -(matVecMul (w.S1 (t : ℝ))ᵀ (Y t ω) +
        matVecMul (w.S1Hat (t : ℝ))ᵀ (expectedProcess P Y t) +
        matVecMul (w.R11 (t : ℝ)) (Z t ω) + matVecMul (w.R11Hat (t : ℝ)) (expectedProcess P Z t) +
        matVecMul (w.R12 (t : ℝ)) (u t ω) + matVecMul (w.R12Hat (t : ℝ)) (expectedProcess P u t) +
        nh.rho1 t ω) := by rfl

/-- Pointwise evaluation of `adjointInhomogDiff`. -/
@[simp, grind =] theorem adjointInhomogDiff_apply (P : Measure Ω) (w : MeanFieldWeights n m)
    (nh : NonhomogTerms Ω n m) (Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (t : ℝ≥0) (ω : Ω) :
    adjointInhomogDiff P w nh Y Z u t ω =
      -(matVecMul (w.S1 (t : ℝ))ᵀ (Y t ω) +
        matVecMul (w.S1Hat (t : ℝ))ᵀ (expectedProcess P Y t) +
        matVecMul (w.R11 (t : ℝ)) (Z t ω) + matVecMul (w.R11Hat (t : ℝ)) (expectedProcess P Z t) +
        matVecMul (w.R12 (t : ℝ)) (u t ω) + matVecMul (w.R12Hat (t : ℝ)) (expectedProcess P u t) +
        nh.rho1 t ω) := by rfl

private lemma memAtTimeL2_adjointInit [IsProbabilityMeasure P] {T : ℝ≥0}
    {w : MeanFieldWeights n m} {nh : NonhomogTerms Ω n m} (hnh : IsAssumptionA2 ℱ P T w nh)
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hY0 : MemAtTimeL2 ℱ P 0 (Y 0)) :
    MemAtTimeL2 ℱ P 0 (adjointInit P w nh Y) := by
  refine (((hY0.matVecMul w.G).add (memAtTimeL2_const ℱ P 0
    (matVecMul w.GHat (expectedProcess P Y 0)))).add hnh.2.1).neg

private lemma memProgressiveL2_adjointInhomogDrift [IsProbabilityMeasure P] {T : ℝ≥0}
    {w : MeanFieldWeights n m} {nh : NonhomogTerms Ω n m} (hnh : IsAssumptionA2 ℱ P T w nh)
    {Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hY : MemProgressiveL2 ℱ P T Y) (hZ : MemProgressiveL2 ℱ P T Z)
    (hu : MemProgressiveL2 ℱ P T u) :
    MemProgressiveL2 ℱ P T (adjointInhomogDrift P w nh Y Z u) :=
  (((((((hY.matVecMul hnh.1.memDetLinfty_Q).add
    (hY.expectedProcess.matVecMul hnh.1.memDetLinfty_QHat)).add
    (hZ.matVecMul hnh.1.memDetLinfty_S1)).add
    (hZ.expectedProcess.matVecMul hnh.1.memDetLinfty_S1Hat)).add
    (hu.matVecMul hnh.1.memDetLinfty_S2)).add
    (hu.expectedProcess.matVecMul hnh.1.memDetLinfty_S2Hat)).add hnh.2.2.1).neg

private lemma memProgressiveL2_adjointInhomogDiff [IsProbabilityMeasure P] {T : ℝ≥0}
    {w : MeanFieldWeights n m} {nh : NonhomogTerms Ω n m} (hnh : IsAssumptionA2 ℱ P T w nh)
    {Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hY : MemProgressiveL2 ℱ P T Y) (hZ : MemProgressiveL2 ℱ P T Z)
    (hu : MemProgressiveL2 ℱ P T u) :
    MemProgressiveL2 ℱ P T (adjointInhomogDiff P w nh Y Z u) :=
  (((((((hY.matVecMul hnh.1.memDetLinfty_S1.transpose).add
    (hY.expectedProcess.matVecMul hnh.1.memDetLinfty_S1Hat.transpose)).add
    (hZ.matVecMul hnh.1.memDetLinfty_R11)).add
    (hZ.expectedProcess.matVecMul hnh.1.memDetLinfty_R11Hat)).add
    (hu.matVecMul hnh.1.memDetLinfty_R12)).add
    (hu.expectedProcess.matVecMul hnh.1.memDetLinfty_R12Hat)).add hnh.2.2.2.1).neg

/-- Solution predicate on `[0, T]` for the adjoint mean-field forward SDE in
`\eqref{eq: Hamiltonian}` (`lines 275–278` of `main.tex`). -/
@[expose] def IsAdjointSDESol (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) (nh : NonhomogTerms Ω n m)
    (Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsMeanFieldLinearSDESol hW T (fun t ↦ -(c.A t)ᵀ) (fun t ↦ -(c.AHat t)ᵀ) (fun t ↦ -(c.C t)ᵀ)
    (fun t ↦ -(c.CHat t)ᵀ) (adjointInit P w nh Y) (adjointInhomogDrift P w nh Y Z u)
    (adjointInhomogDiff P w nh Y Z u) X

/-- Definitional expansion of `IsAdjointSDESol`. -/
theorem isAdjointSDESol_def (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) (nh : NonhomogTerms Ω n m)
    (Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    IsAdjointSDESol hW T c w nh Y Z u X =
      IsMeanFieldLinearSDESol hW T (fun t ↦ -(c.A t)ᵀ) (fun t ↦ -(c.AHat t)ᵀ)
        (fun t ↦ -(c.C t)ᵀ) (fun t ↦ -(c.CHat t)ᵀ) (adjointInit P w nh Y)
        (adjointInhomogDrift P w nh Y Z u) (adjointInhomogDiff P w nh Y Z u) X := by rfl

/-- Characterization of `IsAdjointSDESol`. -/
@[simp, grind =] theorem isAdjointSDESol_iff (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) (nh : NonhomogTerms Ω n m)
    (Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    IsAdjointSDESol hW T c w nh Y Z u X ↔
      IsMeanFieldLinearSDESol hW T (fun t ↦ -(c.A t)ᵀ) (fun t ↦ -(c.AHat t)ᵀ)
        (fun t ↦ -(c.C t)ᵀ) (fun t ↦ -(c.CHat t)ᵀ) (adjointInit P w nh Y)
        (adjointInhomogDrift P w nh Y Z u) (adjointInhomogDiff P w nh Y Z u) X := by rfl

/-- Unique existence of the adjoint SDE solution `X` for any admissible `(Y, Z, u)` under
Assumptions `A1` and `A2`. -/
theorem existsUnique_isAdjointSDESol (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} {nh : NonhomogTerms Ω n m}
    (hc : IsBoundedCoeffs T c) (hnh : IsAssumptionA2 ℱ P T w nh)
    {Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hY0 : MemAtTimeL2 ℱ P 0 (Y 0)) (hY : MemProgressiveL2 ℱ P T Y)
    (hZ : MemProgressiveL2 ℱ P T Z) (hu : MemProgressiveL2 ℱ P T u) :
    ∃ X, IsAdjointSDESol hSW.isFilteredPreBrownian T c w nh Y Z u X ∧
      ∀ X', IsAdjointSDESol hSW.isFilteredPreBrownian T c w nh Y Z u X' →
        ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, X' t ω = X t ω := by
  have := hSW.isProbabilityMeasure
  have hA := hc.1.transpose.neg; have hAH := hc.2.1.transpose.neg
  have hC := hc.2.2.2.2.1.transpose.neg; have hCH := hc.2.2.2.2.2.transpose.neg
  obtain ⟨X, hX⟩ := exists_isMeanFieldLinearSDESol hSW.isFilteredPreBrownian hSW.ae_continuous
    hA hAH hC hCH (memAtTimeL2_adjointInit hnh hY0)
    (memProgressiveL2_adjointInhomogDrift hnh hY hZ hu)
    (memProgressiveL2_adjointInhomogDiff hnh hY hZ hu)
  exact ⟨X, hX, fun X' hX' ↦ hX'.ae_eq_on_Icc hSW.ae_continuous hA hAH hC hCH hX⟩

/-- Stationarity expression
`Bᵀ X + \widehat{B}ᵀ \mathbb{E}[X] + S₂ᵀ Y + \widehat{S}₂ᵀ \mathbb{E}[Y] + R₁₂ᵀ Z +
\widehat{R}₁₂ᵀ \mathbb{E}[Z] + R₂₂ u + \widehat{R}₂₂ \mathbb{E}[u] + ρ₂` (`line 284`). -/
def stationarityExpr (P : Measure Ω) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (nh : NonhomogTerms Ω n m) (X Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  matVecMul (c.B (t : ℝ))ᵀ (X t ω) + matVecMul (c.BHat (t : ℝ))ᵀ (expectedProcess P X t) +
    matVecMul (w.S2 (t : ℝ))ᵀ (Y t ω) + matVecMul (w.S2Hat (t : ℝ))ᵀ (expectedProcess P Y t) +
    matVecMul (w.R12 (t : ℝ))ᵀ (Z t ω) + matVecMul (w.R12Hat (t : ℝ))ᵀ (expectedProcess P Z t) +
    matVecMul (w.R22 (t : ℝ)) (u t ω) + matVecMul (w.R22Hat (t : ℝ)) (expectedProcess P u t) +
    nh.rho2 t ω

/-- Definitional expansion of `stationarityExpr`. -/
theorem stationarityExpr_def (P : Measure Ω) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (nh : NonhomogTerms Ω n m) (X Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) :
    stationarityExpr P c w nh X Y Z u = fun (t : ℝ≥0) (ω : Ω) ↦
      matVecMul (c.B (t : ℝ))ᵀ (X t ω) + matVecMul (c.BHat (t : ℝ))ᵀ (expectedProcess P X t) +
        matVecMul (w.S2 (t : ℝ))ᵀ (Y t ω) + matVecMul (w.S2Hat (t : ℝ))ᵀ (expectedProcess P Y t) +
        matVecMul (w.R12 (t : ℝ))ᵀ (Z t ω) + matVecMul (w.R12Hat (t : ℝ))ᵀ (expectedProcess P Z t) +
        matVecMul (w.R22 (t : ℝ)) (u t ω) + matVecMul (w.R22Hat (t : ℝ)) (expectedProcess P u t) +
        nh.rho2 t ω := by rfl

/-- Pointwise evaluation of `stationarityExpr`. -/
@[simp, grind =] theorem stationarityExpr_apply (P : Measure Ω) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (nh : NonhomogTerms Ω n m)
    (X Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (t : ℝ≥0) (ω : Ω) :
    stationarityExpr P c w nh X Y Z u t ω =
      matVecMul (c.B (t : ℝ))ᵀ (X t ω) + matVecMul (c.BHat (t : ℝ))ᵀ (expectedProcess P X t) +
        matVecMul (w.S2 (t : ℝ))ᵀ (Y t ω) + matVecMul (w.S2Hat (t : ℝ))ᵀ (expectedProcess P Y t) +
        matVecMul (w.R12 (t : ℝ))ᵀ (Z t ω) + matVecMul (w.R12Hat (t : ℝ))ᵀ (expectedProcess P Z t) +
        matVecMul (w.R22 (t : ℝ)) (u t ω) + matVecMul (w.R22Hat (t : ℝ)) (expectedProcess P u t) +
        nh.rho2 t ω := by rfl

/-- Progressive $L^2$ membership of `stationarityExpr`. -/
theorem memProgressiveL2_stationarityExpr [IsProbabilityMeasure P] {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} {nh : NonhomogTerms Ω n m}
    (hc : IsBoundedCoeffs T c) (hnh : IsAssumptionA2 ℱ P T w nh)
    {X Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hX : MemProgressiveL2 ℱ P T X) (hY : MemProgressiveL2 ℱ P T Y)
    (hZ : MemProgressiveL2 ℱ P T Z) (hu : MemProgressiveL2 ℱ P T u) :
    MemProgressiveL2 ℱ P T (stationarityExpr P c w nh X Y Z u) :=
  ((((((((hX.matVecMul hc.2.2.1.transpose).add
    (hX.expectedProcess.matVecMul hc.2.2.2.1.transpose)).add
    (hY.matVecMul hnh.1.memDetLinfty_S2.transpose)).add
    (hY.expectedProcess.matVecMul hnh.1.memDetLinfty_S2Hat.transpose)).add
    (hZ.matVecMul hnh.1.memDetLinfty_R12.transpose)).add
    (hZ.expectedProcess.matVecMul hnh.1.memDetLinfty_R12Hat.transpose)).add
    (hu.matVecMul hnh.1.memDetLinfty_R22)).add
    (hu.expectedProcess.matVecMul hnh.1.memDetLinfty_R22Hat)).add hnh.2.2.2.2

/-- Maximum-principle stationarity condition (`lines 283–284` of `main.tex`): `stationarityExpr`
vanishes almost everywhere with respect to `(timeMeasure T).prod P`. -/
@[expose] def IsStationaryCondition (P : Measure Ω) (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (nh : NonhomogTerms Ω n m)
    (X Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) : Prop :=
  Function.uncurry (stationarityExpr P c w nh X Y Z u) =ᵐ[(timeMeasure T).prod P] 0

/-- Definitional expansion of `IsStationaryCondition`. -/
theorem isStationaryCondition_def (P : Measure Ω) (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (nh : NonhomogTerms Ω n m)
    (X Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) :
    IsStationaryCondition P T c w nh X Y Z u =
      (Function.uncurry (stationarityExpr P c w nh X Y Z u) =ᵐ[(timeMeasure T).prod P] 0) :=
  by rfl

/-- Characterization of `IsStationaryCondition`. -/
@[simp, grind =] theorem isStationaryCondition_iff (P : Measure Ω) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) (nh : NonhomogTerms Ω n m)
    (X Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) :
    IsStationaryCondition P T c w nh X Y Z u ↔
      Function.uncurry (stationarityExpr P c w nh X Y Z u) =ᵐ[(timeMeasure T).prod P] 0 := by
  rfl

/-- Coupled Hamiltonian mean-field FBSDE `\eqref{eq: Hamiltonian}` (`lines 273–285` of `main.tex`)
evaluated at control `u` and state-adjoint triple `(X, Y, Z)`: `(Y, Z)` solves the state BSDE
and `X` solves the adjoint forward SDE. -/
@[expose] def IsHamiltonianFBSDESol (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (nh : NonhomogTerms Ω n m)
    (ζ : Ω → EuclideanSpace ℝ (Fin n)) (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (X Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsStateBSDESol hW T c f ζ u Y Z ∧ IsAdjointSDESol hW T c w nh Y Z u X

/-- Definitional expansion of `IsHamiltonianFBSDESol`. -/
theorem isHamiltonianFBSDESol_def (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (nh : NonhomogTerms Ω n m)
    (ζ : Ω → EuclideanSpace ℝ (Fin n)) (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (X Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    IsHamiltonianFBSDESol hW T c w f nh ζ u X Y Z =
      (IsStateBSDESol hW T c f ζ u Y Z ∧ IsAdjointSDESol hW T c w nh Y Z u X) := by rfl

/-- Characterization of `IsHamiltonianFBSDESol`. -/
@[simp, grind =] theorem isHamiltonianFBSDESol_iff (hW : IsFilteredPreBrownianReal ℱ W P)
    (T : ℝ≥0) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (nh : NonhomogTerms Ω n m)
    (ζ : Ω → EuclideanSpace ℝ (Fin n)) (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (X Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    IsHamiltonianFBSDESol hW T c w f nh ζ u X Y Z ↔
      IsStateBSDESol hW T c f ζ u Y Z ∧ IsAdjointSDESol hW T c w nh Y Z u X := by rfl

private lemma adjointInit_congr_ae {w : MeanFieldWeights n m}
    {nh : NonhomogTerms Ω n m} {Y₁ Y₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hY0 : Y₁ 0 =ᵐ[P] Y₂ 0) : adjointInit P w nh Y₁ =ᵐ[P] adjointInit P w nh Y₂ := by
  have hE0 : expectedProcess P Y₁ 0 = expectedProcess P Y₂ 0 := by
    simp only [expectedProcess_apply]; exact integral_congr_ae hY0
  filter_upwards [hY0] with ω hω; simp only [adjointInit_apply, hω, hE0]

private lemma adjointInhomogDrift_congr_ae [IsProbabilityMeasure P] {T : ℝ≥0}
    {w : MeanFieldWeights n m} {nh : NonhomogTerms Ω n m}
    {Y₁ Z₁ Y₂ Z₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hY : Function.uncurry Y₁ =ᵐ[(timeMeasure T).prod P] Function.uncurry Y₂)
    (hZ : Function.uncurry Z₁ =ᵐ[(timeMeasure T).prod P] Function.uncurry Z₂) :
    Function.uncurry (adjointInhomogDrift P w nh Y₁ Z₁ u) =ᵐ[(timeMeasure T).prod P]
      Function.uncurry (adjointInhomogDrift P w nh Y₂ Z₂ u) := by
  have heY := Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P) |>.ae
    (expectedProcess_congr_ae_prod hY)
  have heZ := Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P) |>.ae
    (expectedProcess_congr_ae_prod hZ)
  filter_upwards [hY, hZ, heY, heZ] with p hpY hpZ hpeY hpeZ
  simp only [Function.uncurry, adjointInhomogDrift_apply] at hpY hpZ hpeY hpeZ ⊢
  rw [hpY, hpZ, hpeY, hpeZ]

private lemma adjointInhomogDiff_congr_ae [IsProbabilityMeasure P] {T : ℝ≥0}
    {w : MeanFieldWeights n m} {nh : NonhomogTerms Ω n m}
    {Y₁ Z₁ Y₂ Z₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hY : Function.uncurry Y₁ =ᵐ[(timeMeasure T).prod P] Function.uncurry Y₂)
    (hZ : Function.uncurry Z₁ =ᵐ[(timeMeasure T).prod P] Function.uncurry Z₂) :
    Function.uncurry (adjointInhomogDiff P w nh Y₁ Z₁ u) =ᵐ[(timeMeasure T).prod P]
      Function.uncurry (adjointInhomogDiff P w nh Y₂ Z₂ u) := by
  have heY := Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P) |>.ae
    (expectedProcess_congr_ae_prod hY)
  have heZ := Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P) |>.ae
    (expectedProcess_congr_ae_prod hZ)
  filter_upwards [hY, hZ, heY, heZ] with p hpY hpZ hpeY hpeZ
  simp only [Function.uncurry, adjointInhomogDiff_apply] at hpY hpZ hpeY hpeZ ⊢
  rw [hpY, hpZ, hpeY, hpeZ]

private lemma isAdjointSDESol_congr_state {hW : IsFilteredPreBrownianReal ℱ W P} {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} {nh : NonhomogTerms Ω n m}
    (hc : IsBoundedCoeffs T c) (hnh : IsAssumptionA2 ℱ P T w nh)
    {uStar : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {X Y₁ Z₁ Y₂ Z₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hu : MemProgressiveL2 ℱ P T uStar)
    (hY₂0 : MemAtTimeL2 ℱ P 0 (Y₂ 0)) (hY₂ : MemProgressiveL2 ℱ P T Y₂)
    (hZ₂ : MemProgressiveL2 ℱ P T Z₂)
    (hY0 : Y₁ 0 =ᵐ[P] Y₂ 0)
    (hY_prod : Function.uncurry Y₁ =ᵐ[(timeMeasure T).prod P] Function.uncurry Y₂)
    (hZ_prod : Function.uncurry Z₁ =ᵐ[(timeMeasure T).prod P] Function.uncurry Z₂)
    (hA : IsAdjointSDESol hW T c w nh Y₁ Z₁ uStar X) :
    IsAdjointSDESol hW T c w nh Y₂ Z₂ uStar X := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hdr := memProgressiveL2_adjointInhomogDrift hnh hY₂ hZ₂ hu
  have hdf := memProgressiveL2_adjointInhomogDiff hnh hY₂ hZ₂ hu
  have hX_prog := hA.1.memProgressiveL2
  have hmdr : MemProgressiveL2 ℱ P T (meanFieldSDEDrift P (fun t ↦ -(c.A t)ᵀ)
      (fun t ↦ -(c.AHat t)ᵀ) (adjointInhomogDrift P w nh Y₂ Z₂ uStar) X) := by
    have h1 := ((hX_prog.matVecMul hc.1.transpose.neg).add
      (hX_prog.expectedProcess.matVecMul hc.2.1.transpose.neg)).add hdr
    have heq : meanFieldSDEDrift P (fun t ↦ -(c.A t)ᵀ) (fun t ↦ -(c.AHat t)ᵀ)
        (adjointInhomogDrift P w nh Y₂ Z₂ uStar) X =
        ((fun (t : ℝ≥0) ω ↦ matVecMul ((-(fun s ↦ (c.A s)ᵀ)) (t : ℝ)) (X t ω)) +
          fun (t : ℝ≥0) ω ↦ matVecMul ((-(fun s ↦ (c.AHat s)ᵀ)) (t : ℝ)) (expectedProcess P X t)) +
          adjointInhomogDrift P w nh Y₂ Z₂ uStar := by
      funext t ω; exact meanFieldSDEDrift_apply _ _ _ _ _ t ω
    simpa only [heq] using h1
  have hmdf : MemProgressiveL2 ℱ P T (meanFieldSDEDiff P (fun t ↦ -(c.C t)ᵀ)
      (fun t ↦ -(c.CHat t)ᵀ) (adjointInhomogDiff P w nh Y₂ Z₂ uStar) X) := by
    have h1 := ((hX_prog.matVecMul hc.2.2.2.2.1.transpose.neg).add
      (hX_prog.expectedProcess.matVecMul hc.2.2.2.2.2.transpose.neg)).add hdf
    have heq : meanFieldSDEDiff P (fun t ↦ -(c.C t)ᵀ) (fun t ↦ -(c.CHat t)ᵀ)
        (adjointInhomogDiff P w nh Y₂ Z₂ uStar) X =
        ((fun (t : ℝ≥0) ω ↦ matVecMul ((-(fun s ↦ (c.C s)ᵀ)) (t : ℝ)) (X t ω)) +
          fun (t : ℝ≥0) ω ↦ matVecMul ((-(fun s ↦ (c.CHat s)ᵀ)) (t : ℝ)) (expectedProcess P X t)) +
          adjointInhomogDiff P w nh Y₂ Z₂ uStar := by
      funext t ω; exact meanFieldSDEDiff_apply _ _ _ _ _ t ω
    simpa only [heq] using h1
  exact ⟨hA.1, hA.2.congr (memAtTimeL2_adjointInit hnh hY₂0) (adjointInit_congr_ae hY0) hmdr
    ((adjointInhomogDrift_congr_ae hY_prod hZ_prod).mono fun p hp ↦ by
      simp only [Function.uncurry, meanFieldSDEDrift_apply] at hp ⊢; rw [hp])
    hmdf
    ((adjointInhomogDiff_congr_ae hY_prod hZ_prod).mono fun p hp ↦ by
      simp only [Function.uncurry, meanFieldSDEDiff_apply] at hp ⊢; rw [hp])
    hA.1.1 hA.1.2.1 fun _ _ ↦ .rfl⟩

private lemma adjoint_uniqueness_of_state (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} {nh : NonhomogTerms Ω n m}
    (hc : IsBoundedCoeffs T c) (hnh : IsAssumptionA2 ℱ P T w nh)
    {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ζ : Ω → EuclideanSpace ℝ (Fin n)}
    {uStar : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {XStar YStar ZStar X' Y' Z' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hu : MemProgressiveL2 ℱ P T uStar)
    (hS : IsStateBSDESol hSW.isFilteredPreBrownian T c f ζ uStar YStar ZStar)
    (hA : IsAdjointSDESol hSW.isFilteredPreBrownian T c w nh YStar ZStar uStar XStar)
    (hS' : IsStateBSDESol hSW.isFilteredPreBrownian T c f ζ uStar Y' Z')
    (hA' : IsAdjointSDESol hSW.isFilteredPreBrownian T c w nh Y' Z' uStar X') :
    (∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, Y' t ω = YStar t ω) ∧
      Function.uncurry Z' =ᵐ[(timeMeasure T).prod P] Function.uncurry ZStar ∧
      (∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, X' t ω = XStar t ω) := by
  have := hSW.isProbabilityMeasure
  have hY_Icc := hS'.ae_eq_on_Icc hSW.ae_continuous hc hS
  have hZ_prod := hS'.ae_eq_prod hSW.ae_continuous hc hS
  have hY0 : Y' 0 =ᵐ[P] YStar 0 := hY_Icc.mono fun _ hω ↦ hω 0 ⟨le_rfl, zero_le⟩
  have hY_prod : Function.uncurry Y' =ᵐ[(timeMeasure T).prod P] Function.uncurry YStar :=
    ae_prod_eq_of_ae_eq_on_Icc hY_Icc
  have hA'_congr := isAdjointSDESol_congr_state hc hnh hu (hS.1.memAtTimeL2 zero_le)
    hS.1.memProgressiveL2 hS.2.1 hY0 hY_prod hZ_prod hA'
  exact ⟨hY_Icc, hZ_prod, hA'_congr.ae_eq_on_Icc hSW.ae_continuous hc.1.transpose.neg
    hc.2.1.transpose.neg hc.2.2.2.2.1.transpose.neg hc.2.2.2.2.2.transpose.neg hA⟩

/-- Unique existence of a solution `(X, Y, Z)` to the Hamiltonian FBSDE `\eqref{eq: Hamiltonian}`
for any fixed admissible control `u`. -/
theorem existsUnique_isHamiltonianFBSDESol (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {nh : NonhomogTerms Ω n m}
    {ζ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hc : IsAssumptionA1 ℱ P T c f) (hnh : IsAssumptionA2 ℱ P T w nh)
    (hζ : MemAtTimeL2 ℱ P T ζ) (hu : MemProgressiveL2 ℱ P T u) :
    ∃ X Y Z, IsHamiltonianFBSDESol hSW.isFilteredPreBrownian T c w f nh ζ u X Y Z ∧
      ∀ X' Y' Z', IsHamiltonianFBSDESol hSW.isFilteredPreBrownian T c w f nh ζ u X' Y' Z' →
        (∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, Y' t ω = Y t ω) ∧
          Function.uncurry Z' =ᵐ[(timeMeasure T).prod P] Function.uncurry Z ∧
          (∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, X' t ω = X t ω) := by
  have := hSW.isProbabilityMeasure
  let Y := stateBSDEY hSW T c f ζ u; let Z := stateBSDEZ hSW T c f ζ u
  have hS := isStateBSDESol_stateBSDE hSW hc hζ hu
  obtain ⟨X, hX, _⟩ := existsUnique_isAdjointSDESol hSW hc.1 hnh (hS.1.memAtTimeL2 zero_le)
    hS.1.memProgressiveL2 hS.2.1 hu
  exact ⟨X, Y, Z, ⟨hS, hX⟩, fun X' Y' Z' h' ↦
    adjoint_uniqueness_of_state hSW hc.1 hnh hu hS hX h'.1 h'.2⟩

private lemma integrable_inner_prod {k : ℕ} {T : ℝ≥0}
    {U V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin k)}
    (hU : MemProgressiveL2 ℱ P T U) (hV : MemProgressiveL2 ℱ P T V) :
    Integrable (fun p : ℝ≥0 × Ω ↦ ⟪U p.1 p.2, V p.1 p.2⟫_ℝ) ((timeMeasure T).prod P) :=
  hU.2.integrable_inner (𝕜 := ℝ) hV.2

private lemma integrable_runningQuadForm_prod_aux {T : ℝ≥0} {w : MeanFieldWeights n m}
    (hw : IsBoundedSymmWeights T w) {Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hY : MemProgressiveL2 ℱ P T Y)
    (hZ : MemProgressiveL2 ℱ P T Z) (hu : MemProgressiveL2 ℱ P T u) :
    Integrable (fun p : ℝ≥0 × Ω ↦ runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ))
      (w.S2 (p.1 : ℝ)) (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ))
      (Y p.1 p.2) (Z p.1 p.2) (u p.1 p.2)) ((timeMeasure T).prod P) := by
  have i := (((((integrable_inner_prod (hY.matVecMul hw.memDetLinfty_Q) hY).add
    ((integrable_inner_prod (hZ.matVecMul hw.memDetLinfty_S1) hY).const_mul 2)).add
    ((integrable_inner_prod (hu.matVecMul hw.memDetLinfty_S2) hY).const_mul 2)).add
    (integrable_inner_prod (hZ.matVecMul hw.memDetLinfty_R11) hZ)).add
    ((integrable_inner_prod (hu.matVecMul hw.memDetLinfty_R12) hZ).const_mul 2)).add
    (integrable_inner_prod (hu.matVecMul hw.memDetLinfty_R22) hu)
  exact i.congr (.of_forall fun p ↦ by
    simp only [Pi.add_apply, runningQuadForm_def])

private lemma integrable_runningQuadForm_hat_aux [IsProbabilityMeasure P] {T : ℝ≥0}
    {w : MeanFieldWeights n m} (hw : IsBoundedSymmWeights T w)
    {Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hY : MemProgressiveL2 ℱ P T Y) (hZ : MemProgressiveL2 ℱ P T Z)
    (hu : MemProgressiveL2 ℱ P T u) :
    Integrable (fun t : ℝ≥0 ↦ runningQuadForm (w.QHat (t : ℝ)) (w.S1Hat (t : ℝ))
      (w.S2Hat (t : ℝ)) (w.R11Hat (t : ℝ)) (w.R12Hat (t : ℝ)) (w.R22Hat (t : ℝ))
      (expectedProcess P Y t) (expectedProcess P Z t) (expectedProcess P u t))
      (timeMeasure T) := by
  have hwH : IsBoundedSymmWeights T ⟨0, 0, w.QHat, 0, w.S1Hat, 0, w.S2Hat, 0, w.R11Hat, 0,
      w.R12Hat, 0, w.R22Hat, 0⟩ :=
    ⟨Matrix.isSymm_zero, Matrix.isSymm_zero, hw.memDetLinfty_QHat, hw.ae_isSymm_QHat,
      memDetLinfty_zero T, .of_forall fun _ ↦ Matrix.isSymm_zero, hw.memDetLinfty_S1Hat,
      memDetLinfty_zero T, hw.memDetLinfty_S2Hat, memDetLinfty_zero T, hw.memDetLinfty_R11Hat,
      hw.ae_isSymm_R11Hat, memDetLinfty_zero T, .of_forall fun _ ↦ Matrix.isSymm_zero,
      hw.memDetLinfty_R12Hat, memDetLinfty_zero T, hw.memDetLinfty_R22Hat, hw.ae_isSymm_R22Hat,
      memDetLinfty_zero T, .of_forall fun _ ↦ Matrix.isSymm_zero⟩
  have hprod := (integrable_runningQuadForm_prod_aux hwH hY.expectedProcess hZ.expectedProcess
    hu.expectedProcess).integral_prod_left
  simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using hprod

private lemma costFirstVariation_eq_explicit [IsProbabilityMeasure P] {T : ℝ≥0}
    {w : MeanFieldWeights n m} {nh : NonhomogTerms Ω n m} (hnh : IsAssumptionA2 ℱ P T w nh)
    {δY δZ Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {δu u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hY0 : MemAtTimeL2 ℱ P 0 (Y 0)) (hδY0 : MemAtTimeL2 ℱ P 0 (δY 0))
    (hY : MemProgressiveL2 ℱ P T Y) (hZ : MemProgressiveL2 ℱ P T Z)
    (hu : MemProgressiveL2 ℱ P T u) (hδY : MemProgressiveL2 ℱ P T δY)
    (hδZ : MemProgressiveL2 ℱ P T δZ) (hδu : MemProgressiveL2 ℱ P T δu) :
    costFirstVariation P T w nh δY δZ δu Y Z u =
      ∫ ω, ⟪matVecMul w.G (δY 0 ω), Y 0 ω⟫_ℝ ∂P +
        ⟪matVecMul w.GHat (expectedProcess P δY 0), expectedProcess P Y 0⟫_ℝ +
        ∫ ω, ⟪nh.g ω, δY 0 ω⟫_ℝ ∂P +
        ∫ p, (⟪nh.q p.1 p.2, δY p.1 p.2⟫_ℝ + ⟪nh.rho1 p.1 p.2, δZ p.1 p.2⟫_ℝ +
          ⟪nh.rho2 p.1 p.2, δu p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P) +
        ∫ p, runningBilinForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ))
          (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ)) (δY p.1 p.2) (δZ p.1 p.2)
          (δu p.1 p.2) (Y p.1 p.2) (Z p.1 p.2) (u p.1 p.2) ∂((timeMeasure T).prod P) +
        ∫ t, runningBilinForm (w.QHat (t : ℝ)) (w.S1Hat (t : ℝ)) (w.S2Hat (t : ℝ))
          (w.R11Hat (t : ℝ)) (w.R12Hat (t : ℝ)) (w.R22Hat (t : ℝ)) (expectedProcess P δY t)
          (expectedProcess P δZ t) (expectedProcess P δu t) (expectedProcess P Y t)
          (expectedProcess P Z t) (expectedProcess P u t) ∂(timeMeasure T) := by
  have hw := hnh.1
  have e1 := quadraticCostOfTriple_add_smul hnh hY0 hδY0 hY hZ hu hδY hδZ hδu 1
  have e2 := quadraticCostOfTriple_add_smul hnh hY0 hδY0 hY hZ hu hδY hδZ hδu (-1)
  let Yp := Y + fun t ω ↦ (1 : ℝ) • δY t ω; let Ym := Y + fun t ω ↦ (-1 : ℝ) • δY t ω
  let Zp := Z + fun t ω ↦ (1 : ℝ) • δZ t ω; let Zm := Z + fun t ω ↦ (-1 : ℝ) • δZ t ω
  let up := u + fun t ω ↦ (1 : ℝ) • δu t ω; let um := u + fun t ω ↦ (-1 : ℝ) • δu t ω
  have hYp0 : MemAtTimeL2 ℱ P 0 (Yp 0) := hY0.add (hδY0.smul 1)
  have hYm0 : MemAtTimeL2 ℱ P 0 (Ym 0) := hY0.add (hδY0.smul (-1))
  have hYp := hY.add (hδY.smul 1); have hYm := hY.add (hδY.smul (-1))
  have hZp := hZ.add (hδZ.smul 1); have hZm := hZ.add (hδZ.smul (-1))
  have hup := hu.add (hδu.smul 1); have hum := hu.add (hδu.smul (-1))
  have hG : ∫ ω, ⟪matVecMul w.G (Yp 0 ω), Yp 0 ω⟫_ℝ ∂P -
        ∫ ω, ⟪matVecMul w.G (Ym 0 ω), Ym 0 ω⟫_ℝ ∂P =
      4 * ∫ ω, ⟪matVecMul w.G (δY 0 ω), Y 0 ω⟫_ℝ ∂P := by
    rw [← integral_sub ((hYp0.matVecMul w.G).2.integrable_inner (𝕜 := ℝ) hYp0.2)
      ((hYm0.matVecMul w.G).2.integrable_inner (𝕜 := ℝ) hYm0.2), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp only [Yp, Ym, Pi.add_apply, one_smul, neg_smul, matVecMul_add, matVecMul_neg,
      inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
      inner_matVecMul_symm hw.isSymm_G (Y 0 ω) (δY 0 ω), real_inner_comm (Y 0 ω)]
    ring
  have hE0_p : expectedProcess P Yp 0 = expectedProcess P Y 0 + expectedProcess P δY 0 := by
    simp only [expectedProcess_apply, Yp, Pi.add_apply, one_smul]
    exact integral_add (hY0.2.integrable one_le_two) (hδY0.2.integrable one_le_two)
  have hE0_m : expectedProcess P Ym 0 = expectedProcess P Y 0 - expectedProcess P δY 0 := by
    simp only [expectedProcess_apply, Ym, Pi.add_apply, neg_smul, one_smul, ← sub_eq_add_neg]
    exact integral_sub (hY0.2.integrable one_le_two) (hδY0.2.integrable one_le_two)
  have hGH : ⟪matVecMul w.GHat (expectedProcess P Yp 0), expectedProcess P Yp 0⟫_ℝ -
      ⟪matVecMul w.GHat (expectedProcess P Ym 0), expectedProcess P Ym 0⟫_ℝ =
      4 * ⟪matVecMul w.GHat (expectedProcess P δY 0), expectedProcess P Y 0⟫_ℝ := by
    rw [hE0_p, hE0_m]
    simp only [matVecMul_add, matVecMul_sub, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_matVecMul_symm hw.isSymm_GHat (expectedProcess P Y 0),
      real_inner_comm (expectedProcess P Y 0)]
    ring
  have hg : ∫ ω, ⟪nh.g ω, Yp 0 ω⟫_ℝ ∂P - ∫ ω, ⟪nh.g ω, Ym 0 ω⟫_ℝ ∂P =
      2 * ∫ ω, ⟪nh.g ω, δY 0 ω⟫_ℝ ∂P := by
    rw [← integral_sub (hnh.2.1.2.integrable_inner (𝕜 := ℝ) hYp0.2)
      (hnh.2.1.2.integrable_inner (𝕜 := ℝ) hYm0.2), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp only [Yp, Ym, Pi.add_apply, one_smul, neg_smul, inner_add_right, inner_neg_right]; ring
  have hl : ∫ p, (⟪nh.q p.1 p.2, Yp p.1 p.2⟫_ℝ + ⟪nh.rho1 p.1 p.2, Zp p.1 p.2⟫_ℝ +
        ⟪nh.rho2 p.1 p.2, up p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P) -
      ∫ p, (⟪nh.q p.1 p.2, Ym p.1 p.2⟫_ℝ + ⟪nh.rho1 p.1 p.2, Zm p.1 p.2⟫_ℝ +
        ⟪nh.rho2 p.1 p.2, um p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P) =
      2 * ∫ p, (⟪nh.q p.1 p.2, δY p.1 p.2⟫_ℝ + ⟪nh.rho1 p.1 p.2, δZ p.1 p.2⟫_ℝ +
        ⟪nh.rho2 p.1 p.2, δu p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P) := by
    have ip : Integrable (fun p : ℝ≥0 × Ω ↦ ⟪nh.q p.1 p.2, Yp p.1 p.2⟫_ℝ +
        ⟪nh.rho1 p.1 p.2, Zp p.1 p.2⟫_ℝ + ⟪nh.rho2 p.1 p.2, up p.1 p.2⟫_ℝ)
        ((timeMeasure T).prod P) :=
      ((integrable_inner_prod hnh.2.2.1 hYp).add (integrable_inner_prod hnh.2.2.2.1 hZp)).add
        (integrable_inner_prod hnh.2.2.2.2 hup)
    have im : Integrable (fun p : ℝ≥0 × Ω ↦ ⟪nh.q p.1 p.2, Ym p.1 p.2⟫_ℝ +
        ⟪nh.rho1 p.1 p.2, Zm p.1 p.2⟫_ℝ + ⟪nh.rho2 p.1 p.2, um p.1 p.2⟫_ℝ)
        ((timeMeasure T).prod P) :=
      ((integrable_inner_prod hnh.2.2.1 hYm).add (integrable_inner_prod hnh.2.2.2.1 hZm)).add
        (integrable_inner_prod hnh.2.2.2.2 hum)
    rw [← integral_sub ip im, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [Yp, Ym, Zp, Zm, up, um, Pi.add_apply, one_smul, neg_smul, inner_add_right,
      inner_neg_right]; ring
  have hQp : ∫ p, runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ))
        (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ)) (Yp p.1 p.2) (Zp p.1 p.2)
        (up p.1 p.2) ∂((timeMeasure T).prod P) -
      ∫ p, runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ)) (w.R11 (p.1 : ℝ))
        (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ)) (Ym p.1 p.2) (Zm p.1 p.2) (um p.1 p.2)
        ∂((timeMeasure T).prod P) =
      4 * ∫ p, runningBilinForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ))
        (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ)) (δY p.1 p.2) (δZ p.1 p.2)
        (δu p.1 p.2) (Y p.1 p.2) (Z p.1 p.2) (u p.1 p.2) ∂((timeMeasure T).prod P) := by
    rw [← integral_sub (integrable_runningQuadForm_prod_aux hw hYp hZp hup)
      (integrable_runningQuadForm_prod_aux hw hYm hZm hum), ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P) |>.ae
        (ae_timeMeasure_of_ae_Icc hw.ae_isSymm_Q),
      Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P) |>.ae
        (ae_timeMeasure_of_ae_Icc hw.ae_isSymm_R11),
      Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P) |>.ae
        (ae_timeMeasure_of_ae_Icc hw.ae_isSymm_R22)] with p hQp hR11p hR22p
    dsimp only [Yp, Ym, Zp, Zm, up, um, Pi.add_apply]
    rw [runningQuadForm_add_smul _ _ hQp hR11p hR22p _ _ _ _ _ _ 1,
      runningQuadForm_add_smul _ _ hQp hR11p hR22p _ _ _ _ _ _ (-1)]
    ring
  have hQHat : ∫ t, runningQuadForm (w.QHat (t : ℝ)) (w.S1Hat (t : ℝ)) (w.S2Hat (t : ℝ))
        (w.R11Hat (t : ℝ)) (w.R12Hat (t : ℝ)) (w.R22Hat (t : ℝ)) (expectedProcess P Yp t)
        (expectedProcess P Zp t) (expectedProcess P up t) ∂(timeMeasure T) -
      ∫ t, runningQuadForm (w.QHat (t : ℝ)) (w.S1Hat (t : ℝ)) (w.S2Hat (t : ℝ))
        (w.R11Hat (t : ℝ)) (w.R12Hat (t : ℝ)) (w.R22Hat (t : ℝ)) (expectedProcess P Ym t)
        (expectedProcess P Zm t) (expectedProcess P um t) ∂(timeMeasure T) =
      4 * ∫ t, runningBilinForm (w.QHat (t : ℝ)) (w.S1Hat (t : ℝ)) (w.S2Hat (t : ℝ))
        (w.R11Hat (t : ℝ)) (w.R12Hat (t : ℝ)) (w.R22Hat (t : ℝ)) (expectedProcess P δY t)
        (expectedProcess P δZ t) (expectedProcess P δu t) (expectedProcess P Y t)
        (expectedProcess P Z t) (expectedProcess P u t) ∂(timeMeasure T) := by
    rw [← integral_sub (integrable_runningQuadForm_hat_aux hw hYp hZp hup)
      (integrable_runningQuadForm_hat_aux hw hYm hZm hum), ← integral_const_mul]
    have hsm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ℝ≥0 → Ω → E) (r : ℝ)
        (t : ℝ≥0) : expectedProcess P (fun s ω ↦ r • v s ω) t = r • expectedProcess P v t := by
      simp only [expectedProcess_apply, integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [expectedProcess_add_ae_time hY (hδY.smul 1),
      expectedProcess_add_ae_time hY (hδY.smul (-1)),
      expectedProcess_add_ae_time hZ (hδZ.smul 1),
      expectedProcess_add_ae_time hZ (hδZ.smul (-1)),
      expectedProcess_add_ae_time hu (hδu.smul 1),
      expectedProcess_add_ae_time hu (hδu.smul (-1)),
      ae_timeMeasure_of_ae_Icc hw.ae_isSymm_QHat, ae_timeMeasure_of_ae_Icc hw.ae_isSymm_R11Hat,
      ae_timeMeasure_of_ae_Icc hw.ae_isSymm_R22Hat]
      with t hYpt hYmt hZpt hZmt hupt humt hQt hR11t hR22t
    rw [hYpt, hYmt, hZpt, hZmt, hupt, humt, hsm δY 1 t, hsm δY (-1) t, hsm δZ 1 t, hsm δZ (-1) t,
      hsm δu 1 t, hsm δu (-1) t,
      runningQuadForm_add_smul _ _ hQt hR11t hR22t _ _ _ _ _ _ 1,
      runningQuadForm_add_smul _ _ hQt hR11t hR22t _ _ _ _ _ _ (-1)]
    ring
  rw [quadraticCostOfTriple_def, quadraticCostOfTriple_def] at e1 e2
  linarith

private lemma integral_inner_expected_eq [IsProbabilityMeasure P] {k : ℕ}
    (U : EuclideanSpace ℝ (Fin k)) {V : Ω → EuclideanSpace ℝ (Fin k)} (hV : MemLp V 2 P) :
    ∫ ω, ⟪U, V ω⟫_ℝ ∂P = ⟪U, ∫ ω, V ω ∂P⟫_ℝ :=
  (innerSL ℝ U).integral_comp_comm (hV.integrable one_le_two)

private lemma integral_inner_expectedProcess_time [IsProbabilityMeasure P] {k : ℕ} {T : ℝ≥0}
    {U V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin k)}
    (hU : MemProgressiveL2 ℱ P T U) (hV : MemProgressiveL2 ℱ P T V) :
    ∫ p, ⟪expectedProcess P U p.1, V p.1 p.2⟫_ℝ ∂((timeMeasure T).prod P) =
      ∫ t, ⟪expectedProcess P U t, expectedProcess P V t⟫_ℝ ∂(timeMeasure T) := by
  rw [integral_prod _ (integrable_inner_prod hU.expectedProcess hV)]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_one_iff_integrable.mp (hV.2.mono_exponent one_le_two)).prod_right_ae]
    with t hVt
  have hcomm : ∫ x, ⟪expectedProcess P U t, V t x⟫_ℝ ∂P =
      ⟪expectedProcess P U t, ∫ x, V t x ∂P⟫_ℝ :=
    (innerSL ℝ (expectedProcess P U t)).integral_comp_comm hVt
  simpa only [Function.uncurry_apply_pair, expectedProcess_apply] using hcomm

private lemma integral_inner_det_time [IsProbabilityMeasure P] {k : ℕ} {T : ℝ≥0}
    {F : ℝ≥0 → EuclideanSpace ℝ (Fin k)} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin k)}
    (hF : MemProgressiveL2 ℱ P T (fun t _ ↦ F t)) (hV : MemProgressiveL2 ℱ P T V) :
    ∫ p, ⟪F p.1, V p.1 p.2⟫_ℝ ∂((timeMeasure T).prod P) =
      ∫ t, ⟪F t, expectedProcess P V t⟫_ℝ ∂(timeMeasure T) := by
  have heq : (fun t ↦ expectedProcess P (fun s _ ↦ F s) t) = F := funext fun t ↦ by
    simp only [expectedProcess_apply, integral_const, probReal_univ, one_smul]
  simpa only [heq] using integral_inner_expectedProcess_time hF hV

private lemma integral_inner_matVecMul_expectedProcess [IsProbabilityMeasure P] {k l : ℕ}
    {T : ℝ≥0} {M : ℝ → Matrix (Fin k) (Fin l) ℝ} (hM : MemDetLinfty T M)
    {U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin k)} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin l)}
    (hU : MemProgressiveL2 ℱ P T U) (hV : MemProgressiveL2 ℱ P T V) :
    ∫ p, ⟪U p.1 p.2, matVecMul (M (p.1 : ℝ)) (expectedProcess P V p.1)⟫_ℝ
        ∂((timeMeasure T).prod P) =
      ∫ p, ⟪matVecMul (M (p.1 : ℝ))ᵀ (expectedProcess P U p.1), V p.1 p.2⟫_ℝ
        ∂((timeMeasure T).prod P) := by
  calc ∫ p, ⟪U p.1 p.2, matVecMul (M (p.1 : ℝ)) (expectedProcess P V p.1)⟫_ℝ
          ∂((timeMeasure T).prod P)
      = ∫ p, ⟪matVecMul (M (p.1 : ℝ)) (expectedProcess P V p.1), U p.1 p.2⟫_ℝ
          ∂((timeMeasure T).prod P) := integral_congr_ae (.of_forall fun _ ↦ real_inner_comm _ _)
    _ = ∫ t, ⟪matVecMul (M (t : ℝ)) (expectedProcess P V t), expectedProcess P U t⟫_ℝ
          ∂(timeMeasure T) := integral_inner_det_time (hV.expectedProcess.matVecMul hM) hU
    _ = ∫ t, ⟪matVecMul (M (t : ℝ))ᵀ (expectedProcess P U t), expectedProcess P V t⟫_ℝ
          ∂(timeMeasure T) := integral_congr_ae (.of_forall fun t ↦ by
        dsimp only; rw [real_inner_comm, inner_matVecMul_right])
    _ = ∫ p, ⟪matVecMul (M (p.1 : ℝ))ᵀ (expectedProcess P U p.1), V p.1 p.2⟫_ℝ
          ∂((timeMeasure T).prod P) :=
        (integral_inner_det_time (hU.expectedProcess.matVecMul hM.transpose) hV).symm

private lemma integral_runningBilin_adjoint_swap [IsProbabilityMeasure P] {T : ℝ≥0}
    {w : MeanFieldWeights n m} {nh : NonhomogTerms Ω n m} (hnh : IsAssumptionA2 ℱ P T w nh)
    {δY δZ Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {δu u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hδY : MemProgressiveL2 ℱ P T δY) (hδZ : MemProgressiveL2 ℱ P T δZ)
    (hδu : MemProgressiveL2 ℱ P T δu) (hY : MemProgressiveL2 ℱ P T Y)
    (hZ : MemProgressiveL2 ℱ P T Z) (hu : MemProgressiveL2 ℱ P T u) :
    ∫ p, (⟪-adjointInhomogDrift P w nh Y Z u p.1 p.2, δY p.1 p.2⟫_ℝ +
        ⟪-adjointInhomogDiff P w nh Y Z u p.1 p.2, δZ p.1 p.2⟫_ℝ +
        ⟪matVecMul (w.S2 (p.1 : ℝ))ᵀ (Y p.1 p.2) +
          matVecMul (w.S2Hat (p.1 : ℝ))ᵀ (expectedProcess P Y p.1) +
          matVecMul (w.R12 (p.1 : ℝ))ᵀ (Z p.1 p.2) +
          matVecMul (w.R12Hat (p.1 : ℝ))ᵀ (expectedProcess P Z p.1) +
          matVecMul (w.R22 (p.1 : ℝ)) (u p.1 p.2) +
          matVecMul (w.R22Hat (p.1 : ℝ)) (expectedProcess P u p.1) +
          nh.rho2 p.1 p.2, δu p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P) =
      ∫ p, runningBilinForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ)) (w.R11 (p.1 : ℝ))
        (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ)) (δY p.1 p.2) (δZ p.1 p.2) (δu p.1 p.2)
        (Y p.1 p.2) (Z p.1 p.2) (u p.1 p.2) ∂((timeMeasure T).prod P) +
      ∫ t, runningBilinForm (w.QHat (t : ℝ)) (w.S1Hat (t : ℝ)) (w.S2Hat (t : ℝ))
        (w.R11Hat (t : ℝ)) (w.R12Hat (t : ℝ)) (w.R22Hat (t : ℝ)) (expectedProcess P δY t)
        (expectedProcess P δZ t) (expectedProcess P δu t) (expectedProcess P Y t)
        (expectedProcess P Z t) (expectedProcess P u t) ∂(timeMeasure T) +
      ∫ p, (⟪nh.q p.1 p.2, δY p.1 p.2⟫_ℝ + ⟪nh.rho1 p.1 p.2, δZ p.1 p.2⟫_ℝ +
        ⟪nh.rho2 p.1 p.2, δu p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P) := by
  have hw := hnh.1
  let fY : ℝ≥0 → EuclideanSpace ℝ (Fin n) := fun t ↦
    matVecMul (w.QHat (t : ℝ)) (expectedProcess P Y t) +
    matVecMul (w.S1Hat (t : ℝ)) (expectedProcess P Z t) +
    matVecMul (w.S2Hat (t : ℝ)) (expectedProcess P u t)
  let fZ : ℝ≥0 → EuclideanSpace ℝ (Fin n) := fun t ↦
    matVecMul (w.S1Hat (t : ℝ))ᵀ (expectedProcess P Y t) +
    matVecMul (w.R11Hat (t : ℝ)) (expectedProcess P Z t) +
    matVecMul (w.R12Hat (t : ℝ)) (expectedProcess P u t)
  let fu : ℝ≥0 → EuclideanSpace ℝ (Fin m) := fun t ↦
    matVecMul (w.S2Hat (t : ℝ))ᵀ (expectedProcess P Y t) +
    matVecMul (w.R12Hat (t : ℝ))ᵀ (expectedProcess P Z t) +
    matVecMul (w.R22Hat (t : ℝ)) (expectedProcess P u t)
  have hfY : MemProgressiveL2 ℱ P T (fun t _ ↦ fY t) :=
    ((hY.expectedProcess.matVecMul hw.memDetLinfty_QHat).add
      (hZ.expectedProcess.matVecMul hw.memDetLinfty_S1Hat)).add
      (hu.expectedProcess.matVecMul hw.memDetLinfty_S2Hat)
  have hfZ : MemProgressiveL2 ℱ P T (fun t _ ↦ fZ t) :=
    ((hY.expectedProcess.matVecMul hw.memDetLinfty_S1Hat.transpose).add
      (hZ.expectedProcess.matVecMul hw.memDetLinfty_R11Hat)).add
      (hu.expectedProcess.matVecMul hw.memDetLinfty_R12Hat)
  have hfu : MemProgressiveL2 ℱ P T (fun t _ ↦ fu t) :=
    ((hY.expectedProcess.matVecMul hw.memDetLinfty_S2Hat.transpose).add
      (hZ.expectedProcess.matVecMul hw.memDetLinfty_R12Hat.transpose)).add
      (hu.expectedProcess.matVecMul hw.memDetLinfty_R22Hat)
  have iFY := integrable_inner_prod hfY hδY
  have iFZ := integrable_inner_prod hfZ hδZ
  have iFu := integrable_inner_prod hfu hδu
  have hLHS_exp :
      (fun p : ℝ≥0 × Ω ↦ ⟪-adjointInhomogDrift P w nh Y Z u p.1 p.2, δY p.1 p.2⟫_ℝ +
        ⟪-adjointInhomogDiff P w nh Y Z u p.1 p.2, δZ p.1 p.2⟫_ℝ +
        ⟪matVecMul (w.S2 (p.1 : ℝ))ᵀ (Y p.1 p.2) +
          matVecMul (w.S2Hat (p.1 : ℝ))ᵀ (expectedProcess P Y p.1) +
          matVecMul (w.R12 (p.1 : ℝ))ᵀ (Z p.1 p.2) +
          matVecMul (w.R12Hat (p.1 : ℝ))ᵀ (expectedProcess P Z p.1) +
          matVecMul (w.R22 (p.1 : ℝ)) (u p.1 p.2) +
          matVecMul (w.R22Hat (p.1 : ℝ)) (expectedProcess P u p.1) +
          nh.rho2 p.1 p.2, δu p.1 p.2⟫_ℝ) =ᵐ[(timeMeasure T).prod P]
      fun p : ℝ≥0 × Ω ↦
        runningBilinForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ)) (w.R11 (p.1 : ℝ))
          (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ)) (δY p.1 p.2) (δZ p.1 p.2) (δu p.1 p.2)
          (Y p.1 p.2) (Z p.1 p.2) (u p.1 p.2) +
        (⟪fY p.1, δY p.1 p.2⟫_ℝ + ⟪fZ p.1, δZ p.1 p.2⟫_ℝ + ⟪fu p.1, δu p.1 p.2⟫_ℝ) +
        (⟪nh.q p.1 p.2, δY p.1 p.2⟫_ℝ + ⟪nh.rho1 p.1 p.2, δZ p.1 p.2⟫_ℝ +
          ⟪nh.rho2 p.1 p.2, δu p.1 p.2⟫_ℝ) := by
    filter_upwards
      [Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P) |>.ae
        (ae_timeMeasure_of_ae_Icc hw.ae_isSymm_Q),
      Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P) |>.ae
        (ae_timeMeasure_of_ae_Icc hw.ae_isSymm_R11),
      Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P) |>.ae
        (ae_timeMeasure_of_ae_Icc hw.ae_isSymm_R22)] with p hQp hR11p hR22p
    simp only [fY, fZ, fu, adjointInhomogDrift_apply, adjointInhomogDiff_apply,
      neg_neg, inner_add_left, runningBilinForm_def, inner_matVecMul_left (w.S1 (p.1 : ℝ))ᵀ,
      inner_matVecMul_left (w.S2 (p.1 : ℝ))ᵀ, inner_matVecMul_left (w.R12 (p.1 : ℝ))ᵀ,
      Matrix.transpose_transpose, inner_matVecMul_symm hQp, inner_matVecMul_symm hR11p,
      inner_matVecMul_symm hR22p, real_inner_comm (matVecMul (w.Q (p.1 : ℝ)) (Y p.1 p.2)),
      real_inner_comm (matVecMul (w.S1 (p.1 : ℝ)) (Z p.1 p.2)),
      real_inner_comm (matVecMul (w.S2 (p.1 : ℝ)) (u p.1 p.2)),
      real_inner_comm (matVecMul (w.R11 (p.1 : ℝ)) (Z p.1 p.2)),
      real_inner_comm (matVecMul (w.R12 (p.1 : ℝ)) (u p.1 p.2)),
      real_inner_comm (matVecMul (w.R22 (p.1 : ℝ)) (u p.1 p.2)),
      real_inner_comm (matVecMul (w.S1 (p.1 : ℝ)) (δZ p.1 p.2)),
      real_inner_comm (matVecMul (w.S2 (p.1 : ℝ)) (δu p.1 p.2)),
      real_inner_comm (matVecMul (w.R12 (p.1 : ℝ)) (δu p.1 p.2))]
    ring
  have hB_int : Integrable (fun p : ℝ≥0 × Ω ↦ runningBilinForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ))
      (w.S2 (p.1 : ℝ)) (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ))
      (δY p.1 p.2) (δZ p.1 p.2) (δu p.1 p.2) (Y p.1 p.2) (Z p.1 p.2) (u p.1 p.2))
      ((timeMeasure T).prod P) := by
    have i := ((((((((integrable_inner_prod (hδY.matVecMul hw.memDetLinfty_Q) hY).add
      (integrable_inner_prod (hδZ.matVecMul hw.memDetLinfty_S1) hY)).add
      (integrable_inner_prod (hδu.matVecMul hw.memDetLinfty_S2) hY)).add
      (integrable_inner_prod hδY (hZ.matVecMul hw.memDetLinfty_S1))).add
      (integrable_inner_prod (hδZ.matVecMul hw.memDetLinfty_R11) hZ)).add
      (integrable_inner_prod (hδu.matVecMul hw.memDetLinfty_R12) hZ)).add
      (integrable_inner_prod hδY (hu.matVecMul hw.memDetLinfty_S2))).add
      (integrable_inner_prod hδZ (hu.matVecMul hw.memDetLinfty_R12))).add
      (integrable_inner_prod (hδu.matVecMul hw.memDetLinfty_R22) hu)
    exact i.congr (.of_forall fun p ↦ by
      simp only [Pi.add_apply, runningBilinForm_def])
  have hL_int : Integrable (fun p : ℝ≥0 × Ω ↦ ⟪nh.q p.1 p.2, δY p.1 p.2⟫_ℝ +
      ⟪nh.rho1 p.1 p.2, δZ p.1 p.2⟫_ℝ + ⟪nh.rho2 p.1 p.2, δu p.1 p.2⟫_ℝ)
      ((timeMeasure T).prod P) :=
    ((integrable_inner_prod hnh.2.2.1 hδY).add (integrable_inner_prod hnh.2.2.2.1 hδZ)).add
      (integrable_inner_prod hnh.2.2.2.2 hδu)
  have hHat_split : ∫ p, (⟪fY p.1, δY p.1 p.2⟫_ℝ + ⟪fZ p.1, δZ p.1 p.2⟫_ℝ + ⟪fu p.1, δu p.1 p.2⟫_ℝ)
        ∂((timeMeasure T).prod P) =
      ∫ t, runningBilinForm (w.QHat (t : ℝ)) (w.S1Hat (t : ℝ)) (w.S2Hat (t : ℝ))
        (w.R11Hat (t : ℝ)) (w.R12Hat (t : ℝ)) (w.R22Hat (t : ℝ)) (expectedProcess P δY t)
        (expectedProcess P δZ t) (expectedProcess P δu t) (expectedProcess P Y t)
        (expectedProcess P Z t) (expectedProcess P u t) ∂(timeMeasure T) := by
    have jY : Integrable (fun t ↦ ⟪fY t, expectedProcess P δY t⟫_ℝ) (timeMeasure T) := by
      simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
        (integrable_inner_prod hfY hδY.expectedProcess).integral_prod_left
    have jZ : Integrable (fun t ↦ ⟪fZ t, expectedProcess P δZ t⟫_ℝ) (timeMeasure T) := by
      simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
        (integrable_inner_prod hfZ hδZ.expectedProcess).integral_prod_left
    have ju : Integrable (fun t ↦ ⟪fu t, expectedProcess P δu t⟫_ℝ) (timeMeasure T) := by
      simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
        (integrable_inner_prod hfu hδu.expectedProcess).integral_prod_left
    have h12 : ∫ p, (⟪fY p.1, δY p.1 p.2⟫_ℝ + ⟪fZ p.1, δZ p.1 p.2⟫_ℝ)
          ∂((timeMeasure T).prod P) =
        ∫ p, ⟪fY p.1, δY p.1 p.2⟫_ℝ ∂((timeMeasure T).prod P) +
          ∫ p, ⟪fZ p.1, δZ p.1 p.2⟫_ℝ ∂((timeMeasure T).prod P) :=
      integral_add iFY iFZ
    have h123 : ∫ p, (⟪fY p.1, δY p.1 p.2⟫_ℝ + ⟪fZ p.1, δZ p.1 p.2⟫_ℝ +
          ⟪fu p.1, δu p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P) =
        ∫ p, (⟪fY p.1, δY p.1 p.2⟫_ℝ + ⟪fZ p.1, δZ p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P) +
          ∫ p, ⟪fu p.1, δu p.1 p.2⟫_ℝ ∂((timeMeasure T).prod P) :=
      integral_add (iFY.add iFZ) iFu
    have hsumJ12 : ∫ t, (⟪fY t, expectedProcess P δY t⟫_ℝ + ⟪fZ t, expectedProcess P δZ t⟫_ℝ)
          ∂(timeMeasure T) =
        ∫ t, ⟪fY t, expectedProcess P δY t⟫_ℝ ∂(timeMeasure T) +
          ∫ t, ⟪fZ t, expectedProcess P δZ t⟫_ℝ ∂(timeMeasure T) :=
      integral_add jY jZ
    have hsumJ123 : ∫ t, (⟪fY t, expectedProcess P δY t⟫_ℝ + ⟪fZ t, expectedProcess P δZ t⟫_ℝ +
          ⟪fu t, expectedProcess P δu t⟫_ℝ) ∂(timeMeasure T) =
        ∫ t, (⟪fY t, expectedProcess P δY t⟫_ℝ + ⟪fZ t, expectedProcess P δZ t⟫_ℝ)
            ∂(timeMeasure T) +
          ∫ t, ⟪fu t, expectedProcess P δu t⟫_ℝ ∂(timeMeasure T) :=
      integral_add (jY.add jZ) ju
    rw [h123, h12, integral_inner_det_time hfY hδY, integral_inner_det_time hfZ hδZ,
      integral_inner_det_time hfu hδu, ← hsumJ12, ← hsumJ123]
    refine integral_congr_ae ?_
    filter_upwards [ae_timeMeasure_of_ae_Icc hw.ae_isSymm_QHat,
      ae_timeMeasure_of_ae_Icc hw.ae_isSymm_R11Hat,
      ae_timeMeasure_of_ae_Icc hw.ae_isSymm_R22Hat] with t hQt hR11t hR22t
    simp only [fY, fZ, fu, inner_add_left, runningBilinForm_def,
      inner_matVecMul_left (w.S1Hat (t : ℝ))ᵀ, inner_matVecMul_left (w.S2Hat (t : ℝ))ᵀ,
      inner_matVecMul_left (w.R12Hat (t : ℝ))ᵀ, Matrix.transpose_transpose,
      inner_matVecMul_symm hQt, inner_matVecMul_symm hR11t, inner_matVecMul_symm hR22t,
      real_inner_comm (matVecMul (w.QHat (t : ℝ)) (expectedProcess P Y t)),
      real_inner_comm (matVecMul (w.S1Hat (t : ℝ)) (expectedProcess P Z t)),
      real_inner_comm (matVecMul (w.S2Hat (t : ℝ)) (expectedProcess P u t)),
      real_inner_comm (matVecMul (w.R11Hat (t : ℝ)) (expectedProcess P Z t)),
      real_inner_comm (matVecMul (w.R12Hat (t : ℝ)) (expectedProcess P u t)),
      real_inner_comm (matVecMul (w.R22Hat (t : ℝ)) (expectedProcess P u t)),
      real_inner_comm (matVecMul (w.S1Hat (t : ℝ)) (expectedProcess P δZ t)),
      real_inner_comm (matVecMul (w.S2Hat (t : ℝ)) (expectedProcess P δu t)),
      real_inner_comm (matVecMul (w.R12Hat (t : ℝ)) (expectedProcess P δu t))]
    ring
  have iHat : Integrable (fun p : ℝ≥0 × Ω ↦ ⟪fY p.1, δY p.1 p.2⟫_ℝ +
      ⟪fZ p.1, δZ p.1 p.2⟫_ℝ + ⟪fu p.1, δu p.1 p.2⟫_ℝ) ((timeMeasure T).prod P) :=
    (iFY.add iFZ).add iFu
  have hsplit1 : ∫ p, (runningBilinForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ))
        (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ)) (δY p.1 p.2) (δZ p.1 p.2)
        (δu p.1 p.2) (Y p.1 p.2) (Z p.1 p.2) (u p.1 p.2) +
      (⟪fY p.1, δY p.1 p.2⟫_ℝ + ⟪fZ p.1, δZ p.1 p.2⟫_ℝ + ⟪fu p.1, δu p.1 p.2⟫_ℝ) +
      (⟪nh.q p.1 p.2, δY p.1 p.2⟫_ℝ + ⟪nh.rho1 p.1 p.2, δZ p.1 p.2⟫_ℝ +
        ⟪nh.rho2 p.1 p.2, δu p.1 p.2⟫_ℝ)) ∂((timeMeasure T).prod P) =
      ∫ p, (runningBilinForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ))
          (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ)) (δY p.1 p.2) (δZ p.1 p.2)
          (δu p.1 p.2) (Y p.1 p.2) (Z p.1 p.2) (u p.1 p.2) +
        (⟪fY p.1, δY p.1 p.2⟫_ℝ + ⟪fZ p.1, δZ p.1 p.2⟫_ℝ + ⟪fu p.1, δu p.1 p.2⟫_ℝ))
          ∂((timeMeasure T).prod P) +
        ∫ p, (⟪nh.q p.1 p.2, δY p.1 p.2⟫_ℝ + ⟪nh.rho1 p.1 p.2, δZ p.1 p.2⟫_ℝ +
          ⟪nh.rho2 p.1 p.2, δu p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P) :=
    integral_add (hB_int.add iHat) hL_int
  have hsplit2 : ∫ p, (runningBilinForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ))
        (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ)) (δY p.1 p.2) (δZ p.1 p.2)
        (δu p.1 p.2) (Y p.1 p.2) (Z p.1 p.2) (u p.1 p.2) +
      (⟪fY p.1, δY p.1 p.2⟫_ℝ + ⟪fZ p.1, δZ p.1 p.2⟫_ℝ + ⟪fu p.1, δu p.1 p.2⟫_ℝ))
        ∂((timeMeasure T).prod P) =
      ∫ p, runningBilinForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ)) (w.R11 (p.1 : ℝ))
        (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ)) (δY p.1 p.2) (δZ p.1 p.2) (δu p.1 p.2)
        (Y p.1 p.2) (Z p.1 p.2) (u p.1 p.2) ∂((timeMeasure T).prod P) +
      ∫ p, (⟪fY p.1, δY p.1 p.2⟫_ℝ + ⟪fZ p.1, δZ p.1 p.2⟫_ℝ + ⟪fu p.1, δu p.1 p.2⟫_ℝ)
        ∂((timeMeasure T).prod P) :=
    integral_add hB_int iHat
  rw [integral_congr_ae hLHS_exp, hsplit1, hsplit2, hHat_split]

private lemma adjoint_state_product_integral [IsProbabilityMeasure P] {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} {nh : NonhomogTerms Ω n m}
    (hc : IsBoundedCoeffs T c) (hnh : IsAssumptionA2 ℱ P T w nh)
    {uStar u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {XStar YStar ZStar δY δZ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_prog : MemProgressiveL2 ℱ P T XStar) (hY_prog : MemProgressiveL2 ℱ P T YStar)
    (hZ_prog : MemProgressiveL2 ℱ P T ZStar) (huStar : MemProgressiveL2 ℱ P T uStar)
    (hδY_prog : MemProgressiveL2 ℱ P T δY) (hδZ_prog : MemProgressiveL2 ℱ P T δZ)
    (hu : MemProgressiveL2 ℱ P T u) :
    ∫ p, (⟪XStar p.1 p.2, meanFieldBSDEDrift P c.A c.AHat c.C c.CHat
        (stateBSDEInhomog P c 0 u) δY δZ p.1 p.2⟫_ℝ +
      ⟪meanFieldSDEDrift P (fun t ↦ -(c.A t)ᵀ) (fun t ↦ -(c.AHat t)ᵀ)
        (adjointInhomogDrift P w nh YStar ZStar uStar) XStar p.1 p.2, δY p.1 p.2⟫_ℝ +
      ⟪meanFieldSDEDiff P (fun t ↦ -(c.C t)ᵀ) (fun t ↦ -(c.CHat t)ᵀ)
        (adjointInhomogDiff P w nh YStar ZStar uStar) XStar p.1 p.2, δZ p.1 p.2⟫_ℝ)
      ∂((timeMeasure T).prod P) =
    ∫ p, ⟪matVecMul (c.B (p.1 : ℝ))ᵀ (XStar p.1 p.2) +
        matVecMul (c.BHat (p.1 : ℝ))ᵀ (expectedProcess P XStar p.1), u p.1 p.2⟫_ℝ
        ∂((timeMeasure T).prod P) -
      ∫ p, (⟪-adjointInhomogDrift P w nh YStar ZStar uStar p.1 p.2, δY p.1 p.2⟫_ℝ +
        ⟪-adjointInhomogDiff P w nh YStar ZStar uStar p.1 p.2, δZ p.1 p.2⟫_ℝ)
        ∂((timeMeasure T).prod P) := by
  have idr := memProgressiveL2_adjointInhomogDrift hnh hY_prog hZ_prog huStar
  have idf := memProgressiveL2_adjointInhomogDiff hnh hY_prog hZ_prog huStar
  have iB := integrable_inner_prod (hX_prog.matVecMul hc.2.2.1.transpose) hu
  have iBH := integrable_inner_prod (hX_prog.expectedProcess.matVecMul hc.2.2.2.1.transpose) hu
  have iXA := integrable_inner_prod hX_prog (hδY_prog.expectedProcess.matVecMul hc.2.1)
  have iAX := integrable_inner_prod (hX_prog.expectedProcess.matVecMul hc.2.1.transpose) hδY_prog
  have iXC := integrable_inner_prod hX_prog (hδZ_prog.expectedProcess.matVecMul hc.2.2.2.2.2)
  have iCX :=
    integrable_inner_prod (hX_prog.expectedProcess.matVecMul hc.2.2.2.2.2.transpose) hδZ_prog
  have iAd : Integrable (fun p : ℝ≥0 × Ω ↦
      ⟪-adjointInhomogDrift P w nh YStar ZStar uStar p.1 p.2, δY p.1 p.2⟫_ℝ)
      ((timeMeasure T).prod P) := integrable_inner_prod idr.neg hδY_prog
  have iDf : Integrable (fun p : ℝ≥0 × Ω ↦
      ⟪-adjointInhomogDiff P w nh YStar ZStar uStar p.1 p.2, δZ p.1 p.2⟫_ℝ)
      ((timeMeasure T).prod P) := integrable_inner_prod idf.neg hδZ_prog
  have iXB := integrable_inner_prod hX_prog (hu.expectedProcess.matVecMul hc.2.2.2.1)
  have hpt : ∀ p : ℝ≥0 × Ω,
      ⟪XStar p.1 p.2, meanFieldBSDEDrift P c.A c.AHat c.C c.CHat
          (stateBSDEInhomog P c 0 u) δY δZ p.1 p.2⟫_ℝ +
        ⟪meanFieldSDEDrift P (fun t ↦ -(c.A t)ᵀ) (fun t ↦ -(c.AHat t)ᵀ)
          (adjointInhomogDrift P w nh YStar ZStar uStar) XStar p.1 p.2, δY p.1 p.2⟫_ℝ +
        ⟪meanFieldSDEDiff P (fun t ↦ -(c.C t)ᵀ) (fun t ↦ -(c.CHat t)ᵀ)
          (adjointInhomogDiff P w nh YStar ZStar uStar) XStar p.1 p.2, δZ p.1 p.2⟫_ℝ =
      (⟪matVecMul (c.B (p.1 : ℝ))ᵀ (XStar p.1 p.2), u p.1 p.2⟫_ℝ +
        ⟪XStar p.1 p.2, matVecMul (c.BHat (p.1 : ℝ)) (expectedProcess P u p.1)⟫_ℝ) +
      (⟪XStar p.1 p.2, matVecMul (c.AHat (p.1 : ℝ)) (expectedProcess P δY p.1)⟫_ℝ -
        ⟪matVecMul (c.AHat (p.1 : ℝ))ᵀ (expectedProcess P XStar p.1), δY p.1 p.2⟫_ℝ) +
      (⟪XStar p.1 p.2, matVecMul (c.CHat (p.1 : ℝ)) (expectedProcess P δZ p.1)⟫_ℝ -
        ⟪matVecMul (c.CHat (p.1 : ℝ))ᵀ (expectedProcess P XStar p.1), δZ p.1 p.2⟫_ℝ) -
      (⟪-adjointInhomogDrift P w nh YStar ZStar uStar p.1 p.2, δY p.1 p.2⟫_ℝ +
        ⟪-adjointInhomogDiff P w nh YStar ZStar uStar p.1 p.2, δZ p.1 p.2⟫_ℝ) := fun p ↦ by
    simp only [meanFieldBSDEDrift_apply, stateBSDEInhomog_apply, meanFieldSDEDrift_apply,
      meanFieldSDEDiff_apply, Pi.zero_apply, add_zero, neg_matVecMul,
      inner_add_right, inner_add_left, inner_neg_left, inner_matVecMul_right (c.A (p.1 : ℝ)),
      inner_matVecMul_right (c.B (p.1 : ℝ)), inner_matVecMul_right (c.C (p.1 : ℝ))]
    ring
  simp_rw [hpt]
  have i1 : Integrable (fun p : ℝ≥0 × Ω ↦
      ⟪matVecMul (c.B (p.1 : ℝ))ᵀ (XStar p.1 p.2), u p.1 p.2⟫_ℝ +
        ⟪XStar p.1 p.2, matVecMul (c.BHat (p.1 : ℝ)) (expectedProcess P u p.1)⟫_ℝ)
      ((timeMeasure T).prod P) := iB.add iXB
  have i2 : Integrable (fun p : ℝ≥0 × Ω ↦
      ⟪XStar p.1 p.2, matVecMul (c.AHat (p.1 : ℝ)) (expectedProcess P δY p.1)⟫_ℝ -
        ⟪matVecMul (c.AHat (p.1 : ℝ))ᵀ (expectedProcess P XStar p.1), δY p.1 p.2⟫_ℝ)
      ((timeMeasure T).prod P) := iXA.sub iAX
  have i3 : Integrable (fun p : ℝ≥0 × Ω ↦
      ⟪XStar p.1 p.2, matVecMul (c.CHat (p.1 : ℝ)) (expectedProcess P δZ p.1)⟫_ℝ -
        ⟪matVecMul (c.CHat (p.1 : ℝ))ᵀ (expectedProcess P XStar p.1), δZ p.1 p.2⟫_ℝ)
      ((timeMeasure T).prod P) := iXC.sub iCX
  have i12 : Integrable (fun p : ℝ≥0 × Ω ↦
      (⟪matVecMul (c.B (p.1 : ℝ))ᵀ (XStar p.1 p.2), u p.1 p.2⟫_ℝ +
        ⟪XStar p.1 p.2, matVecMul (c.BHat (p.1 : ℝ)) (expectedProcess P u p.1)⟫_ℝ) +
      (⟪XStar p.1 p.2, matVecMul (c.AHat (p.1 : ℝ)) (expectedProcess P δY p.1)⟫_ℝ -
        ⟪matVecMul (c.AHat (p.1 : ℝ))ᵀ (expectedProcess P XStar p.1), δY p.1 p.2⟫_ℝ))
      ((timeMeasure T).prod P) := i1.add i2
  have i123 : Integrable (fun p : ℝ≥0 × Ω ↦
      (⟪matVecMul (c.B (p.1 : ℝ))ᵀ (XStar p.1 p.2), u p.1 p.2⟫_ℝ +
        ⟪XStar p.1 p.2, matVecMul (c.BHat (p.1 : ℝ)) (expectedProcess P u p.1)⟫_ℝ) +
      (⟪XStar p.1 p.2, matVecMul (c.AHat (p.1 : ℝ)) (expectedProcess P δY p.1)⟫_ℝ -
        ⟪matVecMul (c.AHat (p.1 : ℝ))ᵀ (expectedProcess P XStar p.1), δY p.1 p.2⟫_ℝ) +
      (⟪XStar p.1 p.2, matVecMul (c.CHat (p.1 : ℝ)) (expectedProcess P δZ p.1)⟫_ℝ -
        ⟪matVecMul (c.CHat (p.1 : ℝ))ᵀ (expectedProcess P XStar p.1), δZ p.1 p.2⟫_ℝ))
      ((timeMeasure T).prod P) := i12.add i3
  have i4 : Integrable (fun p : ℝ≥0 × Ω ↦
      ⟪-adjointInhomogDrift P w nh YStar ZStar uStar p.1 p.2, δY p.1 p.2⟫_ℝ +
        ⟪-adjointInhomogDiff P w nh YStar ZStar uStar p.1 p.2, δZ p.1 p.2⟫_ℝ)
      ((timeMeasure T).prod P) := iAd.add iDf
  have hs := integral_sub i123 i4
  have ha3 := integral_add i12 i3
  have ha2 := integral_add i1 i2
  have hsA := integral_sub iXA iAX
  have hsC := integral_sub iXC iCX
  have haB := integral_add iB iXB
  have haBH := integral_add iB iBH
  rw [hs, ha3, ha2, hsA, integral_inner_matVecMul_expectedProcess hc.2.1 hX_prog hδY_prog,
    sub_self, add_zero, hsC,
    integral_inner_matVecMul_expectedProcess hc.2.2.2.2.2 hX_prog hδZ_prog, sub_self, add_zero,
    haB, integral_inner_matVecMul_expectedProcess hc.2.2.2.1 hX_prog hu, ← haBH]
  congr 1; refine integral_congr_ae (.of_forall fun p ↦ ?_); exact (inner_add_left _ _ _).symm

private def stationarityTail (P : Measure Ω) (w : MeanFieldWeights n m) (nh : NonhomogTerms Ω n m)
    (YStar ZStar : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (uStar : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (t : ℝ≥0) (ω : Ω) :
    EuclideanSpace ℝ (Fin m) :=
  matVecMul (w.S2 (t : ℝ))ᵀ (YStar t ω) +
    matVecMul (w.S2Hat (t : ℝ))ᵀ (expectedProcess P YStar t) +
    matVecMul (w.R12 (t : ℝ))ᵀ (ZStar t ω) +
    matVecMul (w.R12Hat (t : ℝ))ᵀ (expectedProcess P ZStar t) +
    matVecMul (w.R22 (t : ℝ)) (uStar t ω) +
    matVecMul (w.R22Hat (t : ℝ)) (expectedProcess P uStar t) + nh.rho2 t ω

private lemma memProgressiveL2_stationarityTail [IsProbabilityMeasure P] {T : ℝ≥0}
    {w : MeanFieldWeights n m} {nh : NonhomogTerms Ω n m} (hnh : IsAssumptionA2 ℱ P T w nh)
    {YStar ZStar : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {uStar : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hY : MemProgressiveL2 ℱ P T YStar)
    (hZ : MemProgressiveL2 ℱ P T ZStar) (hu : MemProgressiveL2 ℱ P T uStar) :
    MemProgressiveL2 ℱ P T (stationarityTail P w nh YStar ZStar uStar) :=
  have hw := hnh.1
  ((((((hY.matVecMul hw.memDetLinfty_S2.transpose).add
    (hY.expectedProcess.matVecMul hw.memDetLinfty_S2Hat.transpose)).add
    (hZ.matVecMul hw.memDetLinfty_R12.transpose)).add
    (hZ.expectedProcess.matVecMul hw.memDetLinfty_R12Hat.transpose)).add
    (hu.matVecMul hw.memDetLinfty_R22)).add
    (hu.expectedProcess.matVecMul hw.memDetLinfty_R22Hat)).add hnh.2.2.2.2

private lemma adjoint_terminal_boundary_eq (hSW : IsStandardWienerFiltration ℱ W P)
    {T : ℝ≥0} {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} {nh : NonhomogTerms Ω n m}
    {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ζ : Ω → EuclideanSpace ℝ (Fin n)}
    {uStar u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {XStar YStar ZStar δY δZ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hc : IsBoundedCoeffs T c) (hnh : IsAssumptionA2 ℱ P T w nh)
    (hY : IsStateBSDESol hSW.isFilteredPreBrownian T c f ζ uStar YStar ZStar)
    (hX : IsAdjointSDESol hSW.isFilteredPreBrownian T c w nh YStar ZStar uStar XStar)
    (hδS : IsStateBSDESol hSW.isFilteredPreBrownian T c 0 0 u δY δZ)
    (huStar : MemProgressiveL2 ℱ P T uStar) (hu : MemProgressiveL2 ℱ P T u) :
    ∫ p, ⟪matVecMul (c.B (p.1 : ℝ))ᵀ (XStar p.1 p.2) +
        matVecMul (c.BHat (p.1 : ℝ))ᵀ (expectedProcess P XStar p.1), u p.1 p.2⟫_ℝ
        ∂((timeMeasure T).prod P) =
      (∫ ω, ⟪matVecMul w.G (δY 0 ω), YStar 0 ω⟫_ℝ ∂P +
          ⟪matVecMul w.GHat (expectedProcess P δY 0), expectedProcess P YStar 0⟫_ℝ +
          ∫ ω, ⟪nh.g ω, δY 0 ω⟫_ℝ ∂P) +
        ∫ p, (⟪-adjointInhomogDrift P w nh YStar ZStar uStar p.1 p.2, δY p.1 p.2⟫_ℝ +
          ⟪-adjointInhomogDiff P w nh YStar ZStar uStar p.1 p.2, δZ p.1 p.2⟫_ℝ)
          ∂((timeMeasure T).prod P) := by
  have := hSW.isProbabilityMeasure
  obtain ⟨δY₀, hδ_ito⟩ := hδS.2.2.2
  have hIto := hX.2.integral_inner_eq hSW.ae_continuous hδ_ito le_rfl
  have hT0 : ∫ ω, ⟪XStar T ω, δY T ω⟫_ℝ ∂P = 0 := by
    have hae : (fun ω ↦ ⟪XStar T ω, δY T ω⟫_ℝ) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
      hδS.2.2.1.mono fun ω hω ↦ by simp only [hω, Pi.zero_apply, inner_zero_right]
    rw [integral_congr_ae hae, integral_zero]
  have h0_eq : ∫ ω, ⟪adjointInit P w nh YStar ω, δY₀ ω⟫_ℝ ∂P =
      -(∫ ω, ⟪matVecMul w.G (δY 0 ω), YStar 0 ω⟫_ℝ ∂P +
        ⟪matVecMul w.GHat (expectedProcess P δY 0), expectedProcess P YStar 0⟫_ℝ +
        ∫ ω, ⟪nh.g ω, δY 0 ω⟫_ℝ ∂P) := by
    have hδ0 : δY₀ =ᵐ[P] δY 0 := (hδ_ito.zero_ae_eq hSW.ae_continuous).symm
    have hY0 := hY.1.memAtTimeL2 zero_le; have hδY0 := hδS.1.memAtTimeL2 zero_le
    have iG : Integrable (fun ω ↦ ⟪matVecMul w.G (δY 0 ω), YStar 0 ω⟫_ℝ) P :=
      (hδY0.matVecMul w.G).2.integrable_inner (𝕜 := ℝ) hY0.2
    have iGH : Integrable (fun ω ↦ ⟪matVecMul w.GHat (expectedProcess P YStar 0), δY 0 ω⟫_ℝ) P :=
      (memLp_const _).integrable_inner (𝕜 := ℝ) hδY0.2
    have ig : Integrable (fun ω ↦ ⟪nh.g ω, δY 0 ω⟫_ℝ) P :=
      hnh.2.1.2.integrable_inner (𝕜 := ℝ) hδY0.2
    have iGGH : Integrable (fun ω ↦ ⟪matVecMul w.G (δY 0 ω), YStar 0 ω⟫_ℝ +
        ⟪matVecMul w.GHat (expectedProcess P YStar 0), δY 0 ω⟫_ℝ) P := iG.add iGH
    have hae : (fun ω ↦ ⟪adjointInit P w nh YStar ω, δY₀ ω⟫_ℝ) =ᵐ[P]
        fun ω ↦ -(⟪matVecMul w.G (δY 0 ω), YStar 0 ω⟫_ℝ +
          ⟪matVecMul w.GHat (expectedProcess P YStar 0), δY 0 ω⟫_ℝ +
          ⟪nh.g ω, δY 0 ω⟫_ℝ) := hδ0.mono fun ω hω ↦ by
      dsimp only
      rw [hω, adjointInit_apply, inner_neg_left, inner_add_left, inner_add_left,
        inner_matVecMul_symm hnh.1.isSymm_G, real_inner_comm (YStar 0 ω) (matVecMul w.G (δY 0 ω))]
    have hsum : ∫ ω, (⟪matVecMul w.G (δY 0 ω), YStar 0 ω⟫_ℝ +
          ⟪matVecMul w.GHat (expectedProcess P YStar 0), δY 0 ω⟫_ℝ + ⟪nh.g ω, δY 0 ω⟫_ℝ) ∂P =
        ∫ ω, ⟪matVecMul w.G (δY 0 ω), YStar 0 ω⟫_ℝ ∂P +
          ∫ ω, ⟪matVecMul w.GHat (expectedProcess P YStar 0), δY 0 ω⟫_ℝ ∂P +
          ∫ ω, ⟪nh.g ω, δY 0 ω⟫_ℝ ∂P := by
      rw [integral_add iGGH ig, integral_add iG iGH]
    rw [integral_congr_ae hae, integral_neg, hsum, integral_inner_expected_eq _ hδY0.2,
      ← expectedProcess_apply P δY 0, inner_matVecMul_symm hnh.1.isSymm_GHat,
      real_inner_comm (expectedProcess P YStar 0)]
  have hprod_id := adjoint_state_product_integral hc hnh hX.1.memProgressiveL2
    hY.1.memProgressiveL2 hY.2.1 huStar hδS.1.memProgressiveL2 hδS.2.1 hu
  change ∫ ω, ⟪XStar T ω, δY T ω⟫_ℝ ∂P = _ at hIto
  rw [hT0, h0_eq, hprod_id] at hIto
  exact eq_add_of_sub_eq (neg_add_eq_zero.mp hIto.symm).symm

private lemma stationarity_head_add_tail [IsProbabilityMeasure P] {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} {nh : NonhomogTerms Ω n m}
    (hc : IsBoundedCoeffs T c) (hnh : IsAssumptionA2 ℱ P T w nh)
    {uStar u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {XStar YStar ZStar : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_prog : MemProgressiveL2 ℱ P T XStar) (hY_prog : MemProgressiveL2 ℱ P T YStar)
    (hZ_prog : MemProgressiveL2 ℱ P T ZStar) (huStar : MemProgressiveL2 ℱ P T uStar)
    (hu : MemProgressiveL2 ℱ P T u) :
    ∫ p, ⟪matVecMul (c.B (p.1 : ℝ))ᵀ (XStar p.1 p.2) +
        matVecMul (c.BHat (p.1 : ℝ))ᵀ (expectedProcess P XStar p.1), u p.1 p.2⟫_ℝ
        ∂((timeMeasure T).prod P) +
      ∫ p, ⟪stationarityTail P w nh YStar ZStar uStar p.1 p.2, u p.1 p.2⟫_ℝ
        ∂((timeMeasure T).prod P) =
    ∫ p, ⟪stationarityExpr P c w nh XStar YStar ZStar uStar p.1 p.2, u p.1 p.2⟫_ℝ
      ∂((timeMeasure T).prod P) := by
  have iHead : Integrable (fun p : ℝ≥0 × Ω ↦ ⟪matVecMul (c.B (p.1 : ℝ))ᵀ (XStar p.1 p.2) +
      matVecMul (c.BHat (p.1 : ℝ))ᵀ (expectedProcess P XStar p.1), u p.1 p.2⟫_ℝ)
      ((timeMeasure T).prod P) :=
    integrable_inner_prod ((hX_prog.matVecMul hc.2.2.1.transpose).add
      (hX_prog.expectedProcess.matVecMul hc.2.2.2.1.transpose)) hu
  have iTail :=
    integrable_inner_prod (memProgressiveL2_stationarityTail hnh hY_prog hZ_prog huStar) hu
  have had := integral_add iHead iTail
  rw [← had]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [stationarityExpr_apply, stationarityTail, ← inner_add_left]
  congr 1; abel

private lemma stationarity_tail_swap [IsProbabilityMeasure P] {T : ℝ≥0}
    {w : MeanFieldWeights n m} {nh : NonhomogTerms Ω n m} (hnh : IsAssumptionA2 ℱ P T w nh)
    {uStar u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {YStar ZStar δY δZ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hY_prog : MemProgressiveL2 ℱ P T YStar) (hZ_prog : MemProgressiveL2 ℱ P T ZStar)
    (huStar : MemProgressiveL2 ℱ P T uStar) (hδY_prog : MemProgressiveL2 ℱ P T δY)
    (hδZ_prog : MemProgressiveL2 ℱ P T δZ) (hu : MemProgressiveL2 ℱ P T u) :
    ∫ p, (⟪-adjointInhomogDrift P w nh YStar ZStar uStar p.1 p.2, δY p.1 p.2⟫_ℝ +
        ⟪-adjointInhomogDiff P w nh YStar ZStar uStar p.1 p.2, δZ p.1 p.2⟫_ℝ)
        ∂((timeMeasure T).prod P) +
      ∫ p, ⟪stationarityTail P w nh YStar ZStar uStar p.1 p.2, u p.1 p.2⟫_ℝ
        ∂((timeMeasure T).prod P) =
    ∫ p, runningBilinForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ))
        (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ)) (δY p.1 p.2) (δZ p.1 p.2)
        (u p.1 p.2) (YStar p.1 p.2) (ZStar p.1 p.2) (uStar p.1 p.2) ∂((timeMeasure T).prod P) +
      ∫ t, runningBilinForm (w.QHat (t : ℝ)) (w.S1Hat (t : ℝ)) (w.S2Hat (t : ℝ))
        (w.R11Hat (t : ℝ)) (w.R12Hat (t : ℝ)) (w.R22Hat (t : ℝ)) (expectedProcess P δY t)
        (expectedProcess P δZ t) (expectedProcess P u t) (expectedProcess P YStar t)
        (expectedProcess P ZStar t) (expectedProcess P uStar t) ∂(timeMeasure T) +
      ∫ p, (⟪nh.q p.1 p.2, δY p.1 p.2⟫_ℝ + ⟪nh.rho1 p.1 p.2, δZ p.1 p.2⟫_ℝ +
        ⟪nh.rho2 p.1 p.2, u p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P) := by
  have iAdj : Integrable (fun p : ℝ≥0 × Ω ↦
      ⟪-adjointInhomogDrift P w nh YStar ZStar uStar p.1 p.2, δY p.1 p.2⟫_ℝ +
        ⟪-adjointInhomogDiff P w nh YStar ZStar uStar p.1 p.2, δZ p.1 p.2⟫_ℝ)
      ((timeMeasure T).prod P) :=
    (integrable_inner_prod (memProgressiveL2_adjointInhomogDrift hnh hY_prog hZ_prog huStar).neg
      hδY_prog).add
    (integrable_inner_prod (memProgressiveL2_adjointInhomogDiff hnh hY_prog hZ_prog huStar).neg
      hδZ_prog)
  have iTail :=
    integrable_inner_prod (memProgressiveL2_stationarityTail hnh hY_prog hZ_prog huStar) hu
  have had := (integral_add iAdj iTail).symm
  exact had.trans
    (integral_runningBilin_adjoint_swap hnh hδY_prog hδZ_prog hu hY_prog hZ_prog huStar)

private lemma costFirstVariation_eq_integral_stationarity_aux
    (hSW : IsStandardWienerFiltration ℱ W P)
    {T : ℝ≥0} {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} {nh : NonhomogTerms Ω n m}
    {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ζ : Ω → EuclideanSpace ℝ (Fin n)}
    {uStar u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {XStar YStar ZStar δY δZ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hc : IsBoundedCoeffs T c) (hnh : IsAssumptionA2 ℱ P T w nh)
    (hY : IsStateBSDESol hSW.isFilteredPreBrownian T c f ζ uStar YStar ZStar)
    (hX : IsAdjointSDESol hSW.isFilteredPreBrownian T c w nh YStar ZStar uStar XStar)
    (hδS : IsStateBSDESol hSW.isFilteredPreBrownian T c 0 0 u δY δZ)
    (huStar : MemProgressiveL2 ℱ P T uStar) (hu : MemProgressiveL2 ℱ P T u) :
    costFirstVariation P T w nh δY δZ u YStar ZStar uStar =
      ∫ p, ⟪stationarityExpr P c w nh XStar YStar ZStar uStar p.1 p.2, u p.1 p.2⟫_ℝ
        ∂((timeMeasure T).prod P) := by
  have := hSW.isProbabilityMeasure
  have hX_prog := hX.1.memProgressiveL2; have hY_prog := hY.1.memProgressiveL2
  have hδY_prog := hδS.1.memProgressiveL2
  have hsum_rhs := stationarity_head_add_tail hc hnh hX_prog hY_prog hY.2.1 huStar hu
  have hswap' := stationarity_tail_swap hnh hY_prog hY.2.1 huStar hδY_prog hδS.2.1 hu
  have hHead_eq := adjoint_terminal_boundary_eq hSW hc hnh hY hX hδS huStar hu
  have halg : ∀ aG aL aB aBH aA aT : ℝ,
      aA + aT = aB + aBH + aL → aG + aL + aB + aBH = (aG + aA) + aT :=
    fun _ _ _ _ _ _ h ↦ by linarith
  rw [costFirstVariation_eq_explicit hnh (hY.1.memAtTimeL2 zero_le)
    (hδS.1.memAtTimeL2 zero_le) hY_prog hY.2.1 huStar hδY_prog hδS.2.1 hu]
  rw [← hsum_rhs, hHead_eq]
  exact halg _ _ _ _ _ _ hswap'

/-- First-variation duality identity (`lines 306–338` of `main.tex`): for `(Y*, Z*)` solving the
controlled state BSDE under `u*` and `X*` solving the adjoint SDE `\eqref{eq: Hamiltonian}`, the
first variation of `J(\zeta; \cdot)` along `u` equals the space-time inner product of
`stationarityExpr` with `u`. -/
theorem costFirstVariation_eq_integral_stationarity (hSW : IsStandardWienerFiltration ℱ W P)
    {T : ℝ≥0} {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} {nh : NonhomogTerms Ω n m}
    {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ζ : Ω → EuclideanSpace ℝ (Fin n)}
    {uStar u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {XStar YStar ZStar : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hc : IsBoundedCoeffs T c) (hnh : IsAssumptionA2 ℱ P T w nh)
    (hY : IsStateBSDESol hSW.isFilteredPreBrownian T c f ζ uStar YStar ZStar)
    (hX : IsAdjointSDESol hSW.isFilteredPreBrownian T c w nh YStar ZStar uStar XStar)
    (huStar : MemProgressiveL2 ℱ P T uStar) (hu : MemProgressiveL2 ℱ P T u) :
    costFirstVariation P T w nh (stateBSDEY hSW T c 0 0 u) (stateBSDEZ hSW T c 0 0 u) u YStar
        ZStar uStar =
      ∫ p, ⟪stationarityExpr P c w nh XStar YStar ZStar uStar p.1 p.2, u p.1 p.2⟫_ℝ
        ∂((timeMeasure T).prod P) := by
  have := hSW.isProbabilityMeasure
  exact costFirstVariation_eq_integral_stationarity_aux hSW hc hnh hY hX
    (isStateBSDESol_stateBSDE hSW ⟨hc, memProgressiveL2_zero ℱ P T⟩ (memAtTimeL2_zero ℱ P T) hu)
    huStar hu

/-- **Theorem 2.1 (`\label{necessary condition}`, `lines 269–341` of `main.tex`)**: under
Assumptions `A1`–`A2`, an admissible control `u*` is optimal for Problem `(BLQ)` if and only if
(i) `J_0(0; u) ≥ 0` for every admissible `u`, and (ii) the Hamiltonian mean-field FBSDE
`\eqref{eq: Hamiltonian}` admits a unique solution `(X*, Y*, Z*)` satisfying the stationarity
condition a.e. -/
theorem isOptimalControl_iff_hamiltonian (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {nh : NonhomogTerms Ω n m}
    {ζ : Ω → EuclideanSpace ℝ (Fin n)} {uStar : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hc : IsAssumptionA1 ℱ P T c f) (hnh : IsAssumptionA2 ℱ P T w nh)
    (hζ : MemAtTimeL2 ℱ P T ζ) (huStar : MemProgressiveL2 ℱ P T uStar) :
    IsOptimalControl hSW T c w f nh ζ uStar ↔
      (∀ u, MemProgressiveL2 ℱ P T u → 0 ≤ homogCostFunctional hSW T c w 0 u) ∧
      ∃ X Y Z, IsHamiltonianFBSDESol hSW.isFilteredPreBrownian T c w f nh ζ uStar X Y Z ∧
        (∀ X' Y' Z', IsHamiltonianFBSDESol hSW.isFilteredPreBrownian T c w f nh ζ uStar X' Y' Z' →
          (∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, Y' t ω = Y t ω) ∧
            Function.uncurry Z' =ᵐ[(timeMeasure T).prod P] Function.uncurry Z ∧
            (∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, X' t ω = X t ω)) ∧
        IsStationaryCondition P T c w nh X Y Z uStar := by
  have := hSW.isProbabilityMeasure
  obtain ⟨X₀, Y₀, Z₀, hH₀, huniq₀⟩ := existsUnique_isHamiltonianFBSDESol hSW hc hnh hζ huStar
  have hS_state := isStateBSDESol_stateBSDE hSW hc hζ huStar
  constructor
  · intro hopt
    refine ⟨fun u hu ↦ hopt.homogCostFunctional_nonneg hc hnh hζ hu,
      X₀, Y₀, Z₀, hH₀, huniq₀, ?_⟩
    rw [isStationaryCondition_def]
    let S := stationarityExpr P c w nh X₀ Y₀ Z₀ uStar
    have hS_prog : MemProgressiveL2 ℱ P T S :=
      memProgressiveL2_stationarityExpr hc.1 hnh hH₀.2.1.memProgressiveL2
        hH₀.1.1.memProgressiveL2 hH₀.1.2.1 huStar
    have hvar := hopt.costFirstVariation_eq_zero hc hnh hζ hS_prog
    have hY_Icc := hH₀.1.ae_eq_on_Icc hSW.ae_continuous hc.1 hS_state
    have hZ_prod := hH₀.1.ae_eq_prod hSW.ae_continuous hc.1 hS_state
    have hY0 : Y₀ 0 =ᵐ[P] stateBSDEY hSW T c f ζ uStar 0 :=
      hY_Icc.mono fun _ hω ↦ hω 0 ⟨le_rfl, zero_le⟩
    have hY_prod := ae_prod_eq_of_ae_eq_on_Icc hY_Icc
    have hdual := costFirstVariation_eq_integral_stationarity hSW hc.1 hnh hS_state
      (isAdjointSDESol_congr_state hc.1 hnh huStar (hS_state.1.memAtTimeL2 zero_le)
        hS_state.1.memProgressiveL2 hS_state.2.1 hY0 hY_prod hZ_prod hH₀.2)
      huStar hS_prog
    have hS_ae : Function.uncurry (stationarityExpr P c w nh X₀ (stateBSDEY hSW T c f ζ uStar)
        (stateBSDEZ hSW T c f ζ uStar) uStar) =ᵐ[(timeMeasure T).prod P] Function.uncurry S := by
      have heY := Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P) |>.ae
        (expectedProcess_congr_ae_prod hY_prod)
      have heZ := Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P) |>.ae
        (expectedProcess_congr_ae_prod hZ_prod)
      filter_upwards [hY_prod, hZ_prod, heY, heZ] with p hpY hpZ hpeY hpeZ
      simp only [Function.uncurry, S, stationarityExpr_apply] at hpY hpZ hpeY hpeZ ⊢
      rw [hpY, hpZ, hpeY, hpeZ]
    have hint0 : expectedTimeEnergy P T S = 0 := by
      rw [expectedTimeEnergy_apply]
      have hcongr : (fun p : ℝ≥0 × Ω ↦ ‖S p.1 p.2‖ ^ 2) =ᵐ[(timeMeasure T).prod P]
          fun p : ℝ≥0 × Ω ↦ ⟪stationarityExpr P c w nh X₀ (stateBSDEY hSW T c f ζ uStar)
            (stateBSDEZ hSW T c f ζ uStar) uStar p.1 p.2, S p.1 p.2⟫_ℝ :=
        hS_ae.mono fun p hp ↦ by
          dsimp only at hp ⊢
          simp only [Function.uncurry] at hp
          rw [hp, real_inner_self_eq_norm_sq]
      rw [integral_congr_ae hcongr, ← hdual, hvar]
    have hzero := ae_eq_of_expectedTimeEnergy_sub_le_zero hS_prog (memProgressiveL2_zero ℱ P T)
      (by simpa [sub_zero] using hint0.le)
    exact hzero.mono fun p hp ↦ by simpa [Function.uncurry, S] using hp
  · rintro ⟨hconv, X, Y, Z, hH, _, hstat⟩
    rw [isOptimalControl_iff]
    refine ⟨huStar, fun u hu ↦ ?_⟩
    have hv : MemProgressiveL2 ℱ P T (u - uStar) := hu.sub huStar
    have hadd := costFunctional_add_smul hSW hc hnh hζ huStar hv 1
    have hu_eq : uStar + (fun t ω ↦ (1 : ℝ) • (u - uStar) t ω) = u := by
      ext t ω i; simp [Pi.sub_apply]
    rw [hu_eq, one_mul, one_pow, one_mul] at hadd
    have hY_Icc := hH.1.ae_eq_on_Icc hSW.ae_continuous hc.1 hS_state
    have hZ_prod := hH.1.ae_eq_prod hSW.ae_continuous hc.1 hS_state
    have hY0 : Y 0 =ᵐ[P] stateBSDEY hSW T c f ζ uStar 0 :=
      hY_Icc.mono fun _ hω ↦ hω 0 ⟨le_rfl, zero_le⟩
    have hY_prod := ae_prod_eq_of_ae_eq_on_Icc hY_Icc
    have hdual := costFirstVariation_eq_integral_stationarity hSW hc.1 hnh hS_state
      (isAdjointSDESol_congr_state hc.1 hnh huStar (hS_state.1.memAtTimeL2 zero_le)
        hS_state.1.memProgressiveL2 hS_state.2.1 hY0 hY_prod hZ_prod hH.2)
      huStar hv
    have hstat0 : ∫ p, ⟪stationarityExpr P c w nh X (stateBSDEY hSW T c f ζ uStar)
        (stateBSDEZ hSW T c f ζ uStar) uStar p.1 p.2, (u - uStar) p.1 p.2⟫_ℝ
        ∂((timeMeasure T).prod P) = 0 := by
      have heY := Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P) |>.ae
        (expectedProcess_congr_ae_prod hY_prod)
      have heZ := Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P) |>.ae
        (expectedProcess_congr_ae_prod hZ_prod)
      have hae : (fun p : ℝ≥0 × Ω ↦ ⟪stationarityExpr P c w nh X (stateBSDEY hSW T c f ζ uStar)
            (stateBSDEZ hSW T c f ζ uStar) uStar p.1 p.2, (u - uStar) p.1 p.2⟫_ℝ)
            =ᵐ[(timeMeasure T).prod P] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hstat, hY_prod, hZ_prod, heY, heZ] with p hpS hpY hpZ hpeY hpeZ
        simp only [Function.uncurry, stationarityExpr_apply, Pi.zero_apply]
          at hpS hpY hpZ hpeY hpeZ ⊢
        rw [← hpY, ← hpZ, ← hpeY, ← hpeZ, hpS, inner_zero_left]
      rw [integral_congr_ae hae, integral_zero]
    linarith [hconv (u - uStar) hv]

/-- Ergonomic corollary of Theorem 2.1: any Hamiltonian solution `(X, Y, Z)` for an admissible
control `u*` satisfying `IsStationaryCondition` together with `J_0(0; u) ≥ 0` certifies optimality
of `u*`. -/
theorem isOptimalControl_of_hamiltonian_stationary (hSW : IsStandardWienerFiltration ℱ W P)
    {T : ℝ≥0} {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {nh : NonhomogTerms Ω n m}
    {ζ : Ω → EuclideanSpace ℝ (Fin n)} {uStar : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {X Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hc : IsAssumptionA1 ℱ P T c f) (hnh : IsAssumptionA2 ℱ P T w nh)
    (hζ : MemAtTimeL2 ℱ P T ζ) (huStar : MemProgressiveL2 ℱ P T uStar)
    (hconv : ∀ u, MemProgressiveL2 ℱ P T u → 0 ≤ homogCostFunctional hSW T c w 0 u)
    (hH : IsHamiltonianFBSDESol hSW.isFilteredPreBrownian T c w f nh ζ uStar X Y Z)
    (hstat : IsStationaryCondition P T c w nh X Y Z uStar) :
    IsOptimalControl hSW T c w f nh ζ uStar := by
  obtain ⟨X₀, Y₀, Z₀, hH₀, huniq₀⟩ := existsUnique_isHamiltonianFBSDESol hSW hc hnh hζ huStar
  have huniq : ∀ X' Y' Z', IsHamiltonianFBSDESol hSW.isFilteredPreBrownian T c w f nh ζ uStar
      X' Y' Z' → (∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, Y' t ω = Y t ω) ∧
        Function.uncurry Z' =ᵐ[(timeMeasure T).prod P] Function.uncurry Z ∧
        (∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, X' t ω = X t ω) := fun X' Y' Z' hH' ↦ by
    have h1 := huniq₀ X Y Z hH; have h2 := huniq₀ X' Y' Z' hH'
    exact ⟨h2.1.and h1.1 |>.mono fun ω ⟨a, b⟩ t ht ↦ (a t ht).trans (b t ht).symm,
      h2.2.1.trans h1.2.1.symm,
      h2.2.2.and h1.2.2 |>.mono fun ω ⟨a, b⟩ t ht ↦ (a t ht).trans (b t ht).symm⟩
  exact (isOptimalControl_iff_hamiltonian hSW hc hnh hζ huStar).mpr
    ⟨hconv, X, Y, Z, hH, huniq, hstat⟩

/-- **Unique optimal control under Assumption `A3`** (`line 372` of `main.tex`): if `u₁, u₂` are
both optimal controls for Problem `(BLQ)` under `A1`–`A3`, then `u₁ = u₂` a.e. -/
theorem ae_eq_of_isOptimalControl_of_isAssumptionA3 (hSW : IsStandardWienerFiltration ℱ W P)
    {T : ℝ≥0} {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {nh : NonhomogTerms Ω n m}
    {ζ : Ω → EuclideanSpace ℝ (Fin n)} {u₁ u₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hc : IsAssumptionA1 ℱ P T c f) (hnh : IsAssumptionA2 ℱ P T w nh)
    (ha3 : IsAssumptionA3 hSW T c w) (hζ : MemAtTimeL2 ℱ P T ζ)
    (h₁ : IsOptimalControl hSW T c w f nh ζ u₁)
    (h₂ : IsOptimalControl hSW T c w f nh ζ u₂) :
    Function.uncurry u₁ =ᵐ[(timeMeasure T).prod P] Function.uncurry u₂ := by
  have := hSW.isProbabilityMeasure
  obtain ⟨α, hα, hcoerc⟩ := ha3
  have h12 := costFunctional_add_smul hSW hc hnh hζ h₁.1 (h₂.1.sub h₁.1) 1
  have hu_eq : u₁ + (fun t ω ↦ (1 : ℝ) • (u₂ - u₁) t ω) = u₂ := by ext t ω i; simp [Pi.sub_apply]
  rw [hu_eq, one_mul, one_pow, one_mul] at h12
  have hvar := h₁.costFirstVariation_eq_zero hc hnh hζ (h₂.1.sub h₁.1)
  have hle : costFunctional hSW T c w f nh ζ u₂ ≤ costFunctional hSW T c w f nh ζ u₁ := h₂.2 u₁ h₁.1
  have hge : costFunctional hSW T c w f nh ζ u₁ ≤ costFunctional hSW T c w f nh ζ u₂ := h₁.2 u₂ h₂.1
  have hJ0 : homogCostFunctional hSW T c w 0 (u₂ - u₁) = 0 := by linarith
  have hen : expectedTimeEnergy P T (u₂ - u₁) ≤ 0 := by
    have := hcoerc (u₂ - u₁) (h₂.1.sub h₁.1); nlinarith
  exact (ae_eq_of_expectedTimeEnergy_sub_le_zero h₂.1 h₁.1 hen).symm

end Hamiltonian

end Papers.arxiv_2412_20650

end
