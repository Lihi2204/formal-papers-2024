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

public import Papers.arxiv_2412_20650.EquivCost
public import Papers.arxiv_2412_20650.LyapunovODE
public import Papers.arxiv_2412_20650.MatrixRiccati

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Problems `(BLQA)` and `(NC-BLQ)`, and Control-System Reduction

This module formalizes the auxiliary Lyapunov-shifted Problem `(BLQA)` (`\eqref{eq:equi1}`,
`lines 681–706`), the no-cross-term Problem `(NC-BLQ)` (`lines 573–628`), the invertible control
transformation `\eqref{linear trans1}`–`\eqref{linear trans2}`, the control-system equivalence
reduction (`\label{control system lemma}`, `lines 629–729`), and invariance of Assumption `A3` for
Wencan Wang and Huanjun Zhang, *Indefinite linear quadratic control of mean-field backward
stochastic differential equation* (`arXiv:2412.20650v1`).

## Main declarations

- **Lyapunov shift & Problem `(BLQA)` (`lines 608–621, 681–706`)**:
  `Papers.arxiv_2412_20650.phiLyapunov`, `Papers.arxiv_2412_20650.phiTildeLyapunov`,
  `Papers.arxiv_2412_20650.blqaWeights`, `Papers.arxiv_2412_20650.blqaNonhomog`,
  `Papers.arxiv_2412_20650.blqaCostFunctional`,
  `Papers.arxiv_2412_20650.costFunctional_eq_blqaCostFunctional`.
- **Problem `(NC-BLQ)` & control transformation (`lines 573–656, 707–729`)**:
  `Papers.arxiv_2412_20650.ncCoeffs`, `Papers.arxiv_2412_20650.ncWeights`,
  `Papers.arxiv_2412_20650.ncNonhomog`, `Papers.arxiv_2412_20650.ncCostFunctional`,
  `Papers.arxiv_2412_20650.isSimplifiedWeights_ncWeights`,
  `Papers.arxiv_2412_20650.isBoundedCoeffs_ncCoeffs`,
  `Papers.arxiv_2412_20650.isBoundedSymmWeights_ncWeights`,
  `Papers.arxiv_2412_20650.isAssumptionA1_nc`, `Papers.arxiv_2412_20650.isAssumptionA2_nc`,
  `Papers.arxiv_2412_20650.ncControlTransform`,
  `Papers.arxiv_2412_20650.ncControlInvTransform`,
  `Papers.arxiv_2412_20650.theorem_control_system_reduction`,
  `Papers.arxiv_2412_20650.isAssumptionA3_nc_iff`.

## Source correspondence

- `main.tex` (`arXiv:2412.20650v1`):
  - Section 3.2 (`lines 573–729`).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

/-! ### 3. Lyapunov Shift and Problem `(BLQA)` (`\eqref{eq:equi1}`, `lines 608–621, 681–706`) -/

section LyapunovAndBLQA

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Lyapunov solution $\Phi$ solving $\dot{\Phi} + \Phi A + A^\top \Phi + Q = 0$,
$\Phi(0) = -G$ (`lines 609–614` of `main.tex`). -/
def phiLyapunov (T : ℝ≥0) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) :
    ℝ → Matrix (Fin n) (Fin n) ℝ :=
  lyapunovSol T c.A w.Q w.G

/-- Definitional expansion of `phiLyapunov`. -/
theorem phiLyapunov_def (T : ℝ≥0) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) :
    phiLyapunov T c w = lyapunovSol T c.A w.Q w.G := by rfl

/-- Aggregate Lyapunov solution $\widetilde{\Phi}$ solving
$\dot{\widetilde{\Phi}} + \widetilde{\Phi}\widetilde{A} + \widetilde{A}^\top\widetilde{\Phi} +
\widetilde{Q} = 0$, $\widetilde{\Phi}(0) = -\widetilde{G}$ (`lines 616–621` of `main.tex`). -/
def phiTildeLyapunov (T : ℝ≥0) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) :
    ℝ → Matrix (Fin n) (Fin n) ℝ :=
  lyapunovSol T c.ATilde w.QTilde w.GTilde

/-- Definitional expansion of `phiTildeLyapunov`. -/
theorem phiTildeLyapunov_def (T : ℝ≥0) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) :
    phiTildeLyapunov T c w = lyapunovSol T c.ATilde w.QTilde w.GTilde := by rfl

/-- `phiLyapunov T c w` solves `IsLyapunovSol T c.A w.Q w.G`. -/
theorem isLyapunovSol_phiLyapunov {T : ℝ≥0} {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w) :
    IsLyapunovSol T c.A w.Q w.G (phiLyapunov T c w) :=
  isLyapunovSol_lyapunovSol hc.1 hw.memDetLinfty_Q hw.ae_isSymm_Q hw.isSymm_G

/-- `phiTildeLyapunov T c w` solves `IsLyapunovSol T c.ATilde w.QTilde w.GTilde`. -/
theorem isLyapunovSol_phiTildeLyapunov {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w) :
    IsLyapunovSol T c.ATilde w.QTilde w.GTilde (phiTildeLyapunov T c w) :=
  isLyapunovSol_lyapunovSol hc.memDetLinfty_ATilde hw.memDetLinfty_QTilde hw.ae_isSymm_QTilde
    hw.isSymm_GTilde

/-- `phiLyapunov` belongs to `MemDetLinfty T`. -/
theorem memDetLinfty_phiLyapunov (T : ℝ≥0) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) :
    MemDetLinfty T (phiLyapunov T c w) := memDetLinfty_lyapunovSol T c.A w.Q w.G

/-- `phiTildeLyapunov` belongs to `MemDetLinfty T`. -/
theorem memDetLinfty_phiTildeLyapunov (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) : MemDetLinfty T (phiTildeLyapunov T c w) :=
  memDetLinfty_lyapunovSol T c.ATilde w.QTilde w.GTilde

/-- Auxiliary weighting matrices for Problem `(BLQA)` (`lines 689–696` of `main.tex`). -/
def blqaWeights (T : ℝ≥0) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) :
    MeanFieldWeights n m :=
  let Φ := phiLyapunov T c w; let ΦT := phiTildeLyapunov T c w
  { G := 0, GHat := 0, Q := 0, QHat := 0,
    S1 := fun t ↦ w.S1 t + Φ t * c.C t
    S1Hat := fun t ↦ w.S1Hat t + ΦT t * c.CTilde t - Φ t * c.C t
    S2 := fun t ↦ w.S2 t + Φ t * c.B t
    S2Hat := fun t ↦ w.S2Hat t + ΦT t * c.BTilde t - Φ t * c.B t
    R11 := fun t ↦ w.R11 t + Φ t, R11Hat := w.R11Hat
    R12 := w.R12, R12Hat := w.R12Hat, R22 := w.R22, R22Hat := w.R22Hat }

/-- Definitional expansion of `blqaWeights`. -/
theorem blqaWeights_def (T : ℝ≥0) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) :
    blqaWeights T c w =
      ⟨0, 0, 0, 0, fun t ↦ w.S1 t + phiLyapunov T c w t * c.C t,
        fun t ↦ w.S1Hat t + phiTildeLyapunov T c w t * c.CTilde t - phiLyapunov T c w t * c.C t,
        fun t ↦ w.S2 t + phiLyapunov T c w t * c.B t,
        fun t ↦ w.S2Hat t + phiTildeLyapunov T c w t * c.BTilde t - phiLyapunov T c w t * c.B t,
        fun t ↦ w.R11 t + phiLyapunov T c w t, w.R11Hat, w.R12, w.R12Hat, w.R22, w.R22Hat⟩ := by
  rfl

@[simp] theorem blqaWeights_G (T : ℝ≥0) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) :
    (blqaWeights T c w).G = 0 := by rfl
@[simp] theorem blqaWeights_GTilde (T : ℝ≥0) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) :
    (blqaWeights T c w).GTilde = 0 := by
  ext i j; simp [blqaWeights_def]
@[simp] theorem blqaWeights_Q (T : ℝ≥0) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) :
    (blqaWeights T c w).Q = 0 := by rfl
@[simp] theorem blqaWeights_QTilde (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) : (blqaWeights T c w).QTilde = 0 := by
  ext t i j; simp [MeanFieldWeights.QTilde_apply, blqaWeights_def]
@[simp] theorem blqaWeights_S1 (T : ℝ≥0) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (t : ℝ) : (blqaWeights T c w).S1 t = w.S1 t + phiLyapunov T c w t * c.C t := by rfl
@[simp] theorem blqaWeights_S2 (T : ℝ≥0) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (t : ℝ) : (blqaWeights T c w).S2 t = w.S2 t + phiLyapunov T c w t * c.B t := by rfl
@[simp] theorem blqaWeights_R11 (T : ℝ≥0) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (t : ℝ) : (blqaWeights T c w).R11 t = w.R11 t + phiLyapunov T c w t := by rfl
@[simp] theorem blqaWeights_R12 (T : ℝ≥0) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) :
    (blqaWeights T c w).R12 = w.R12 := by rfl
@[simp] theorem blqaWeights_R12Tilde (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) : (blqaWeights T c w).R12Tilde = w.R12Tilde := by
  ext t i j; simp [MeanFieldWeights.R12Tilde_apply, blqaWeights_def]
@[simp] theorem blqaWeights_R22 (T : ℝ≥0) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) :
    (blqaWeights T c w).R22 = w.R22 := by rfl
@[simp] theorem blqaWeights_R22Tilde (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) : (blqaWeights T c w).R22Tilde = w.R22Tilde := by
  ext t i j; simp [MeanFieldWeights.R22Tilde_apply, blqaWeights_def]

/-- Nonhomogeneous terms for Problem `(BLQA)` (`line 697` of `main.tex`). -/
def blqaNonhomog (P : Measure Ω) (T : ℝ≥0) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (nh : NonhomogTerms Ω n m) :
    NonhomogTerms Ω n m :=
  equivNonhomog P f nh (phiLyapunov T c w) (phiTildeLyapunov T c w)

/-- Definitional expansion of `blqaNonhomog`. -/
theorem blqaNonhomog_def (P : Measure Ω) (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (nh : NonhomogTerms Ω n m) :
    blqaNonhomog P T c w f nh = equivNonhomog P f nh (phiLyapunov T c w) (phiTildeLyapunov T c w) :=
  by rfl

@[simp] theorem blqaNonhomog_g (P : Measure Ω) (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (nh : NonhomogTerms Ω n m) : (blqaNonhomog P T c w f nh).g = nh.g := by
  rw [blqaNonhomog_def, equivNonhomog_def]
@[simp] theorem blqaNonhomog_rho1 (P : Measure Ω) (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (nh : NonhomogTerms Ω n m) : (blqaNonhomog P T c w f nh).rho1 = nh.rho1 := by
  rw [blqaNonhomog_def, equivNonhomog_def]
@[simp] theorem blqaNonhomog_rho2 (P : Measure Ω) (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (nh : NonhomogTerms Ω n m) : (blqaNonhomog P T c w f nh).rho2 = nh.rho2 := by
  rw [blqaNonhomog_def, equivNonhomog_def]

/-- Auxiliary cost functional $\widehat{J}(\zeta; u)$ of Problem `(BLQA)` (`lines 687–705`). -/
def blqaCostFunctional (hSW : IsStandardWienerFiltration ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (nh : NonhomogTerms Ω n m) (ζ : Ω → EuclideanSpace ℝ (Fin n))
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) : ℝ :=
  costFunctional hSW T c (blqaWeights T c w) f (blqaNonhomog P T c w f nh) ζ u

/-- Definitional expansion of `blqaCostFunctional`. -/
theorem blqaCostFunctional_def (hSW : IsStandardWienerFiltration ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (nh : NonhomogTerms Ω n m) (ζ : Ω → EuclideanSpace ℝ (Fin n))
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) :
    blqaCostFunctional hSW T c w f nh ζ u =
      costFunctional hSW T c (blqaWeights T c w) f (blqaNonhomog P T c w f nh) ζ u := by rfl

private lemma blqaWeights_eq_equivWeights {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w) :
    let Φ := phiLyapunov T c w; let ΦT := phiTildeLyapunov T c w
    let Φ' := fun t ↦ -(Φ t * c.A t + (c.A t)ᵀ * Φ t + w.Q t)
    let ΦT' := fun t ↦ -(ΦT t * c.ATilde t + (c.ATilde t)ᵀ * ΦT t + w.QTilde t)
    blqaWeights T c w = equivWeights c w Φ Φ' ΦT ΦT' := by
  have hΦ := isLyapunovSol_phiLyapunov hc hw
  have hΦT := isLyapunovSol_phiTildeLyapunov hc hw
  dsimp only
  rw [blqaWeights_def, equivWeights_def]
  ext <;> simp [hΦ.2.2.1, hΦT.2.2.1, MeanFieldWeights.GTilde_def, MeanFieldWeights.QTilde_apply];
    abel

/-- `blqaWeights T c w` satisfies `IsBoundedSymmWeights T`. -/
theorem isBoundedSymmWeights_blqaWeights {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w) :
    IsBoundedSymmWeights T (blqaWeights T c w) := by
  have hΦ := isLyapunovSol_phiLyapunov hc hw; have hΦT := isLyapunovSol_phiTildeLyapunov hc hw
  have hΦm := memDetLinfty_phiLyapunov T c w; have hΦTm := memDetLinfty_phiTildeLyapunov T c w
  rw [blqaWeights_eq_equivWeights hc hw]
  exact isBoundedSymmWeights_equivWeights hc hw hΦ.1 hΦ.2.1
    (((hΦm.mul hc.1).add (hc.1.transpose.mul hΦm)).add hw.memDetLinfty_Q).neg hΦ.2.2.2 hΦT.1
    hΦT.2.1 (((hΦTm.mul hc.memDetLinfty_ATilde).add
      (hc.memDetLinfty_ATilde.transpose.mul hΦTm)).add hw.memDetLinfty_QTilde).neg hΦT.2.2.2

/-- `(blqaWeights, blqaNonhomog)` satisfies `IsAssumptionA2`. -/
theorem isAssumptionA2_blqa [IsProbabilityMeasure P] {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {nh : NonhomogTerms Ω n m} (hc : IsAssumptionA1 ℱ P T c f)
    (hnh : IsAssumptionA2 ℱ P T w nh) :
    IsAssumptionA2 ℱ P T (blqaWeights T c w) (blqaNonhomog P T c w f nh) := by
  have hΦ := isLyapunovSol_phiLyapunov hc.1 hnh.1
  have hΦT := isLyapunovSol_phiTildeLyapunov hc.1 hnh.1
  have hΦm := memDetLinfty_phiLyapunov T c w; have hΦTm := memDetLinfty_phiTildeLyapunov T c w
  rw [blqaWeights_eq_equivWeights hc.1 hnh.1, blqaNonhomog_def]
  exact isAssumptionA2_equiv hc hnh hΦ.1 hΦ.2.1
    (((hΦm.mul hc.1.1).add (hc.1.1.transpose.mul hΦm)).add hnh.1.memDetLinfty_Q).neg hΦ.2.2.2
    hΦT.1 hΦT.2.1 (((hΦTm.mul hc.1.memDetLinfty_ATilde).add
      (hc.1.memDetLinfty_ATilde.transpose.mul hΦTm)).add hnh.1.memDetLinfty_QTilde).neg
    hΦT.2.2.2

/-- Identity `\eqref{eq:equi1}` (`line 683` of `main.tex`) relating Problem `(BLQ)` and Problem
`(BLQA)`. -/
theorem costFunctional_eq_blqaCostFunctional (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {nh : NonhomogTerms Ω n m}
    {ζ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hc : IsAssumptionA1 ℱ P T c f) (hnh : IsAssumptionA2 ℱ P T w nh)
    (hu : MemProgressiveL2 ℱ P T u) (hζ : MemAtTimeL2 ℱ P T ζ) :
    costFunctional hSW T c w f nh ζ u =
      blqaCostFunctional hSW T c w f nh ζ u -
        (1 / 2 : ℝ) * ∫ ω, (⟪matVecMul (phiLyapunov T c w T) (ζ ω - ∫ ω', ζ ω' ∂P),
            ζ ω - ∫ ω', ζ ω' ∂P⟫_ℝ +
          ⟪matVecMul (phiTildeLyapunov T c w T) (∫ ω', ζ ω' ∂P), ∫ ω', ζ ω' ∂P⟫_ℝ) ∂P := by
  have hΦ := isLyapunovSol_phiLyapunov hc.1 hnh.1
  have hΦT := isLyapunovSol_phiTildeLyapunov hc.1 hnh.1
  have hΦm := memDetLinfty_phiLyapunov T c w; have hΦTm := memDetLinfty_phiTildeLyapunov T c w
  have heq := costFunctional_eq_equivCostFunctional hSW hc hnh hu hζ hΦ.1 hΦ.2.1
    (((hΦm.mul hc.1.1).add (hc.1.1.transpose.mul hΦm)).add hnh.1.memDetLinfty_Q).neg hΦ.2.2.2
    hΦT.1 hΦT.2.1 (((hΦTm.mul hc.1.memDetLinfty_ATilde).add
      (hc.1.memDetLinfty_ATilde.transpose.mul hΦTm)).add hnh.1.memDetLinfty_QTilde).neg
    hΦT.2.2.2
  rw [blqaCostFunctional_def, blqaNonhomog_def, blqaWeights_eq_equivWeights hc.1 hnh.1,
    ← equivCostFunctional_def]
  exact heq

/-- Optimality equivalence between Problem `(BLQ)` and Problem `(BLQA)` (`lines 702–706`). -/
theorem isOptimalControl_blq_iff_blqa (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {nh : NonhomogTerms Ω n m}
    {ζ : Ω → EuclideanSpace ℝ (Fin n)} {uStar : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hc : IsAssumptionA1 ℱ P T c f) (hnh : IsAssumptionA2 ℱ P T w nh)
    (hζ : MemAtTimeL2 ℱ P T ζ) :
    IsOptimalControl hSW T c w f nh ζ uStar ↔
      IsOptimalControl hSW T c (blqaWeights T c w) f (blqaNonhomog P T c w f nh) ζ uStar := by
  simp only [isOptimalControl_iff]
  refine and_congr_right fun huStar ↦ forall₂_congr fun u hu ↦ ?_
  rw [← blqaCostFunctional_def, ← blqaCostFunctional_def,
    costFunctional_eq_blqaCostFunctional hSW hc hnh huStar hζ,
    costFunctional_eq_blqaCostFunctional hSW hc hnh hu hζ]
  constructor <;> intro h <;> linarith

end LyapunovAndBLQA

/-! ### 4. Problem `(NC-BLQ)`, Linear Transformation, and Control-System Reduction -/

section NCBLQAndReduction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Reduced state-BSDE coefficients for Problem `(NC-BLQ)` (`lines 575–577, 599`). -/
def ncCoeffs (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) : MeanFieldCoeffs n m :=
  let C_nc := fun t ↦ c.C t - c.B t * (w.R22 t)⁻¹ * (w.R12 t)ᵀ
  let CT_nc := fun t ↦ c.CTilde t - c.BTilde t * (w.R22Tilde t)⁻¹ * (w.R12Tilde t)ᵀ
  { A := c.A, AHat := c.AHat, B := c.B, BHat := c.BHat,
    C := C_nc, CHat := fun t ↦ CT_nc t - C_nc t }

/-- Definitional expansion of `ncCoeffs`. -/
theorem ncCoeffs_def (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) :
    ncCoeffs c w = ⟨c.A, c.AHat, c.B, c.BHat,
      fun t ↦ c.C t - c.B t * (w.R22 t)⁻¹ * (w.R12 t)ᵀ,
      fun t ↦ (c.CTilde t - c.BTilde t * (w.R22Tilde t)⁻¹ * (w.R12Tilde t)ᵀ) -
        (c.C t - c.B t * (w.R22 t)⁻¹ * (w.R12 t)ᵀ)⟩ := by rfl

@[simp] theorem ncCoeffs_A (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) :
    (ncCoeffs c w).A = c.A := by rfl
@[simp] theorem ncCoeffs_AHat (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) :
    (ncCoeffs c w).AHat = c.AHat := by rfl
@[simp] theorem ncCoeffs_ATilde (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) :
    (ncCoeffs c w).ATilde = c.ATilde := by
  ext t i j; simp [MeanFieldCoeffs.ATilde_apply, ncCoeffs_def]
@[simp] theorem ncCoeffs_B (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) :
    (ncCoeffs c w).B = c.B := by rfl
@[simp] theorem ncCoeffs_BHat (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) :
    (ncCoeffs c w).BHat = c.BHat := by rfl
@[simp] theorem ncCoeffs_BTilde (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) :
    (ncCoeffs c w).BTilde = c.BTilde := by
  ext t i j; simp [MeanFieldCoeffs.BTilde_apply, ncCoeffs_def]
@[simp] theorem ncCoeffs_C (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) (t : ℝ) :
    (ncCoeffs c w).C t = c.C t - c.B t * (w.R22 t)⁻¹ * (w.R12 t)ᵀ := by rfl
theorem ncCoeffs_CTilde (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) (t : ℝ) :
    (ncCoeffs c w).CTilde t = c.CTilde t - c.BTilde t * (w.R22Tilde t)⁻¹ * (w.R12Tilde t)ᵀ := by
  rw [MeanFieldCoeffs.CTilde_apply, ncCoeffs_def]; dsimp; abel

/-- Reduced no-cross-term weighting matrices for Problem `(NC-BLQ)` (`lines 586–605`). -/
def ncWeights (T : ℝ≥0) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) :
    MeanFieldWeights n m :=
  let Φ := phiLyapunov T c w; let ΦT := phiTildeLyapunov T c w
  let C_nc := fun t ↦ c.C t - c.B t * (w.R22 t)⁻¹ * (w.R12 t)ᵀ
  let CT_nc := fun t ↦ c.CTilde t - c.BTilde t * (w.R22Tilde t)⁻¹ * (w.R12Tilde t)ᵀ
  let S1_nc := fun t ↦ w.S1 t - w.S2 t * (w.R22 t)⁻¹ * (w.R12 t)ᵀ + Φ t * C_nc t
  let S1T_nc := fun t ↦
    w.S1Tilde t - w.S2Tilde t * (w.R22Tilde t)⁻¹ * (w.R12Tilde t)ᵀ + ΦT t * CT_nc t
  let S2_nc := fun t ↦ w.S2 t + Φ t * c.B t
  let S2T_nc := fun t ↦ w.S2Tilde t + ΦT t * c.BTilde t
  let R11_nc := fun t ↦ w.R11 t - w.R12 t * (w.R22 t)⁻¹ * (w.R12 t)ᵀ + Φ t
  let R11T_nc := fun t ↦ w.R11Tilde t - w.R12Tilde t * (w.R22Tilde t)⁻¹ * (w.R12Tilde t)ᵀ + Φ t
  { G := 0, GHat := 0, Q := 0, QHat := 0,
    S1 := S1_nc, S1Hat := fun t ↦ S1T_nc t - S1_nc t,
    S2 := S2_nc, S2Hat := fun t ↦ S2T_nc t - S2_nc t,
    R11 := R11_nc, R11Hat := fun t ↦ R11T_nc t - R11_nc t,
    R12 := 0, R12Hat := 0, R22 := w.R22, R22Hat := w.R22Hat }

/-- Definitional expansion of `ncWeights`. -/
theorem ncWeights_def (T : ℝ≥0) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) :
    ncWeights T c w =
      ⟨0, 0, 0, 0,
        fun t ↦ w.S1 t - w.S2 t * (w.R22 t)⁻¹ * (w.R12 t)ᵀ +
          phiLyapunov T c w t * (ncCoeffs c w).C t,
        fun t ↦ (w.S1Tilde t - w.S2Tilde t * (w.R22Tilde t)⁻¹ * (w.R12Tilde t)ᵀ +
          phiTildeLyapunov T c w t * (ncCoeffs c w).CTilde t) -
          (w.S1 t - w.S2 t * (w.R22 t)⁻¹ * (w.R12 t)ᵀ +
          phiLyapunov T c w t * (ncCoeffs c w).C t),
        fun t ↦ w.S2 t + phiLyapunov T c w t * c.B t,
        fun t ↦ (w.S2Tilde t + phiTildeLyapunov T c w t * c.BTilde t) -
          (w.S2 t + phiLyapunov T c w t * c.B t),
        fun t ↦ w.R11 t - w.R12 t * (w.R22 t)⁻¹ * (w.R12 t)ᵀ + phiLyapunov T c w t,
        fun t ↦ (w.R11Tilde t - w.R12Tilde t * (w.R22Tilde t)⁻¹ * (w.R12Tilde t)ᵀ +
          phiLyapunov T c w t) -
          (w.R11 t - w.R12 t * (w.R22 t)⁻¹ * (w.R12 t)ᵀ + phiLyapunov T c w t),
        0, 0, w.R22, w.R22Hat⟩ := by
  ext t i j <;> simp [ncWeights, ncCoeffs]

@[simp] theorem ncWeights_G (T : ℝ≥0) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) :
    (ncWeights T c w).G = 0 := by rfl
@[simp] theorem ncWeights_GTilde (T : ℝ≥0) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) :
    (ncWeights T c w).GTilde = 0 := by
  ext i j; simp [ncWeights_def]
@[simp] theorem ncWeights_Q (T : ℝ≥0) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) :
    (ncWeights T c w).Q = 0 := by rfl
@[simp] theorem ncWeights_QTilde (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) : (ncWeights T c w).QTilde = 0 := by
  ext t i j; simp [MeanFieldWeights.QTilde_apply, ncWeights_def]
@[simp] theorem ncWeights_S1 (T : ℝ≥0) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (t : ℝ) :
    (ncWeights T c w).S1 t =
      w.S1 t - w.S2 t * (w.R22 t)⁻¹ * (w.R12 t)ᵀ + phiLyapunov T c w t * (ncCoeffs c w).C t :=
  by rfl
theorem ncWeights_S1Tilde (T : ℝ≥0) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (t : ℝ) :
    (ncWeights T c w).S1Tilde t = w.S1Tilde t - w.S2Tilde t * (w.R22Tilde t)⁻¹ * (w.R12Tilde t)ᵀ +
      phiTildeLyapunov T c w t * (ncCoeffs c w).CTilde t := by
  rw [MeanFieldWeights.S1Tilde_apply, ncWeights_def]; dsimp; abel
@[simp] theorem ncWeights_S2 (T : ℝ≥0) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (t : ℝ) : (ncWeights T c w).S2 t = w.S2 t + phiLyapunov T c w t * c.B t := by rfl
theorem ncWeights_S2Tilde (T : ℝ≥0) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (t : ℝ) :
    (ncWeights T c w).S2Tilde t = w.S2Tilde t + phiTildeLyapunov T c w t * c.BTilde t := by
  rw [MeanFieldWeights.S2Tilde_apply, ncWeights_def]; dsimp; abel
@[simp] theorem ncWeights_R11 (T : ℝ≥0) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (t : ℝ) :
    (ncWeights T c w).R11 t =
      w.R11 t - w.R12 t * (w.R22 t)⁻¹ * (w.R12 t)ᵀ + phiLyapunov T c w t := by rfl
theorem ncWeights_R11Tilde (T : ℝ≥0) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (t : ℝ) :
    (ncWeights T c w).R11Tilde t =
      w.R11Tilde t - w.R12Tilde t * (w.R22Tilde t)⁻¹ * (w.R12Tilde t)ᵀ + phiLyapunov T c w t := by
  rw [MeanFieldWeights.R11Tilde_apply, ncWeights_def]; dsimp; abel
@[simp] theorem ncWeights_R12 (T : ℝ≥0) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) :
    (ncWeights T c w).R12 = 0 := by rfl
@[simp] theorem ncWeights_R12Tilde (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) : (ncWeights T c w).R12Tilde = 0 := by
  ext t i j; simp [MeanFieldWeights.R12Tilde_apply, ncWeights_def]
@[simp] theorem ncWeights_R22 (T : ℝ≥0) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) :
    (ncWeights T c w).R22 = w.R22 := by rfl
@[simp] theorem ncWeights_R22Tilde (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) : (ncWeights T c w).R22Tilde = w.R22Tilde := by
  ext t i j; simp [MeanFieldWeights.R22Tilde_apply, ncWeights_def]

/-- Reduced nonhomogeneous terms `(g, \widetilde{q}, \widetilde{\rho}_1, \rho_2)` for Problem
`(NC-BLQ)` (`lines 584, 598`). -/
def ncNonhomog (P : Measure Ω) (T : ℝ≥0) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (nh : NonhomogTerms Ω n m) :
    NonhomogTerms Ω n m :=
  let K₁ := fun t ↦ w.R12 t * (w.R22 t)⁻¹
  let K₂ := fun t ↦ w.R12Tilde t * (w.R22Tilde t)⁻¹
  { g := nh.g, q := (blqaNonhomog P T c w f nh).q,
    rho1 := fun t ω ↦ nh.rho1 t ω - matVecMul (K₁ (t : ℝ)) (nh.rho2 t ω) -
      matVecMul (K₂ (t : ℝ) - K₁ (t : ℝ)) (expectedProcess P nh.rho2 t),
    rho2 := nh.rho2 }

/-- Definitional expansion of `ncNonhomog`. -/
theorem ncNonhomog_def (P : Measure Ω) (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (nh : NonhomogTerms Ω n m) :
    ncNonhomog P T c w f nh =
      ⟨nh.g, (blqaNonhomog P T c w f nh).q,
        fun t ω ↦ nh.rho1 t ω - matVecMul (w.R12 (t : ℝ) * (w.R22 (t : ℝ))⁻¹) (nh.rho2 t ω) -
          matVecMul (w.R12Tilde (t : ℝ) * (w.R22Tilde (t : ℝ))⁻¹ -
            w.R12 (t : ℝ) * (w.R22 (t : ℝ))⁻¹) (expectedProcess P nh.rho2 t),
        nh.rho2⟩ := by rfl

@[simp] theorem ncNonhomog_g (P : Measure Ω) (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (nh : NonhomogTerms Ω n m) : (ncNonhomog P T c w f nh).g = nh.g := by rfl
@[simp] theorem ncNonhomog_q (P : Measure Ω) (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (nh : NonhomogTerms Ω n m) :
    (ncNonhomog P T c w f nh).q = (blqaNonhomog P T c w f nh).q := by rfl
@[simp] theorem ncNonhomog_rho2 (P : Measure Ω) (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (nh : NonhomogTerms Ω n m) : (ncNonhomog P T c w f nh).rho2 = nh.rho2 := by rfl

@[simp] theorem ncNonhomog_zero (P : Measure Ω) (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) :
    ncNonhomog P T c w (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (0 : NonhomogTerms Ω n m) = 0 := by
  ext <;> simp [ncNonhomog_def, blqaNonhomog_def, equivNonhomog_def, expectedProcess_apply]

/-- Cost functional $\widetilde{J}(\zeta; u_0)$ of Problem `(NC-BLQ)` (`lines 582–594`). -/
def ncCostFunctional (hSW : IsStandardWienerFiltration ℱ W P) (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (nh : NonhomogTerms Ω n m) (ζ : Ω → EuclideanSpace ℝ (Fin n))
    (u₀ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) : ℝ :=
  costFunctional hSW T (ncCoeffs c w) (ncWeights T c w) f (ncNonhomog P T c w f nh) ζ u₀

/-- Definitional expansion of `ncCostFunctional`. -/
theorem ncCostFunctional_def (hSW : IsStandardWienerFiltration ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (nh : NonhomogTerms Ω n m) (ζ : Ω → EuclideanSpace ℝ (Fin n))
    (u₀ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) :
    ncCostFunctional hSW T c w f nh ζ u₀ =
      costFunctional hSW T (ncCoeffs c w) (ncWeights T c w) f (ncNonhomog P T c w f nh) ζ u₀ :=
  by rfl

/-- `ncWeights T c w` always satisfies `IsSimplifiedWeights T` (`\eqref{eq: simcoeff}`). -/
theorem isSimplifiedWeights_ncWeights (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) : IsSimplifiedWeights T (ncWeights T c w) := by
  rw [isSimplifiedWeights_iff, ncWeights_def]
  refine ⟨rfl, ?_, .of_forall fun _ ↦ ⟨rfl, ?_, rfl, ?_⟩⟩ <;>
    ext <;> simp [MeanFieldWeights.GTilde_apply, MeanFieldWeights.QTilde_apply,
      MeanFieldWeights.R12Tilde_apply]

/-- `ncCoeffs c w` satisfies `IsBoundedCoeffs T` when `R_{22}, \widetilde{R}_{22} \gg 0`. -/
theorem isBoundedCoeffs_ncCoeffs {T : ℝ≥0} {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w) (hR22 : IsUniformlyPosDefOn T w.R22)
    (hR22T : IsUniformlyPosDefOn T w.R22Tilde) : IsBoundedCoeffs T (ncCoeffs c w) := by
  have h22i := hR22.memDetLinfty_inv hw.memDetLinfty_R22
  have h22Ti := hR22T.memDetLinfty_inv hw.memDetLinfty_R22Tilde
  have hC := hc.2.2.2.2.1.sub ((hc.2.2.1.mul h22i).mul hw.memDetLinfty_R12.transpose)
  have hCT := hc.memDetLinfty_CTilde.sub
    ((hc.memDetLinfty_BTilde.mul h22Ti).mul hw.memDetLinfty_R12Tilde.transpose)
  exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hC, hCT.sub hC⟩

/-- `ncWeights T c w` satisfies `IsBoundedSymmWeights T` when `R_{22}, \widetilde{R}_{22} \gg 0`. -/
theorem isBoundedSymmWeights_ncWeights {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    (hR22 : IsUniformlyPosDefOn T w.R22) (hR22T : IsUniformlyPosDefOn T w.R22Tilde) :
    IsBoundedSymmWeights T (ncWeights T c w) := by
  have hnc := isBoundedCoeffs_ncCoeffs hc hw hR22 hR22T
  have h22i := hR22.memDetLinfty_inv hw.memDetLinfty_R22
  have h22Ti := hR22T.memDetLinfty_inv hw.memDetLinfty_R22Tilde
  have hΦ := isLyapunovSol_phiLyapunov hc hw
  have hΦm := memDetLinfty_phiLyapunov T c w; have hΦTm := memDetLinfty_phiTildeLyapunov T c w
  have hS1 := (hw.memDetLinfty_S1.sub ((hw.memDetLinfty_S2.mul h22i).mul
    hw.memDetLinfty_R12.transpose)).add (hΦm.mul hnc.2.2.2.2.1)
  have hS1T := (hw.memDetLinfty_S1Tilde.sub ((hw.memDetLinfty_S2Tilde.mul h22Ti).mul
    hw.memDetLinfty_R12Tilde.transpose)).add (hΦTm.mul hnc.memDetLinfty_CTilde)
  have hS2 := hw.memDetLinfty_S2.add (hΦm.mul hc.2.2.1)
  have hS2T := hw.memDetLinfty_S2Tilde.add (hΦTm.mul hc.memDetLinfty_BTilde)
  have hR11 := (hw.memDetLinfty_R11.sub ((hw.memDetLinfty_R12.mul h22i).mul
    hw.memDetLinfty_R12.transpose)).add hΦm
  have hR11T := (hw.memDetLinfty_R11Tilde.sub ((hw.memDetLinfty_R12Tilde.mul h22Ti).mul
    hw.memDetLinfty_R12Tilde.transpose)).add hΦm
  have hmem : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), t ∈ Icc (0 : ℝ) T :=
    ae_restrict_mem measurableSet_Icc
  have hR11_s : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), ((ncWeights T c w).R11 t).IsSymm := by
    filter_upwards [hw.ae_isSymm_R11, hR22.1, hmem] with t h1 h2 ht
    exact (h1.sub (isSymm_conj_inv h2)).add (hΦ.2.1 t ht)
  have hR11T_s : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), ((ncWeights T c w).R11Hat t).IsSymm := by
    filter_upwards [hw.ae_isSymm_R11Tilde, hR22T.1, hR11_s, hmem] with t h1 h2 h3 ht
    exact ((h1.sub (isSymm_conj_inv h2)).add (hΦ.2.1 t ht)).sub h3
  rw [ncWeights_def] at hR11_s hR11T_s ⊢
  exact ⟨Matrix.isSymm_zero, Matrix.isSymm_zero, memDetLinfty_zero T,
    .of_forall fun _ ↦ Matrix.isSymm_zero, memDetLinfty_zero T,
    .of_forall fun _ ↦ Matrix.isSymm_zero, hS1, hS1T.sub hS1, hS2, hS2T.sub hS2, hR11, hR11_s,
    hR11T.sub hR11, hR11T_s, memDetLinfty_zero T, memDetLinfty_zero T, hw.memDetLinfty_R22,
    hw.ae_isSymm_R22, hw.memDetLinfty_R22Hat, hw.ae_isSymm_R22Hat⟩

/-- Problem `(NC-BLQ)` inherits Assumption `A1`. -/
theorem isAssumptionA1_nc {T : ℝ≥0} {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hc : IsAssumptionA1 ℱ P T c f)
    (hw : IsBoundedSymmWeights T w) (hR22 : IsUniformlyPosDefOn T w.R22)
    (hR22T : IsUniformlyPosDefOn T w.R22Tilde) : IsAssumptionA1 ℱ P T (ncCoeffs c w) f :=
  ⟨isBoundedCoeffs_ncCoeffs hc.1 hw hR22 hR22T, hc.2⟩

/-- Problem `(NC-BLQ)` inherits Assumption `A2`. -/
theorem isAssumptionA2_nc [IsProbabilityMeasure P] {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {nh : NonhomogTerms Ω n m} (hc : IsAssumptionA1 ℱ P T c f) (hnh : IsAssumptionA2 ℱ P T w nh)
    (hR22 : IsUniformlyPosDefOn T w.R22) (hR22T : IsUniformlyPosDefOn T w.R22Tilde) :
    IsAssumptionA2 ℱ P T (ncWeights T c w) (ncNonhomog P T c w f nh) := by
  have hK₁ := hnh.1.memDetLinfty_R12.mul (hR22.memDetLinfty_inv hnh.1.memDetLinfty_R22)
  have hK₂ := hnh.1.memDetLinfty_R12Tilde.mul (hR22T.memDetLinfty_inv hnh.1.memDetLinfty_R22Tilde)
  exact ⟨isBoundedSymmWeights_ncWeights hc.1 hnh.1 hR22 hR22T, hnh.2.1,
    (isAssumptionA2_blqa hc hnh).2.2.1,
    (hnh.2.2.2.1.sub (hnh.2.2.2.2.matVecMul hK₁)).sub
      (hnh.2.2.2.2.expectedProcess.matVecMul (hK₂.sub hK₁)),
    hnh.2.2.2.2⟩

/-- Linear control transformation `u₀ = u + R_{22}^{-1} R_{12}^⊤ (Z - \mathbb{E}[Z]) +
\widetilde{R}_{22}^{-1} \widetilde{R}_{12}^⊤ \mathbb{E}[Z]`
(`\eqref{linear trans1}`–`\eqref{linear trans2}`, `lines 631–650`). -/
def ncControlTransform (P : Measure Ω) (w : MeanFieldWeights n m)
    (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  u t ω + matVecMul ((w.R22 (t : ℝ))⁻¹ * (w.R12 (t : ℝ))ᵀ) (Z t ω - expectedProcess P Z t) +
    matVecMul ((w.R22Tilde (t : ℝ))⁻¹ * (w.R12Tilde (t : ℝ))ᵀ) (expectedProcess P Z t)

/-- Inverse linear control transformation `u = u₀ - R_{22}^{-1} R_{12}^⊤ (Z₀ - \mathbb{E}[Z₀]) -
\widetilde{R}_{22}^{-1} \widetilde{R}_{12}^⊤ \mathbb{E}[Z₀]` (`lines 708–726`). -/
def ncControlInvTransform (P : Measure Ω) (w : MeanFieldWeights n m)
    (Z₀ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (u₀ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  u₀ t ω - matVecMul ((w.R22 (t : ℝ))⁻¹ * (w.R12 (t : ℝ))ᵀ) (Z₀ t ω - expectedProcess P Z₀ t) -
    matVecMul ((w.R22Tilde (t : ℝ))⁻¹ * (w.R12Tilde (t : ℝ))ᵀ) (expectedProcess P Z₀ t)

@[simp] theorem ncControlInvTransform_ncControlTransform (P : Measure Ω)
    (w : MeanFieldWeights n m) (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) :
    ncControlInvTransform P w Z (ncControlTransform P w Z u) = u := by
  funext t ω; dsimp only [ncControlInvTransform, ncControlTransform]; abel

@[simp] theorem ncControlTransform_ncControlInvTransform (P : Measure Ω)
    (w : MeanFieldWeights n m) (Z₀ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (u₀ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) :
    ncControlTransform P w Z₀ (ncControlInvTransform P w Z₀ u₀) = u₀ := by
  funext t ω; dsimp only [ncControlTransform, ncControlInvTransform]; abel

/-- `ncControlTransform` preserves `MemProgressiveL2 ℱ P T`. -/
theorem memProgressiveL2_ncControlTransform [IsProbabilityMeasure P] {T : ℝ≥0}
    {w : MeanFieldWeights n m} (hw : IsBoundedSymmWeights T w)
    (hR22 : IsUniformlyPosDefOn T w.R22) (hR22T : IsUniformlyPosDefOn T w.R22Tilde)
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hZ : MemProgressiveL2 ℱ P T Z) (hu : MemProgressiveL2 ℱ P T u) :
    MemProgressiveL2 ℱ P T (ncControlTransform P w Z u) :=
  (hu.add ((hZ.sub hZ.expectedProcess).matVecMul
    ((hR22.memDetLinfty_inv hw.memDetLinfty_R22).mul hw.memDetLinfty_R12.transpose))).add
    (hZ.expectedProcess.matVecMul
      ((hR22T.memDetLinfty_inv hw.memDetLinfty_R22Tilde).mul hw.memDetLinfty_R12Tilde.transpose))

/-- `ncControlInvTransform` preserves `MemProgressiveL2 ℱ P T`. -/
theorem memProgressiveL2_ncControlInvTransform [IsProbabilityMeasure P] {T : ℝ≥0}
    {w : MeanFieldWeights n m} (hw : IsBoundedSymmWeights T w)
    (hR22 : IsUniformlyPosDefOn T w.R22) (hR22T : IsUniformlyPosDefOn T w.R22Tilde)
    {Z₀ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {u₀ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hZ₀ : MemProgressiveL2 ℱ P T Z₀) (hu₀ : MemProgressiveL2 ℱ P T u₀) :
    MemProgressiveL2 ℱ P T (ncControlInvTransform P w Z₀ u₀) :=
  (hu₀.sub ((hZ₀.sub hZ₀.expectedProcess).matVecMul
    ((hR22.memDetLinfty_inv hw.memDetLinfty_R22).mul hw.memDetLinfty_R12.transpose))).sub
    (hZ₀.expectedProcess.matVecMul
      ((hR22T.memDetLinfty_inv hw.memDetLinfty_R22Tilde).mul hw.memDetLinfty_R12Tilde.transpose))

private lemma expectedProcess_ncControlTransform_ae [IsProbabilityMeasure P] {T : ℝ≥0}
    {w : MeanFieldWeights n m} {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hZ : MemProgressiveL2 ℱ P T Z)
    (hu : MemProgressiveL2 ℱ P T u) :
    ∀ᵐ t ∂(timeMeasure T), expectedProcess P (ncControlTransform P w Z u) t =
      expectedProcess P u t +
        matVecMul ((w.R22Tilde (t : ℝ))⁻¹ * (w.R12Tilde (t : ℝ))ᵀ) (expectedProcess P Z t) := by
  filter_upwards [ae_memLp_two_of_memProgressiveL2 hZ,
    ae_memLp_two_of_memProgressiveL2 hu] with t hZt hut
  have iZ := hZt.integrable one_le_two; have iu := hut.integrable one_le_two
  have hsub : Integrable (fun ω ↦ Z t ω - expectedProcess P Z t) P := iZ.sub (integrable_const _)
  have iZf : Integrable (fun ω ↦ matVecMul ((w.R22 (t : ℝ))⁻¹ * (w.R12 (t : ℝ))ᵀ)
      (Z t ω - expectedProcess P Z t)) P := by
    simpa only [← matVecCLM_apply] using (matVecCLM _).integrable_comp hsub
  have hZf0 : ∫ ω, matVecMul ((w.R22 (t : ℝ))⁻¹ * (w.R12 (t : ℝ))ᵀ)
      (Z t ω - expectedProcess P Z t) ∂P = 0 := by
    simp_rw [← matVecCLM_apply]
    rw [(matVecCLM _).integral_comp_comm hsub,
      integral_sub iZ (integrable_const _), integral_const, probReal_univ, one_smul,
      expectedProcess_apply, sub_self, matVecCLM_apply, matVecMul_zero]
  have hiu : Integrable (fun ω ↦ u t ω + matVecMul ((w.R22 (t : ℝ))⁻¹ * (w.R12 (t : ℝ))ᵀ)
      (Z t ω - expectedProcess P Z t)) P := iu.add iZf
  rw [expectedProcess_apply]
  change ∫ ω, (u t ω + matVecMul ((w.R22 (t : ℝ))⁻¹ * (w.R12 (t : ℝ))ᵀ)
      (Z t ω - expectedProcess P Z t) +
    matVecMul ((w.R22Tilde (t : ℝ))⁻¹ * (w.R12Tilde (t : ℝ))ᵀ) (expectedProcess P Z t)) ∂P = _
  rw [integral_add hiu (integrable_const _), integral_add iu iZf, hZf0, add_zero,
    integral_const, probReal_univ, one_smul]
  simp only [expectedProcess_apply]

private lemma expectedProcess_ncControlInvTransform_ae [IsProbabilityMeasure P] {T : ℝ≥0}
    {w : MeanFieldWeights n m} {Z₀ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {u₀ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hZ₀ : MemProgressiveL2 ℱ P T Z₀)
    (hu₀ : MemProgressiveL2 ℱ P T u₀) :
    ∀ᵐ t ∂(timeMeasure T), expectedProcess P (ncControlInvTransform P w Z₀ u₀) t =
      expectedProcess P u₀ t -
        matVecMul ((w.R22Tilde (t : ℝ))⁻¹ * (w.R12Tilde (t : ℝ))ᵀ) (expectedProcess P Z₀ t) := by
  filter_upwards [ae_memLp_two_of_memProgressiveL2 hZ₀,
    ae_memLp_two_of_memProgressiveL2 hu₀] with t hZt hut
  have iZ := hZt.integrable one_le_two; have iu := hut.integrable one_le_two
  have hsub : Integrable (fun ω ↦ Z₀ t ω - expectedProcess P Z₀ t) P := iZ.sub (integrable_const _)
  have iZf : Integrable (fun ω ↦ matVecMul ((w.R22 (t : ℝ))⁻¹ * (w.R12 (t : ℝ))ᵀ)
      (Z₀ t ω - expectedProcess P Z₀ t)) P := by
    simpa only [← matVecCLM_apply] using (matVecCLM _).integrable_comp hsub
  have hZf0 : ∫ ω, matVecMul ((w.R22 (t : ℝ))⁻¹ * (w.R12 (t : ℝ))ᵀ)
      (Z₀ t ω - expectedProcess P Z₀ t) ∂P = 0 := by
    simp_rw [← matVecCLM_apply]
    rw [(matVecCLM _).integral_comp_comm hsub,
      integral_sub iZ (integrable_const _), integral_const, probReal_univ, one_smul,
      expectedProcess_apply, sub_self, matVecCLM_apply, matVecMul_zero]
  have hiu : Integrable (fun ω ↦ u₀ t ω - matVecMul ((w.R22 (t : ℝ))⁻¹ * (w.R12 (t : ℝ))ᵀ)
      (Z₀ t ω - expectedProcess P Z₀ t)) P := iu.sub iZf
  rw [expectedProcess_apply]
  change ∫ ω, (u₀ t ω - matVecMul ((w.R22 (t : ℝ))⁻¹ * (w.R12 (t : ℝ))ᵀ)
      (Z₀ t ω - expectedProcess P Z₀ t) -
    matVecMul ((w.R22Tilde (t : ℝ))⁻¹ * (w.R12Tilde (t : ℝ))ᵀ) (expectedProcess P Z₀ t)) ∂P = _
  rw [integral_sub hiu (integrable_const _), integral_sub iu iZf, hZf0, sub_zero,
    integral_const, probReal_univ, one_smul]
  simp only [expectedProcess_apply]

private lemma stateBSDEInhomog_nc_ae [IsProbabilityMeasure P] {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {f Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hZ : MemProgressiveL2 ℱ P T Z) (hu : MemProgressiveL2 ℱ P T u) :
    Function.uncurry (meanFieldBSDEDrift P (ncCoeffs c w).A (ncCoeffs c w).AHat
        (ncCoeffs c w).C (ncCoeffs c w).CHat
        (stateBSDEInhomog P (ncCoeffs c w) f (ncControlTransform P w Z u)) Y Z) =ᵐ[(timeMeasure
        T).prod P]
      Function.uncurry (meanFieldBSDEDrift P c.A c.AHat c.C c.CHat (stateBSDEInhomog P c f u) Y
        Z) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (expectedProcess_ncControlTransform_ae (w := w) hZ hu)] with p hp
  simp only [Function.uncurry, meanFieldBSDEDrift_apply, stateBSDEInhomog_apply, hp,
    ncCoeffs_def, ncControlTransform, MeanFieldCoeffs.BTilde_apply, MeanFieldCoeffs.CTilde_apply,
    Matrix.add_mul, Matrix.mul_assoc, sub_matVecMul, add_matVecMul, matVecMul_sub, matVecMul_add,
    matVecMul_matVecMul]
  abel

/-- Equivalence of controlled state BSDE solutions between `(c, u)` and
`(ncCoeffs c w, ncControlTransform P w Z u)`. -/
theorem isStateBSDESol_nc_iff {hW : IsFilteredPreBrownianReal ℱ W P} {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ζ : Ω → EuclideanSpace ℝ (Fin n)}
    {Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hc : IsAssumptionA1 ℱ P T c f) (hw : IsBoundedSymmWeights T w)
    (hR22 : IsUniformlyPosDefOn T w.R22) (hR22T : IsUniformlyPosDefOn T w.R22Tilde)
    (hu : MemProgressiveL2 ℱ P T u) :
    IsStateBSDESol hW T c f ζ u Y Z ↔
      IsStateBSDESol hW T (ncCoeffs c w) f ζ (ncControlTransform P w Z u) Y Z := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hnc := isAssumptionA1_nc hc hw hR22 hR22T
  constructor
  · intro hsol
    have hZ := hsol.2.1; have hu₀ := memProgressiveL2_ncControlTransform hw hR22 hR22T hZ hu
    obtain ⟨Y₀, hito⟩ := hsol.2.2.2
    refine ⟨hsol.1, hZ, hsol.2.2.1, Y₀, hito.congr hito.memAtTimeL2_init .rfl
      (memProgressiveL2_meanFieldBSDEDrift hnc.1.1 hnc.1.2.1 hnc.1.2.2.2.2.1 hnc.1.2.2.2.2.2
        (memProgressiveL2_stateBSDEInhomog hnc hu₀) hsol.1.memProgressiveL2 hZ)
      (stateBSDEInhomog_nc_ae hZ hu).symm hZ .rfl hsol.1.1 hsol.1.2.1 fun _ _ ↦ .rfl⟩
  · intro hsol₀
    have hZ := hsol₀.2.1
    obtain ⟨Y₀, hito⟩ := hsol₀.2.2.2
    refine ⟨hsol₀.1, hZ, hsol₀.2.2.1, Y₀, hito.congr hito.memAtTimeL2_init .rfl
      (memProgressiveL2_meanFieldBSDEDrift hc.1.1 hc.1.2.1 hc.1.2.2.2.2.1 hc.1.2.2.2.2.2
        (memProgressiveL2_stateBSDEInhomog hc hu) hsol₀.1.memProgressiveL2 hZ)
      (stateBSDEInhomog_nc_ae hZ hu) hZ .rfl hsol₀.1.1 hsol₀.1.2.1 fun _ _ ↦ .rfl⟩

/-- Exact cost-functional identity between Problem `(BLQ)` and Problem `(NC-BLQ)`
(`\label{control system lemma}`, `line 656`). -/
theorem costFunctional_eq_ncCostFunctional (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {nh : NonhomogTerms Ω n m}
    {ζ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hc : IsAssumptionA1 ℱ P T c f) (hnh : IsAssumptionA2 ℱ P T w nh)
    (hR22 : IsUniformlyPosDefOn T w.R22) (hR22T : IsUniformlyPosDefOn T w.R22Tilde)
    (hu : MemProgressiveL2 ℱ P T u) (hζ : MemAtTimeL2 ℱ P T ζ) :
    let u₀ := ncControlTransform P w (stateBSDEZ hSW T c f ζ u) u
    costFunctional hSW T c w f nh ζ u = ncCostFunctional hSW T c w f nh ζ u₀ -
      (1 / 2 : ℝ) * ∫ ω, (⟪matVecMul (phiLyapunov T c w T) (ζ ω - ∫ ω', ζ ω' ∂P),
          ζ ω - ∫ ω', ζ ω' ∂P⟫_ℝ +
        ⟪matVecMul (phiTildeLyapunov T c w T) (∫ ω', ζ ω' ∂P), ∫ ω', ζ ω' ∂P⟫_ℝ) ∂P := by
  have := hSW.isProbabilityMeasure
  intro u₀
  rw [costFunctional_eq_blqaCostFunctional hSW hc hnh hu hζ]
  congr 1
  set Y := stateBSDEY hSW T c f ζ u; set Z := stateBSDEZ hSW T c f ζ u
  have hsol := isStateBSDESol_stateBSDE hSW hc hζ hu
  have hY := hsol.1.memProgressiveL2; have hZ := hsol.2.1
  have hY0 := hsol.1.memAtTimeL2 zero_le
  have hnc_a1 := isAssumptionA1_nc hc hnh.1 hR22 hR22T
  have hnc_a2 := isAssumptionA2_nc hc hnh hR22 hR22T
  have hblqa_a2 := isAssumptionA2_blqa hc hnh
  have hu₀ := memProgressiveL2_ncControlTransform hnh.1 hR22 hR22T hZ hu
  have hsol₀ : IsStateBSDESol hSW.isFilteredPreBrownian T (ncCoeffs c w) f ζ u₀ Y Z :=
    (isStateBSDESol_nc_iff hc hnh.1 hR22 hR22T hu).mp hsol
  have hsol_can := isStateBSDESol_stateBSDE hSW hnc_a1 hζ hu₀
  have hnc_congr : ncCostFunctional hSW T c w f nh ζ u₀ =
      quadraticCostOfTriple P T (ncWeights T c w) (ncNonhomog P T c w f nh) Y Z u₀ := by
    rw [ncCostFunctional_def, costFunctional_def]
    exact quadraticCostOfTriple_congr_on_Icc
      (hsol_can.ae_eq_on_Icc hSW.ae_continuous hnc_a1.1 hsol₀)
      (hsol_can.ae_eq_prod hSW.ae_continuous hnc_a1.1 hsol₀) .rfl
  rw [blqaCostFunctional_def, costFunctional_def, hnc_congr,
    quadraticCostOfTriple_eq_fluct_add_mean hblqa_a2.1 hY0 hY hZ hu,
    quadraticCostOfTriple_eq_fluct_add_mean hnc_a2.1 hY0 hY hZ hu₀]
  have h22i := hR22.memDetLinfty_inv hnh.1.memDetLinfty_R22
  have h22Ti := hR22T.memDetLinfty_inv hnh.1.memDetLinfty_R22Tilde
  have hK₁ := hnh.1.memDetLinfty_R12.mul h22i
  have hK₂ := hnh.1.memDetLinfty_R12Tilde.mul h22Ti
  have hlin_u : ∫ p, ⟪nh.rho2 p.1 p.2, u p.1 p.2⟫_ℝ ∂((timeMeasure T).prod P) =
      ∫ p, ⟪nh.rho2 p.1 p.2, u₀ p.1 p.2⟫_ℝ ∂((timeMeasure T).prod P) -
        ∫ p, ⟪matVecMul (w.R12 p.1 * (w.R22 p.1)⁻¹) (nh.rho2 p.1 p.2) +
          matVecMul (w.R12Tilde p.1 * (w.R22Tilde p.1)⁻¹ - w.R12 p.1 * (w.R22 p.1)⁻¹)
            (expectedProcess P nh.rho2 p.1), Z p.1 p.2⟫_ℝ ∂((timeMeasure T).prod P) := by
    have iρu₀ : Integrable (fun p : ℝ≥0 × Ω ↦ ⟪nh.rho2 p.1 p.2, u₀ p.1 p.2⟫_ℝ)
        ((timeMeasure T).prod P) := by
      dsimp only [u₀]
      simpa only [Function.uncurry] using hnh.2.2.2.2.2.integrable_inner (𝕜 := ℝ) hu₀.2
    have iρK : Integrable (fun p : ℝ≥0 × Ω ↦ ⟪nh.rho2 p.1 p.2,
        matVecMul ((w.R22 p.1)⁻¹ * (w.R12 p.1)ᵀ) (Z p.1 p.2 - expectedProcess P Z p.1) +
        matVecMul ((w.R22Tilde p.1)⁻¹ * (w.R12Tilde p.1)ᵀ) (expectedProcess P Z p.1)⟫_ℝ)
        ((timeMeasure T).prod P) := by
      dsimp only [Z]
      simpa only [Function.uncurry, Pi.add_apply, Pi.sub_apply] using
        hnh.2.2.2.2.2.integrable_inner (𝕜 := ℝ) (((hZ.sub hZ.expectedProcess).matVecMul
          (h22i.mul hnh.1.memDetLinfty_R12.transpose)).add (hZ.expectedProcess.matVecMul
          (h22Ti.mul hnh.1.memDetLinfty_R12Tilde.transpose))).2
    have hsplit_u : (fun p : ℝ≥0 × Ω ↦ ⟪nh.rho2 p.1 p.2, u p.1 p.2⟫_ℝ) =
        fun p ↦ ⟪nh.rho2 p.1 p.2, u₀ p.1 p.2⟫_ℝ - ⟪nh.rho2 p.1 p.2,
          matVecMul ((w.R22 p.1)⁻¹ * (w.R12 p.1)ᵀ) (Z p.1 p.2 - expectedProcess P Z p.1) +
          matVecMul ((w.R22Tilde p.1)⁻¹ * (w.R12Tilde p.1)ᵀ) (expectedProcess P Z p.1)⟫_ℝ := by
      funext p; rw [← inner_sub_right]; congr 1
      dsimp only [u₀, ncControlTransform]; abel
    have hae_K : (fun p : ℝ≥0 × Ω ↦ ⟪nh.rho2 p.1 p.2,
          matVecMul ((w.R22 p.1)⁻¹ * (w.R12 p.1)ᵀ) (Z p.1 p.2 - expectedProcess P Z p.1) +
          matVecMul ((w.R22Tilde p.1)⁻¹ * (w.R12Tilde p.1)ᵀ) (expectedProcess P Z p.1)⟫_ℝ) =ᵐ[(
          timeMeasure T).prod P]
        fun p ↦ ⟪nh.rho2 p.1 p.2,
          matVecMul (w.R12 p.1 * (w.R22 p.1)⁻¹)ᵀ (Z p.1 p.2 - expectedProcess P Z p.1) +
          matVecMul (w.R12Tilde p.1 * (w.R22Tilde p.1)⁻¹)ᵀ (expectedProcess P Z p.1)⟫_ℝ := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_timeMeasure_of_ae_Icc hR22.1),
        Measure.quasiMeasurePreserving_fst.ae (ae_timeMeasure_of_ae_Icc hR22T.1)] with p h1 h2
      rw [Matrix.transpose_mul, Matrix.transpose_mul, symm_inv_transpose h1,
        symm_inv_transpose h2]
    have hshift := integral_prod_inner_det_shift hK₁ hK₂ hnh.2.2.2.2 hZ
    dsimp only [Z] at hsplit_u iρu₀ iρK hae_K ⊢
    rw [hsplit_u, integral_sub iρu₀ iρK, integral_congr_ae hae_K, hshift]
  have hlin_all : ∫ p, (⟪(blqaNonhomog P T c w f nh).q p.1 p.2, Y p.1 p.2⟫_ℝ +
        ⟪nh.rho1 p.1 p.2, Z p.1 p.2⟫_ℝ + ⟪nh.rho2 p.1 p.2, u p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P) =
      ∫ p, (⟪(ncNonhomog P T c w f nh).q p.1 p.2, Y p.1 p.2⟫_ℝ +
        ⟪(ncNonhomog P T c w f nh).rho1 p.1 p.2, Z p.1 p.2⟫_ℝ +
        ⟪(ncNonhomog P T c w f nh).rho2 p.1 p.2, u₀ p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P) := by
    have iqY : Integrable (fun p : ℝ≥0 × Ω ↦ ⟪(blqaNonhomog P T c w f nh).q p.1 p.2, Y p.1 p.2⟫_ℝ)
        ((timeMeasure T).prod P) := by
      dsimp only [Y]
      simpa only [Function.uncurry] using hblqa_a2.2.2.1.2.integrable_inner (𝕜 := ℝ) hY.2
    have ir1Z : Integrable (fun p : ℝ≥0 × Ω ↦ ⟪nh.rho1 p.1 p.2, Z p.1 p.2⟫_ℝ)
        ((timeMeasure T).prod P) := by
      dsimp only [Z]
      simpa only [Function.uncurry] using hnh.2.2.2.1.2.integrable_inner (𝕜 := ℝ) hZ.2
    have ir2u : Integrable (fun p : ℝ≥0 × Ω ↦ ⟪nh.rho2 p.1 p.2, u p.1 p.2⟫_ℝ)
        ((timeMeasure T).prod P) := by
      simpa only [Function.uncurry] using hnh.2.2.2.2.2.integrable_inner (𝕜 := ℝ) hu.2
    have ir2u₀ : Integrable (fun p : ℝ≥0 × Ω ↦ ⟪nh.rho2 p.1 p.2, u₀ p.1 p.2⟫_ℝ)
        ((timeMeasure T).prod P) := by
      dsimp only [u₀]
      simpa only [Function.uncurry] using hnh.2.2.2.2.2.integrable_inner (𝕜 := ℝ) hu₀.2
    have iKZ : Integrable (fun p : ℝ≥0 × Ω ↦ ⟪matVecMul (w.R12 (p.1 : ℝ) * (w.R22 (p.1 : ℝ))⁻¹)
        (nh.rho2 p.1 p.2) + matVecMul (w.R12Tilde (p.1 : ℝ) * (w.R22Tilde (p.1 : ℝ))⁻¹ -
          w.R12 (p.1 : ℝ) * (w.R22 (p.1 : ℝ))⁻¹) (expectedProcess P nh.rho2 p.1), Z p.1 p.2⟫_ℝ)
        ((timeMeasure T).prod P) := by
      dsimp only [Z]
      simpa only [Function.uncurry, Pi.add_apply, Pi.sub_apply] using
        ((hnh.2.2.2.2.matVecMul hK₁).add
          (hnh.2.2.2.2.expectedProcess.matVecMul (hK₂.sub hK₁))).2.integrable_inner (𝕜 := ℝ) hZ.2
    have iqY_nc : Integrable (fun p : ℝ≥0 × Ω ↦
        ⟪(ncNonhomog P T c w f nh).q p.1 p.2, Y p.1 p.2⟫_ℝ) ((timeMeasure T).prod P) := by
      dsimp only [Y]
      simpa only [Function.uncurry] using hnc_a2.2.2.1.2.integrable_inner (𝕜 := ℝ) hY.2
    have ir1Z_nc : Integrable (fun p : ℝ≥0 × Ω ↦
        ⟪(ncNonhomog P T c w f nh).rho1 p.1 p.2, Z p.1 p.2⟫_ℝ) ((timeMeasure T).prod P) := by
      dsimp only [Z]
      simpa only [Function.uncurry] using hnc_a2.2.2.2.1.2.integrable_inner (𝕜 := ℝ) hZ.2
    have iqY_r1Z : Integrable (fun p : ℝ≥0 × Ω ↦
        ⟪(blqaNonhomog P T c w f nh).q p.1 p.2, Y p.1 p.2⟫_ℝ + ⟪nh.rho1 p.1 p.2, Z p.1 p.2⟫_ℝ)
        ((timeMeasure T).prod P) :=
      (iqY.add ir1Z).congr (.of_forall fun _ ↦ Pi.add_apply _ _ _)
    have iqY_r1Z_nc : Integrable (fun p : ℝ≥0 × Ω ↦
        ⟪(ncNonhomog P T c w f nh).q p.1 p.2, Y p.1 p.2⟫_ℝ +
        ⟪(ncNonhomog P T c w f nh).rho1 p.1 p.2, Z p.1 p.2⟫_ℝ) ((timeMeasure T).prod P) :=
      (iqY_nc.add ir1Z_nc).congr (.of_forall fun _ ↦ Pi.add_apply _ _ _)
    have hsplit1 : ∫ p, (⟪(blqaNonhomog P T c w f nh).q p.1 p.2, Y p.1 p.2⟫_ℝ +
          ⟪nh.rho1 p.1 p.2, Z p.1 p.2⟫_ℝ + ⟪nh.rho2 p.1 p.2, u p.1 p.2⟫_ℝ)
          ∂((timeMeasure T).prod P) =
        ∫ p, ⟪(blqaNonhomog P T c w f nh).q p.1 p.2, Y p.1 p.2⟫_ℝ ∂((timeMeasure T).prod P) +
        ∫ p, ⟪nh.rho1 p.1 p.2, Z p.1 p.2⟫_ℝ ∂((timeMeasure T).prod P) +
        ∫ p, ⟪nh.rho2 p.1 p.2, u p.1 p.2⟫_ℝ ∂((timeMeasure T).prod P) := by
      rw [integral_add iqY_r1Z ir2u, integral_add iqY ir1Z]
    have hsplit2 : ∫ p, (⟪(ncNonhomog P T c w f nh).q p.1 p.2, Y p.1 p.2⟫_ℝ +
          ⟪(ncNonhomog P T c w f nh).rho1 p.1 p.2, Z p.1 p.2⟫_ℝ +
          ⟪(ncNonhomog P T c w f nh).rho2 p.1 p.2, u₀ p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P) =
        ∫ p, ⟪(blqaNonhomog P T c w f nh).q p.1 p.2, Y p.1 p.2⟫_ℝ ∂((timeMeasure T).prod P) +
        (∫ p, ⟪nh.rho1 p.1 p.2, Z p.1 p.2⟫_ℝ ∂((timeMeasure T).prod P) -
          ∫ p, ⟪matVecMul (w.R12 p.1 * (w.R22 p.1)⁻¹) (nh.rho2 p.1 p.2) +
            matVecMul (w.R12Tilde p.1 * (w.R22Tilde p.1)⁻¹ - w.R12 p.1 * (w.R22 p.1)⁻¹)
              (expectedProcess P nh.rho2 p.1), Z p.1 p.2⟫_ℝ ∂((timeMeasure T).prod P)) +
        ∫ p, ⟪nh.rho2 p.1 p.2, u₀ p.1 p.2⟫_ℝ ∂((timeMeasure T).prod P) := by
      have hrho1 : ∫ p, ⟪(ncNonhomog P T c w f nh).rho1 p.1 p.2, Z p.1 p.2⟫_ℝ
            ∂((timeMeasure T).prod P) =
          ∫ p, ⟪nh.rho1 p.1 p.2, Z p.1 p.2⟫_ℝ ∂((timeMeasure T).prod P) -
          ∫ p, ⟪matVecMul (w.R12 p.1 * (w.R22 p.1)⁻¹) (nh.rho2 p.1 p.2) +
            matVecMul (w.R12Tilde p.1 * (w.R22Tilde p.1)⁻¹ - w.R12 p.1 * (w.R22 p.1)⁻¹)
              (expectedProcess P nh.rho2 p.1), Z p.1 p.2⟫_ℝ ∂((timeMeasure T).prod P) := by
        rw [← integral_sub ir1Z iKZ]
        refine integral_congr_ae (.of_forall fun p ↦ ?_)
        simp only [ncNonhomog, inner_sub_left, inner_add_left]; ring
      simp only [ncNonhomog_rho2]
      rw [integral_add iqY_r1Z_nc ir2u₀, integral_add iqY_nc ir1Z_nc, hrho1]; rfl
    rw [hsplit1, hsplit2, hlin_u]; ring
  have hfluct : ∫ p, runningQuadForm ((blqaWeights T c w).Q p.1) ((blqaWeights T c w).S1 p.1)
        ((blqaWeights T c w).S2 p.1) ((blqaWeights T c w).R11 p.1) ((blqaWeights T c w).R12 p.1)
        ((blqaWeights T c w).R22 p.1) (Y p.1 p.2 - expectedProcess P Y p.1)
        (Z p.1 p.2 - expectedProcess P Z p.1) (u p.1 p.2 - expectedProcess P u p.1)
        ∂((timeMeasure T).prod P) =
      ∫ p, runningQuadForm ((ncWeights T c w).Q p.1) ((ncWeights T c w).S1 p.1)
        ((ncWeights T c w).S2 p.1) ((ncWeights T c w).R11 p.1) ((ncWeights T c w).R12 p.1)
        ((ncWeights T c w).R22 p.1) (Y p.1 p.2 - expectedProcess P Y p.1)
        (Z p.1 p.2 - expectedProcess P Z p.1) (u₀ p.1 p.2 - expectedProcess P u₀ p.1)
        ∂((timeMeasure T).prod P) := by
    refine integral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (expectedProcess_ncControlTransform_ae
      (w := w) hZ hu), Measure.quasiMeasurePreserving_fst.ae (ae_timeMeasure_of_ae_Icc hR22.1),
      Measure.quasiMeasurePreserving_fst.ae
        (ae_timeMeasure_of_ae_Icc hR22.ae_isUnit_and_inv_norm_le.1)] with p hp hsym hunit
    have hu_fl : u p.1 p.2 - expectedProcess P u p.1 = (u₀ p.1 p.2 - expectedProcess P u₀ p.1) -
        matVecMul ((w.R22 p.1)⁻¹ * (w.R12 p.1)ᵀ) (Z p.1 p.2 - expectedProcess P Z p.1) := by
      dsimp only [u₀, ncControlTransform] at hp ⊢; rw [hp]; abel
    rw [hu_fl, blqaWeights_Q, blqaWeights_R12, blqaWeights_R22, ncWeights_Q, ncWeights_R12,
      ncWeights_R22]
    change runningQuadForm 0 _ _ _ _ _ _ _ _ = runningQuadForm 0 _ _ _ 0 _ _ _ _
    rw [runningQuadForm_schur_shift hsym hunit]
    simp only [blqaWeights_S1, blqaWeights_S2, blqaWeights_R11, ncWeights_S1, ncWeights_S2,
      ncWeights_R11, ncCoeffs_C, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]
    congr 2 <;> abel
  have hmean : ∫ t, runningQuadForm ((blqaWeights T c w).QTilde t) ((blqaWeights T c w).S1Tilde t)
        ((blqaWeights T c w).S2Tilde t) ((blqaWeights T c w).R11Tilde t)
        ((blqaWeights T c w).R12Tilde t) ((blqaWeights T c w).R22Tilde t)
        (expectedProcess P Y t) (expectedProcess P Z t) (expectedProcess P u t) ∂(timeMeasure T) =
      ∫ t, runningQuadForm ((ncWeights T c w).QTilde t) ((ncWeights T c w).S1Tilde t)
        ((ncWeights T c w).S2Tilde t) ((ncWeights T c w).R11Tilde t)
        ((ncWeights T c w).R12Tilde t) ((ncWeights T c w).R22Tilde t)
        (expectedProcess P Y t) (expectedProcess P Z t) (expectedProcess P u₀ t)
        ∂(timeMeasure T) := by
    refine integral_congr_ae ?_
    filter_upwards [expectedProcess_ncControlTransform_ae (w := w) hZ hu,
      ae_timeMeasure_of_ae_Icc hR22T.1,
      ae_timeMeasure_of_ae_Icc hR22T.ae_isUnit_and_inv_norm_le.1] with t ht hsym hunit
    have hu_m : expectedProcess P u t = expectedProcess P u₀ t -
        matVecMul ((w.R22Tilde t)⁻¹ * (w.R12Tilde t)ᵀ) (expectedProcess P Z t) := by
      dsimp only [u₀] at ht ⊢; rw [ht]; abel
    rw [hu_m, blqaWeights_QTilde, blqaWeights_R12Tilde, blqaWeights_R22Tilde, ncWeights_QTilde,
      ncWeights_R12Tilde, ncWeights_R22Tilde]
    change runningQuadForm 0 _ _ _ _ _ _ _ _ = runningQuadForm 0 _ _ _ 0 _ _ _ _
    rw [runningQuadForm_schur_shift hsym hunit]
    have hS1T : (blqaWeights T c w).S1Tilde t =
        w.S1Tilde t + phiTildeLyapunov T c w t * c.CTilde t := by
      simp only [MeanFieldWeights.S1Tilde_apply, blqaWeights_def]; abel
    have hS2T : (blqaWeights T c w).S2Tilde t =
        w.S2Tilde t + phiTildeLyapunov T c w t * c.BTilde t := by
      simp only [MeanFieldWeights.S2Tilde_apply, blqaWeights_def]; abel
    have hR11T : (blqaWeights T c w).R11Tilde t = w.R11Tilde t + phiLyapunov T c w t := by
      simp only [MeanFieldWeights.R11Tilde_apply, blqaWeights_def]; abel
    rw [hS1T, hS2T, hR11T, ncWeights_S1Tilde, ncWeights_S2Tilde, ncWeights_R11Tilde,
      ncCoeffs_CTilde]
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]; congr 2 <;> abel
  simp only [blqaWeights_G, blqaWeights_GTilde, ncWeights_G, ncWeights_GTilde,
    blqaNonhomog_g, blqaNonhomog_rho1, blqaNonhomog_rho2, ncNonhomog_g, ncNonhomog_rho2]
  dsimp only [Y, Z, u₀] at hlin_all hfluct hmean
  rw [hlin_all, hfluct, hmean]
  simp only [ncNonhomog_rho2]

/-- Optimality equivalence between Problem `(BLQ)` and Problem `(NC-BLQ)`
(`\label{control system lemma}`, `lines 651–656`). -/
theorem isOptimalControl_blq_iff_nc (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {nh : NonhomogTerms Ω n m}
    {ζ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hc : IsAssumptionA1 ℱ P T c f) (hnh : IsAssumptionA2 ℱ P T w nh)
    (hR22 : IsUniformlyPosDefOn T w.R22) (hR22T : IsUniformlyPosDefOn T w.R22Tilde)
    (hζ : MemAtTimeL2 ℱ P T ζ) (hu : MemProgressiveL2 ℱ P T u) :
    let u₀ := ncControlTransform P w (stateBSDEZ hSW T c f ζ u) u
    IsOptimalControl hSW T c w f nh ζ u ↔
      IsOptimalControl hSW T (ncCoeffs c w) (ncWeights T c w) f
        (ncNonhomog P T c w f nh) ζ u₀ := by
  have := hSW.isProbabilityMeasure
  intro u₀
  have hZ := memProgressiveL2_stateBSDEZ hSW hc hζ hu
  have hu₀ := memProgressiveL2_ncControlTransform hnh.1 hR22 hR22T hZ hu
  have hnc_a1 := isAssumptionA1_nc hc hnh.1 hR22 hR22T
  simp only [isOptimalControl_iff, hu, true_and]
  have hcost_u := costFunctional_eq_ncCostFunctional hSW hc hnh hR22 hR22T hu hζ
  constructor
  · intro hmin
    refine ⟨hu₀, fun v₀ hv₀ ↦ ?_⟩
    set Zv₀ := stateBSDEZ hSW T (ncCoeffs c w) f ζ v₀
    set Yv₀ := stateBSDEY hSW T (ncCoeffs c w) f ζ v₀
    set v := ncControlInvTransform P w Zv₀ v₀
    have hv : MemProgressiveL2 ℱ P T v :=
      memProgressiveL2_ncControlInvTransform hnh.1 hR22 hR22T
        (memProgressiveL2_stateBSDEZ hSW hnc_a1 hζ hv₀) hv₀
    have hsol_v₀ := isStateBSDESol_stateBSDE hSW hnc_a1 hζ hv₀
    have hsol_v : IsStateBSDESol hSW.isFilteredPreBrownian T c f ζ v Yv₀ Zv₀ := by
      have heqv : ncControlTransform P w Zv₀ v = v₀ :=
        ncControlTransform_ncControlInvTransform P w Zv₀ v₀
      exact (isStateBSDESol_nc_iff hc hnh.1 hR22 hR22T hv).mpr (heqv ▸ hsol_v₀)
    have hZv_eq : Function.uncurry (stateBSDEZ hSW T c f ζ v) =ᵐ[(timeMeasure T).prod P]
        Function.uncurry Zv₀ :=
      (isStateBSDESol_stateBSDE hSW hc hζ hv).ae_eq_prod hSW.ae_continuous hc.1 hsol_v
    have hv₀_eq : Function.uncurry (ncControlTransform P w (stateBSDEZ hSW T c f ζ v) v) =ᵐ[(
        timeMeasure T).prod P] Function.uncurry v₀ := by
      filter_upwards [hZv_eq, Measure.quasiMeasurePreserving_fst.ae
        (expectedProcess_congr_ae_prod hZv_eq)] with p hp hpe
      simp only [Function.uncurry, ncControlTransform] at hp hpe ⊢
      rw [hp, hpe]; exact congrFun (congrFun (ncControlTransform_ncControlInvTransform P w Zv₀ v₀)
        p.1) p.2
    have hcost_v0_eq : ncCostFunctional hSW T c w f nh ζ v₀ = ncCostFunctional hSW T c w f nh ζ
        (ncControlTransform P w (stateBSDEZ hSW T c f ζ v) v) := by
      have hu_trans := memProgressiveL2_ncControlTransform hnh.1 hR22 hR22T
        (memProgressiveL2_stateBSDEZ hSW hc hζ hv) hv
      have hsol_a := isStateBSDESol_stateBSDE hSW hnc_a1 hζ hu_trans
      have hsol_b : IsStateBSDESol hSW.isFilteredPreBrownian T (ncCoeffs c w) f ζ
          (ncControlTransform P w (stateBSDEZ hSW T c f ζ v) v) Yv₀ Zv₀ :=
        (hsol_v₀).congr_data hnc_a1.1.1 hnc_a1.1.2.1 hnc_a1.1.2.2.2.2.1 hnc_a1.1.2.2.2.2.2
          (memProgressiveL2_stateBSDEInhomog hnc_a1 hu_trans) (by
            filter_upwards [hv₀_eq, Measure.quasiMeasurePreserving_fst.ae
              (expectedProcess_congr_ae_prod hv₀_eq)] with p hp hpe
            simp only [Function.uncurry] at hp hpe
            simp only [Function.uncurry, stateBSDEInhomog_apply]
            rw [← hp, ← hpe]) .rfl
      rw [ncCostFunctional_def, costFunctional_def, ncCostFunctional_def, costFunctional_def]
      exact quadraticCostOfTriple_congr_on_Icc
        (hsol_b.ae_eq_on_Icc hSW.ae_continuous hnc_a1.1 hsol_a)
        (hsol_b.ae_eq_prod hSW.ae_continuous hnc_a1.1 hsol_a) hv₀_eq.symm
    have hcost_v := costFunctional_eq_ncCostFunctional hSW hc hnh hR22 hR22T hv hζ
    have hle := hmin v hv
    rw [← ncCostFunctional_def, ← ncCostFunctional_def]
    linarith
  · rintro ⟨_, hmin⟩ v hv
    have hv₀ := memProgressiveL2_ncControlTransform hnh.1 hR22 hR22T
      (memProgressiveL2_stateBSDEZ hSW hc hζ hv) hv
    have hcost_v := costFunctional_eq_ncCostFunctional hSW hc hnh hR22 hR22T hv hζ
    have hle := hmin _ hv₀
    rw [← ncCostFunctional_def, ← ncCostFunctional_def] at hle
    linarith

/-- Control-system equivalence reduction (`\label{control system lemma}`, `lines 629–729` of
`main.tex`) under `A1`, `A2`, `R_{22} \gg 0`, and `\widetilde{R}_{22} \gg 0` (strictly
generalizing `A1`–`A3`):
1. Admissible-triple equivalence between `(BLQ)` and `(NC-BLQ)` under `u₀ = ncControlTransform`;
2. Exact cost identity `J(ζ; u) = \widetilde{J}(ζ; u₀) - const`;
3. Optimal-control equivalence between `(BLQ)` at `u` and `(NC-BLQ)` at `u₀`. -/
theorem theorem_control_system_reduction (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {nh : NonhomogTerms Ω n m}
    (hc : IsAssumptionA1 ℱ P T c f) (hnh : IsAssumptionA2 ℱ P T w nh)
    (hR22 : IsUniformlyPosDefOn T w.R22) (hR22T : IsUniformlyPosDefOn T w.R22Tilde)
    {ζ : Ω → EuclideanSpace ℝ (Fin n)} (hζ : MemAtTimeL2 ℱ P T ζ)
    (Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) :
    let u₀ := ncControlTransform P w Z u
    (MemProgressiveL2 ℱ P T u ∧ IsStateBSDESol hSW.isFilteredPreBrownian T c f ζ u Y Z ↔
        MemProgressiveL2 ℱ P T u₀ ∧
          IsStateBSDESol hSW.isFilteredPreBrownian T (ncCoeffs c w) f ζ u₀ Y Z) ∧
      (MemProgressiveL2 ℱ P T u ∧ IsStateBSDESol hSW.isFilteredPreBrownian T c f ζ u Y Z →
        costFunctional hSW T c w f nh ζ u = ncCostFunctional hSW T c w f nh ζ u₀ -
          (1 / 2 : ℝ) * ∫ ω, (⟪matVecMul (phiLyapunov T c w T) (ζ ω - ∫ ω', ζ ω' ∂P),
              ζ ω - ∫ ω', ζ ω' ∂P⟫_ℝ +
            ⟪matVecMul (phiTildeLyapunov T c w T) (∫ ω', ζ ω' ∂P), ∫ ω', ζ ω' ∂P⟫_ℝ) ∂P) ∧
      (MemProgressiveL2 ℱ P T u ∧ IsStateBSDESol hSW.isFilteredPreBrownian T c f ζ u Y Z →
        (IsOptimalControl hSW T c w f nh ζ u ↔
          IsOptimalControl hSW T (ncCoeffs c w) (ncWeights T c w) f
            (ncNonhomog P T c w f nh) ζ u₀)) := by
  have := hSW.isProbabilityMeasure
  intro u₀
  have hnc_a1 := isAssumptionA1_nc hc hnh.1 hR22 hR22T
  have h1 : MemProgressiveL2 ℱ P T u ∧ IsStateBSDESol hSW.isFilteredPreBrownian T c f ζ u Y Z ↔
      MemProgressiveL2 ℱ P T u₀ ∧
        IsStateBSDESol hSW.isFilteredPreBrownian T (ncCoeffs c w) f ζ u₀ Y Z := by
    constructor
    · rintro ⟨hu, hsol⟩
      exact ⟨memProgressiveL2_ncControlTransform hnh.1 hR22 hR22T hsol.2.1 hu,
        (isStateBSDESol_nc_iff hc hnh.1 hR22 hR22T hu).mp hsol⟩
    · rintro ⟨hu₀, hsol₀⟩
      have hu : MemProgressiveL2 ℱ P T u := by
        rw [← ncControlInvTransform_ncControlTransform P w Z u]
        exact memProgressiveL2_ncControlInvTransform hnh.1 hR22 hR22T hsol₀.2.1 hu₀
      exact ⟨hu, (isStateBSDESol_nc_iff hc hnh.1 hR22 hR22T hu).mpr hsol₀⟩
  have hcongr : ∀ (hu : MemProgressiveL2 ℱ P T u)
      (hsol : IsStateBSDESol hSW.isFilteredPreBrownian T c f ζ u Y Z),
      ncCostFunctional hSW T c w f nh ζ u₀ = ncCostFunctional hSW T c w f nh ζ
        (ncControlTransform P w (stateBSDEZ hSW T c f ζ u) u) := by
    intro hu hsol
    have hZ_eq := (isStateBSDESol_stateBSDE hSW hc hζ hu).ae_eq_prod hSW.ae_continuous hc.1 hsol
    have hu_eq : Function.uncurry u₀ =ᵐ[(timeMeasure T).prod P]
        Function.uncurry (ncControlTransform P w (stateBSDEZ hSW T c f ζ u) u) := by
      filter_upwards [hZ_eq, Measure.quasiMeasurePreserving_fst.ae
        (expectedProcess_congr_ae_prod hZ_eq)] with p hp hpe
      simp only [Function.uncurry, u₀, ncControlTransform] at hp hpe ⊢; rw [hp, hpe]
    have hu₀ := memProgressiveL2_ncControlTransform hnh.1 hR22 hR22T hsol.2.1 hu
    have hu₁ := memProgressiveL2_ncControlTransform hnh.1 hR22 hR22T
      (memProgressiveL2_stateBSDEZ hSW hc hζ hu) hu
    have hs₀ := isStateBSDESol_stateBSDE hSW hnc_a1 hζ hu₀
    have hs₁ := (isStateBSDESol_stateBSDE hSW hnc_a1 hζ hu₁).congr_data hnc_a1.1.1 hnc_a1.1.2.1
      hnc_a1.1.2.2.2.2.1 hnc_a1.1.2.2.2.2.2 (memProgressiveL2_stateBSDEInhomog hnc_a1 hu₀) (by
        filter_upwards [hu_eq, Measure.quasiMeasurePreserving_fst.ae
          (expectedProcess_congr_ae_prod hu_eq)] with p hp hpe
        simp only [Function.uncurry] at hp hpe
        simp only [Function.uncurry, stateBSDEInhomog_apply]
        rw [← hp, ← hpe]) .rfl
    rw [ncCostFunctional_def, costFunctional_def, ncCostFunctional_def, costFunctional_def]
    exact quadraticCostOfTriple_congr_on_Icc
      (hs₀.ae_eq_on_Icc hSW.ae_continuous hnc_a1.1 hs₁)
      (hs₀.ae_eq_prod hSW.ae_continuous hnc_a1.1 hs₁) hu_eq
  refine ⟨h1, fun ⟨hu, hsol⟩ ↦ ?_, fun ⟨hu, hsol⟩ ↦ ?_⟩
  · rw [hcongr hu hsol]
    exact costFunctional_eq_ncCostFunctional hSW hc hnh hR22 hR22T hu hζ
  · have hu₀ : MemProgressiveL2 ℱ P T u₀ :=
      memProgressiveL2_ncControlTransform hnh.1 hR22 hR22T hsol.2.1 hu
    have hu₁ := memProgressiveL2_ncControlTransform hnh.1 hR22 hR22T
      (memProgressiveL2_stateBSDEZ hSW hc hζ hu) hu
    have h_opt := isOptimalControl_blq_iff_nc hSW hc hnh hR22 hR22T hζ hu
    dsimp only at h_opt; rw [h_opt]
    simp only [isOptimalControl_iff, hu₀, hu₁, true_and]
    simp_rw [← ncCostFunctional_def, ← hcongr hu hsol]

/-- Assumption `A3` is invariant under the `(NC-BLQ)` reduction whenever `R_{22}, \widetilde{R}_{22}
\gg 0`. -/
theorem isAssumptionA3_nc_iff (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    (hR22 : IsUniformlyPosDefOn T w.R22) (hR22T : IsUniformlyPosDefOn T w.R22Tilde) :
    IsAssumptionA3 hSW T c w ↔ IsAssumptionA3 hSW T (ncCoeffs c w) (ncWeights T c w) := by
  have := hSW.isProbabilityMeasure
  have hc0 : IsAssumptionA1 ℱ P T c 0 := ⟨hc, memProgressiveL2_zero ℱ P T⟩
  have hnc_a1 := isAssumptionA1_nc hc0 hw hR22 hR22T
  have hK₁ := (hR22.memDetLinfty_inv hw.memDetLinfty_R22).mul hw.memDetLinfty_R12.transpose
  have hK₂ := (hR22T.memDetLinfty_inv hw.memDetLinfty_R22Tilde).mul
    hw.memDetLinfty_R12Tilde.transpose
  obtain ⟨c₁, hc₁0, hc₁⟩ := hK₁.exists_ae_norm_le
  obtain ⟨c₂, _, hc₂⟩ := (hK₂.sub hK₁).exists_ae_norm_le
  let L : ℝ := max c₁ c₂
  have hbd_Z {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hZ : MemProgressiveL2 ℱ P T Z) :
      expectedTimeEnergy P T (fun t ω ↦ matVecMul ((w.R22 (t : ℝ))⁻¹ * (w.R12 (t : ℝ))ᵀ)
        (Z t ω - expectedProcess P Z t) +
        matVecMul ((w.R22Tilde (t : ℝ))⁻¹ * (w.R12Tilde (t : ℝ))ᵀ) (expectedProcess P Z t)) ≤
        4 * L ^ 2 * expectedTimeEnergy P T Z := by
    have hm := integral_exp_matVecMul_mean_sq_le (ℱ := ℱ) (P := P) 0 hK₁ (hK₂.sub hK₁)
      ((ae_timeMeasure_norm_le_of_memDetLinfty hc₁).mono fun _ h ↦ h.trans (le_max_left _ _))
      ((ae_timeMeasure_norm_le_of_memDetLinfty hc₂).mono fun _ h ↦ h.trans (le_max_right _ _)) hZ
    have heq : (fun (t : ℝ≥0) ω ↦ matVecMul ((w.R22 (t : ℝ))⁻¹ * (w.R12 (t : ℝ))ᵀ)
          (Z t ω - expectedProcess P Z t) +
        matVecMul ((w.R22Tilde (t : ℝ))⁻¹ * (w.R12Tilde (t : ℝ))ᵀ) (expectedProcess P Z t)) =
        fun (t : ℝ≥0) ω ↦ matVecMul ((w.R22 (t : ℝ))⁻¹ * (w.R12 (t : ℝ))ᵀ) (Z t ω) +
          matVecMul ((w.R22Tilde (t : ℝ))⁻¹ * (w.R12Tilde (t : ℝ))ᵀ -
            (w.R22 (t : ℝ))⁻¹ * (w.R12 (t : ℝ))ᵀ) (expectedProcess P Z t) := by
      funext t ω; simp only [sub_matVecMul, matVecMul_sub]; abel
    rw [heq]; dsimp only [L]; simp only [expectedTimeEnergy_apply]
    simpa only [zero_mul, Real.exp_zero, one_mul, Pi.sub_apply, expectedTimeEnergy_apply] using hm
  obtain ⟨K₁, hK₁pos, hK₁_bd⟩ := exists_energy_bound_isStateBSDESol (ℱ := ℱ) (P := P) hc
  obtain ⟨K₂, hK₂pos, hK₂_bd⟩ := exists_energy_bound_isStateBSDESol (ℱ := ℱ) (P := P) hnc_a1.1
  have hC1 : 0 < 2 + 8 * L ^ 2 * K₁ := by positivity
  have hC2 : 0 < 2 + 8 * L ^ 2 * K₂ := by positivity
  have hw0 := hw.isAssumptionA2_zero_nh ℱ P (Ω := Ω)
  have hζ0 := memAtTimeL2_zero ℱ P T (E := EuclideanSpace ℝ (Fin n))
  simp only [isAssumptionA3_iff]
  constructor
  · rintro ⟨α, hα, hA3⟩
    refine ⟨α / (2 + 8 * L ^ 2 * K₁), by positivity, fun u₀ hu₀ ↦ ?_⟩
    set Z₀ := stateBSDEZ hSW T (ncCoeffs c w) 0 0 u₀
    set Y₀ := stateBSDEY hSW T (ncCoeffs c w) 0 0 u₀
    set u := ncControlInvTransform P w Z₀ u₀
    have hsol₀ := isStateBSDESol_stateBSDE hSW hnc_a1 hζ0 hu₀
    have hZ₀ := hsol₀.2.1
    have hu : MemProgressiveL2 ℱ P T u :=
      memProgressiveL2_ncControlInvTransform hw hR22 hR22T hZ₀ hu₀
    have hsol : IsStateBSDESol hSW.isFilteredPreBrownian T c 0 0 u Y₀ Z₀ := by
      refine (isStateBSDESol_nc_iff hc0 hw hR22 hR22T hu).mpr ?_
      dsimp only [u, Y₀, Z₀]
      rw [ncControlTransform_ncControlInvTransform]
      exact hsol₀
    have hE_u₀ : expectedTimeEnergy P T u₀ ≤ (2 + 8 * L ^ 2 * K₁) * expectedTimeEnergy P T u := by
      have htri := integral_exp_add_norm_sq_le (ℱ := ℱ) (P := P) 0 hu
        (((hZ₀.sub hZ₀.expectedProcess).matVecMul hK₁).add (hZ₀.expectedProcess.matVecMul hK₂))
      have htri' : expectedTimeEnergy P T (fun t ω ↦ u t ω +
            (matVecMul ((w.R22 (t : ℝ))⁻¹ * (w.R12 (t : ℝ))ᵀ) (Z₀ t ω - expectedProcess P Z₀ t) +
            matVecMul ((w.R22Tilde (t : ℝ))⁻¹ * (w.R12Tilde (t : ℝ))ᵀ)
              (expectedProcess P Z₀ t))) ≤
          2 * expectedTimeEnergy P T u + 2 * expectedTimeEnergy P T (fun t ω ↦
            matVecMul ((w.R22 (t : ℝ))⁻¹ * (w.R12 (t : ℝ))ᵀ) (Z₀ t ω - expectedProcess P Z₀ t) +
            matVecMul ((w.R22Tilde (t : ℝ))⁻¹ * (w.R12Tilde (t : ℝ))ᵀ)
              (expectedProcess P Z₀ t)) := by
        dsimp only [Z₀]; simp only [expectedTimeEnergy_apply]
        simpa only [zero_mul, Real.exp_zero, one_mul, Pi.add_apply, Pi.sub_apply,
          expectedTimeEnergy_apply] using htri
      have hZ_le := (hK₁_bd hSW.ae_continuous (memProgressiveL2_zero ℱ P T) hu hsol).1
      have hnn1 : 0 ≤ ∫ ω, (sSup ((fun t ↦ ‖Y₀ t ω‖) '' Icc 0 T)) ^ 2 ∂P :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hnn2 := expectedTimeEnergy_nonneg P T Y₀
      have hZ_bd : expectedTimeEnergy P T Z₀ ≤ K₁ * expectedTimeEnergy P T u := by
        have hz0 : ∫ ω, ‖(0 : Ω → EuclideanSpace ℝ (Fin n)) ω‖ ^ 2 ∂P = 0 := by simp
        have he0 : expectedTimeEnergy P T (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) = 0 := by
          simp [expectedTimeEnergy_apply]
        rw [hz0, he0, zero_add, zero_add] at hZ_le; linarith
      have hu₀_eq : expectedTimeEnergy P T u₀ = expectedTimeEnergy P T (fun t ω ↦ u t ω +
          (matVecMul ((w.R22 (t : ℝ))⁻¹ * (w.R12 (t : ℝ))ᵀ) (Z₀ t ω - expectedProcess P Z₀ t) +
          matVecMul ((w.R22Tilde (t : ℝ))⁻¹ * (w.R12Tilde (t : ℝ))ᵀ)
            (expectedProcess P Z₀ t))) := by
        congr 1; funext t ω; dsimp only [u, ncControlInvTransform]; abel
      calc expectedTimeEnergy P T u₀
          ≤ 2 * expectedTimeEnergy P T u + 2 * expectedTimeEnergy P T (fun t ω ↦
              matVecMul ((w.R22 (t : ℝ))⁻¹ * (w.R12 (t : ℝ))ᵀ) (Z₀ t ω - expectedProcess P Z₀ t) +
              matVecMul ((w.R22Tilde (t : ℝ))⁻¹ * (w.R12Tilde (t : ℝ))ᵀ)
                (expectedProcess P Z₀ t)) := hu₀_eq ▸ htri'
        _ ≤ 2 * expectedTimeEnergy P T u + 2 * (4 * L ^ 2 * expectedTimeEnergy P T Z₀) := by
            have hbd := hbd_Z hZ₀; dsimp only [Z₀]; linarith
        _ ≤ 2 * expectedTimeEnergy P T u + 2 * (4 * L ^ 2 * (K₁ * expectedTimeEnergy P T u)) := by
            have : 0 ≤ 2 * (4 * L ^ 2) := by positivity
            gcongr
        _ = (2 + 8 * L ^ 2 * K₁) * expectedTimeEnergy P T u := by ring
    have hcost_eq : homogCostFunctional hSW T c w 0 u =
        homogCostFunctional hSW T (ncCoeffs c w) (ncWeights T c w) 0 u₀ := by
      have ht := (theorem_control_system_reduction hSW hc0 hw0 hR22 hR22T hζ0 Y₀ Z₀ u).2.1
        ⟨hu, hsol⟩
      dsimp only [u] at ht
      rw [ncControlTransform_ncControlInvTransform] at ht
      simpa [homogCostFunctional_def, ncCostFunctional_def, ncNonhomog_zero] using ht
    calc α / (2 + 8 * L ^ 2 * K₁) * expectedTimeEnergy P T u₀
        ≤ α / (2 + 8 * L ^ 2 * K₁) * ((2 + 8 * L ^ 2 * K₁) * expectedTimeEnergy P T u) :=
          mul_le_mul_of_nonneg_left hE_u₀ (div_nonneg hα.le hC1.le)
      _ = α * expectedTimeEnergy P T u := by rw [← mul_assoc, div_mul_cancel₀ _ hC1.ne']
      _ ≤ homogCostFunctional hSW T c w 0 u := hA3 u hu
      _ = homogCostFunctional hSW T (ncCoeffs c w) (ncWeights T c w) 0 u₀ := hcost_eq
  · rintro ⟨α₀, hα₀, hA3⟩
    refine ⟨α₀ / (2 + 8 * L ^ 2 * K₂), by positivity, fun u hu ↦ ?_⟩
    set Z := stateBSDEZ hSW T c 0 0 u
    set Y := stateBSDEY hSW T c 0 0 u
    set u₀ := ncControlTransform P w Z u
    have hsol := isStateBSDESol_stateBSDE hSW hc0 hζ0 hu
    have hZ := hsol.2.1
    have hu₀ := memProgressiveL2_ncControlTransform hw hR22 hR22T hZ hu
    have hsol₀ : IsStateBSDESol hSW.isFilteredPreBrownian T (ncCoeffs c w) 0 0 u₀ Y Z :=
      (isStateBSDESol_nc_iff hc0 hw hR22 hR22T hu).mp hsol
    have hE_u : expectedTimeEnergy P T u ≤ (2 + 8 * L ^ 2 * K₂) * expectedTimeEnergy P T u₀ := by
      have htri := integral_exp_add_norm_sq_le (ℱ := ℱ) (P := P) 0 hu₀
        (((hZ.sub hZ.expectedProcess).matVecMul hK₁).add (hZ.expectedProcess.matVecMul hK₂)).neg
      have htri' : expectedTimeEnergy P T (fun t ω ↦ u₀ t ω +
            -(matVecMul ((w.R22 (t : ℝ))⁻¹ * (w.R12 (t : ℝ))ᵀ) (Z t ω - expectedProcess P Z t) +
            matVecMul ((w.R22Tilde (t : ℝ))⁻¹ * (w.R12Tilde (t : ℝ))ᵀ)
              (expectedProcess P Z t))) ≤
          2 * expectedTimeEnergy P T u₀ + 2 * expectedTimeEnergy P T (fun t ω ↦
            -(matVecMul ((w.R22 (t : ℝ))⁻¹ * (w.R12 (t : ℝ))ᵀ) (Z t ω - expectedProcess P Z t) +
            matVecMul ((w.R22Tilde (t : ℝ))⁻¹ * (w.R12Tilde (t : ℝ))ᵀ)
              (expectedProcess P Z t))) := by
        dsimp only [u₀, Z]; simp only [expectedTimeEnergy_apply]
        simpa only [zero_mul, Real.exp_zero, one_mul, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
          expectedTimeEnergy_apply] using htri
      have hZ_le := (hK₂_bd hSW.ae_continuous (memProgressiveL2_zero ℱ P T) hu₀ hsol₀).1
      have hnn1 : 0 ≤ ∫ ω, (sSup ((fun t ↦ ‖Y t ω‖) '' Icc 0 T)) ^ 2 ∂P :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hnn2 := expectedTimeEnergy_nonneg P T Y
      have hZ_bd : expectedTimeEnergy P T Z ≤ K₂ * expectedTimeEnergy P T u₀ := by
        have hz0 : ∫ ω, ‖(0 : Ω → EuclideanSpace ℝ (Fin n)) ω‖ ^ 2 ∂P = 0 := by simp
        have he0 : expectedTimeEnergy P T (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) = 0 := by
          simp [expectedTimeEnergy_apply]
        rw [hz0, he0, zero_add, zero_add] at hZ_le; linarith
      have hu_eq : expectedTimeEnergy P T u = expectedTimeEnergy P T (fun t ω ↦ u₀ t ω +
          -(matVecMul ((w.R22 (t : ℝ))⁻¹ * (w.R12 (t : ℝ))ᵀ) (Z t ω - expectedProcess P Z t) +
          matVecMul ((w.R22Tilde (t : ℝ))⁻¹ * (w.R12Tilde (t : ℝ))ᵀ)
            (expectedProcess P Z t))) := by
        congr 1; funext t ω; dsimp only [u₀, ncControlTransform]; abel
      have hneg : expectedTimeEnergy P T (fun t ω ↦ -(matVecMul ((w.R22 (t : ℝ))⁻¹ *
          (w.R12 (t : ℝ))ᵀ) (Z t ω - expectedProcess P Z t) +
          matVecMul ((w.R22Tilde (t : ℝ))⁻¹ * (w.R12Tilde (t : ℝ))ᵀ) (expectedProcess P Z t))) ≤
          4 * L ^ 2 * expectedTimeEnergy P T Z := by
        have h_eq : expectedTimeEnergy P T (fun t ω ↦ -(matVecMul ((w.R22 (t : ℝ))⁻¹ *
            (w.R12 (t : ℝ))ᵀ) (Z t ω - expectedProcess P Z t) +
            matVecMul ((w.R22Tilde (t : ℝ))⁻¹ * (w.R12Tilde (t : ℝ))ᵀ)
              (expectedProcess P Z t))) =
            expectedTimeEnergy P T (fun t ω ↦ matVecMul ((w.R22 (t : ℝ))⁻¹ *
            (w.R12 (t : ℝ))ᵀ) (Z t ω - expectedProcess P Z t) +
            matVecMul ((w.R22Tilde (t : ℝ))⁻¹ * (w.R12Tilde (t : ℝ))ᵀ)
              (expectedProcess P Z t)) := by
          simp only [expectedTimeEnergy_apply, norm_neg]
        rw [h_eq]; dsimp only [Z]; exact hbd_Z hZ
      calc expectedTimeEnergy P T u
          ≤ 2 * expectedTimeEnergy P T u₀ + 2 * expectedTimeEnergy P T (fun t ω ↦ -(matVecMul
              ((w.R22 (t : ℝ))⁻¹ * (w.R12 (t : ℝ))ᵀ) (Z t ω - expectedProcess P Z t) +
              matVecMul ((w.R22Tilde (t : ℝ))⁻¹ * (w.R12Tilde (t : ℝ))ᵀ)
                (expectedProcess P Z t))) := hu_eq ▸ htri'
        _ ≤ 2 * expectedTimeEnergy P T u₀ + 2 * (4 * L ^ 2 * expectedTimeEnergy P T Z) := by
            linarith
        _ ≤ 2 * expectedTimeEnergy P T u₀ + 2 * (4 * L ^ 2 * (K₂ * expectedTimeEnergy P T u₀)) := by
            have : 0 ≤ 2 * (4 * L ^ 2) := by positivity
            gcongr
        _ = (2 + 8 * L ^ 2 * K₂) * expectedTimeEnergy P T u₀ := by ring
    have hcost_eq : homogCostFunctional hSW T c w 0 u =
        homogCostFunctional hSW T (ncCoeffs c w) (ncWeights T c w) 0 u₀ := by
      have ht := costFunctional_eq_ncCostFunctional hSW hc0 hw0 hR22 hR22T hu hζ0
      simpa [homogCostFunctional_def, ncCostFunctional_def, ncNonhomog_zero] using ht
    calc α₀ / (2 + 8 * L ^ 2 * K₂) * expectedTimeEnergy P T u
        ≤ α₀ / (2 + 8 * L ^ 2 * K₂) * ((2 + 8 * L ^ 2 * K₂) * expectedTimeEnergy P T u₀) :=
          mul_le_mul_of_nonneg_left hE_u (div_nonneg hα₀.le hC2.le)
      _ = α₀ * expectedTimeEnergy P T u₀ := by rw [← mul_assoc, div_mul_cancel₀ _ hC2.ne']
      _ ≤ homogCostFunctional hSW T (ncCoeffs c w) (ncWeights T c w) 0 u₀ := hA3 u₀ hu₀
      _ = homogCostFunctional hSW T c w 0 u := hcost_eq.symm

end NCBLQAndReduction

end Papers.arxiv_2412_20650

end
