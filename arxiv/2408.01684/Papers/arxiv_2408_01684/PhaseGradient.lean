module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Pandelis
   Kourtessis, Symeon Chatzinotas, Dimitra I. Kaklamani, Iakovos S. Venieris, "Near-Field
   Beamforming for Stacked Intelligent Metasurfaces-assisted MIMO Networks", arXiv:2408.01684
   (v1), https://arxiv.org/abs/2408.01684v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01684.ChannelModel
public import Papers.arxiv_2408_01684.Subproblems
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Phase-Shift Differential, Wirtinger Calculus, Counterexamples, and Projected Gradient Descent

This module formalizes the layer-$l$ wave-domain phase-shift optimization subproblem
$(\mathcal{P}2.2)$, the exact Fréchet differential and `TauCeti.conjWirtingerDeriv` Wirtinger
conjugate gradient formulas, non-degenerate $K = 2, M = 2, N = 2, L = 2$ near-field SIM-MIMO
counterexamples to both the omitted linear term in Lemma 1 and the
literal ascent sign and Armijo criterion of Eqs. (25)–(27), and a repaired Armijo-Goldstein
projected gradient descent step with guaranteed monotone improvement of `weightedWmmseObj`, under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for `arXiv:2408.01684v1`.

## Source correspondence

* Section IV.A.4, Eqs. (25)–(27): `projUnitCircle`, `projUnitModulusVec`,
  `projAscentStep`, `quadApproxPaper`, `armijoConditionPaper`,
  `eq25_ascent_increases_phaseObj_counterexample`, `projDescentStep`, `quadMajorant`,
  `armijoDescentCondition`, `quadMajorant_projDescentStep_le`,
  `exists_armijoDescent_backtracking`, `layerPhaseObjSum_projDescentStep_le_of_armijo`,
  `weightedWmmseObj_le_projDescentStep`.
* Section IV.A.4, Lemma 1, Eqs. (28)–(31):
  `layerSimMatrix`, `layerPhaseObj`, `layerPhaseObjSum`, `layerPhaseDifferential`,
  `layerPhaseDifferentialCLM`, `layerPhaseDifferentialSum`, `layerPhaseDifferentialSumCLM`,
  `lemmaGradientPaperFormula`, `lemmaGradientLinearTerm`, `lemmaGradientRepaired`,
  `lemmaGradientSumRepaired`, `hasFDerivAt_layerPhaseObj`, `hasFDerivAt_layerPhaseObjSum`,
  `contDiff_layerPhaseObj`, `contDiff_layerPhaseObjSum`,
  `conjWirtingerDeriv_layerPhaseObj_eq_repaired`,
  `conjWirtingerDeriv_layerPhaseObjSum_eq_repaired`, `lemmaGradient_paperFormula_counterexample`.

## Formalization notes

* In Lemma 1 (Eqs. (28) and (31) of `arXiv:2408.01684v1`), the closed-form gradient omits the
  linear-term Wirtinger contribution $-\mathrm{diag}(\mathbf{J}_l^* \mathbf{E}_i^*
  \mathbf{R}_l^*)$ present in Eq. (30).
* In Section IV.A.4 (Eqs. (25)–(27)), problem $(\mathcal{P}2.2)$ minimizes $\sum_i g_i$, yet Eq.
  (25) steps in the ascent direction $+\mu_i \nabla g_j$ and Eq. (26) tests a quadratic minorant
  for ascent. `eq25_ascent_increases_phaseObj_counterexample` constructs a non-degenerate
  $K = 2, M = 2, N = 2, L = 2$ instance satisfying Eq. (26) while strictly increasing
  `layerPhaseObjSum` and strictly decreasing `weightedWmmseObj`.
-/

public section

namespace Papers.arxiv_2408_01684

open Matrix
open scoped ComplexOrder InnerProductSpace Matrix.Norms.Frobenius

/-! ### Private Helpers -/

private lemma trace_mul_diagonal_mul {N : ℕ}
    (X Y : Matrix (Fin N) (Fin N) ℂ) (δ : Fin N → ℂ) :
    (X * Matrix.diagonal δ * Y).trace = ∑ n : Fin N, (Y * X) n n * δ n := by
  rw [Matrix.trace_mul_comm (X * Matrix.diagonal δ) Y, ← Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]

private lemma map_star_mul {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin n) (Fin p) ℂ) :
    A.map star * B.map star = (A * B).map star := by
  ext i j; simp [Matrix.mul_apply]

private lemma transpose_eq_map_star_of_isHermitian {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) : Aᵀ = A.map star := by
  ext i j
  simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using
    (congr_fun (congr_fun hA.eq j) i).symm

private lemma transpose_eq_conjTranspose_map_star {N : ℕ} (G : Matrix (Fin N) (Fin N) ℂ) :
    Gᵀ = Gᴴ.map star := by
  ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]

private lemma abs_re_trace_quad_le {N : ℕ} (C D G : Matrix (Fin N) (Fin N) ℂ) :
    |((Gᴴ * C * G * D).trace).re| ≤ ‖C‖ * ‖D‖ * ‖G‖ ^ 2 := by
  have htr : (Gᴴ * C * G * D).trace = ⟪G, C * G * D⟫_ℂ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have hmul : ‖C * G * D‖ ≤ ‖C‖ * ‖G‖ * ‖D‖ :=
    (Matrix.frobenius_norm_mul (C * G) D).trans
      (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul C G) (norm_nonneg D))
  calc |((Gᴴ * C * G * D).trace).re|
      ≤ ‖(Gᴴ * C * G * D).trace‖ := Complex.abs_re_le_norm _
    _ = ‖⟪G, C * G * D⟫_ℂ‖ := congrArg norm htr
    _ ≤ ‖G‖ * ‖C * G * D‖ := norm_inner_le_norm G (C * G * D)
    _ ≤ ‖G‖ * (‖C‖ * ‖G‖ * ‖D‖) := mul_le_mul_of_nonneg_left hmul (norm_nonneg G)
    _ = ‖C‖ * ‖D‖ * ‖G‖ ^ 2 := by ring

/-! ### Layer-$l$ SIM Matrix, Objective, Differential, and Wirtinger Calculus -/

/-- End-to-end SIM response matrix $\mathbf{R}_l \mathrm{diag}(\boldsymbol{\phi}_l) \mathbf{J}_l$
parameterized by the $l$-th metasurface layer phase-shift vector $\boldsymbol{\phi}_l$. -/
def layerSimMatrix {N : ℕ} (R_l J_l : Matrix (Fin N) (Fin N) ℂ) (φ_l : Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  R_l * Matrix.diagonal φ_l * J_l

/-- Definitional expansion of `layerSimMatrix`. -/
theorem layerSimMatrix_def {N : ℕ} (R_l J_l : Matrix (Fin N) (Fin N) ℂ) (φ_l : Fin N → ℂ) :
    layerSimMatrix R_l J_l φ_l = R_l * Matrix.diagonal φ_l * J_l := by rfl

/-- Entrywise evaluation of `layerSimMatrix`. -/
@[simp, grind =]
theorem layerSimMatrix_apply {N : ℕ} (R_l J_l : Matrix (Fin N) (Fin N) ℂ) (φ_l : Fin N → ℂ)
    (r c : Fin N) :
    layerSimMatrix R_l J_l φ_l r c = (R_l * Matrix.diagonal φ_l * J_l) r c := by rfl

/-- Additivity of `layerSimMatrix` in the phase-shift vector. -/
@[simp]
theorem layerSimMatrix_add {N : ℕ} (R_l J_l : Matrix (Fin N) (Fin N) ℂ) (φ_l δ : Fin N → ℂ) :
    layerSimMatrix R_l J_l (φ_l + δ) =
      layerSimMatrix R_l J_l φ_l + layerSimMatrix R_l J_l δ := by
  have hdiag : Matrix.diagonal (φ_l + δ) = Matrix.diagonal φ_l + Matrix.diagonal δ := by
    ext i j; by_cases h : i = j <;> simp [h]
  simp only [layerSimMatrix_def, hdiag, Matrix.mul_add, Matrix.add_mul]

/-- Complex homogeneity of `layerSimMatrix` in the phase-shift vector. -/
@[simp]
theorem layerSimMatrix_smul {N : ℕ} (R_l J_l : Matrix (Fin N) (Fin N) ℂ) (c : ℂ)
    (δ : Fin N → ℂ) :
    layerSimMatrix R_l J_l (c • δ) = c • layerSimMatrix R_l J_l δ := by
  have hdiag : Matrix.diagonal (c • δ) = c • Matrix.diagonal δ := by
    ext i j; simp [Matrix.diagonal_apply]
  simp only [layerSimMatrix_def, hdiag, Matrix.mul_smul, Matrix.smul_mul]

/-- Frobenius-norm bound on `layerSimMatrix` in terms of the Euclidean norm of the layer phase
vector. -/
theorem norm_layerSimMatrix_le {N : ℕ} (R_l J_l : Matrix (Fin N) (Fin N) ℂ) (δ : Fin N → ℂ) :
    ‖layerSimMatrix R_l J_l δ‖ ≤ ‖R_l‖ * Real.sqrt (∑ n : Fin N, ‖δ n‖ ^ 2) * ‖J_l‖ := by
  rw [layerSimMatrix_def]
  have hmul : ‖R_l * Matrix.diagonal δ * J_l‖ ≤ ‖R_l‖ * ‖Matrix.diagonal δ‖ * ‖J_l‖ :=
    (Matrix.frobenius_norm_mul (R_l * Matrix.diagonal δ) J_l).trans
      (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul R_l (Matrix.diagonal δ))
        (norm_nonneg J_l))
  have hdiag : ‖Matrix.diagonal δ‖ = Real.sqrt (∑ n : Fin N, ‖δ n‖ ^ 2) := by
    rw [Matrix.frobenius_norm_diagonal, PiLp.norm_eq_of_L2]
  exact hmul.trans_eq (by rw [hdiag])

/-- Per-user layer-$l$ phase-shift objective
$g_i(\boldsymbol{\phi}_l) = \mathrm{Re}\,\mathrm{tr}(\mathbf{G}(\boldsymbol{\phi}_l)^{\mathsf{H}}
\mathbf{C}_i \mathbf{G}(\boldsymbol{\phi}_l) \mathbf{D}) -
2\,\mathrm{Re}\,\mathrm{tr}(\mathbf{E}_i \mathbf{G}(\boldsymbol{\phi}_l))$. -/
def layerPhaseObj {N : ℕ} (C_i D E_i R_l J_l : Matrix (Fin N) (Fin N) ℂ) (φ_l : Fin N → ℂ) :
    ℝ :=
  phaseSubproblemUserObj C_i D E_i (layerSimMatrix R_l J_l φ_l)

/-- Definitional expansion of `layerPhaseObj`. -/
theorem layerPhaseObj_def {N : ℕ} (C_i D E_i R_l J_l : Matrix (Fin N) (Fin N) ℂ)
    (φ_l : Fin N → ℂ) :
    layerPhaseObj C_i D E_i R_l J_l φ_l =
      phaseSubproblemUserObj C_i D E_i (layerSimMatrix R_l J_l φ_l) := by rfl

/-- Summed multi-user layer-$l$ phase-shift objective $\sum_{i=1}^K g_i(\boldsymbol{\phi}_l)$. -/
def layerPhaseObjSum {K N : ℕ} (C : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (D : Matrix (Fin N) (Fin N) ℂ) (E : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_l J_l : Matrix (Fin N) (Fin N) ℂ) (φ_l : Fin N → ℂ) : ℝ :=
  ∑ i : Fin K, layerPhaseObj (C i) D (E i) R_l J_l φ_l

/-- Definitional expansion of `layerPhaseObjSum`. -/
theorem layerPhaseObjSum_def {K N : ℕ} (C : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (D : Matrix (Fin N) (Fin N) ℂ) (E : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_l J_l : Matrix (Fin N) (Fin N) ℂ) (φ_l : Fin N → ℂ) :
    layerPhaseObjSum C D E R_l J_l φ_l =
      ∑ i : Fin K, layerPhaseObj (C i) D (E i) R_l J_l φ_l := by rfl

/-- Identification of `layerPhaseObjSum` with `phaseSubproblemSumObj` composed with
`layerSimMatrix`. -/
theorem layerPhaseObjSum_eq_phaseSubproblemSumObj {K N : ℕ}
    (C : Fin K → Matrix (Fin N) (Fin N) ℂ) (D : Matrix (Fin N) (Fin N) ℂ)
    (E : Fin K → Matrix (Fin N) (Fin N) ℂ) (R_l J_l : Matrix (Fin N) (Fin N) ℂ)
    (φ_l : Fin N → ℂ) :
    layerPhaseObjSum C D E R_l J_l φ_l =
      phaseSubproblemSumObj C D E (layerSimMatrix R_l J_l φ_l) := by
  rw [layerPhaseObjSum_def, phaseSubproblemSumObj_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [layerPhaseObj_def]

/-- First-order real directional differential of `layerPhaseObj` at $\boldsymbol{\phi}_l$ along
$\boldsymbol{\delta} \in \mathbb{C}^N$. -/
def layerPhaseDifferential {N : ℕ} (C_i D E_i R_l J_l : Matrix (Fin N) (Fin N) ℂ)
    (φ_l δ : Fin N → ℂ) : ℝ :=
  (((J_lᴴ * (Matrix.diagonal δ)ᴴ * R_lᴴ * C_i * (layerSimMatrix R_l J_l φ_l) * D) +
      ((layerSimMatrix R_l J_l φ_l)ᴴ * C_i * R_l * Matrix.diagonal δ * J_l * D)).trace).re -
    2 * ((E_i * R_l * Matrix.diagonal δ * J_l).trace).re

/-- Definitional expansion of `layerPhaseDifferential`. -/
theorem layerPhaseDifferential_def {N : ℕ} (C_i D E_i R_l J_l : Matrix (Fin N) (Fin N) ℂ)
    (φ_l δ : Fin N → ℂ) :
    layerPhaseDifferential C_i D E_i R_l J_l φ_l δ =
      (((J_lᴴ * (Matrix.diagonal δ)ᴴ * R_lᴴ * C_i * (layerSimMatrix R_l J_l φ_l) * D) +
          ((layerSimMatrix R_l J_l φ_l)ᴴ * C_i * R_l * Matrix.diagonal δ * J_l * D)).trace).re -
        2 * ((E_i * R_l * Matrix.diagonal δ * J_l).trace).re := by rfl

/-- Additivity of `layerPhaseDifferential` in the direction $\boldsymbol{\delta}$. -/
theorem layerPhaseDifferential_add {N : ℕ} (C_i D E_i R_l J_l : Matrix (Fin N) (Fin N) ℂ)
    (φ_l δ₁ δ₂ : Fin N → ℂ) :
    layerPhaseDifferential C_i D E_i R_l J_l φ_l (δ₁ + δ₂) =
      layerPhaseDifferential C_i D E_i R_l J_l φ_l δ₁ +
        layerPhaseDifferential C_i D E_i R_l J_l φ_l δ₂ := by
  have hdiag : Matrix.diagonal (δ₁ + δ₂) = Matrix.diagonal δ₁ + Matrix.diagonal δ₂ := by
    ext i j; by_cases h : i = j <;> simp [h]
  simp only [layerPhaseDifferential_def, hdiag, Matrix.conjTranspose_add, Matrix.add_mul,
    Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  ring

/-- Real homogeneity of `layerPhaseDifferential` in the direction $\boldsymbol{\delta}$. -/
theorem layerPhaseDifferential_smul {N : ℕ} (C_i D E_i R_l J_l : Matrix (Fin N) (Fin N) ℂ)
    (φ_l : Fin N → ℂ) (c : ℝ) (δ : Fin N → ℂ) :
    layerPhaseDifferential C_i D E_i R_l J_l φ_l (c • δ) =
      c * layerPhaseDifferential C_i D E_i R_l J_l φ_l δ := by
  have hdiag : Matrix.diagonal (c • δ) = (c : ℂ) • Matrix.diagonal δ := by
    ext i j; simp [Matrix.diagonal_apply, Complex.real_smul]
  simp only [layerPhaseDifferential_def, hdiag, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  ring

/-- Continuous $\mathbb{R}$-linear map realizing the Fréchet derivative of `layerPhaseObj` at
$\boldsymbol{\phi}_l$. -/
noncomputable def layerPhaseDifferentialCLM {N : ℕ}
    (C_i D E_i R_l J_l : Matrix (Fin N) (Fin N) ℂ) (φ_l : Fin N → ℂ) : (Fin N → ℂ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := layerPhaseDifferential C_i D E_i R_l J_l φ_l
      map_add' := layerPhaseDifferential_add C_i D E_i R_l J_l φ_l
      map_smul' := layerPhaseDifferential_smul C_i D E_i R_l J_l φ_l }

/-- Definitional expansion of `layerPhaseDifferentialCLM`. -/
theorem layerPhaseDifferentialCLM_def {N : ℕ}
    (C_i D E_i R_l J_l : Matrix (Fin N) (Fin N) ℂ) (φ_l : Fin N → ℂ) :
    layerPhaseDifferentialCLM C_i D E_i R_l J_l φ_l =
      LinearMap.toContinuousLinearMap
        { toFun := layerPhaseDifferential C_i D E_i R_l J_l φ_l
          map_add' := layerPhaseDifferential_add C_i D E_i R_l J_l φ_l
          map_smul' := layerPhaseDifferential_smul C_i D E_i R_l J_l φ_l } := by rfl

/-- Application of `layerPhaseDifferentialCLM` coincides with `layerPhaseDifferential`. -/
@[simp, grind =]
theorem layerPhaseDifferentialCLM_apply {N : ℕ}
    (C_i D E_i R_l J_l : Matrix (Fin N) (Fin N) ℂ) (φ_l δ : Fin N → ℂ) :
    layerPhaseDifferentialCLM C_i D E_i R_l J_l φ_l δ =
      layerPhaseDifferential C_i D E_i R_l J_l φ_l δ := by rfl

/-- Summed directional differential of `layerPhaseObjSum` across all users. -/
def layerPhaseDifferentialSum {K N : ℕ} (C : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (D : Matrix (Fin N) (Fin N) ℂ) (E : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_l J_l : Matrix (Fin N) (Fin N) ℂ) (φ_l δ : Fin N → ℂ) : ℝ :=
  ∑ i : Fin K, layerPhaseDifferential (C i) D (E i) R_l J_l φ_l δ

/-- Definitional expansion of `layerPhaseDifferentialSum`. -/
theorem layerPhaseDifferentialSum_def {K N : ℕ} (C : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (D : Matrix (Fin N) (Fin N) ℂ) (E : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_l J_l : Matrix (Fin N) (Fin N) ℂ) (φ_l δ : Fin N → ℂ) :
    layerPhaseDifferentialSum C D E R_l J_l φ_l δ =
      ∑ i : Fin K, layerPhaseDifferential (C i) D (E i) R_l J_l φ_l δ := by rfl

/-- Additivity of `layerPhaseDifferentialSum` in the direction $\boldsymbol{\delta}$. -/
theorem layerPhaseDifferentialSum_add {K N : ℕ} (C : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (D : Matrix (Fin N) (Fin N) ℂ) (E : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_l J_l : Matrix (Fin N) (Fin N) ℂ) (φ_l δ₁ δ₂ : Fin N → ℂ) :
    layerPhaseDifferentialSum C D E R_l J_l φ_l (δ₁ + δ₂) =
      layerPhaseDifferentialSum C D E R_l J_l φ_l δ₁ +
        layerPhaseDifferentialSum C D E R_l J_l φ_l δ₂ := by
  simp only [layerPhaseDifferentialSum_def, layerPhaseDifferential_add, Finset.sum_add_distrib]

/-- Real homogeneity of `layerPhaseDifferentialSum` in the direction $\boldsymbol{\delta}$. -/
theorem layerPhaseDifferentialSum_smul {K N : ℕ} (C : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (D : Matrix (Fin N) (Fin N) ℂ) (E : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_l J_l : Matrix (Fin N) (Fin N) ℂ) (φ_l : Fin N → ℂ) (c : ℝ) (δ : Fin N → ℂ) :
    layerPhaseDifferentialSum C D E R_l J_l φ_l (c • δ) =
      c * layerPhaseDifferentialSum C D E R_l J_l φ_l δ := by
  simp only [layerPhaseDifferentialSum_def, layerPhaseDifferential_smul, ← Finset.mul_sum]

/-- Continuous $\mathbb{R}$-linear map realizing the Fréchet derivative of `layerPhaseObjSum` at
$\boldsymbol{\phi}_l$. -/
noncomputable def layerPhaseDifferentialSumCLM {K N : ℕ}
    (C : Fin K → Matrix (Fin N) (Fin N) ℂ) (D : Matrix (Fin N) (Fin N) ℂ)
    (E : Fin K → Matrix (Fin N) (Fin N) ℂ) (R_l J_l : Matrix (Fin N) (Fin N) ℂ)
    (φ_l : Fin N → ℂ) : (Fin N → ℂ) →L[ℝ] ℝ :=
  ∑ i : Fin K, layerPhaseDifferentialCLM (C i) D (E i) R_l J_l φ_l

/-- Definitional expansion of `layerPhaseDifferentialSumCLM`. -/
theorem layerPhaseDifferentialSumCLM_def {K N : ℕ}
    (C : Fin K → Matrix (Fin N) (Fin N) ℂ) (D : Matrix (Fin N) (Fin N) ℂ)
    (E : Fin K → Matrix (Fin N) (Fin N) ℂ) (R_l J_l : Matrix (Fin N) (Fin N) ℂ)
    (φ_l : Fin N → ℂ) :
    layerPhaseDifferentialSumCLM C D E R_l J_l φ_l =
      ∑ i : Fin K, layerPhaseDifferentialCLM (C i) D (E i) R_l J_l φ_l := by rfl

/-- Application of `layerPhaseDifferentialSumCLM` coincides with `layerPhaseDifferentialSum`. -/
@[simp, grind =]
theorem layerPhaseDifferentialSumCLM_apply {K N : ℕ}
    (C : Fin K → Matrix (Fin N) (Fin N) ℂ) (D : Matrix (Fin N) (Fin N) ℂ)
    (E : Fin K → Matrix (Fin N) (Fin N) ℂ) (R_l J_l : Matrix (Fin N) (Fin N) ℂ)
    (φ_l δ : Fin N → ℂ) :
    layerPhaseDifferentialSumCLM C D E R_l J_l φ_l δ =
      layerPhaseDifferentialSum C D E R_l J_l φ_l δ := by
  simp only [layerPhaseDifferentialSumCLM_def, sum_apply,
    layerPhaseDifferentialCLM_apply, layerPhaseDifferentialSum_def]

/-- Quadratic-term Wirtinger conjugate gradient formula
$\mathrm{diag}(\mathbf{J}_l^* \mathbf{D}^{\mathsf{T}} \mathbf{G}^{\mathsf{T}}
\mathbf{C}_i^{\mathsf{T}} \mathbf{R}_l^*)$ matching the quadratic trace component. -/
def lemmaGradientPaperFormula {N : ℕ} (C_i D R_l J_l : Matrix (Fin N) (Fin N) ℂ)
    (φ_l : Fin N → ℂ) : Fin N → ℂ :=
  Matrix.diag (J_l.map star * Dᵀ * (layerSimMatrix R_l J_l φ_l)ᵀ * C_iᵀ * R_l.map star)

/-- Definitional expansion of `lemmaGradientPaperFormula`. -/
theorem lemmaGradientPaperFormula_def {N : ℕ} (C_i D R_l J_l : Matrix (Fin N) (Fin N) ℂ)
    (φ_l : Fin N → ℂ) :
    lemmaGradientPaperFormula C_i D R_l J_l φ_l =
      Matrix.diag
        (J_l.map star * Dᵀ * (layerSimMatrix R_l J_l φ_l)ᵀ * C_iᵀ * R_l.map star) := by rfl

/-- Entrywise evaluation of `lemmaGradientPaperFormula`. -/
@[simp, grind =]
theorem lemmaGradientPaperFormula_apply {N : ℕ} (C_i D R_l J_l : Matrix (Fin N) (Fin N) ℂ)
    (φ_l : Fin N → ℂ) (n : Fin N) :
    lemmaGradientPaperFormula C_i D R_l J_l φ_l n =
      (J_l.map star * Dᵀ * (layerSimMatrix R_l J_l φ_l)ᵀ * C_iᵀ * R_l.map star) n n := by rfl

/-- Wirtinger conjugate gradient contribution
$\mathrm{diag}(\mathbf{J}_l^* \mathbf{E}_i^* \mathbf{R}_l^*)$ arising from the linear trace
term $\mathrm{Re}\,\mathrm{tr}(\mathbf{E}_i \mathbf{G}(\boldsymbol{\phi}_l))$. -/
def lemmaGradientLinearTerm {N : ℕ} (E_i R_l J_l : Matrix (Fin N) (Fin N) ℂ) : Fin N → ℂ :=
  Matrix.diag (J_l.map star * E_i.map star * R_l.map star)

/-- Definitional expansion of `lemmaGradientLinearTerm`. -/
theorem lemmaGradientLinearTerm_def {N : ℕ} (E_i R_l J_l : Matrix (Fin N) (Fin N) ℂ) :
    lemmaGradientLinearTerm E_i R_l J_l =
      Matrix.diag (J_l.map star * E_i.map star * R_l.map star) := by rfl

/-- Entrywise evaluation of `lemmaGradientLinearTerm`. -/
@[simp, grind =]
theorem lemmaGradientLinearTerm_apply {N : ℕ} (E_i R_l J_l : Matrix (Fin N) (Fin N) ℂ)
    (n : Fin N) :
    lemmaGradientLinearTerm E_i R_l J_l n =
      (J_l.map star * E_i.map star * R_l.map star) n n := by rfl

/-- Full repaired per-user Wirtinger conjugate gradient
$\nabla_{\boldsymbol{\phi}_l} g_i(\boldsymbol{\phi}_l) =
\mathrm{diag}(\mathbf{J}_l^* \mathbf{D}^{\mathsf{T}} \mathbf{G}^{\mathsf{T}}
\mathbf{C}_i^{\mathsf{T}} \mathbf{R}_l^*) -
\mathrm{diag}(\mathbf{J}_l^* \mathbf{E}_i^* \mathbf{R}_l^*)$. -/
def lemmaGradientRepaired {N : ℕ} (C_i D E_i R_l J_l : Matrix (Fin N) (Fin N) ℂ)
    (φ_l : Fin N → ℂ) : Fin N → ℂ :=
  lemmaGradientPaperFormula C_i D R_l J_l φ_l - lemmaGradientLinearTerm E_i R_l J_l

/-- Definitional expansion of `lemmaGradientRepaired`. -/
theorem lemmaGradientRepaired_def {N : ℕ} (C_i D E_i R_l J_l : Matrix (Fin N) (Fin N) ℂ)
    (φ_l : Fin N → ℂ) :
    lemmaGradientRepaired C_i D E_i R_l J_l φ_l =
      lemmaGradientPaperFormula C_i D R_l J_l φ_l - lemmaGradientLinearTerm E_i R_l J_l := by rfl

/-- Entrywise evaluation of `lemmaGradientRepaired`. -/
@[simp, grind =]
theorem lemmaGradientRepaired_apply {N : ℕ} (C_i D E_i R_l J_l : Matrix (Fin N) (Fin N) ℂ)
    (φ_l : Fin N → ℂ) (n : Fin N) :
    lemmaGradientRepaired C_i D E_i R_l J_l φ_l n =
      lemmaGradientPaperFormula C_i D R_l J_l φ_l n -
        lemmaGradientLinearTerm E_i R_l J_l n := by rfl

/-- Summed multi-user repaired Wirtinger conjugate gradient $\sum_{i=1}^K
\nabla_{\boldsymbol{\phi}_l} g_i(\boldsymbol{\phi}_l)$. -/
def lemmaGradientSumRepaired {K N : ℕ} (C : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (D : Matrix (Fin N) (Fin N) ℂ) (E : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_l J_l : Matrix (Fin N) (Fin N) ℂ) (φ_l : Fin N → ℂ) : Fin N → ℂ :=
  ∑ i : Fin K, lemmaGradientRepaired (C i) D (E i) R_l J_l φ_l

/-- Definitional expansion of `lemmaGradientSumRepaired`. -/
theorem lemmaGradientSumRepaired_def {K N : ℕ} (C : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (D : Matrix (Fin N) (Fin N) ℂ) (E : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_l J_l : Matrix (Fin N) (Fin N) ℂ) (φ_l : Fin N → ℂ) :
    lemmaGradientSumRepaired C D E R_l J_l φ_l =
      ∑ i : Fin K, lemmaGradientRepaired (C i) D (E i) R_l J_l φ_l := by rfl

/-- Entrywise evaluation of `lemmaGradientSumRepaired`. -/
@[simp, grind =]
theorem lemmaGradientSumRepaired_apply {K N : ℕ} (C : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (D : Matrix (Fin N) (Fin N) ℂ) (E : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (R_l J_l : Matrix (Fin N) (Fin N) ℂ) (φ_l : Fin N → ℂ) (n : Fin N) :
    lemmaGradientSumRepaired C D E R_l J_l φ_l n =
      ∑ i : Fin K, lemmaGradientRepaired (C i) D (E i) R_l J_l φ_l n := by
  simp only [lemmaGradientSumRepaired_def, Finset.sum_apply]

/-- Exact second-order Taylor perturbation expansion of `layerPhaseObj` along any direction
$\boldsymbol{\delta} \in \mathbb{C}^N$ for real step $t \in \mathbb{R}$. -/
theorem layerPhaseObj_perturbation_expansion {N : ℕ}
    (C_i D E_i R_l J_l : Matrix (Fin N) (Fin N) ℂ) (φ_l δ : Fin N → ℂ) (t : ℝ) :
    layerPhaseObj C_i D E_i R_l J_l (φ_l + (t : ℂ) • δ) =
      layerPhaseObj C_i D E_i R_l J_l φ_l + t * layerPhaseDifferential C_i D E_i R_l J_l φ_l δ +
        t ^ 2 *
          (((layerSimMatrix R_l J_l δ)ᴴ * C_i * (layerSimMatrix R_l J_l δ) * D).trace).re := by
  rw [layerPhaseObj_def, layerPhaseObj_def, phaseSubproblemUserObj_def,
    phaseSubproblemUserObj_def, layerPhaseDifferential_def, layerSimMatrix_add,
    layerSimMatrix_smul]
  set G0 := layerSimMatrix R_l J_l φ_l
  set dG := layerSimMatrix R_l J_l δ
  have hdG_H : dGᴴ = J_lᴴ * (Matrix.diagonal δ)ᴴ * R_lᴴ := by
    simp only [dG, layerSimMatrix_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hdG_R : G0ᴴ * C_i * R_l * Matrix.diagonal δ * J_l * D = G0ᴴ * C_i * dG * D := by
    simp only [dG, layerSimMatrix_def, Matrix.mul_assoc]
  have hdG_E : E_i * R_l * Matrix.diagonal δ * J_l = E_i * dG := by
    simp only [dG, layerSimMatrix_def, Matrix.mul_assoc]
  rw [← hdG_H, hdG_R, hdG_E]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private lemma star_lemmaGradientPaperFormula_eq {N : ℕ}
    (C_i D R_l J_l : Matrix (Fin N) (Fin N) ℂ) (φ_l : Fin N → ℂ)
    (hC : C_i.IsHermitian) (hD : D.IsHermitian) (n : Fin N) :
    star (lemmaGradientPaperFormula C_i D R_l J_l φ_l n) =
      (J_l * D * (layerSimMatrix R_l J_l φ_l)ᴴ * C_i * R_l) n n := by
  rw [lemmaGradientPaperFormula_apply, transpose_eq_map_star_of_isHermitian hD,
    transpose_eq_conjTranspose_map_star (layerSimMatrix R_l J_l φ_l),
    transpose_eq_map_star_of_isHermitian hC]
  simp only [map_star_mul, Matrix.map_apply, star_star]

private lemma star_lemmaGradientLinearTerm_eq {N : ℕ}
    (E_i R_l J_l : Matrix (Fin N) (Fin N) ℂ) (n : Fin N) :
    star (lemmaGradientLinearTerm E_i R_l J_l n) = (J_l * E_i * R_l) n n := by
  rw [lemmaGradientLinearTerm_apply]; simp only [map_star_mul, Matrix.map_apply, star_star]

/-- When the linear matrix vanishes ($\mathbf{E}_i = \mathbf{0}$) and $\mathbf{C}_i, \mathbf{D}$
are Hermitian, `layerPhaseDifferential` is represented by the real inner product with
`lemmaGradientPaperFormula`. -/
theorem layerPhaseDifferential_eq_inner_paperFormula_of_zero {N : ℕ}
    (C_i D R_l J_l : Matrix (Fin N) (Fin N) ℂ) (φ_l δ : Fin N → ℂ)
    (hC : C_i.IsHermitian) (hD : D.IsHermitian) :
    layerPhaseDifferential C_i D 0 R_l J_l φ_l δ =
      2 * ∑ n : Fin N, (star (lemmaGradientPaperFormula C_i D R_l J_l φ_l n) * δ n).re := by
  rw [layerPhaseDifferential_def]
  set G0 := layerSimMatrix R_l J_l φ_l
  set T1 := J_lᴴ * (Matrix.diagonal δ)ᴴ * R_lᴴ * C_i * G0 * D
  set T2 := G0ᴴ * C_i * R_l * Matrix.diagonal δ * J_l * D
  have hT2_H : T2ᴴ = D * (J_lᴴ * (Matrix.diagonal δ)ᴴ * R_lᴴ * C_i * G0) := by
    simp only [T2, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hC.eq, hD.eq, Matrix.mul_assoc]
  have hT1_eq : (T1.trace).re = (T2.trace).re := by
    rw [← re_trace_conjTranspose T2, hT2_H, Matrix.trace_mul_comm D _]
  have hT2_trace : T2.trace =
      ∑ n : Fin N, star (lemmaGradientPaperFormula C_i D R_l J_l φ_l n) * δ n := by
    rw [show T2 = (G0ᴴ * C_i * R_l) * Matrix.diagonal δ * (J_l * D) by
        simp [T2, Matrix.mul_assoc], trace_mul_diagonal_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [star_lemmaGradientPaperFormula_eq C_i D R_l J_l φ_l hC hD n]
    simp only [G0, Matrix.mul_assoc]
  simp only [Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re, mul_zero, sub_zero,
    Matrix.trace_add, Complex.add_re, hT1_eq, hT2_trace, Complex.re_sum]
  ring

/-- Exact inner-product representation of `layerPhaseDifferential`: for Hermitian $\mathbf{C}_i,
$\mathbf{D}$ and arbitrary $\mathbf{E}_i$, the directional differential equals
$2\,\mathrm{Re}\,\langle \nabla_{\boldsymbol{\phi}_l} g_i(\boldsymbol{\phi}_l),
\boldsymbol{\delta} \rangle$ with gradient given by `lemmaGradientRepaired`. -/
theorem layerPhaseDifferential_eq_inner_repaired {N : ℕ}
    (C_i D E_i R_l J_l : Matrix (Fin N) (Fin N) ℂ) (φ_l δ : Fin N → ℂ)
    (hC : C_i.IsHermitian) (hD : D.IsHermitian) :
    layerPhaseDifferential C_i D E_i R_l J_l φ_l δ =
      2 * ∑ n : Fin N, (star (lemmaGradientRepaired C_i D E_i R_l J_l φ_l n) * δ n).re := by
  have hquad := layerPhaseDifferential_eq_inner_paperFormula_of_zero C_i D R_l J_l φ_l δ hC hD
  rw [layerPhaseDifferential_def] at hquad ⊢
  simp only [Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re, mul_zero, sub_zero] at hquad
  have hlin : (E_i * R_l * Matrix.diagonal δ * J_l).trace =
      ∑ n : Fin N, star (lemmaGradientLinearTerm E_i R_l J_l n) * δ n := by
    rw [trace_mul_diagonal_mul (E_i * R_l) J_l δ]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [star_lemmaGradientLinearTerm_eq E_i R_l J_l n]; simp only [Matrix.mul_assoc]
  rw [hquad, hlin, Complex.re_sum]
  simp only [lemmaGradientRepaired_apply, star_sub, sub_mul, Complex.sub_re,
    Finset.sum_sub_distrib]
  ring

/-- Exact inner-product representation of the summed directional differential
`layerPhaseDifferentialSum` via `lemmaGradientSumRepaired`. -/
theorem layerPhaseDifferentialSum_eq_inner_repaired {K N : ℕ}
    (C : Fin K → Matrix (Fin N) (Fin N) ℂ) (D : Matrix (Fin N) (Fin N) ℂ)
    (E : Fin K → Matrix (Fin N) (Fin N) ℂ) (R_l J_l : Matrix (Fin N) (Fin N) ℂ)
    (φ_l δ : Fin N → ℂ) (hC : ∀ i, (C i).IsHermitian) (hD : D.IsHermitian) :
    layerPhaseDifferentialSum C D E R_l J_l φ_l δ =
      2 * ∑ n : Fin N, (star (lemmaGradientSumRepaired C D E R_l J_l φ_l n) * δ n).re := by
  rw [layerPhaseDifferentialSum_def]
  simp_rw [layerPhaseDifferential_eq_inner_repaired _ D _ R_l J_l φ_l δ (hC _) hD]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun n _ ↦ by
    simp only [lemmaGradientSumRepaired_apply, star_sum, Finset.sum_mul, Complex.re_sum]

/-- Real Fréchet differentiability of the per-user layer-$l$ phase-shift objective `layerPhaseObj`
with derivative `layerPhaseDifferentialCLM`. -/
theorem hasFDerivAt_layerPhaseObj {N : ℕ}
    (C_i D E_i R_l J_l : Matrix (Fin N) (Fin N) ℂ) (φ_l : Fin N → ℂ) :
    HasFDerivAt (layerPhaseObj C_i D E_i R_l J_l)
      (layerPhaseDifferentialCLM C_i D E_i R_l J_l φ_l) φ_l := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem (δ : Fin N → ℂ) :
      layerPhaseObj C_i D E_i R_l J_l (φ_l + δ) - layerPhaseObj C_i D E_i R_l J_l φ_l -
          layerPhaseDifferentialCLM C_i D E_i R_l J_l φ_l δ =
        (((layerSimMatrix R_l J_l δ)ᴴ * C_i * (layerSimMatrix R_l J_l δ) * D).trace).re := by
    have hexp := layerPhaseObj_perturbation_expansion C_i D E_i R_l J_l φ_l δ 1
    simp only [Complex.ofReal_one, one_smul, one_mul, one_pow] at hexp
    rw [hexp, layerPhaseDifferentialCLM_apply]; ring
  simp_rw [hrem]
  have hbound (δ : Fin N → ℂ) :
      ‖(((layerSimMatrix R_l J_l δ)ᴴ * C_i * (layerSimMatrix R_l J_l δ) * D).trace).re‖ ≤
        (‖C_i‖ * ‖D‖ * ‖R_l‖ ^ 2 * ‖J_l‖ ^ 2 * (N : ℝ)) * (‖δ‖ * ‖δ‖) := by
    have hsum : ∑ n : Fin N, ‖δ n‖ ^ 2 ≤ (N : ℝ) * ‖δ‖ ^ 2 :=
      (Finset.sum_le_sum fun n _ ↦ pow_le_pow_left₀ (norm_nonneg _)
        (norm_le_pi_norm δ n) 2).trans_eq (by simp)
    have hsq_nn : 0 ≤ ∑ n : Fin N, ‖δ n‖ ^ 2 := Finset.sum_nonneg fun n _ ↦ sq_nonneg _
    have hGsq : ‖layerSimMatrix R_l J_l δ‖ ^ 2 ≤
        ‖R_l‖ ^ 2 * (N : ℝ) * ‖J_l‖ ^ 2 * ‖δ‖ ^ 2 := by
      have h2' := pow_le_pow_left₀ (norm_nonneg _) (norm_layerSimMatrix_le R_l J_l δ) 2
      rw [mul_pow, mul_pow, Real.sq_sqrt hsq_nn] at h2'
      exact h2'.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)) (sq_nonneg _)).trans_eq (by ring))
    calc ‖(((layerSimMatrix R_l J_l δ)ᴴ * C_i * (layerSimMatrix R_l J_l δ) * D).trace).re‖
        = |(((layerSimMatrix R_l J_l δ)ᴴ * C_i * (layerSimMatrix R_l J_l δ) * D).trace).re| :=
          Real.norm_eq_abs _
      _ ≤ ‖C_i‖ * ‖D‖ * ‖layerSimMatrix R_l J_l δ‖ ^ 2 := abs_re_trace_quad_le _ _ _
      _ ≤ ‖C_i‖ * ‖D‖ * (‖R_l‖ ^ 2 * (N : ℝ) * ‖J_l‖ ^ 2 * ‖δ‖ ^ 2) := by gcongr
      _ = (‖C_i‖ * ‖D‖ * ‖R_l‖ ^ 2 * ‖J_l‖ ^ 2 * (N : ℝ)) * (‖δ‖ * ‖δ‖) := by ring
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set K : ℝ := ‖C_i‖ * ‖D‖ * ‖R_l‖ ^ 2 * ‖J_l‖ ^ 2 * (N : ℝ)
  filter_upwards
    [Metric.ball_mem_nhds (0 : Fin N → ℂ) (div_pos hc (by positivity : 0 < K + 1))] with δ hδ
  rw [mem_ball_zero_iff] at hδ
  have h1 : K * ‖δ‖ ≤ (K + 1) * (c / (K + 1)) :=
    mul_le_mul (by linarith) hδ.le (norm_nonneg δ) (by positivity)
  calc ‖(((layerSimMatrix R_l J_l δ)ᴴ * C_i * (layerSimMatrix R_l J_l δ) * D).trace).re‖
      ≤ (K * ‖δ‖) * ‖δ‖ := (hbound δ).trans_eq (by ring)
    _ ≤ ((K + 1) * (c / (K + 1))) * ‖δ‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg δ)
    _ = c * ‖id δ‖ := by rw [mul_div_cancel₀ _ (by positivity), id_eq]

/-- Real Fréchet differentiability of the summed multi-user layer-$l$ phase-shift objective
`layerPhaseObjSum` with derivative `layerPhaseDifferentialSumCLM`. -/
theorem hasFDerivAt_layerPhaseObjSum {K N : ℕ}
    (C : Fin K → Matrix (Fin N) (Fin N) ℂ) (D : Matrix (Fin N) (Fin N) ℂ)
    (E : Fin K → Matrix (Fin N) (Fin N) ℂ) (R_l J_l : Matrix (Fin N) (Fin N) ℂ)
    (φ_l : Fin N → ℂ) :
    HasFDerivAt (layerPhaseObjSum C D E R_l J_l)
      (layerPhaseDifferentialSumCLM C D E R_l J_l φ_l) φ_l := by
  have hfun : layerPhaseObjSum C D E R_l J_l =
      fun φ ↦ ∑ i : Fin K, layerPhaseObj (C i) D (E i) R_l J_l φ := by
    ext φ; rw [layerPhaseObjSum_def]
  rw [hfun, layerPhaseDifferentialSumCLM_def]
  exact HasFDerivAt.fun_sum fun i _ ↦ hasFDerivAt_layerPhaseObj (C i) D (E i) R_l J_l φ_l

private noncomputable def layerSimMatrixCLM {N : ℕ} (R_l J_l : Matrix (Fin N) (Fin N) ℂ) :
    (Fin N → ℂ) →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := layerSimMatrix R_l J_l
      map_add' := layerSimMatrix_add R_l J_l
      map_smul' := fun c δ ↦ by
        simpa [Complex.real_smul] using layerSimMatrix_smul R_l J_l (c : ℂ) δ }

private noncomputable def conjTransposeCLM {N : ℕ} :
    Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun c A ↦ by ext i j; simp [Complex.real_smul] }

private noncomputable def reTraceCLM {N : ℕ} : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ (A.trace).re
      map_add' := fun A B ↦ by simp
      map_smul' := fun c A ↦ by simp [Complex.real_smul] }

private lemma isBoundedBilinearMap_matrixMul {N : ℕ} :
    IsBoundedBilinearMap ℝ
      (fun p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ↦ p.1 * p.2) where
  add_left := Matrix.add_mul
  smul_left c A B := smul_mul_assoc c A B
  add_right := Matrix.mul_add
  smul_right c A B := mul_smul_comm c A B
  bound := ⟨1, zero_lt_one, fun A B ↦ by
    simpa only [one_mul] using Matrix.frobenius_norm_mul A B⟩

/-- Smoothness (`ContDiff ℝ n` for every order `n : WithTop ℕ∞`, including `1`, `∞`, and `⊤`)
of the per-user layer-$l$ phase-shift objective `layerPhaseObj`. -/
theorem contDiff_layerPhaseObj {N : ℕ}
    (C_i D E_i R_l J_l : Matrix (Fin N) (Fin N) ℂ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (layerPhaseObj C_i D E_i R_l J_l) := by
  have hG : ContDiff ℝ n (layerSimMatrix R_l J_l) := (layerSimMatrixCLM R_l J_l).contDiff
  have hGH : ContDiff ℝ n (fun φ ↦ (layerSimMatrix R_l J_l φ)ᴴ) :=
    conjTransposeCLM.contDiff.comp hG
  have hmul : ∀ {f g : (Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ},
      ContDiff ℝ n f → ContDiff ℝ n g → ContDiff ℝ n (fun φ ↦ f φ * g φ) :=
    fun hf hg ↦ isBoundedBilinearMap_matrixMul.contDiff.comp (hf.prodMk hg)
  have hquad : ContDiff ℝ n
      (fun φ ↦ (((layerSimMatrix R_l J_l φ)ᴴ * C_i * (layerSimMatrix R_l J_l φ) * D).trace).re) :=
    reTraceCLM.contDiff.comp (hmul (hmul (hmul hGH contDiff_const) hG) contDiff_const)
  have hlin : ContDiff ℝ n (fun φ ↦ 2 * ((E_i * layerSimMatrix R_l J_l φ).trace).re) :=
    contDiff_const.mul (reTraceCLM.contDiff.comp (hmul contDiff_const hG))
  have heq : layerPhaseObj C_i D E_i R_l J_l =
      fun φ ↦ (((layerSimMatrix R_l J_l φ)ᴴ * C_i * (layerSimMatrix R_l J_l φ) * D).trace).re -
        2 * ((E_i * layerSimMatrix R_l J_l φ).trace).re := by
    ext φ; rw [layerPhaseObj_def, phaseSubproblemUserObj_def]
  rw [heq]; exact hquad.sub hlin

/-- Smoothness (`ContDiff ℝ n` for every order `n : WithTop ℕ∞`, including `1`, `∞`, and `⊤`)
of the summed multi-user layer-$l$ phase-shift objective `layerPhaseObjSum`. -/
theorem contDiff_layerPhaseObjSum {K N : ℕ}
    (C : Fin K → Matrix (Fin N) (Fin N) ℂ) (D : Matrix (Fin N) (Fin N) ℂ)
    (E : Fin K → Matrix (Fin N) (Fin N) ℂ) (R_l J_l : Matrix (Fin N) (Fin N) ℂ)
    {n : WithTop ℕ∞} :
    ContDiff ℝ n (layerPhaseObjSum C D E R_l J_l) := by
  have heq : layerPhaseObjSum C D E R_l J_l =
      fun φ ↦ ∑ i : Fin K, layerPhaseObj (C i) D (E i) R_l J_l φ := by
    ext φ; rw [layerPhaseObjSum_def]
  rw [heq]; exact ContDiff.sum fun i _ ↦ contDiff_layerPhaseObj (C i) D (E i) R_l J_l

private lemma sum_re_star_piSingle {N : ℕ} (w : Fin N → ℂ) (n : Fin N) :
    (∑ m : Fin N, (star (w m) * (Pi.single n 1 : Fin N → ℂ) m).re) = (w n).re ∧
      (∑ m : Fin N,
        (star (w m) * (Complex.I • (Pi.single n 1 : Fin N → ℂ)) m).re) = (w n).im := by
  refine ⟨?_, ?_⟩ <;>
  · rw [Finset.sum_eq_single n]
    · simp
    · intro m _ hm; simp [hm]
    · intro hn; exact False.elim (hn (Finset.mem_univ n))

/-- Exact Wirtinger conjugate derivative of `layerPhaseObj` along the $n$-th coordinate vector
equals the $n$-th entry of `lemmaGradientRepaired` whenever $\mathbf{C}_i$ and $\mathbf{D}$ are
Hermitian. -/
theorem conjWirtingerDeriv_layerPhaseObj_eq_repaired {N : ℕ}
    (C_i D E_i R_l J_l : Matrix (Fin N) (Fin N) ℂ) (φ_l : Fin N → ℂ)
    (hC : C_i.IsHermitian) (hD : D.IsHermitian) (n : Fin N) :
    TauCeti.conjWirtingerDeriv (fun y ↦ (layerPhaseObj C_i D E_i R_l J_l y : ℂ)) φ_l
        (Pi.single n 1) =
      lemmaGradientRepaired C_i D E_i R_l J_l φ_l n := by
  classical
  have hderiv :
      HasFDerivAt (fun y ↦ (layerPhaseObj C_i D E_i R_l J_l y : ℂ))
        (Complex.ofRealCLM.comp (layerPhaseDifferentialCLM C_i D E_i R_l J_l φ_l)) φ_l :=
    Complex.ofRealCLM.hasFDerivAt.comp φ_l (hasFDerivAt_layerPhaseObj C_i D E_i R_l J_l φ_l)
  rw [TauCeti.conjWirtingerDeriv_apply, hderiv.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    layerPhaseDifferentialCLM_apply, layerPhaseDifferential_eq_inner_repaired _ _ _ _ _ _ _ hC hD]
  obtain ⟨h1, h2⟩ := sum_re_star_piSingle (lemmaGradientRepaired C_i D E_i R_l J_l φ_l) n
  rw [h1, h2]; apply Complex.ext <;> simp [smul_eq_mul]

/-- Exact Wirtinger conjugate derivative of `layerPhaseObjSum` along the $n$-th coordinate vector
equals the $n$-th entry of `lemmaGradientSumRepaired` whenever every $\mathbf{C}_i$ and
$\mathbf{D}$ are Hermitian. -/
theorem conjWirtingerDeriv_layerPhaseObjSum_eq_repaired {K N : ℕ}
    (C : Fin K → Matrix (Fin N) (Fin N) ℂ) (D : Matrix (Fin N) (Fin N) ℂ)
    (E : Fin K → Matrix (Fin N) (Fin N) ℂ) (R_l J_l : Matrix (Fin N) (Fin N) ℂ)
    (φ_l : Fin N → ℂ) (hC : ∀ i, (C i).IsHermitian) (hD : D.IsHermitian) (n : Fin N) :
    TauCeti.conjWirtingerDeriv (fun y ↦ (layerPhaseObjSum C D E R_l J_l y : ℂ)) φ_l
        (Pi.single n 1) =
      lemmaGradientSumRepaired C D E R_l J_l φ_l n := by
  classical
  have hderiv :
      HasFDerivAt (fun y ↦ (layerPhaseObjSum C D E R_l J_l y : ℂ))
        (Complex.ofRealCLM.comp (layerPhaseDifferentialSumCLM C D E R_l J_l φ_l)) φ_l :=
    Complex.ofRealCLM.hasFDerivAt.comp φ_l (hasFDerivAt_layerPhaseObjSum C D E R_l J_l φ_l)
  rw [TauCeti.conjWirtingerDeriv_apply, hderiv.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    layerPhaseDifferentialSumCLM_apply,
    layerPhaseDifferentialSum_eq_inner_repaired _ _ _ _ _ _ _ hC hD]
  obtain ⟨h1, h2⟩ := sum_re_star_piSingle (lemmaGradientSumRepaired C D E R_l J_l φ_l) n
  rw [h1, h2]; apply Complex.ext <;> simp [smul_eq_mul]

/-! ### Unit-Circle Projection and Literal Armijo-Goldstein Ascent Definitions -/

/-- Radial projection of a complex scalar onto the unit circle $\{w \in \mathbb{C} : \|w\| = 1\}$,
mapping $0 \mapsto 1$ and $z \ne 0 \mapsto z / \|z\|$. -/
noncomputable def projUnitCircle (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / (‖z‖ : ℂ)

/-- Definitional expansion of `projUnitCircle`. -/
theorem projUnitCircle_def (z : ℂ) :
    projUnitCircle z = if z = 0 then 1 else z / (‖z‖ : ℂ) := by rfl

/-- Componentwise projection of a complex vector $\mathbf{z} \in \mathbb{C}^N$ onto the
unit-modulus torus. -/
noncomputable def projUnitModulusVec {N : ℕ} (z : Fin N → ℂ) : Fin N → ℂ :=
  fun n ↦ projUnitCircle (z n)

/-- Definitional expansion of `projUnitModulusVec`. -/
theorem projUnitModulusVec_def {N : ℕ} (z : Fin N → ℂ) :
    projUnitModulusVec z = fun n ↦ projUnitCircle (z n) := by rfl

/-- Entrywise evaluation of `projUnitModulusVec`. -/
@[simp, grind =]
theorem projUnitModulusVec_apply {N : ℕ} (z : Fin N → ℂ) (n : Fin N) :
    projUnitModulusVec z n = projUnitCircle (z n) := by rfl

/-- Every scalar projected by `projUnitCircle` has unit modulus. -/
@[simp]
theorem norm_projUnitCircle (z : ℂ) : ‖projUnitCircle z‖ = 1 := by
  rw [projUnitCircle_def]
  split_ifs with hz
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]

/-- Every component of `projUnitModulusVec z` has unit modulus. -/
theorem norm_projUnitModulusVec {N : ℕ} (z : Fin N → ℂ) (n : Fin N) :
    ‖projUnitModulusVec z n‖ = 1 :=
  norm_projUnitCircle (z n)

/-- Complex numbers on the unit circle are fixed by `projUnitCircle`. -/
theorem projUnitCircle_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : projUnitCircle z = z := by
  have hne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  simp [projUnitCircle_def, hne, hz]

/-- Vectors on the unit-modulus torus are fixed by `projUnitModulusVec`. -/
theorem projUnitModulusVec_of_norm_eq_one {N : ℕ} {φ : Fin N → ℂ} (hφ : IsUnitModulus φ) :
    projUnitModulusVec φ = φ :=
  funext fun n ↦ projUnitCircle_of_norm_eq_one ((isUnitModulus_iff φ).mp hφ n)

/-- Every projected vector lies in the feasible unit-modulus torus `unitModulusTorus N`. -/
theorem projUnitModulusVec_mem_unitModulusTorus {N : ℕ} (z : Fin N → ℂ) :
    projUnitModulusVec z ∈ unitModulusTorus N :=
  (mem_unitModulusTorus_iff _).mpr ((isUnitModulus_iff _).mpr (norm_projUnitModulusVec z))

/-- Distance from any $z \in \mathbb{C}$ to its unit-circle projection is $|\|z\| - 1|$. -/
theorem norm_sub_projUnitCircle (z : ℂ) : ‖z - projUnitCircle z‖ = |‖z‖ - 1| := by
  rw [projUnitCircle_def]
  split_ifs with hz
  · simp [hz]
  · have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have hfactor : z - z / (‖z‖ : ℂ) = (((‖z‖ - 1 : ℝ) : ℂ)) * (z / (‖z‖ : ℂ)) := by
      push_cast; rw [sub_mul, one_mul, mul_div_cancel₀ z hnorm]
    rw [hfactor, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz), mul_one]

/-- Metric projection optimality on the complex unit circle. -/
theorem norm_sub_projUnitCircle_le (z w : ℂ) (hw : ‖w‖ = 1) :
    ‖z - projUnitCircle z‖ ≤ ‖z - w‖ := by
  rw [norm_sub_projUnitCircle, ← hw]; exact abs_norm_sub_norm_le z w

/-- Metric projection optimality on the unit-modulus torus `unitModulusTorus N`. -/
theorem sum_norm_sq_sub_projUnitModulusVec_le {N : ℕ} (z φ : Fin N → ℂ)
    (hφ : IsUnitModulus φ) :
    (∑ n : Fin N, ‖z n - projUnitModulusVec z n‖ ^ 2) ≤ ∑ n : Fin N, ‖z n - φ n‖ ^ 2 :=
  Finset.sum_le_sum fun n _ ↦ pow_le_pow_left₀ (norm_nonneg _)
    (norm_sub_projUnitCircle_le (z n) (φ n) ((isUnitModulus_iff φ).mp hφ n)) 2

/-- Literal projected gradient ascent step
$P_{\Phi_l}(\boldsymbol{\phi}_l + \mu \nabla_{\boldsymbol{\phi}_l} g(\boldsymbol{\phi}_l))$. -/
noncomputable def projAscentStep {N : ℕ} (φ_l grad : Fin N → ℂ) (μ : ℝ) : Fin N → ℂ :=
  projUnitModulusVec (φ_l + (μ : ℂ) • grad)

/-- Definitional expansion of `projAscentStep`. -/
theorem projAscentStep_def {N : ℕ} (φ_l grad : Fin N → ℂ) (μ : ℝ) :
    projAscentStep φ_l grad μ = projUnitModulusVec (φ_l + (μ : ℂ) • grad) := by rfl

/-- Every component produced by `projAscentStep` has unit modulus. -/
@[simp]
theorem norm_projAscentStep {N : ℕ} (φ_l grad : Fin N → ℂ) (μ : ℝ) (n : Fin N) :
    ‖projAscentStep φ_l grad μ n‖ = 1 :=
  norm_projUnitModulusVec _ n

/-- Quadratic minorant $B_\mu(\boldsymbol{\phi}_l; \mathbf{x})$ used in the literal
Armijo-Goldstein ascent test. -/
noncomputable def quadApproxPaper {N : ℕ} (g_val : ℝ) (φ_l grad x : Fin N → ℂ) (μ : ℝ) : ℝ :=
  g_val + (∑ n : Fin N, (star (grad n) * (x n - φ_l n)).re) -
    (1 / μ) * (∑ n : Fin N, ‖x n - φ_l n‖ ^ 2)

/-- Definitional expansion of `quadApproxPaper`. -/
theorem quadApproxPaper_def {N : ℕ} (g_val : ℝ) (φ_l grad x : Fin N → ℂ) (μ : ℝ) :
    quadApproxPaper g_val φ_l grad x μ =
      g_val + (∑ n : Fin N, (star (grad n) * (x n - φ_l n)).re) -
        (1 / μ) * (∑ n : Fin N, ‖x n - φ_l n‖ ^ 2) := by rfl

/-- Evaluation of `quadApproxPaper` at the base point $\mathbf{x} = \boldsymbol{\phi}_l$. -/
@[simp]
theorem quadApproxPaper_self {N : ℕ} (g_val : ℝ) (φ_l grad : Fin N → ℂ) (μ : ℝ) :
    quadApproxPaper g_val φ_l grad φ_l μ = g_val := by simp [quadApproxPaper_def]

/-- Literal Armijo-Goldstein ascent line search inequality
$g(\boldsymbol{\phi}_l^{i+1}) \ge B_{T_i \bar{\kappa}^{m_i}}(\boldsymbol{\phi}_l^i;
\boldsymbol{\phi}_l^{i+1})$. -/
def armijoConditionPaper {N : ℕ} (g : (Fin N → ℂ) → ℝ) (grad : Fin N → ℂ)
    (φ_l : Fin N → ℂ) (T_i κ_bar : ℝ) (m_i : ℕ) : Prop :=
  quadApproxPaper (g φ_l) φ_l grad (projAscentStep φ_l grad (T_i * κ_bar ^ m_i))
      (T_i * κ_bar ^ m_i) ≤
    g (projAscentStep φ_l grad (T_i * κ_bar ^ m_i))

/-- Definitional expansion of `armijoConditionPaper`. -/
theorem armijoConditionPaper_def {N : ℕ} (g : (Fin N → ℂ) → ℝ) (grad : Fin N → ℂ)
    (φ_l : Fin N → ℂ) (T_i κ_bar : ℝ) (m_i : ℕ) :
    armijoConditionPaper g grad φ_l T_i κ_bar m_i =
      (quadApproxPaper (g φ_l) φ_l grad (projAscentStep φ_l grad (T_i * κ_bar ^ m_i))
          (T_i * κ_bar ^ m_i) ≤
        g (projAscentStep φ_l grad (T_i * κ_bar ^ m_i))) := by rfl

/-- Characterization of `armijoConditionPaper`. -/
@[simp, grind =]
theorem armijoConditionPaper_iff {N : ℕ} (g : (Fin N → ℂ) → ℝ) (grad : Fin N → ℂ)
    (φ_l : Fin N → ℂ) (T_i κ_bar : ℝ) (m_i : ℕ) :
    armijoConditionPaper g grad φ_l T_i κ_bar m_i ↔
      quadApproxPaper (g φ_l) φ_l grad (projAscentStep φ_l grad (T_i * κ_bar ^ m_i))
          (T_i * κ_bar ^ m_i) ≤
        g (projAscentStep φ_l grad (T_i * κ_bar ^ m_i)) := by rfl

/-! ### Layer-Update Factor Preservation -/

/-- Updating layer $l$'s phase-shift vector preserves the left SIM layer factor $\mathbf{R}_l$. -/
theorem simLeftFactor_update_self {N m : ℕ} (Φ : Fin (m + 1) → Fin N → ℂ)
    (W : Fin m → Matrix (Fin N) (Fin N) ℂ) (l : Fin (m + 1)) (φ_next : Fin N → ℂ) :
    simLeftFactor m (Function.update Φ l φ_next) W l = simLeftFactor m Φ W l := by
  induction m with
  | zero => rw [simLeftFactor_zero_layers, simLeftFactor_zero_layers]
  | succ m ih =>
      refine Fin.lastCases (by rw [simLeftFactor_last, simLeftFactor_last]) (fun l' ↦ ?_) l
      rw [simLeftFactor_castSucc, simLeftFactor_castSucc]
      have hlast : Function.update Φ (Fin.castSucc l') φ_next (Fin.last (m + 1)) =
          Φ (Fin.last (m + 1)) :=
        Function.update_of_ne (Fin.castSucc_lt_last l').ne' φ_next Φ
      have hcomp : Function.update Φ (Fin.castSucc l') φ_next ∘ Fin.castSucc =
          Function.update (Φ ∘ Fin.castSucc) l' φ_next := by
        funext j; simp [Function.update_apply, Fin.castSucc_inj]
      rw [hlast, hcomp, ih (Φ ∘ Fin.castSucc) (W ∘ Fin.castSucc) l']

/-- Updating layer $l$'s phase-shift vector preserves the right SIM layer factor
$\mathbf{J}_l$. -/
theorem simRightFactor_update_self {N m : ℕ} (Φ : Fin (m + 1) → Fin N → ℂ)
    (W : Fin m → Matrix (Fin N) (Fin N) ℂ) (l : Fin (m + 1)) (φ_next : Fin N → ℂ) :
    simRightFactor m (Function.update Φ l φ_next) W l = simRightFactor m Φ W l := by
  induction m with
  | zero => rw [simRightFactor_zero_layers, simRightFactor_zero_layers]
  | succ m ih =>
      refine Fin.lastCases ?_ (fun l' ↦ ?_) l
      · rw [simRightFactor_last, simRightFactor_last]
        have hcomp : Function.update Φ (Fin.last (m + 1)) φ_next ∘ Fin.castSucc =
            Φ ∘ Fin.castSucc := by
          funext j; simp [(Fin.castSucc_lt_last j).ne]
        rw [hcomp]
      · rw [simRightFactor_castSucc, simRightFactor_castSucc]
        have hcomp : Function.update Φ (Fin.castSucc l') φ_next ∘ Fin.castSucc =
            Function.update (Φ ∘ Fin.castSucc) l' φ_next := by
          funext j; simp [Function.update_apply, Fin.castSucc_inj]
        rw [hcomp, ih (Φ ∘ Fin.castSucc) (W ∘ Fin.castSucc) l']

/-- Replacing layer $l$'s phase-shift vector in `simChain` yields `layerSimMatrix` evaluated at
the unchanged layer-$l$ factors $\mathbf{R}_l, \mathbf{J}_l$. -/
theorem simChain_update_eq_layerSimMatrix {N m : ℕ} (Φ : Fin (m + 1) → Fin N → ℂ)
    (W : Fin m → Matrix (Fin N) (Fin N) ℂ) (l : Fin (m + 1)) (φ_next : Fin N → ℂ) :
    simChain m (Function.update Φ l φ_next) W =
      layerSimMatrix (simLeftFactor m Φ W l) (simRightFactor m Φ W l) φ_next := by
  rw [simChain_eq_mul_layer m (Function.update Φ l φ_next) W l,
    simLeftFactor_update_self, simRightFactor_update_self, Function.update_self,
    phaseShiftMatrix_def, layerSimMatrix_def]

/-! ### Non-Degenerate $K=2, M=2, N=2, L=2$ Counterexample Helpers -/

private noncomputable def ceUserX (k : Fin 2) : ℝ := if k = 0 then 5 else 9

private noncomputable def ceDist (k m n : Fin 2) : ℝ :=
  nearFieldDist (userAntennaPos (ceUserX k) 0 12 m.1) (simElementPos 2 12 0 0 n.1)

private noncomputable def ceH (k : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  nearFieldLoSMatrix 1 (ceDist k)

private noncomputable def cePhi : Fin 2 → Fin 2 → ℂ := ![![1, Complex.I], ![1, 1]]
private noncomputable def ceW : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
private noncomputable def ceA0 : ℝ := 1 / (20 * Real.pi)
private noncomputable def ceB0 : ℝ := 1 / (52 * Real.pi)
private noncomputable def ceA1 : ℝ := 1 / (36 * Real.pi)
private noncomputable def ceB1 : ℝ := 1 / (60 * Real.pi)

private lemma ceDist_eq :
    (ceDist 0 0 0 = 5 ∧ ceDist 0 0 1 = 13 ∧ ceDist 0 1 0 = 13 ∧ ceDist 0 1 1 = 5) ∧
    (ceDist 1 0 0 = 9 ∧ ceDist 1 0 1 = 15 ∧ ceDist 1 1 0 = 15 ∧ ceDist 1 1 1 = 9) := by
  have hstep (k m n : Fin 2) (d : ℝ) (hd : 0 ≤ d)
      (hsq : ceUserX k ^ 2 +
        ((m.1 : ℝ) * 12 - (simColCoord 2 n.1 : ℝ) * 12) ^ 2 +
        ((simRowCoord 2 n.1 : ℝ) * 12) ^ 2 = d ^ 2) : ceDist k m n = d := by
    have h1 := nearFieldDist_sq_eq 2 12 0 0 (ceUserX k) 0 12 m.1 n.1
    have hnn : 0 ≤ ceDist k m n := nearFieldDist_nonneg _ _
    change ceDist k m n ^ 2 = _ at h1
    simp only [add_zero] at h1; rw [hsq] at h1
    nlinarith [sq_nonneg (ceDist k m n - d)]
  refine ⟨⟨hstep 0 0 0 5 (by norm_num) ?_, hstep 0 0 1 13 (by norm_num) ?_,
      hstep 0 1 0 13 (by norm_num) ?_, hstep 0 1 1 5 (by norm_num) ?_⟩,
    ⟨hstep 1 0 0 9 (by norm_num) ?_, hstep 1 0 1 15 (by norm_num) ?_,
      hstep 1 1 0 15 (by norm_num) ?_, hstep 1 1 1 9 (by norm_num) ?_⟩⟩
    <;> simp [ceUserX, simColCoord_def, simRowCoord_def] <;> norm_num

private lemma nearFieldLoSEntry_one_nat (n : ℕ) :
    nearFieldLoSEntry 1 (n : ℝ) = ((1 / (4 * Real.pi * (n : ℝ)) : ℝ) : ℂ) := by
  rw [nearFieldLoSEntry_def, freeSpacePathLoss_def]
  have hexp : Complex.exp (-Complex.I * ((2 * Real.pi * (n : ℝ) / 1 : ℝ) : ℂ)) = 1 := by
    have hneg : -Complex.I * ((2 * Real.pi * (n : ℝ) / 1 : ℝ) : ℂ) =
        -((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by push_cast; ring
    rw [hneg, Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I, inv_one]
  rw [hexp, mul_one]

private lemma ceLoS_of_eq {d c : ℝ} {n : ℕ} (hd : d = (n : ℝ))
    (hc : (1 / (4 * Real.pi * (n : ℝ)) : ℝ) = c) :
    nearFieldLoSEntry 1 d = (c : ℂ) := by
  rw [hd, nearFieldLoSEntry_one_nat, hc]

private lemma ceH0_apply (m n : Fin 2) :
    ceH 0 m n = if m = n then (ceA0 : ℂ) else (ceB0 : ℂ) := by
  obtain ⟨⟨h00, h01, h10, h11⟩, _⟩ := ceDist_eq
  rw [ceH, nearFieldLoSMatrix_apply]
  fin_cases m <;> fin_cases n
  · exact ceLoS_of_eq (n := 5) (h00.trans (by norm_num)) (by simp [ceA0]; ring)
  · exact ceLoS_of_eq (n := 13) (h01.trans (by norm_num)) (by simp [ceB0]; ring)
  · exact ceLoS_of_eq (n := 13) (h10.trans (by norm_num)) (by simp [ceB0]; ring)
  · exact ceLoS_of_eq (n := 5) (h11.trans (by norm_num)) (by simp [ceA0]; ring)

private lemma ceH1_apply (m n : Fin 2) :
    ceH 1 m n = if m = n then (ceA1 : ℂ) else (ceB1 : ℂ) := by
  obtain ⟨_, ⟨h00, h01, h10, h11⟩⟩ := ceDist_eq
  rw [ceH, nearFieldLoSMatrix_apply]
  fin_cases m <;> fin_cases n
  · exact ceLoS_of_eq (n := 9) (h00.trans (by norm_num)) (by simp [ceA1]; ring)
  · exact ceLoS_of_eq (n := 15) (h01.trans (by norm_num)) (by simp [ceB1]; ring)
  · exact ceLoS_of_eq (n := 15) (h10.trans (by norm_num)) (by simp [ceB1]; ring)
  · exact ceLoS_of_eq (n := 9) (h11.trans (by norm_num)) (by simp [ceA1]; ring)

private lemma cePhi_isUnitModulus : ∀ l_idx, IsUnitModulus (cePhi l_idx) := by
  intro l_idx; rw [isUnitModulus_iff]; intro n
  fin_cases l_idx <;> fin_cases n <;> simp [cePhi]

private lemma ceLeftFactor_eq_one : simLeftFactor 1 cePhi ceW 0 = 1 := by
  rw [show (0 : Fin 2) = Fin.castSucc 0 from rfl, simLeftFactor_castSucc,
    simLeftFactor_zero_layers, mul_one]
  have hΦ1 : cePhi (Fin.last 1) = ![1, 1] := rfl
  rw [hΦ1, phaseShiftMatrix_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp [ceW]

private lemma satisfiesPowerConstraint_one_two :
    SatisfiesPowerConstraint (fun _ : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 4 := by
  rw [satisfiesPowerConstraint_iff]
  have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ^ 2 = 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]; simp [Fin.sum_univ_two]; norm_num
  simp [h1]; norm_num

/-! ### Non-Degenerate $K=2, M=2, N=2, L=2$ Counterexamples to Source Formulas -/

/-- Non-degenerate $K = 2, M = 2, N = 2, L = 2$ near-field SIM-MIMO counterexample showing that
the omitted linear term $\mathrm{diag}(\mathbf{J}_l^* \mathbf{E}_i^* \mathbf{R}_l^*)$ makes
`lemmaGradientPaperFormula` disagree with both `layerPhaseDifferential` and
`lemmaGradientRepaired`. -/
theorem lemmaGradient_paperFormula_counterexample :
    let lam : ℝ := 1
    let σ : ℝ := 1
    let P_max : ℝ := 4
    let η : Fin 2 → ℝ := fun _ ↦ 1
    let Z : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let U : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let W1 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let W : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let Φ : Fin 2 → Fin 2 → ℂ := ![![1, Complex.I], ![1, 1]]
    let l : Fin 2 := 0
    let x_u : Fin 2 → ℝ := fun k ↦ if k = 0 then 5 else 9
    let r : Fin 2 → Fin 2 → Fin 2 → ℝ := fun k m n ↦
      nearFieldDist (userAntennaPos (x_u k) 0 12 m.1) (simElementPos 2 12 0 0 n.1)
    let H : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ nearFieldLoSMatrix lam (r k)
    let R_l := simLeftFactor 1 Φ W l
    let J_l := simRightFactor 1 Φ W l
    let C := fun k ↦ phaseQuadLeftMatrix (η k) (H k) (U k) (Z k)
    let D := phaseQuadRightMatrix W1 P
    let E := fun k ↦ phaseLinMatrix (η k) (W1 k) (P k) (Z k) (U k) (H k)
    let δ : Fin 2 → ℂ := ![1, 0]
    (0 < lam ∧ 0 < σ) ∧
      (∀ k, 0 < η k ∧ (Z k).PosDef ∧ (P k).PosDef) ∧
      SatisfiesPowerConstraint P P_max ∧
      (∀ l_idx, IsUnitModulus (Φ l_idx)) ∧
      simChain 1 Φ W = R_l * phaseShiftMatrix (Φ l) * J_l ∧
      layerPhaseDifferential (C 0) D (E 0) R_l J_l (Φ l) δ ≠
        2 * ∑ n : Fin 2, (star (lemmaGradientPaperFormula (C 0) D R_l J_l (Φ l) n) * δ n).re ∧
      lemmaGradientPaperFormula (C 0) D R_l J_l (Φ l) ≠
        lemmaGradientRepaired (C 0) D (E 0) R_l J_l (Φ l) := by
  intro lam σ P_max η Z U P W1 W Φ l x_u r H R_l J_l C D E δ
  have hΦ : ∀ l_idx, IsUnitModulus (Φ l_idx) := cePhi_isUnitModulus
  have hR : R_l = 1 := ceLeftFactor_eq_one
  have hJ : J_l = 1 := simRightFactor_zero 1 Φ W
  have hE0 : E 0 = ceH 0 := by
    ext i j; simp [E, phaseLinMatrix_def, η, W1, P, Z, U, H, r, x_u, ceH, ceDist, ceUserX, lam]
  have hlin0 : lemmaGradientLinearTerm (E 0) R_l J_l 0 = (ceA0 : ℂ) := by
    rw [lemmaGradientLinearTerm_apply, hR, hJ, hE0]; simp [ceH0_apply]
  have ha0_pos : 0 < ceA0 := by rw [ceA0]; positivity
  refine ⟨⟨zero_lt_one, zero_lt_one⟩, fun _ ↦ ⟨zero_lt_one, Matrix.PosDef.one, Matrix.PosDef.one⟩,
    satisfiesPowerConstraint_one_two, hΦ, simChain_eq_mul_layer 1 Φ W l, ?_, ?_⟩
  · have hC0 : (C 0).IsHermitian :=
      isHermitian_phaseQuadLeftMatrix (η 0) (H 0) (U 0) (Z 0) Matrix.PosDef.one.isHermitian
    have hD : D.IsHermitian := isHermitian_phaseQuadRightMatrix W1 P
    rw [layerPhaseDifferential_eq_inner_repaired (C 0) D (E 0) R_l J_l (Φ l) δ hC0 hD]
    have hδ0 : δ 0 = 1 := rfl
    have hδ1 : δ 1 = 0 := rfl
    have hdiff :
        2 * ∑ n : Fin 2, (star (lemmaGradientRepaired (C 0) D (E 0) R_l J_l (Φ l) n) * δ n).re =
          2 * ∑ n : Fin 2,
            (star (lemmaGradientPaperFormula (C 0) D R_l J_l (Φ l) n) * δ n).re - 2 * ceA0 := by
      simp_rw [Fin.sum_univ_two, lemmaGradientRepaired_apply]
      rw [hδ0, hδ1, hlin0]; simp; ring
    rw [hdiff]; linarith
  · intro hEq
    have h0 := congr_fun hEq 0
    rw [lemmaGradientRepaired_apply, eq_comm, sub_eq_self, hlin0, Complex.ofReal_eq_zero] at h0
    exact ha0_pos.ne' h0

/-- Non-degenerate $K = 2, M = 2, N = 2, L = 2$ near-field SIM-MIMO counterexample showing that
the literal projected gradient ascent step and quadratic minorant test yield a feasible point
passing the line search criterion while strictly increasing `layerPhaseObjSum` and strictly
decreasing `weightedWmmseObj`. -/
theorem eq25_ascent_increases_phaseObj_counterexample :
    let lam : ℝ := 1
    let σ : ℝ := 1
    let P_max : ℝ := 4
    let T_i : ℝ := 2
    let κ_bar : ℝ := 1 / 2
    let m_i : ℕ := 1
    let η : Fin 2 → ℝ := fun _ ↦ 1
    let Z : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let U : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let W1 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let W : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let Φ : Fin 2 → Fin 2 → ℂ := ![![1, Complex.I], ![1, 1]]
    let l : Fin 2 := 0
    let x_u : Fin 2 → ℝ := fun k ↦ if k = 0 then 5 else 9
    let r : Fin 2 → Fin 2 → Fin 2 → ℝ := fun k m n ↦
      nearFieldDist (userAntennaPos (x_u k) 0 12 m.1) (simElementPos 2 12 0 0 n.1)
    let H : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ nearFieldLoSMatrix lam (r k)
    let R_l := simLeftFactor 1 Φ W l
    let J_l := simRightFactor 1 Φ W l
    let C := fun k ↦ phaseQuadLeftMatrix (η k) (H k) (U k) (Z k)
    let D := phaseQuadRightMatrix W1 P
    let E := fun k ↦ phaseLinMatrix (η k) (W1 k) (P k) (Z k) (U k) (H k)
    let grad := lemmaGradientSumRepaired C D E R_l J_l (Φ l)
    let φ_next := projAscentStep (Φ l) grad (T_i * κ_bar ^ m_i)
    (0 < lam ∧ 0 < σ ∧ 0 < T_i ∧ 0 < κ_bar ∧ κ_bar < 1 ∧ 1 ≤ m_i) ∧
      (∀ k, 0 < η k ∧ (Z k).PosDef ∧ (P k).PosDef) ∧
      SatisfiesPowerConstraint P P_max ∧
      (∀ l_idx, IsUnitModulus (Φ l_idx)) ∧
      IsUnitModulus φ_next ∧
      armijoConditionPaper (layerPhaseObjSum C D E R_l J_l) grad (Φ l) T_i κ_bar m_i ∧
      layerPhaseObjSum C D E R_l J_l (Φ l) < layerPhaseObjSum C D E R_l J_l φ_next ∧
      weightedWmmseObj η H (simChain 1 (Function.update Φ l φ_next) W) W1 P σ Z U <
        weightedWmmseObj η H (simChain 1 Φ W) W1 P σ Z U := by
  intro lam σ P_max T_i κ_bar m_i η Z U P W1 W Φ l x_u r H R_l J_l C D E grad φ_next
  have hΦ : ∀ l_idx, IsUnitModulus (Φ l_idx) := cePhi_isUnitModulus
  have hφ_next_unit : IsUnitModulus φ_next :=
    (isUnitModulus_iff _).mpr (norm_projAscentStep (Φ l) grad (T_i * κ_bar ^ m_i))
  have hR : R_l = 1 := ceLeftFactor_eq_one
  have hJ : J_l = 1 := simRightFactor_zero 1 Φ W
  have hD : D = (2 : ℂ) • 1 := by
    rw [show D = phaseQuadRightMatrix W1 P from rfl, phaseQuadRightMatrix_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [W1, P]
  have hH0 : H 0 = ceH 0 := rfl
  have hH1 : H 1 = ceH 1 := rfl
  have hE0_diag : ∀ n : Fin 2, E 0 n n = (ceA0 : ℂ) := fun n ↦ by
    simp [E, phaseLinMatrix_def, η, W1, P, Z, U, hH0, ceH0_apply]
  have hE1_diag : ∀ n : Fin 2, E 1 n n = (ceA1 : ℂ) := fun n ↦ by
    simp [E, phaseLinMatrix_def, η, W1, P, Z, U, hH1, ceH1_apply]
  set c_diag : ℝ := (ceA0 ^ 2 + ceB0 ^ 2) + (ceA1 ^ 2 + ceB1 ^ 2)
  set e_diag : ℝ := ceA0 + ceA1
  have hC0_diag : ∀ n : Fin 2, C 0 n n = ((ceA0 ^ 2 + ceB0 ^ 2 : ℝ) : ℂ) := fun n ↦ by
    rw [show C 0 = phaseQuadLeftMatrix (η 0) (H 0) (U 0) (Z 0) from rfl, phaseQuadLeftMatrix_def]
    fin_cases n <;> simp [η, U, Z, hH0, Matrix.mul_apply, Fin.sum_univ_two, ceH0_apply, sq]; ring
  have hC1_diag : ∀ n : Fin 2, C 1 n n = ((ceA1 ^ 2 + ceB1 ^ 2 : ℝ) : ℂ) := fun n ↦ by
    rw [show C 1 = phaseQuadLeftMatrix (η 1) (H 1) (U 1) (Z 1) from rfl, phaseQuadLeftMatrix_def]
    fin_cases n <;> simp [η, U, Z, hH1, Matrix.mul_apply, Fin.sum_univ_two, ceH1_apply, sq]; ring
  have ha0_pos : 0 < ceA0 := by rw [ceA0]; positivity
  have ha1_pos : 0 < ceA1 := by rw [ceA1]; positivity
  have hc_pos : 0 < c_diag := by
    nlinarith [sq_pos_of_pos ha0_pos, sq_nonneg ceB0, sq_nonneg ceA1, sq_nonneg ceB1]
  have he_pos : 0 < e_diag := by linarith
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have ha0_ub : ceA0 ≤ 1 / 40 := by rw [ceA0]; gcongr; linarith
  have ha1_ub : ceA1 ≤ 1 / 72 := by rw [ceA1]; gcongr; linarith
  have h2c_lt_e : 2 * c_diag < e_diag := by
    have hb0 : ceB0 < ceA0 := by rw [ceA0, ceB0]; gcongr; norm_num
    have hb1 : ceB1 < ceA1 := by rw [ceA1, ceB1]; gcongr; norm_num
    have hb0_nn : 0 ≤ ceB0 := by rw [ceB0]; positivity
    have hb1_nn : 0 ≤ ceB1 := by rw [ceB1]; positivity
    have hq0 : 2 * (ceA0 ^ 2 + ceB0 ^ 2) < ceA0 := by nlinarith
    have hq1 : 2 * (ceA1 ^ 2 + ceB1 ^ 2) < ceA1 := by nlinarith
    linarith
  have hφ0 : Φ l 0 = 1 := rfl
  have hφ1 : Φ l 1 = Complex.I := rfl
  have hμ_eq : T_i * κ_bar ^ m_i = 1 := by norm_num [T_i, κ_bar, m_i]
  have hμ_c : ((T_i * κ_bar ^ m_i : ℝ) : ℂ) = 1 := by rw [hμ_eq, Complex.ofReal_one]
  have hmap1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).map star = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp
  have hgrad_entry (i n : Fin 2) :
      lemmaGradientRepaired (C i) D (E i) R_l J_l (Φ l) n =
        2 * (Φ l n * C i n n) - star (E i n n) := by
    rw [lemmaGradientRepaired_apply, lemmaGradientPaperFormula_apply,
      lemmaGradientLinearTerm_apply, hR, hJ, hD, hmap1, layerSimMatrix_def]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.diagonal_transpose, Matrix.mul_smul, Matrix.smul_mul]
    fin_cases n <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hgrad0 : grad 0 = ((2 * c_diag - e_diag : ℝ) : ℂ) := by
    rw [show grad = lemmaGradientSumRepaired C D E R_l J_l (Φ l) from rfl,
      lemmaGradientSumRepaired_apply, Fin.sum_univ_two, hgrad_entry 0 0, hgrad_entry 1 0, hφ0,
      hC0_diag 0, hC1_diag 0, hE0_diag 0, hE1_diag 0]
    simp [c_diag, e_diag]; ring
  have hgrad1 : grad 1 = (-e_diag : ℂ) + ((2 * c_diag : ℝ) : ℂ) * Complex.I := by
    rw [show grad = lemmaGradientSumRepaired C D E R_l J_l (Φ l) from rfl,
      lemmaGradientSumRepaired_apply, Fin.sum_univ_two, hgrad_entry 0 1, hgrad_entry 1 1, hφ1,
      hC0_diag 1, hC1_diag 1, hE0_diag 1, hE1_diag 1]
    simp [c_diag, e_diag]; ring
  have hnext0 : φ_next 0 = 1 := by
    have hval : 0 < 1 + (2 * c_diag - e_diag) := by linarith
    have hz0 : (Φ l + ((T_i * κ_bar ^ m_i : ℝ) : ℂ) • grad) 0 =
        ((1 + (2 * c_diag - e_diag) : ℝ) : ℂ) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hμ_c, one_mul, hφ0, hgrad0]
      push_cast; ring
    have hne : (((1 + (2 * c_diag - e_diag) : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hval.ne'
    rw [show φ_next = projAscentStep (Φ l) grad (T_i * κ_bar ^ m_i) from rfl,
      projAscentStep_def, projUnitModulusVec_apply, hz0, projUnitCircle_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne), Complex.norm_real,
      Real.norm_of_nonneg hval.le]
    exact div_self hne
  set z₁ : ℂ := (-e_diag : ℂ) + ((1 + 2 * c_diag : ℝ) : ℂ) * Complex.I
  have hz₁_eq : (Φ l + ((T_i * κ_bar ^ m_i : ℝ) : ℂ) • grad) 1 = z₁ := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hμ_c, one_mul, hφ1, hgrad1, z₁]
    push_cast; ring
  have hz₁_ne : z₁ ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp [z₁] at hre; linarith
  have hz₁_norm_pos : 0 < ‖z₁‖ := norm_pos_iff.mpr hz₁_ne
  have hz₁_gt : 1 + 2 * c_diag < ‖z₁‖ := by
    have hsq : (1 + 2 * c_diag) ^ 2 < ‖z₁‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, show z₁ = ((-e_diag : ℝ) : ℂ) +
        ((1 + 2 * c_diag : ℝ) : ℂ) * Complex.I by simp [z₁], Complex.normSq_add_mul_I]
      nlinarith [sq_pos_of_pos he_pos]
    nlinarith
  set w : ℂ := φ_next 1
  have hw_eq : w = z₁ / (‖z₁‖ : ℂ) := by
    change projAscentStep (Φ l) grad (T_i * κ_bar ^ m_i) 1 = _
    rw [projAscentStep_def, projUnitModulusVec_apply, hz₁_eq, projUnitCircle_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hz₁_ne)]
  have hw_re_neg : w.re < 0 := by
    rw [hw_eq, Complex.div_ofReal_re, show z₁.re = -e_diag by simp [z₁]]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr he_pos) hz₁_norm_pos
  have hw_im_lt : w.im < 1 := by
    rw [hw_eq, Complex.div_ofReal_im, show z₁.im = 1 + 2 * c_diag by simp [z₁]]
    exact (div_lt_one hz₁_norm_pos).mpr hz₁_gt
  have hquad_eq (φ : Fin 2 → ℂ) (hφu : IsUnitModulus φ) :
      (∑ i : Fin 2,
          (((layerSimMatrix R_l J_l φ)ᴴ * C i * layerSimMatrix R_l J_l φ * D).trace).re) =
        2 * (2 * c_diag) := by
    have hunit_mul (i n : Fin 2) :
        ((Matrix.diagonal φ)ᴴ * C i * Matrix.diagonal φ) n n = C i n n := by
      have hss := star_mul_self_of_norm_eq_one ((isUnitModulus_iff φ).mp hφu n)
      have hdiag : ((Matrix.diagonal φ)ᴴ * C i * Matrix.diagonal φ) n n =
          (star (φ n) * φ n) * C i n n := by
        fin_cases n <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      rw [hdiag, hss, one_mul]
    have htr (i : Fin 2) :
        ((Matrix.diagonal φ)ᴴ * C i * Matrix.diagonal φ).trace = C i 0 0 + C i 1 1 := by
      rw [Matrix.trace, Fin.sum_univ_two]; simp only [Matrix.diag_apply, hunit_mul]
    simp only [layerSimMatrix_def, hR, hJ, Matrix.one_mul, Matrix.mul_one, hD, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, htr, Fin.sum_univ_two, hC0_diag, hC1_diag, c_diag]
    simp [sq]; ring
  have hobj_eq : layerPhaseObjSum C D E R_l J_l φ_next =
      layerPhaseObjSum C D E R_l J_l (Φ l) - 2 * e_diag * w.re := by
    have hexpand (φ : Fin 2 → ℂ) (hφu : IsUnitModulus φ) :
        layerPhaseObjSum C D E R_l J_l φ =
          2 * (2 * c_diag) - 2 * ∑ i : Fin 2, ((E i * Matrix.diagonal φ).trace).re := by
      rw [layerPhaseObjSum_def]
      simp only [layerPhaseObj_def, phaseSubproblemUserObj_def, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hquad_eq φ hφu]
      congr 2; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [layerSimMatrix_def, hR, hJ, Matrix.one_mul, Matrix.mul_one]
    have htr_diff :
        (∑ i : Fin 2, ((E i * Matrix.diagonal φ_next).trace).re) -
          (∑ i : Fin 2, ((E i * Matrix.diagonal (Φ l)).trace).re) = e_diag * w.re := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Fin.sum_univ_two,
        Complex.add_re, hE0_diag, hE1_diag, hnext0, hφ0, hφ1, show φ_next 1 = w from rfl]
      simp [e_diag]; ring
    rw [hexpand φ_next hφ_next_unit, hexpand (Φ l) (hΦ l)]; linarith
  have ht1 : e_diag * w.re < 0 := mul_neg_of_pos_of_neg he_pos hw_re_neg
  have ht2 : 2 * c_diag * (w.im - 1) < 0 := by nlinarith
  have hobj_lt :
      layerPhaseObjSum C D E R_l J_l (Φ l) < layerPhaseObjSum C D E R_l J_l φ_next := by linarith
  have harm : armijoConditionPaper (layerPhaseObjSum C D E R_l J_l) grad (Φ l) T_i κ_bar m_i := by
    rw [armijoConditionPaper_iff]
    change quadApproxPaper (layerPhaseObjSum C D E R_l J_l (Φ l)) (Φ l) grad φ_next
        (T_i * κ_bar ^ m_i) ≤ layerPhaseObjSum C D E R_l J_l φ_next
    rw [quadApproxPaper_def, hμ_eq, div_one, one_mul]
    have hinner : (∑ n : Fin 2, (star (grad n) * (φ_next n - Φ l n)).re) =
        -e_diag * w.re + 2 * c_diag * (w.im - 1) := by
      rw [Fin.sum_univ_two, hnext0, hφ0, sub_self, mul_zero, Complex.zero_re, zero_add, hgrad1,
        hφ1, show φ_next 1 = w from rfl]; simp
    have hnorm_sq : 0 ≤ ∑ n : Fin 2, ‖φ_next n - Φ l n‖ ^ 2 :=
      Finset.sum_nonneg fun n _ ↦ sq_nonneg _
    rw [hinner, hobj_eq]; linarith
  have hwmmse :
      weightedWmmseObj η H (simChain 1 (Function.update Φ l φ_next) W) W1 P σ Z U <
        weightedWmmseObj η H (simChain 1 Φ W) W1 P σ Z U := by
    have hZ : ∀ k, (Z k).IsHermitian := fun _ ↦ Matrix.PosDef.one.isHermitian
    rw [weightedWmmseObj_eq_const_sub_phaseSubproblemSumObj η H _ W1 P σ Z U hZ,
      weightedWmmseObj_eq_const_sub_phaseSubproblemSumObj η H (simChain 1 Φ W) W1 P σ Z U hZ]
    have hG0 : simChain 1 Φ W = layerSimMatrix R_l J_l (Φ l) := by
      rw [simChain_eq_mul_layer 1 Φ W l, layerSimMatrix_def, phaseShiftMatrix_def]
    rw [hG0, simChain_update_eq_layerSimMatrix Φ W l φ_next,
      ← layerPhaseObjSum_eq_phaseSubproblemSumObj, ← layerPhaseObjSum_eq_phaseSubproblemSumObj]
    linarith
  refine ⟨⟨zero_lt_one, zero_lt_one, by norm_num [T_i], by norm_num [κ_bar], by norm_num [κ_bar],
    by norm_num [m_i]⟩, fun _ ↦ ⟨zero_lt_one, Matrix.PosDef.one, Matrix.PosDef.one⟩,
    satisfiesPowerConstraint_one_two, hΦ, hφ_next_unit, harm, hobj_lt, hwmmse⟩

/-! ### Repaired Armijo-Goldstein Projected Gradient Descent and WMMSE Monotonicity -/

/-- Repaired projected gradient descent update
$\boldsymbol{\phi}_l^{i+1} = P_{\Phi_l}(\boldsymbol{\phi}_l^i - \mu \nabla_{\boldsymbol{\phi}_l}
g(\boldsymbol{\phi}_l^i))$ for minimization of the layer-$l$ phase-shift objective. -/
noncomputable def projDescentStep {N : ℕ} (φ_l grad : Fin N → ℂ) (μ : ℝ) : Fin N → ℂ :=
  projUnitModulusVec (φ_l - (μ : ℂ) • grad)

/-- Definitional expansion of `projDescentStep`. -/
theorem projDescentStep_def {N : ℕ} (φ_l grad : Fin N → ℂ) (μ : ℝ) :
    projDescentStep φ_l grad μ = projUnitModulusVec (φ_l - (μ : ℂ) • grad) := by rfl

/-- Every component produced by `projDescentStep` has unit modulus. -/
@[simp]
theorem norm_projDescentStep {N : ℕ} (φ_l grad : Fin N → ℂ) (μ : ℝ) (n : Fin N) :
    ‖projDescentStep φ_l grad μ n‖ = 1 :=
  norm_projUnitModulusVec _ n

/-- Every iterate produced by `projDescentStep` lies in `unitModulusTorus N`. -/
theorem projDescentStep_mem_unitModulusTorus {N : ℕ} (φ_l grad : Fin N → ℂ) (μ : ℝ) :
    projDescentStep φ_l grad μ ∈ unitModulusTorus N :=
  projUnitModulusVec_mem_unitModulusTorus _

/-- Quadratic majorant
$Q_\mu(\boldsymbol{\phi}_l; \mathbf{x}) = g(\boldsymbol{\phi}_l) +
2\,\mathrm{Re}\,\langle \nabla_{\boldsymbol{\phi}_l} g(\boldsymbol{\phi}_l),
\mathbf{x} - \boldsymbol{\phi}_l \rangle + \frac{1}{\mu} \|\mathbf{x} - \boldsymbol{\phi}_l\|_2^2$
for descent backtracking. -/
noncomputable def quadMajorant {N : ℕ} (g_val : ℝ) (φ_l grad x : Fin N → ℂ) (μ : ℝ) : ℝ :=
  g_val + 2 * (∑ n : Fin N, (star (grad n) * (x n - φ_l n)).re) +
    (1 / μ) * (∑ n : Fin N, ‖x n - φ_l n‖ ^ 2)

/-- Definitional expansion of `quadMajorant`. -/
theorem quadMajorant_def {N : ℕ} (g_val : ℝ) (φ_l grad x : Fin N → ℂ) (μ : ℝ) :
    quadMajorant g_val φ_l grad x μ =
      g_val + 2 * (∑ n : Fin N, (star (grad n) * (x n - φ_l n)).re) +
        (1 / μ) * (∑ n : Fin N, ‖x n - φ_l n‖ ^ 2) := by rfl

/-- Evaluation of `quadMajorant` at the base point $\mathbf{x} = \boldsymbol{\phi}_l$. -/
@[simp]
theorem quadMajorant_self {N : ℕ} (g_val : ℝ) (φ_l grad : Fin N → ℂ) (μ : ℝ) :
    quadMajorant g_val φ_l grad φ_l μ = g_val := by simp [quadMajorant_def]

/-- Repaired Armijo-Goldstein descent line search inequality
$g(\boldsymbol{\phi}_l^{i+1}) \le Q_{T_i \bar{\kappa}^{m_i}}(\boldsymbol{\phi}_l^i;
\boldsymbol{\phi}_l^{i+1})$. -/
def armijoDescentCondition {N : ℕ} (g : (Fin N → ℂ) → ℝ) (grad : Fin N → ℂ)
    (φ_l : Fin N → ℂ) (T_i κ_bar : ℝ) (m_i : ℕ) : Prop :=
  g (projDescentStep φ_l grad (T_i * κ_bar ^ m_i)) ≤
    quadMajorant (g φ_l) φ_l grad (projDescentStep φ_l grad (T_i * κ_bar ^ m_i))
      (T_i * κ_bar ^ m_i)

/-- Definitional expansion of `armijoDescentCondition`. -/
theorem armijoDescentCondition_def {N : ℕ} (g : (Fin N → ℂ) → ℝ) (grad : Fin N → ℂ)
    (φ_l : Fin N → ℂ) (T_i κ_bar : ℝ) (m_i : ℕ) :
    armijoDescentCondition g grad φ_l T_i κ_bar m_i =
      (g (projDescentStep φ_l grad (T_i * κ_bar ^ m_i)) ≤
        quadMajorant (g φ_l) φ_l grad (projDescentStep φ_l grad (T_i * κ_bar ^ m_i))
          (T_i * κ_bar ^ m_i)) := by rfl

/-- Characterization of `armijoDescentCondition`. -/
@[simp, grind =]
theorem armijoDescentCondition_iff {N : ℕ} (g : (Fin N → ℂ) → ℝ) (grad : Fin N → ℂ)
    (φ_l : Fin N → ℂ) (T_i κ_bar : ℝ) (m_i : ℕ) :
    armijoDescentCondition g grad φ_l T_i κ_bar m_i ↔
      g (projDescentStep φ_l grad (T_i * κ_bar ^ m_i)) ≤
        quadMajorant (g φ_l) φ_l grad (projDescentStep φ_l grad (T_i * κ_bar ^ m_i))
          (T_i * κ_bar ^ m_i) := by rfl

/-- Projection descent increment bound: at any unit-modulus vector $\boldsymbol{\phi}_l$ and step
size $\mu > 0$, the quadratic majorant increment along `projDescentStep` is non-positive. -/
theorem quadMajorant_projDescentStep_diff_le {N : ℕ} {φ_l : Fin N → ℂ} (grad : Fin N → ℂ)
    {μ : ℝ} (hφ : IsUnitModulus φ_l) (hμ : 0 < μ) :
    2 * (∑ n : Fin N, (star (grad n) * (projDescentStep φ_l grad μ n - φ_l n)).re) +
        (1 / μ) * (∑ n : Fin N, ‖projDescentStep φ_l grad μ n - φ_l n‖ ^ 2) ≤ 0 := by
  set z : Fin N → ℂ := φ_l - (μ : ℂ) • grad
  set x : Fin N → ℂ := projDescentStep φ_l grad μ
  have hopt := sum_norm_sq_sub_projUnitModulusVec_le z φ_l hφ
  change (∑ n : Fin N, ‖z n - x n‖ ^ 2) ≤ ∑ n : Fin N, ‖z n - φ_l n‖ ^ 2 at hopt
  have hterm_lhs (n : Fin N) : ‖z n - x n‖ ^ 2 =
      ‖x n - φ_l n‖ ^ 2 + 2 * μ * (star (grad n) * (x n - φ_l n)).re +
        ‖(μ : ℂ) * grad n‖ ^ 2 := by
    rw [show z n - x n = -((x n - φ_l n) + (μ : ℂ) * grad n) by simp [z]; ring,
      norm_neg, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    have hre : ((x n - φ_l n) * (starRingEnd ℂ) ((μ : ℂ) * grad n)).re =
        μ * (star (grad n) * (x n - φ_l n)).re := by
      rw [map_mul, Complex.conj_ofReal, ← Complex.star_def,
        show (x n - φ_l n) * ((μ : ℂ) * star (grad n)) =
          (μ : ℂ) * (star (grad n) * (x n - φ_l n)) by ring,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hre]; ring
  have hterm_rhs (n : Fin N) : ‖z n - φ_l n‖ ^ 2 = ‖(μ : ℂ) * grad n‖ ^ 2 := by
    rw [show z n - φ_l n = -((μ : ℂ) * grad n) by simp [z], norm_neg]
  simp_rw [hterm_lhs, hterm_rhs, Finset.sum_add_distrib, ← Finset.mul_sum] at hopt
  have hle : (∑ n : Fin N, ‖x n - φ_l n‖ ^ 2) +
      2 * μ * ∑ n : Fin N, (star (grad n) * (x n - φ_l n)).re ≤ 0 := by linarith
  calc 2 * (∑ n : Fin N, (star (grad n) * (x n - φ_l n)).re) +
        (1 / μ) * (∑ n : Fin N, ‖x n - φ_l n‖ ^ 2)
      = ((∑ n : Fin N, ‖x n - φ_l n‖ ^ 2) +
          2 * μ * ∑ n : Fin N, (star (grad n) * (x n - φ_l n)).re) / μ := by
        field_simp [hμ.ne']; ring
    _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle hμ.le

/-- Majorant non-positivity at the projected gradient descent step:
$Q_\mu(\boldsymbol{\phi}_l; P_{\Phi_l}(\boldsymbol{\phi}_l - \mu \mathbf{g})) \le
g(\boldsymbol{\phi}_l)$. -/
theorem quadMajorant_projDescentStep_le {N : ℕ} (g_val : ℝ) {φ_l : Fin N → ℂ} (grad : Fin N → ℂ)
    {μ : ℝ} (hφ : IsUnitModulus φ_l) (hμ : 0 < μ) :
    quadMajorant g_val φ_l grad (projDescentStep φ_l grad μ) μ ≤ g_val := by
  rw [quadMajorant_def]; have hdiff := quadMajorant_projDescentStep_diff_le grad hφ hμ; linarith

/-- Frobenius-norm quadratic Lipschitz constant for `layerPhaseObjSum`. -/
noncomputable def phaseObjLipschitzConst {K N : ℕ}
    (C : Fin K → Matrix (Fin N) (Fin N) ℂ) (D R_l J_l : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (∑ i : Fin K, ‖C i‖ * ‖D‖) * ‖R_l‖ ^ 2 * ‖J_l‖ ^ 2

/-- Definitional expansion of `phaseObjLipschitzConst`. -/
theorem phaseObjLipschitzConst_def {K N : ℕ}
    (C : Fin K → Matrix (Fin N) (Fin N) ℂ) (D R_l J_l : Matrix (Fin N) (Fin N) ℂ) :
    phaseObjLipschitzConst C D R_l J_l =
      (∑ i : Fin K, ‖C i‖ * ‖D‖) * ‖R_l‖ ^ 2 * ‖J_l‖ ^ 2 := by rfl

/-- Non-negativity of `phaseObjLipschitzConst`. -/
theorem phaseObjLipschitzConst_nonneg {K N : ℕ}
    (C : Fin K → Matrix (Fin N) (Fin N) ℂ) (D R_l J_l : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ phaseObjLipschitzConst C D R_l J_l := by
  rw [phaseObjLipschitzConst_def]; positivity

/-- Quadratic descent upper bound on `layerPhaseObjSum` with explicit Lipschitz constant
`phaseObjLipschitzConst C D R_l J_l`. -/
theorem layerPhaseObjSum_add_le {K N : ℕ}
    (C : Fin K → Matrix (Fin N) (Fin N) ℂ) (D : Matrix (Fin N) (Fin N) ℂ)
    (E : Fin K → Matrix (Fin N) (Fin N) ℂ) (R_l J_l : Matrix (Fin N) (Fin N) ℂ)
    (φ_l δ : Fin N → ℂ) (hC : ∀ i, (C i).IsHermitian) (hD : D.IsHermitian) :
    layerPhaseObjSum C D E R_l J_l (φ_l + δ) ≤
      layerPhaseObjSum C D E R_l J_l φ_l +
        2 * ∑ n : Fin N, (star (lemmaGradientSumRepaired C D E R_l J_l φ_l n) * δ n).re +
        phaseObjLipschitzConst C D R_l J_l * ∑ n : Fin N, ‖δ n‖ ^ 2 := by
  have hexp (i : Fin K) : layerPhaseObj (C i) D (E i) R_l J_l (φ_l + δ) =
      layerPhaseObj (C i) D (E i) R_l J_l φ_l +
        layerPhaseDifferential (C i) D (E i) R_l J_l φ_l δ +
        (((layerSimMatrix R_l J_l δ)ᴴ * C i * layerSimMatrix R_l J_l δ * D).trace).re := by
    simpa only [Complex.ofReal_one, one_smul, one_mul, one_pow] using
      layerPhaseObj_perturbation_expansion (C i) D (E i) R_l J_l φ_l δ 1
  rw [layerPhaseObjSum_def, layerPhaseObjSum_def]
  simp_rw [hexp, Finset.sum_add_distrib]
  rw [← layerPhaseDifferentialSum_def,
    layerPhaseDifferentialSum_eq_inner_repaired C D E R_l J_l φ_l δ hC hD]
  have hGsq : ‖layerSimMatrix R_l J_l δ‖ ^ 2 ≤
      ‖R_l‖ ^ 2 * (∑ n : Fin N, ‖δ n‖ ^ 2) * ‖J_l‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_layerSimMatrix_le R_l J_l δ) 2
    have hnn : 0 ≤ ∑ n : Fin N, ‖δ n‖ ^ 2 := Finset.sum_nonneg fun n _ ↦ sq_nonneg _
    rwa [mul_pow, mul_pow, Real.sq_sqrt hnn] at h1
  set dG := layerSimMatrix R_l J_l δ
  have hquad : (∑ i : Fin K, ((dGᴴ * C i * dG * D).trace).re) ≤
      phaseObjLipschitzConst C D R_l J_l * ∑ n : Fin N, ‖δ n‖ ^ 2 := by
    calc (∑ i : Fin K, ((dGᴴ * C i * dG * D).trace).re)
        ≤ ∑ i : Fin K, |((dGᴴ * C i * dG * D).trace).re| :=
            Finset.sum_le_sum fun i _ ↦ le_abs_self _
      _ ≤ ∑ i : Fin K, ‖C i‖ * ‖D‖ * ‖dG‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ abs_re_trace_quad_le (C i) D dG
      _ = (∑ i : Fin K, ‖C i‖ * ‖D‖) * ‖dG‖ ^ 2 := by rw [Finset.sum_mul]
      _ ≤ (∑ i : Fin K, ‖C i‖ * ‖D‖) * (‖R_l‖ ^ 2 * (∑ n : Fin N, ‖δ n‖ ^ 2) * ‖J_l‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hGsq (by positivity)
      _ = phaseObjLipschitzConst C D R_l J_l * ∑ n : Fin N, ‖δ n‖ ^ 2 := by
          rw [phaseObjLipschitzConst_def]; ring
  linarith

/-- Finite-step termination of Armijo-Goldstein backtracking line search for the repaired
projected gradient descent step on `layerPhaseObjSum`. -/
theorem exists_armijoDescent_backtracking {K N : ℕ}
    (C : Fin K → Matrix (Fin N) (Fin N) ℂ) (D : Matrix (Fin N) (Fin N) ℂ)
    (E : Fin K → Matrix (Fin N) (Fin N) ℂ) (R_l J_l : Matrix (Fin N) (Fin N) ℂ)
    (φ_l : Fin N → ℂ) {T_i κ_bar : ℝ}
    (hC : ∀ i, (C i).IsHermitian) (hD : D.IsHermitian)
    (hT : 0 < T_i) (hκ₁ : 0 < κ_bar) (hκ₂ : κ_bar < 1) :
    ∃ m_i : ℕ, 1 ≤ m_i ∧
      armijoDescentCondition (layerPhaseObjSum C D E R_l J_l)
        (lemmaGradientSumRepaired C D E R_l J_l φ_l) φ_l T_i κ_bar m_i := by
  set L : ℝ := phaseObjLipschitzConst C D R_l J_l
  have hL_nn : 0 ≤ L := phaseObjLipschitzConst_nonneg C D R_l J_l
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 1 / (T_i * (L + 1))) hκ₂
  refine ⟨m₀ + 1, Nat.succ_le_succ (Nat.zero_le m₀), ?_⟩
  rw [armijoDescentCondition_iff]
  set μ : ℝ := T_i * κ_bar ^ (m₀ + 1)
  have hμ_pos : 0 < μ := mul_pos hT (pow_pos hκ₁ (m₀ + 1))
  have hpow_le : κ_bar ^ (m₀ + 1) ≤ κ_bar ^ m₀ := by
    rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hκ₁.le m₀) hκ₂.le
  have hμ_le : μ ≤ 1 / (L + 1) :=
    ((mul_lt_mul_of_pos_left (lt_of_le_of_lt hpow_le hm₀) hT).trans_eq
      (by field_simp [hT.ne'])).le
  have hL_le_inv : L ≤ 1 / μ := by
    have h1 := (le_div_iff₀ (by positivity : 0 < L + 1)).mp hμ_le
    have hL1 : L + 1 ≤ 1 / μ := (le_div_iff₀ hμ_pos).mpr (by linarith)
    linarith
  set grad := lemmaGradientSumRepaired C D E R_l J_l φ_l
  set x := projDescentStep φ_l grad μ
  have hadd := layerPhaseObjSum_add_le C D E R_l J_l φ_l (x - φ_l) hC hD
  rw [add_sub_cancel] at hadd; simp only [Pi.sub_apply] at hadd
  have hquad_le : L * ∑ n : Fin N, ‖x n - φ_l n‖ ^ 2 ≤
      (1 / μ) * ∑ n : Fin N, ‖x n - φ_l n‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hL_le_inv (Finset.sum_nonneg fun n _ ↦ sq_nonneg _)
  rw [quadMajorant_def]; linarith

/-- Any repaired Armijo-Goldstein descent step from a unit-modulus vector decreases or preserves
`layerPhaseObjSum`. -/
theorem layerPhaseObjSum_projDescentStep_le_of_armijo {K N : ℕ}
    (C : Fin K → Matrix (Fin N) (Fin N) ℂ) (D : Matrix (Fin N) (Fin N) ℂ)
    (E : Fin K → Matrix (Fin N) (Fin N) ℂ) (R_l J_l : Matrix (Fin N) (Fin N) ℂ)
    {φ_l : Fin N → ℂ} (grad : Fin N → ℂ) {μ : ℝ}
    (hφ : IsUnitModulus φ_l) (hμ : 0 < μ)
    (harm : layerPhaseObjSum C D E R_l J_l (projDescentStep φ_l grad μ) ≤
      quadMajorant (layerPhaseObjSum C D E R_l J_l φ_l) φ_l grad (projDescentStep φ_l grad μ) μ) :
    layerPhaseObjSum C D E R_l J_l (projDescentStep φ_l grad μ) ≤
      layerPhaseObjSum C D E R_l J_l φ_l :=
  harm.trans (quadMajorant_projDescentStep_le _ grad hφ hμ)

/-- Guaranteed monotone non-decrease of the weighted WMMSE objective `weightedWmmseObj` under a
repaired layer-$l$ Armijo-Goldstein projected gradient descent update. -/
theorem weightedWmmseObj_le_projDescentStep {K M N m : ℕ} (η : Fin K → ℝ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (Φ : Fin (m + 1) → Fin N → ℂ)
    (W : Fin m → Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (σ : ℝ)
    (Z U : Fin K → Matrix (Fin M) (Fin M) ℂ) (l : Fin (m + 1))
    (grad : Fin N → ℂ) {μ : ℝ}
    (hZ : ∀ k, (Z k).IsHermitian) (hΦ : IsUnitModulus (Φ l)) (hμ : 0 < μ)
    (harm :
      let C := fun k ↦ phaseQuadLeftMatrix (η k) (H k) (U k) (Z k)
      let D := phaseQuadRightMatrix W1 P
      let E := fun k ↦ phaseLinMatrix (η k) (W1 k) (P k) (Z k) (U k) (H k)
      let R_l := simLeftFactor m Φ W l
      let J_l := simRightFactor m Φ W l
      let φ_next := projDescentStep (Φ l) grad μ
      layerPhaseObjSum C D E R_l J_l φ_next ≤
        quadMajorant (layerPhaseObjSum C D E R_l J_l (Φ l)) (Φ l) grad φ_next μ) :
    weightedWmmseObj η H (simChain m Φ W) W1 P σ Z U ≤
      weightedWmmseObj η H
        (simChain m (Function.update Φ l (projDescentStep (Φ l) grad μ)) W) W1 P σ Z U := by
  set C := fun k ↦ phaseQuadLeftMatrix (η k) (H k) (U k) (Z k)
  set D := phaseQuadRightMatrix W1 P
  set E := fun k ↦ phaseLinMatrix (η k) (W1 k) (P k) (Z k) (U k) (H k)
  set R_l := simLeftFactor m Φ W l
  set J_l := simRightFactor m Φ W l
  set φ_next := projDescentStep (Φ l) grad μ
  have hphase := layerPhaseObjSum_projDescentStep_le_of_armijo C D E R_l J_l grad hΦ hμ harm
  have hG0 : simChain m Φ W = layerSimMatrix R_l J_l (Φ l) := by
    rw [simChain_eq_mul_layer m Φ W l, layerSimMatrix_def, phaseShiftMatrix_def]
  have hG1 := simChain_update_eq_layerSimMatrix Φ W l φ_next
  rw [weightedWmmseObj_eq_const_sub_phaseSubproblemSumObj η H (simChain m Φ W) W1 P σ Z U hZ,
    weightedWmmseObj_eq_const_sub_phaseSubproblemSumObj η H
      (simChain m (Function.update Φ l φ_next) W) W1 P σ Z U hZ,
    hG0, hG1, ← layerPhaseObjSum_eq_phaseSubproblemSumObj,
    ← layerPhaseObjSum_eq_phaseSubproblemSumObj]
  linarith

end Papers.arxiv_2408_01684
