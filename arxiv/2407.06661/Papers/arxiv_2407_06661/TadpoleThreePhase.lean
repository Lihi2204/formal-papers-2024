module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Eric Bonnetier, Alessandro
   Duca, "Networks of sign-changing metamaterials: existence and spectral properties",
   arXiv:2407.06661 (v1), https://arxiv.org/abs/2407.06661. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2407_06661.Defs
public import Papers.arxiv_2407_06661.IntervalLifts

/-!
# Three-Edge Tadpole Metamaterial Networks: Transmission Matrix and Well-Posedness

This module formalizes the stationary conductivity problem on three-edge tadpole-shaped metric
graphs under standard Lean axioms, covering Section 4.2 of Ammari--Bonnetier--Duca
(`arXiv:2407.06661v1`):

* Variational formulation on `ThreeTadpoleH10` and `ThreeTadpoleH1`, strong `H²` Kirchhoff
  integration-by-parts equivalence, and the `5 × 5` internal-vertex transmission matrix `M` and its
  exact determinant `-((k₀ / L₀ + k₁ / L₁) * (k₂ / L₂))`.
* Two-parameter harmonic loop/tail decomposition, explicit involutive $T$-coercivity under
  `k₀ / L₀ + k₁ / L₁ ≠ 0`, resonance sharpness via a nonzero harmonic circulation state when
  `k₀ / L₀ + k₁ / L₁ = 0`, equilateral (Theorem 4.3) and general (Corollary 4.4) well-posedness,
  plus a counterexample and sharp repair for pure-Neumann zero-mean solvability (Remark 4.5).

## Main declarations

* Variational formulation, `H²` equivalence, and `5 × 5` vertex transmission matrix:
  `Papers.arxiv_2407_06661.threeTadpoleFormConst`,
  `Papers.arxiv_2407_06661.IsThreeTadpoleWeakSolution`,
  `Papers.arxiv_2407_06661.threeTadpoleLoopState`,
  `Papers.arxiv_2407_06661.threeTadpoleTailState`,
  `Papers.arxiv_2407_06661.threeTadpoleFormConst_eq_sum_neg_secondDeriv_iff`,
  `Papers.arxiv_2407_06661.threeTadpoleMatrix`,
  `Papers.arxiv_2407_06661.threeTadpoleMatrix_det`, and
  `Papers.arxiv_2407_06661.threeTadpoleMatrix_det_equilateral`.
* $T$-coercivity, resonance sharpness, equilateral and general well-posedness, and pure-Neumann
  counterexample and repair:
  `Papers.arxiv_2407_06661.exists_ne_zero_threeTadpole_of_loop_resonant`,
  `Papers.arxiv_2407_06661.isTCoercive_threeTadpoleFormConst`,
  `Papers.arxiv_2407_06661.threeTadpoleMatrix_det_ne_zero_iff_isTCoercive`,
  `Papers.arxiv_2407_06661.existsUnique_threeTadpole_equilateral`,
  `Papers.arxiv_2407_06661.existsUnique_threeTadpole_general`,
  `Papers.arxiv_2407_06661.threeTadpoleNeumannFormConst`,
  `Papers.arxiv_2407_06661.threeTadpoleConstOneState`,
  `Papers.arxiv_2407_06661.threeTadpoleTotalIntegral`,
  `Papers.arxiv_2407_06661.exists_ne_zero_threeTadpoleNeumann_zeroMean_of_loop_resonant`, and
  `Papers.arxiv_2407_06661.existsUnique_threeTadpoleNeumann_zeroMean`.

## Source correspondence

* Section 4.2 (`\eqref{mainxT_weird}`, `\eqref{1}`--`\eqref{4}`, Theorem 4.3
  `\label{th_tadpole_weird}`, Corollary 4.4 `\label{th_tadpole_weirdbis}`, Remark 4.5, Remark 4.6):
  three-edge tadpole vertex matrix, $T$-coercivity, resonance sharpness, and pure-Neumann analysis.

## Formalization Notes

* In Section 4.2, Remark 4.5 (`arXiv:2407.06661v1`, p. 15) states that replacing the external
  Dirichlet condition on the three-edge tadpole by a Neumann condition yields existence and
  uniqueness for zero-mean sources independently of the conductivities. Unlike a star graph, the
  two-edge head loop retains a zero-mean circulation mode whenever `k₀ / L₀ + k₁ / L₁ = 0`
  (`exists_ne_zero_threeTadpoleNeumann_zeroMean_of_loop_resonant`); unique zero-mean solvability
  holds under the sharp head-loop non-resonance condition `k₀ / L₀ + k₁ / L₁ ≠ 0`
  (`existsUnique_threeTadpoleNeumann_zeroMean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2407_06661

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace

/-! ### Three-edge tadpole bilinear form, strong `H²` equivalence, and `5 × 5` vertex matrix -/

private def threeTadpoleH10DerivProj (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) (j : Fin 3) :
    ThreeTadpoleH10 L hL →L[ℝ] EdgeL2 (L j) :=
  (edgeDerivL2 (L j)).comp ((starH1HatProj L j).comp (threeTadpoleH10Submodule L hL).subtypeL)

/-- Continuous bilinear form on `ThreeTadpoleH10 L hL` for edgewise-constant conductivities
`k : Fin 3 → ℝ`, sending `(ψ, φ)` to `∑ j : Fin 3, k j * ⟪ψ_j', φ_j'⟫_{L²(0, L_j)}`. -/
def threeTadpoleFormConst (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) (k : Fin 3 → ℝ) :
    ThreeTadpoleH10 L hL →L[ℝ] ThreeTadpoleH10 L hL →L[ℝ] ℝ :=
  ∑ j : Fin 3, k j •
    ((((innerSL ℝ).comp (threeTadpoleH10DerivProj L hL j)).flip.comp
      (threeTadpoleH10DerivProj L hL j)).flip)

@[simp]
theorem threeTadpoleFormConst_apply (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) (k : Fin 3 → ℝ)
    (ψ φ : ThreeTadpoleH10 L hL) :
    threeTadpoleFormConst L hL k ψ φ =
      ∑ j : Fin 3, k j * ⟪edgeDerivL2 (L j) (ψ.val j), edgeDerivL2 (L j) (φ.val j)⟫_ℝ := by
  simp only [threeTadpoleFormConst, threeTadpoleH10DerivProj, sum_apply, smul_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    Submodule.subtypeL_apply, starH1HatProj_apply, smul_eq_mul]

theorem threeTadpoleFormConst_def (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) (k : Fin 3 → ℝ)
    (ψ φ : ThreeTadpoleH10 L hL) :
    threeTadpoleFormConst L hL k ψ φ =
      ∑ j : Fin 3, k j * ⟪edgeDerivL2 (L j) (ψ.val j), edgeDerivL2 (L j) (φ.val j)⟫_ℝ :=
  threeTadpoleFormConst_apply L hL k ψ φ

/-- Weak-solution predicate on `ThreeTadpoleH10 L hL` for constant conductivities `k` and source
functional `f ∈ H⁻¹(𝒯̃)`. -/
def IsThreeTadpoleWeakSolution (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) (k : Fin 3 → ℝ)
    (f : ThreeTadpoleHMinus1 L hL) (ψ : ThreeTadpoleH10 L hL) : Prop :=
  ∀ φ : ThreeTadpoleH10 L hL, threeTadpoleFormConst L hL k ψ φ = f φ

theorem isThreeTadpoleWeakSolution_def (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) (k : Fin 3 → ℝ)
    (f : ThreeTadpoleHMinus1 L hL) (ψ : ThreeTadpoleH10 L hL) :
    IsThreeTadpoleWeakSolution L hL k f ψ ↔
      ∀ φ : ThreeTadpoleH10 L hL, threeTadpoleFormConst L hL k ψ φ = f φ := Iff.rfl

theorem isThreeTadpoleWeakSolution_iff {L : Fin 3 → ℝ} {hL : ∀ j, 0 < L j} {k : Fin 3 → ℝ}
    {f : ThreeTadpoleHMinus1 L hL} {ψ : ThreeTadpoleH10 L hL} :
    IsThreeTadpoleWeakSolution L hL k f ψ ↔
      ∀ φ : ThreeTadpoleH10 L hL, threeTadpoleFormConst L hL k ψ φ = f φ := Iff.rfl

/-- Harmonic head-loop state in `ThreeTadpoleH10 L hL` taking value `-1` at the left loop vertex
`x = 0` on edges `0, 1` and `0` at the right junction `x = L_j`, while vanishing on the tail. -/
def threeTadpoleLoopState (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) : ThreeTadpoleH10 L hL :=
  ⟨WithLp.toLp 2 fun j : Fin 3 ↦ match j with
    | ⟨0, _⟩ => w1pAffine (hL 0) (1 / L 0) (-1)
    | ⟨1, _⟩ => w1pAffine (hL 1) (1 / L 1) (-1)
    | ⟨2, _⟩ => 0,
    mem_threeTadpoleH10Submodule_iff.mpr
      ⟨by simp, by simp,
        by simp [inv_mul_cancel₀ (hL 0).ne', inv_mul_cancel₀ (hL 1).ne'],
        by simp [inv_mul_cancel₀ (hL 1).ne']⟩⟩

@[simp]
theorem threeTadpoleLoopState_coe_zero (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) :
    (threeTadpoleLoopState L hL).val 0 = w1pAffine (hL 0) (1 / L 0) (-1) := (rfl)

@[simp]
theorem threeTadpoleLoopState_coe_one (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) :
    (threeTadpoleLoopState L hL).val 1 = w1pAffine (hL 1) (1 / L 1) (-1) := (rfl)

@[simp]
theorem threeTadpoleLoopState_coe_two (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) :
    (threeTadpoleLoopState L hL).val 2 = 0 := (rfl)

/-- Harmonic tail-extension state in `ThreeTadpoleH10 L hL` equal to `1` across the head loop
and `x / L₂` along the tail edge. -/
def threeTadpoleTailState (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) : ThreeTadpoleH10 L hL :=
  ⟨WithLp.toLp 2 fun j : Fin 3 ↦ match j with
    | ⟨0, _⟩ => w1pAffine (hL 0) 0 1
    | ⟨1, _⟩ => w1pAffine (hL 1) 0 1
    | ⟨2, _⟩ => w1pAffine (hL 2) (1 / L 2) 0,
    mem_threeTadpoleH10Submodule_iff.mpr
      ⟨by simp, by simp, by simp, by simp [inv_mul_cancel₀ (hL 2).ne']⟩⟩

@[simp]
theorem threeTadpoleTailState_coe_zero (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) :
    (threeTadpoleTailState L hL).val 0 = w1pAffine (hL 0) 0 1 := (rfl)

@[simp]
theorem threeTadpoleTailState_coe_one (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) :
    (threeTadpoleTailState L hL).val 1 = w1pAffine (hL 1) 0 1 := (rfl)

@[simp]
theorem threeTadpoleTailState_coe_two (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) :
    (threeTadpoleTailState L hL).val 2 = w1pAffine (hL 2) (1 / L 2) 0 := (rfl)

/-- Strong `H²` integration-by-parts characterization on `ThreeTadpoleH10 L hL`: a broken `H²`
state with `ThreeTadpoleH10` traces represents `-k_j u_j''` variationally if and only if both
internal Kirchhoff flux conditions `k₀ u₀'(0) + k₁ u₁'(0) = 0` and `∑ j, k_j u_j'(L_j) = 0` hold. -/
theorem threeTadpoleFormConst_eq_sum_neg_secondDeriv_iff (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j)
    (k : Fin 3 → ℝ) (u : StarH2Hat L)
    (hu : (WithLp.toLp 2 fun j : Fin 3 ↦ edgeH2ToH1 (L j) (u j)) ∈
      threeTadpoleH10Submodule L hL) :
    (∀ φ : ThreeTadpoleH10 L hL,
      threeTadpoleFormConst L hL k ⟨WithLp.toLp 2 fun j ↦ edgeH2ToH1 (L j) (u j), hu⟩ φ =
        ∑ j : Fin 3, -(k j * ⟪edgeSecondDerivL2 (L j) (u j), edgeValueL2 (L j) (φ.val j)⟫_ℝ)) ↔
      k 0 * edgeH2DerivTrace0 (hL 0) (u 0) + k 1 * edgeH2DerivTrace0 (hL 1) (u 1) = 0 ∧
        ∑ j : Fin 3, k j * edgeH2DerivTraceL (hL j) (u j) = 0 := by
  have hibp : ∀ φ : ThreeTadpoleH10 L hL,
      threeTadpoleFormConst L hL k ⟨WithLp.toLp 2 fun j ↦ edgeH2ToH1 (L j) (u j), hu⟩ φ =
        (∑ j : Fin 3, k j * edgeH2DerivTraceL (hL j) (u j)) * edgeTraceL (hL 2) (φ.val 2) -
        (k 0 * edgeH2DerivTrace0 (hL 0) (u 0) + k 1 * edgeH2DerivTrace0 (hL 1) (u 1)) *
          edgeTrace0 (hL 0) (φ.val 0) +
        ∑ j : Fin 3,
          -(k j * ⟪edgeSecondDerivL2 (L j) (u j), edgeValueL2 (L j) (φ.val j)⟫_ℝ) := by
    intro φ
    obtain ⟨h20, h01, hL01, hL12⟩ := mem_threeTadpoleH10Submodule_iff.mp φ.property
    have h0 := inner_edgeSecondDerivL2_eq (hL 0) (u 0) (φ.val 0)
    have h1 := inner_edgeSecondDerivL2_eq (hL 1) (u 1) (φ.val 1)
    have h2 := inner_edgeSecondDerivL2_eq (hL 2) (u 2) (φ.val 2)
    rw [hL01, hL12] at h0
    rw [← h01, hL12] at h1
    rw [h20, mul_zero, sub_zero] at h2
    rw [threeTadpoleFormConst_apply, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    change k 0 * ⟪edgeDerivL2 (L 0) (edgeH2ToH1 (L 0) (u 0)), edgeDerivL2 (L 0) (φ.val 0)⟫_ℝ +
        k 1 * ⟪edgeDerivL2 (L 1) (edgeH2ToH1 (L 1) (u 1)), edgeDerivL2 (L 1) (φ.val 1)⟫_ℝ +
        k 2 * ⟪edgeDerivL2 (L 2) (edgeH2ToH1 (L 2) (u 2)), edgeDerivL2 (L 2) (φ.val 2)⟫_ℝ = _
    linarith [congrArg (k 0 * ·) h0, congrArg (k 1 * ·) h1, congrArg (k 2 * ·) h2]
  refine ⟨fun h ↦ ?_, fun ⟨hf0, hfL⟩ φ ↦ by rw [hibp φ, hf0, hfL, zero_mul, zero_mul]; ring⟩
  have hloop := h (threeTadpoleLoopState L hL)
  rw [hibp (threeTadpoleLoopState L hL)] at hloop
  have hl0 : edgeTrace0 (hL 0) ((threeTadpoleLoopState L hL).val 0) = -1 := by
    rw [threeTadpoleLoopState_coe_zero, edgeTrace0_w1pAffine]
  have hlR : edgeTraceL (hL 2) ((threeTadpoleLoopState L hL).val 2) = 0 := by
    rw [threeTadpoleLoopState_coe_two, map_zero]
  rw [hl0, hlR] at hloop
  have hf0 : k 0 * edgeH2DerivTrace0 (hL 0) (u 0) + k 1 * edgeH2DerivTrace0 (hL 1) (u 1) = 0 := by
    linarith
  have htail := h (threeTadpoleTailState L hL)
  rw [hibp (threeTadpoleTailState L hL), hf0] at htail
  have htR : edgeTraceL (hL 2) ((threeTadpoleTailState L hL).val 2) = 1 := by
    rw [threeTadpoleTailState_coe_two, edgeTraceL_w1pAffine, div_mul_cancel₀ _ (hL 2).ne',
      add_zero]
  rw [htR] at htail
  exact ⟨hf0, by linarith⟩

/-- The `5 × 5` internal-vertex transmission matrix `M` acting on the boundary-value vector
`(ψ₀(L₀), ψ₁(L₁), ψ₂(L₂), ψ₀(0), ψ₁(0))` of the three-edge tadpole graph. -/
def threeTadpoleMatrix (L k : Fin 3 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j : Fin 5 ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 0, 1 => -1
    | 1, 1 => 1
    | 1, 2 => -1
    | 2, 3 => 1
    | 2, 4 => -1
    | 3, 0 => k 0 / L 0
    | 3, 1 => k 1 / L 1
    | 3, 3 => -(k 0 / L 0)
    | 3, 4 => -(k 1 / L 1)
    | 4, 0 => k 0 / L 0
    | 4, 1 => k 1 / L 1
    | 4, 2 => k 2 / L 2
    | 4, 3 => -(k 0 / L 0)
    | 4, 4 => -(k 1 / L 1)
    | _, _ => 0

/-- Exact determinant of the `5 × 5` three-edge tadpole transmission matrix `M`:
`det M = -((k₀ / L₀ + k₁ / L₁) * (k₂ / L₂))`. -/
theorem threeTadpoleMatrix_det (L k : Fin 3 → ℝ) :
    (threeTadpoleMatrix L k).det = -((k 0 / L 0 + k 1 / L 1) * (k 2 / L 2)) := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.submatrix_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero,
    pow_one, one_mul, neg_one_mul, add_zero]
  simp [threeTadpoleMatrix, Fin.succAbove]
  ring

/-- On the equilateral two-phase three-edge tadpole with `k = ![kMinus, kPlus, kPlus]`,
`det M = -kPlus * (kPlus + kMinus)`. -/
theorem threeTadpoleMatrix_det_equilateral (kMinus kPlus : ℝ) :
    (threeTadpoleMatrix (fun _ ↦ 1) ![kMinus, kPlus, kPlus]).det = -kPlus * (kPlus + kMinus) := by
  rw [threeTadpoleMatrix_det]; simp; ring

/-! ### Harmonic 2D decomposition, $T$-coercivity, resonance sharpness, and pure-Neumann theory -/

private def signScalar (r : ℝ) : ℝ := if 0 < r then 1 else -1

private theorem signScalar_mul_self (r : ℝ) : signScalar r * signScalar r = 1 := by
  simp only [signScalar]; split_ifs <;> norm_num

private theorem mul_signScalar_eq_abs {r : ℝ} (hr : r ≠ 0) : r * signScalar r = |r| := by
  simp only [signScalar]; split_ifs with h
  · rw [mul_one, abs_of_pos h]
  · rw [mul_neg_one, abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hr)]

private def threeTadpoleTraceLeft (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) :
    ThreeTadpoleH10 L hL →L[ℝ] ℝ :=
  (edgeTrace0 (hL 0)).comp ((starH1HatProj L 0).comp (threeTadpoleH10Submodule L hL).subtypeL)

private theorem threeTadpoleTraceLeft_apply (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j)
    (ψ : ThreeTadpoleH10 L hL) :
    threeTadpoleTraceLeft L hL ψ = edgeTrace0 (hL 0) (ψ.val 0) := by
  simp only [threeTadpoleTraceLeft, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, starH1HatProj_apply]

private def threeTadpoleTraceRight (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) :
    ThreeTadpoleH10 L hL →L[ℝ] ℝ :=
  (edgeTraceL (hL 2)).comp ((starH1HatProj L 2).comp (threeTadpoleH10Submodule L hL).subtypeL)

private theorem threeTadpoleTraceRight_apply (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j)
    (ψ : ThreeTadpoleH10 L hL) :
    threeTadpoleTraceRight L hL ψ = edgeTraceL (hL 2) (ψ.val 2) := by
  simp only [threeTadpoleTraceRight, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, starH1HatProj_apply]

private def threeTadpoleDiffCoord (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) :
    ThreeTadpoleH10 L hL →L[ℝ] ℝ :=
  threeTadpoleTraceRight L hL - threeTadpoleTraceLeft L hL

private theorem threeTadpoleDiffCoord_apply (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j)
    (ψ : ThreeTadpoleH10 L hL) :
    threeTadpoleDiffCoord L hL ψ =
      edgeTraceL (hL 2) (ψ.val 2) - edgeTrace0 (hL 0) (ψ.val 0) := by
  simp only [threeTadpoleDiffCoord, sub_apply, threeTadpoleTraceRight_apply,
    threeTadpoleTraceLeft_apply]

private def threeTadpoleZeroProj (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) :
    ThreeTadpoleH10 L hL →L[ℝ] ThreeTadpoleH10 L hL :=
  ContinuousLinearMap.id ℝ (ThreeTadpoleH10 L hL) -
    (threeTadpoleDiffCoord L hL).smulRight (threeTadpoleLoopState L hL) -
    (threeTadpoleTraceRight L hL).smulRight (threeTadpoleTailState L hL)

private theorem threeTadpoleZeroProj_apply (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j)
    (ψ : ThreeTadpoleH10 L hL) :
    threeTadpoleZeroProj L hL ψ =
      ψ - threeTadpoleDiffCoord L hL ψ • threeTadpoleLoopState L hL -
        threeTadpoleTraceRight L hL ψ • threeTadpoleTailState L hL := by
  simp only [threeTadpoleZeroProj, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply]

private theorem threeTadpoleZeroProj_coe (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j)
    (ψ : ThreeTadpoleH10 L hL) (j : Fin 3) :
    (threeTadpoleZeroProj L hL ψ).val j =
      ψ.val j - threeTadpoleDiffCoord L hL ψ • (threeTadpoleLoopState L hL).val j -
        threeTadpoleTraceRight L hL ψ • (threeTadpoleTailState L hL).val j := (rfl)

private theorem threeTadpoleZeroProj_add_decomp (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j)
    (ψ : ThreeTadpoleH10 L hL) :
    threeTadpoleZeroProj L hL ψ +
      threeTadpoleDiffCoord L hL ψ • threeTadpoleLoopState L hL +
      threeTadpoleTraceRight L hL ψ • threeTadpoleTailState L hL = ψ := by
  rw [threeTadpoleZeroProj_apply]
  abel

private theorem threeTadpoleZeroProj_traces (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j)
    (ψ : ThreeTadpoleH10 L hL) (j : Fin 3) :
    edgeTrace0 (hL j) ((threeTadpoleZeroProj L hL ψ).val j) = 0 ∧
      edgeTraceL (hL j) ((threeTadpoleZeroProj L hL ψ).val j) = 0 := by
  obtain ⟨h20, h01, hL01, hL12⟩ := mem_threeTadpoleH10Submodule_iff.mp ψ.property
  rw [threeTadpoleZeroProj_coe, (edgeTrace0 (hL j)).map_sub, (edgeTrace0 (hL j)).map_sub,
    (edgeTrace0 (hL j)).map_smul, (edgeTrace0 (hL j)).map_smul,
    (edgeTraceL (hL j)).map_sub, (edgeTraceL (hL j)).map_sub,
    (edgeTraceL (hL j)).map_smul, (edgeTraceL (hL j)).map_smul,
    threeTadpoleDiffCoord_apply, threeTadpoleTraceRight_apply]
  fin_cases j
  · simp [hL01, hL12, inv_mul_cancel₀ (hL 0).ne']
  · simp [← h01, hL12, inv_mul_cancel₀ (hL 1).ne']
  · simp [h20, inv_mul_cancel₀ (hL 2).ne']

private theorem inner_edgeDerivL2_w1pAffine_of_zero_traces {L : ℝ} (hL : 0 < L) {w : EdgeH1 L}
    (hw0 : edgeTrace0 hL w = 0) (hwL : edgeTraceL hL w = 0) (a b : ℝ) :
    ⟪edgeDerivL2 L w, edgeDerivL2 L (w1pAffine hL a b)⟫_ℝ = 0 := by
  rw [inner_edgeL2_eq_intervalIntegral hL.le]
  have hcongr : (∫ x in (0 : ℝ)..L,
      edgeDerivL2 L w x * edgeDerivL2 L (w1pAffine hL a b) x) =
      ∫ x in (0 : ℝ)..L, edgeDerivL2 L w x * a := by
    rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae <| (edgeDerivL2_w1pAffine_ae hL a b).mono fun _ hx ↦ by simp [hx]
  rw [hcongr, intervalIntegral.integral_mul_const, integral_edgeDerivL2_eq_sub hL w, hw0, hwL,
    sub_self, zero_mul]

private theorem inner_edgeDerivL2_w1pAffine_w1pAffine {L : ℝ} (hL : 0 < L) (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪edgeDerivL2 L (w1pAffine hL a₁ b₁), edgeDerivL2 L (w1pAffine hL a₂ b₂)⟫_ℝ =
      L * (a₁ * a₂) := by
  rw [inner_edgeL2_eq_setIntegral]
  have hcongr : (∫ x in Ioo 0 L,
      edgeDerivL2 L (w1pAffine hL a₁ b₁) x * edgeDerivL2 L (w1pAffine hL a₂ b₂) x) =
      ∫ _ in Ioo 0 L, a₁ * a₂ := by
    refine integral_congr_ae ?_
    filter_upwards [edgeDerivL2_w1pAffine_ae hL a₁ b₁, edgeDerivL2_w1pAffine_ae hL a₂ b₂]
      with _ h1 h2
    rw [h1, h2]
  rw [hcongr, setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal hL.le, smul_eq_mul]

private theorem threeTadpoleFormConst_orthog_zeroProj (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j)
    (k : Fin 3 → ℝ) (ψ : ThreeTadpoleH10 L hL) :
    threeTadpoleFormConst L hL k (threeTadpoleZeroProj L hL ψ) (threeTadpoleLoopState L hL) = 0 ∧
    threeTadpoleFormConst L hL k (threeTadpoleZeroProj L hL ψ)
      (threeTadpoleTailState L hL) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [threeTadpoleFormConst_apply, Fin.sum_univ_three]
    have h0 := threeTadpoleZeroProj_traces L hL ψ 0
    have h1 := threeTadpoleZeroProj_traces L hL ψ 1
    change k 0 * ⟪edgeDerivL2 (L 0) ((threeTadpoleZeroProj L hL ψ).val 0),
          edgeDerivL2 (L 0) (w1pAffine (hL 0) (1 / L 0) (-1))⟫_ℝ +
        k 1 * ⟪edgeDerivL2 (L 1) ((threeTadpoleZeroProj L hL ψ).val 1),
          edgeDerivL2 (L 1) (w1pAffine (hL 1) (1 / L 1) (-1))⟫_ℝ +
        k 2 * ⟪edgeDerivL2 (L 2) ((threeTadpoleZeroProj L hL ψ).val 2),
          edgeDerivL2 (L 2) 0⟫_ℝ = 0
    rw [inner_edgeDerivL2_w1pAffine_of_zero_traces (hL 0) h0.1 h0.2,
      inner_edgeDerivL2_w1pAffine_of_zero_traces (hL 1) h1.1 h1.2, map_zero, inner_zero_right]
    ring
  · rw [threeTadpoleFormConst_apply, Fin.sum_univ_three]
    have h0 := threeTadpoleZeroProj_traces L hL ψ 0
    have h1 := threeTadpoleZeroProj_traces L hL ψ 1
    have h2 := threeTadpoleZeroProj_traces L hL ψ 2
    change k 0 * ⟪edgeDerivL2 (L 0) ((threeTadpoleZeroProj L hL ψ).val 0),
          edgeDerivL2 (L 0) (w1pAffine (hL 0) 0 1)⟫_ℝ +
        k 1 * ⟪edgeDerivL2 (L 1) ((threeTadpoleZeroProj L hL ψ).val 1),
          edgeDerivL2 (L 1) (w1pAffine (hL 1) 0 1)⟫_ℝ +
        k 2 * ⟪edgeDerivL2 (L 2) ((threeTadpoleZeroProj L hL ψ).val 2),
          edgeDerivL2 (L 2) (w1pAffine (hL 2) (1 / L 2) 0)⟫_ℝ = 0
    rw [inner_edgeDerivL2_w1pAffine_of_zero_traces (hL 0) h0.1 h0.2,
      inner_edgeDerivL2_w1pAffine_of_zero_traces (hL 1) h1.1 h1.2,
      inner_edgeDerivL2_w1pAffine_of_zero_traces (hL 2) h2.1 h2.2]
    ring

private theorem threeTadpoleFormConst_harmonic_entries (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j)
    (k : Fin 3 → ℝ) :
    threeTadpoleFormConst L hL k (threeTadpoleLoopState L hL) (threeTadpoleLoopState L hL) =
      k 0 / L 0 + k 1 / L 1 ∧
    threeTadpoleFormConst L hL k (threeTadpoleTailState L hL) (threeTadpoleTailState L hL) =
      k 2 / L 2 ∧
    threeTadpoleFormConst L hL k (threeTadpoleLoopState L hL) (threeTadpoleTailState L hL) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [threeTadpoleFormConst_apply, Fin.sum_univ_three]
    change k 0 * ⟪edgeDerivL2 (L 0) (w1pAffine (hL 0) (1 / L 0) (-1)),
          edgeDerivL2 (L 0) (w1pAffine (hL 0) (1 / L 0) (-1))⟫_ℝ +
        k 1 * ⟪edgeDerivL2 (L 1) (w1pAffine (hL 1) (1 / L 1) (-1)),
          edgeDerivL2 (L 1) (w1pAffine (hL 1) (1 / L 1) (-1))⟫_ℝ +
        k 2 * ⟪edgeDerivL2 (L 2) 0, edgeDerivL2 (L 2) 0⟫_ℝ = _
    rw [inner_edgeDerivL2_w1pAffine_w1pAffine (hL 0),
      inner_edgeDerivL2_w1pAffine_w1pAffine (hL 1), map_zero, inner_zero_left]
    field_simp [(hL 0).ne', (hL 1).ne']; ring
  · rw [threeTadpoleFormConst_apply, Fin.sum_univ_three]
    change k 0 * ⟪edgeDerivL2 (L 0) (w1pAffine (hL 0) 0 1),
          edgeDerivL2 (L 0) (w1pAffine (hL 0) 0 1)⟫_ℝ +
        k 1 * ⟪edgeDerivL2 (L 1) (w1pAffine (hL 1) 0 1),
          edgeDerivL2 (L 1) (w1pAffine (hL 1) 0 1)⟫_ℝ +
        k 2 * ⟪edgeDerivL2 (L 2) (w1pAffine (hL 2) (1 / L 2) 0),
          edgeDerivL2 (L 2) (w1pAffine (hL 2) (1 / L 2) 0)⟫_ℝ = _
    rw [inner_edgeDerivL2_w1pAffine_w1pAffine (hL 0),
      inner_edgeDerivL2_w1pAffine_w1pAffine (hL 1),
      inner_edgeDerivL2_w1pAffine_w1pAffine (hL 2)]
    field_simp [(hL 2).ne']; ring
  · rw [threeTadpoleFormConst_apply, Fin.sum_univ_three]
    change k 0 * ⟪edgeDerivL2 (L 0) (w1pAffine (hL 0) (1 / L 0) (-1)),
          edgeDerivL2 (L 0) (w1pAffine (hL 0) 0 1)⟫_ℝ +
        k 1 * ⟪edgeDerivL2 (L 1) (w1pAffine (hL 1) (1 / L 1) (-1)),
          edgeDerivL2 (L 1) (w1pAffine (hL 1) 0 1)⟫_ℝ +
        k 2 * ⟪edgeDerivL2 (L 2) 0,
          edgeDerivL2 (L 2) (w1pAffine (hL 2) (1 / L 2) 0)⟫_ℝ = 0
    rw [inner_edgeDerivL2_w1pAffine_w1pAffine (hL 0),
      inner_edgeDerivL2_w1pAffine_w1pAffine (hL 1), map_zero, inner_zero_left]
    ring

private theorem threeTadpoleFormConst_symm (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) (k : Fin 3 → ℝ)
    (ψ φ : ThreeTadpoleH10 L hL) :
    threeTadpoleFormConst L hL k ψ φ = threeTadpoleFormConst L hL k φ ψ := by
  simp only [threeTadpoleFormConst_apply, real_inner_comm]

private theorem threeTadpoleFormConst_decomp (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) (k : Fin 3 → ℝ)
    (ψ φ : ThreeTadpoleH10 L hL) :
    threeTadpoleFormConst L hL k ψ φ =
      threeTadpoleFormConst L hL k (threeTadpoleZeroProj L hL ψ) (threeTadpoleZeroProj L hL φ) +
      (k 0 / L 0 + k 1 / L 1) * threeTadpoleDiffCoord L hL ψ * threeTadpoleDiffCoord L hL φ +
      (k 2 / L 2) * threeTadpoleTraceRight L hL ψ * threeTadpoleTraceRight L hL φ := by
  have hψ : ψ = threeTadpoleZeroProj L hL ψ +
      threeTadpoleDiffCoord L hL ψ • threeTadpoleLoopState L hL +
      threeTadpoleTraceRight L hL ψ • threeTadpoleTailState L hL :=
    (threeTadpoleZeroProj_add_decomp L hL ψ).symm
  have hφ : φ = threeTadpoleZeroProj L hL φ +
      threeTadpoleDiffCoord L hL φ • threeTadpoleLoopState L hL +
      threeTadpoleTraceRight L hL φ • threeTadpoleTailState L hL :=
    (threeTadpoleZeroProj_add_decomp L hL φ).symm
  obtain ⟨hoψL, hoψT⟩ := threeTadpoleFormConst_orthog_zeroProj L hL k ψ
  obtain ⟨hoφL, hoφT⟩ := threeTadpoleFormConst_orthog_zeroProj L hL k φ
  obtain ⟨hLL, hTT, hLT⟩ := threeTadpoleFormConst_harmonic_entries L hL k
  have hLφ : threeTadpoleFormConst L hL k (threeTadpoleLoopState L hL)
      (threeTadpoleZeroProj L hL φ) = 0 := by rw [threeTadpoleFormConst_symm]; exact hoφL
  have hTφ : threeTadpoleFormConst L hL k (threeTadpoleTailState L hL)
      (threeTadpoleZeroProj L hL φ) = 0 := by rw [threeTadpoleFormConst_symm]; exact hoφT
  have hTL : threeTadpoleFormConst L hL k (threeTadpoleTailState L hL)
      (threeTadpoleLoopState L hL) = 0 := by rw [threeTadpoleFormConst_symm]; exact hLT
  conv_lhs => rw [hψ, hφ]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hoψL, hoψT, hLφ, hTφ,
    hLL, hTT, hLT, hTL]
  ring

/-- Resonance sharpness on `ThreeTadpoleH10 L hL`: whenever `k₀ / L₀ + k₁ / L₁ = 0`, the nonzero
harmonic circulation state `threeTadpoleLoopState L hL` solves the homogeneous problem (`f = 0`). -/
theorem exists_ne_zero_threeTadpole_of_loop_resonant (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j)
    {k : Fin 3 → ℝ} (hloop : k 0 / L 0 + k 1 / L 1 = 0) :
    ∃ ψ : ThreeTadpoleH10 L hL, ψ ≠ 0 ∧ IsThreeTadpoleWeakSolution L hL k 0 ψ := by
  refine ⟨threeTadpoleLoopState L hL, ?_, fun φ ↦ ?_⟩
  · intro h0
    have htr := congrArg (threeTadpoleTraceLeft L hL) h0
    rw [threeTadpoleTraceLeft_apply, threeTadpoleLoopState_coe_zero, edgeTrace0_w1pAffine,
      (threeTadpoleTraceLeft L hL).map_zero] at htr
    norm_num at htr
  · have huL : threeTadpoleDiffCoord L hL (threeTadpoleLoopState L hL) = 1 := by
      rw [threeTadpoleDiffCoord_apply, threeTadpoleLoopState_coe_two,
        threeTadpoleLoopState_coe_zero, map_zero, edgeTrace0_w1pAffine]
      ring
    have hvL : threeTadpoleTraceRight L hL (threeTadpoleLoopState L hL) = 0 := by
      rw [threeTadpoleTraceRight_apply, threeTadpoleLoopState_coe_two, map_zero]
    have hzL : threeTadpoleZeroProj L hL (threeTadpoleLoopState L hL) = 0 := by
      rw [threeTadpoleZeroProj_apply, huL, hvL, one_smul, zero_smul, sub_self, sub_zero]
    rw [threeTadpoleFormConst_decomp L hL k, hzL, hvL, hloop, threeTadpoleFormConst_apply,
      zero_apply, Finset.sum_eq_zero fun j _ ↦ by
        rw [Submodule.coe_zero, PiLp.zero_apply, (edgeDerivL2 (L j)).map_zero,
          inner_zero_left, mul_zero]]
    ring

private def threeTadpoleSignZeroMap (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) (s : Fin 3 → ℝ) :
    ThreeTadpoleH10 L hL →L[ℝ] ThreeTadpoleH10 L hL :=
  let zP := threeTadpoleZeroProj L hL
  let hatMap : ThreeTadpoleH10 L hL →L[ℝ] StarH1Hat L :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun j : Fin 3 ↦ EdgeH1 (L j))).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j : Fin 3 ↦
        s j • ((starH1HatProj L j).comp ((threeTadpoleH10Submodule L hL).subtypeL.comp zP)))
  hatMap.codRestrict (threeTadpoleH10Submodule L hL) fun ψ ↦ by
    have h0 := threeTadpoleZeroProj_traces L hL ψ 0
    have h1 := threeTadpoleZeroProj_traces L hL ψ 1
    have h2 := threeTadpoleZeroProj_traces L hL ψ 2
    exact mem_threeTadpoleH10Submodule_iff.mpr ⟨by simp [hatMap, zP, h2.1],
      by simp [hatMap, zP, h0.1, h1.1], by simp [hatMap, zP, h0.2, h1.2],
      by simp [hatMap, zP, h1.2, h2.2]⟩

private theorem threeTadpoleSignZeroMap_coe_apply (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j)
    (s : Fin 3 → ℝ) (ψ : ThreeTadpoleH10 L hL) (j : Fin 3) :
    (threeTadpoleSignZeroMap L hL s ψ).val j = s j • (threeTadpoleZeroProj L hL ψ).val j := by
  simp [threeTadpoleSignZeroMap]

private def threeTadpoleTMap (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) (k : Fin 3 → ℝ) :
    ThreeTadpoleH10 L hL →L[ℝ] ThreeTadpoleH10 L hL :=
  threeTadpoleSignZeroMap L hL (fun j ↦ signScalar (k j)) +
    (signScalar (k 0 / L 0 + k 1 / L 1) • threeTadpoleDiffCoord L hL).smulRight
      (threeTadpoleLoopState L hL) +
    (signScalar (k 2) • threeTadpoleTraceRight L hL).smulRight (threeTadpoleTailState L hL)

private theorem threeTadpoleTMap_coords (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) (k : Fin 3 → ℝ)
    (ψ : ThreeTadpoleH10 L hL) :
    threeTadpoleDiffCoord L hL (threeTadpoleTMap L hL k ψ) =
      signScalar (k 0 / L 0 + k 1 / L 1) * threeTadpoleDiffCoord L hL ψ ∧
    threeTadpoleTraceRight L hL (threeTadpoleTMap L hL k ψ) =
      signScalar (k 2) * threeTadpoleTraceRight L hL ψ ∧
    threeTadpoleZeroProj L hL (threeTadpoleTMap L hL k ψ) =
      threeTadpoleSignZeroMap L hL (fun j ↦ signScalar (k j)) ψ := by
  have hz0 := threeTadpoleZeroProj_traces L hL ψ 0
  have hz2 := threeTadpoleZeroProj_traces L hL ψ 2
  have hsL : threeTadpoleTraceLeft L hL
      (threeTadpoleSignZeroMap L hL (fun j ↦ signScalar (k j)) ψ) = 0 := by
    simp [threeTadpoleTraceLeft, threeTadpoleSignZeroMap, hz0.1]
  have hsR : threeTadpoleTraceRight L hL
      (threeTadpoleSignZeroMap L hL (fun j ↦ signScalar (k j)) ψ) = 0 := by
    simp [threeTadpoleTraceRight, threeTadpoleSignZeroMap, hz2.2]
  have hLL : threeTadpoleTraceLeft L hL (threeTadpoleLoopState L hL) = -1 := by
    simp [threeTadpoleTraceLeft]
  have hLR : threeTadpoleTraceRight L hL (threeTadpoleLoopState L hL) = 0 := by
    simp [threeTadpoleTraceRight]
  have hTL : threeTadpoleTraceLeft L hL (threeTadpoleTailState L hL) = 1 := by
    simp [threeTadpoleTraceLeft]
  have hTR : threeTadpoleTraceRight L hL (threeTadpoleTailState L hL) = 1 := by
    simp [threeTadpoleTraceRight, inv_mul_cancel₀ (hL 2).ne']
  have hd : threeTadpoleDiffCoord L hL (threeTadpoleTMap L hL k ψ) =
      signScalar (k 0 / L 0 + k 1 / L 1) * threeTadpoleDiffCoord L hL ψ := by
    simp only [threeTadpoleTMap, threeTadpoleDiffCoord, sub_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, map_add, map_smul, smul_eq_mul,
      hsL, hsR, hLL, hLR, hTL, hTR]
    ring
  have hr : threeTadpoleTraceRight L hL (threeTadpoleTMap L hL k ψ) =
      signScalar (k 2) * threeTadpoleTraceRight L hL ψ := by
    simp only [threeTadpoleTMap, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      map_add, map_smul, smul_eq_mul, hsR, hLR, hTR]
    ring
  refine ⟨hd, hr, ?_⟩
  rw [threeTadpoleZeroProj_apply, hd, hr]
  simp only [threeTadpoleTMap, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    smul_eq_mul]
  abel

private theorem threeTadpoleTMap_involutive (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) (k : Fin 3 → ℝ)
    (ψ : ThreeTadpoleH10 L hL) :
    threeTadpoleTMap L hL k (threeTadpoleTMap L hL k ψ) = ψ := by
  obtain ⟨hd, hr, hz⟩ := threeTadpoleTMap_coords L hL k ψ
  have hsz : threeTadpoleSignZeroMap L hL (fun j ↦ signScalar (k j))
      (threeTadpoleTMap L hL k ψ) = threeTadpoleZeroProj L hL ψ := by
    apply Subtype.ext; apply PiLp.ext; intro j
    rw [threeTadpoleSignZeroMap_coe_apply, hz, threeTadpoleSignZeroMap_coe_apply, smul_smul,
      signScalar_mul_self, one_smul]
  calc threeTadpoleTMap L hL k (threeTadpoleTMap L hL k ψ)
      = threeTadpoleSignZeroMap L hL (fun j ↦ signScalar (k j)) (threeTadpoleTMap L hL k ψ) +
          (signScalar (k 0 / L 0 + k 1 / L 1) *
            threeTadpoleDiffCoord L hL (threeTadpoleTMap L hL k ψ)) •
            threeTadpoleLoopState L hL +
          (signScalar (k 2) * threeTadpoleTraceRight L hL (threeTadpoleTMap L hL k ψ)) •
            threeTadpoleTailState L hL := by
        simp only [threeTadpoleTMap, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
          smul_eq_mul]
    _ = threeTadpoleZeroProj L hL ψ +
          threeTadpoleDiffCoord L hL ψ • threeTadpoleLoopState L hL +
          threeTadpoleTraceRight L hL ψ • threeTadpoleTailState L hL := by
        rw [hsz, hd, hr, ← mul_assoc, signScalar_mul_self, one_mul, ← mul_assoc,
          signScalar_mul_self, one_mul]
    _ = ψ := threeTadpoleZeroProj_add_decomp L hL ψ

private def threeTadpoleTEquiv (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) (k : Fin 3 → ℝ) :
    ThreeTadpoleH10 L hL ≃L[ℝ] ThreeTadpoleH10 L hL :=
  ContinuousLinearEquiv.equivOfInverse (threeTadpoleTMap L hL k) (threeTadpoleTMap L hL k)
    (threeTadpoleTMap_involutive L hL k) (threeTadpoleTMap_involutive L hL k)

private theorem norm_add_add_sq_le {E : Type*} [SeminormedAddCommGroup E] (x y z : E) :
    ‖x + y + z‖ ^ 2 ≤ 3 * ‖x‖ ^ 2 + 3 * ‖y‖ ^ 2 + 3 * ‖z‖ ^ 2 := by
  have htri : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := by
    linarith [norm_add_le (x + y) z, norm_add_le x y]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖x‖ - ‖z‖), sq_nonneg (‖y‖ - ‖z‖)]

private theorem norm_smul_threeTadpole_sq (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j)
    (a : ℝ) (w : ThreeTadpoleH10 L hL) :
    ‖a • w‖ ^ 2 = a ^ 2 * ‖w‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- On `ThreeTadpoleH10 L hL`, whenever `∀ j, k j ≠ 0` and `k₀ / L₀ + k₁ / L₁ ≠ 0`, the bilinear
form `threeTadpoleFormConst L hL k` is $T$-coercive. -/
theorem isTCoercive_threeTadpoleFormConst (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) {k : Fin 3 → ℝ}
    (hk : ∀ j, k j ≠ 0) (hloop : k 0 / L 0 + k 1 / L 1 ≠ 0) :
    IsTCoercive (threeTadpoleFormConst L hL k) := by
  let mEdge : ℝ := min |k 0| (min |k 1| |k 2|)
  have hmEdge : 0 < mEdge :=
    lt_min (abs_pos.mpr (hk 0)) (lt_min (abs_pos.mpr (hk 1)) (abs_pos.mpr (hk 2)))
  let MEdge : ℝ := max (1 + L 0 ^ 2) (max (1 + L 1 ^ 2) (1 + L 2 ^ 2))
  have hMEdge : 0 < MEdge :=
    lt_of_lt_of_le (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)) (le_max_left _ _)
  let c₀ : ℝ := mEdge / MEdge
  have hc₀ : 0 < c₀ := div_pos hmEdge hMEdge
  have hdenL : 0 < 1 + ‖threeTadpoleLoopState L hL‖ ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)
  let cL : ℝ := |k 0 / L 0 + k 1 / L 1| / (1 + ‖threeTadpoleLoopState L hL‖ ^ 2)
  have hcL : 0 < cL := div_pos (abs_pos.mpr hloop) hdenL
  have hdenT : 0 < 1 + ‖threeTadpoleTailState L hL‖ ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)
  let cT : ℝ := (|k 2| / L 2) / (1 + ‖threeTadpoleTailState L hL‖ ^ 2)
  have hcT : 0 < cT := div_pos (div_pos (abs_pos.mpr (hk 2)) (hL 2)) hdenT
  let cMin : ℝ := min c₀ (min cL cT)
  have hcMin : 0 < cMin := lt_min hc₀ (lt_min hcL hcT)
  refine IsTCoercive.of_apply_right (threeTadpoleTEquiv L hL k) (c := cMin / 3)
    (div_pos hcMin (by norm_num)) fun ψ ↦ ?_
  obtain ⟨hd, hr, hz⟩ := threeTadpoleTMap_coords L hL k ψ
  have hBT : threeTadpoleFormConst L hL k ψ (threeTadpoleTEquiv L hL k ψ) =
      (∑ j : Fin 3, |k j| * ‖edgeDerivL2 (L j) ((threeTadpoleZeroProj L hL ψ).val j)‖ ^ 2) +
      |k 0 / L 0 + k 1 / L 1| * (threeTadpoleDiffCoord L hL ψ) ^ 2 +
      (|k 2| / L 2) * (threeTadpoleTraceRight L hL ψ) ^ 2 := by
    change threeTadpoleFormConst L hL k ψ (threeTadpoleTMap L hL k ψ) = _
    rw [threeTadpoleFormConst_decomp L hL k ψ (threeTadpoleTMap L hL k ψ), hd, hr, hz]
    have h0term : threeTadpoleFormConst L hL k (threeTadpoleZeroProj L hL ψ)
        (threeTadpoleSignZeroMap L hL (fun j ↦ signScalar (k j)) ψ) =
        ∑ j : Fin 3, |k j| * ‖edgeDerivL2 (L j) ((threeTadpoleZeroProj L hL ψ).val j)‖ ^ 2 := by
      rw [threeTadpoleFormConst_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [threeTadpoleSignZeroMap_coe_apply, map_smul, inner_smul_right,
        real_inner_self_eq_norm_sq, ← mul_assoc, mul_signScalar_eq_abs (hk j)]
    have hloop_abs : (k 0 / L 0 + k 1 / L 1) * threeTadpoleDiffCoord L hL ψ *
        (signScalar (k 0 / L 0 + k 1 / L 1) * threeTadpoleDiffCoord L hL ψ) =
        |k 0 / L 0 + k 1 / L 1| * (threeTadpoleDiffCoord L hL ψ) ^ 2 := by
      calc (k 0 / L 0 + k 1 / L 1) * threeTadpoleDiffCoord L hL ψ *
            (signScalar (k 0 / L 0 + k 1 / L 1) * threeTadpoleDiffCoord L hL ψ)
          = ((k 0 / L 0 + k 1 / L 1) * signScalar (k 0 / L 0 + k 1 / L 1)) *
              (threeTadpoleDiffCoord L hL ψ) ^ 2 := by ring
        _ = |k 0 / L 0 + k 1 / L 1| * (threeTadpoleDiffCoord L hL ψ) ^ 2 := by
            rw [mul_signScalar_eq_abs hloop]
    have htail_abs : (k 2 / L 2) * threeTadpoleTraceRight L hL ψ *
        (signScalar (k 2) * threeTadpoleTraceRight L hL ψ) =
        (|k 2| / L 2) * (threeTadpoleTraceRight L hL ψ) ^ 2 := by
      calc (k 2 / L 2) * threeTadpoleTraceRight L hL ψ *
            (signScalar (k 2) * threeTadpoleTraceRight L hL ψ)
          = ((k 2 * signScalar (k 2)) / L 2) * (threeTadpoleTraceRight L hL ψ) ^ 2 := by ring
        _ = (|k 2| / L 2) * (threeTadpoleTraceRight L hL ψ) ^ 2 := by
            rw [mul_signScalar_eq_abs (hk 2)]
    rw [h0term, hloop_abs, htail_abs]
  rw [hBT]
  set ψ₀ := threeTadpoleZeroProj L hL ψ
  set u := threeTadpoleDiffCoord L hL ψ
  set v := threeTadpoleTraceRight L hL ψ
  have hnorm3 : ‖ψ‖ ^ 2 ≤ 3 * ‖ψ₀‖ ^ 2 + 3 * ‖u • threeTadpoleLoopState L hL‖ ^ 2 +
      3 * ‖v • threeTadpoleTailState L hL‖ ^ 2 := by
    calc ‖ψ‖ ^ 2 = ‖ψ₀ + u • threeTadpoleLoopState L hL + v • threeTadpoleTailState L hL‖ ^ 2 := by
          rw [threeTadpoleZeroProj_add_decomp]
      _ ≤ 3 * ‖ψ₀‖ ^ 2 + 3 * ‖u • threeTadpoleLoopState L hL‖ ^ 2 +
          3 * ‖v • threeTadpoleTailState L hL‖ ^ 2 :=
          norm_add_add_sq_le _ _ _
  have h0_bound : cMin * ‖ψ₀‖ ^ 2 ≤
      ∑ j : Fin 3, |k j| * ‖edgeDerivL2 (L j) (ψ₀.val j)‖ ^ 2 := by
    have hpoinc : ‖ψ₀‖ ^ 2 ≤ MEdge * ∑ j : Fin 3, ‖edgeDerivL2 (L j) (ψ₀.val j)‖ ^ 2 := by
      rw [← Submodule.norm_coe, norm_starH1Hat_sq_eq_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj := norm_edgeH1_sq_le_of_edgeTrace0_eq_zero (hL j)
        (threeTadpoleZeroProj_traces L hL ψ j).1
      have hMj : 1 + (L j) ^ 2 ≤ MEdge := by
        fin_cases j
        · exact le_max_left _ _
        · exact (le_max_left _ _).trans (le_max_right _ _)
        · exact (le_max_right _ _).trans (le_max_right _ _)
      exact hj.trans (mul_le_mul_of_nonneg_right hMj (sq_nonneg _))
    have hc0_le : cMin ≤ c₀ := min_le_left _ _
    calc cMin * ‖ψ₀‖ ^ 2 ≤ c₀ * ‖ψ₀‖ ^ 2 := mul_le_mul_of_nonneg_right hc0_le (sq_nonneg _)
      _ ≤ c₀ * (MEdge * ∑ j : Fin 3, ‖edgeDerivL2 (L j) (ψ₀.val j)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hpoinc hc₀.le
      _ = ∑ j : Fin 3, mEdge * ‖edgeDerivL2 (L j) (ψ₀.val j)‖ ^ 2 := by
          dsimp only [c₀]
          rw [← mul_assoc, div_mul_cancel₀ _ hMEdge.ne', Finset.mul_sum]
      _ ≤ ∑ j : Fin 3, |k j| * ‖edgeDerivL2 (L j) (ψ₀.val j)‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          fin_cases j
          · exact min_le_left _ _
          · exact (min_le_right _ _).trans (min_le_left _ _)
          · exact (min_le_right _ _).trans (min_le_right _ _)
  have hL_bound : cMin * ‖u • threeTadpoleLoopState L hL‖ ^ 2 ≤
      |k 0 / L 0 + k 1 / L 1| * u ^ 2 := by
    rw [norm_smul_threeTadpole_sq L hL u (threeTadpoleLoopState L hL)]
    have hcL_le : cMin ≤ cL := (min_le_right _ _).trans (min_le_left _ _)
    calc cMin * (u ^ 2 * ‖threeTadpoleLoopState L hL‖ ^ 2)
        ≤ cL * (u ^ 2 * (1 + ‖threeTadpoleLoopState L hL‖ ^ 2)) := by
          have h1 : ‖threeTadpoleLoopState L hL‖ ^ 2 ≤ 1 + ‖threeTadpoleLoopState L hL‖ ^ 2 :=
            le_add_of_nonneg_left zero_le_one
          exact (mul_le_mul_of_nonneg_right hcL_le (mul_nonneg (sq_nonneg u) (sq_nonneg _))).trans
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (sq_nonneg u)) hcL.le)
      _ = |k 0 / L 0 + k 1 / L 1| * u ^ 2 := by
          dsimp only [cL]
          rw [mul_left_comm, div_mul_cancel₀ _ hdenL.ne', mul_comm]
  have hT_bound : cMin * ‖v • threeTadpoleTailState L hL‖ ^ 2 ≤ (|k 2| / L 2) * v ^ 2 := by
    rw [norm_smul_threeTadpole_sq L hL v (threeTadpoleTailState L hL)]
    have hcT_le : cMin ≤ cT := (min_le_right _ _).trans (min_le_right _ _)
    calc cMin * (v ^ 2 * ‖threeTadpoleTailState L hL‖ ^ 2)
        ≤ cT * (v ^ 2 * (1 + ‖threeTadpoleTailState L hL‖ ^ 2)) := by
          have h1 : ‖threeTadpoleTailState L hL‖ ^ 2 ≤ 1 + ‖threeTadpoleTailState L hL‖ ^ 2 :=
            le_add_of_nonneg_left zero_le_one
          exact (mul_le_mul_of_nonneg_right hcT_le (mul_nonneg (sq_nonneg v) (sq_nonneg _))).trans
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (sq_nonneg v)) hcT.le)
      _ = (|k 2| / L 2) * v ^ 2 := by
          dsimp only [cT]
          rw [mul_left_comm, div_mul_cancel₀ _ hdenT.ne', mul_comm]
  calc (cMin / 3) * ‖ψ‖ ^ 2
      ≤ (cMin / 3) * (3 * ‖ψ₀‖ ^ 2 + 3 * ‖u • threeTadpoleLoopState L hL‖ ^ 2 +
          3 * ‖v • threeTadpoleTailState L hL‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm3 (div_nonneg hcMin.le (by norm_num))
    _ = cMin * ‖ψ₀‖ ^ 2 + cMin * ‖u • threeTadpoleLoopState L hL‖ ^ 2 +
          cMin * ‖v • threeTadpoleTailState L hL‖ ^ 2 := by ring
    _ ≤ (∑ j : Fin 3, |k j| * ‖edgeDerivL2 (L j) (ψ₀.val j)‖ ^ 2) +
          |k 0 / L 0 + k 1 / L 1| * u ^ 2 + (|k 2| / L 2) * v ^ 2 :=
        add_le_add (add_le_add h0_bound hL_bound) hT_bound

/-- Equivalence between invertibility of `threeTadpoleMatrix L k` and $T$-coercivity of
`threeTadpoleFormConst L hL k` for nonzero edge conductivities `∀ j, k j ≠ 0`. -/
theorem threeTadpoleMatrix_det_ne_zero_iff_isTCoercive (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j)
    {k : Fin 3 → ℝ} (hk : ∀ j, k j ≠ 0) :
    (threeTadpoleMatrix L k).det ≠ 0 ↔ IsTCoercive (threeTadpoleFormConst L hL k) := by
  rw [threeTadpoleMatrix_det, neg_ne_zero, mul_ne_zero_iff]
  refine ⟨fun ⟨hloop, _⟩ ↦ isTCoercive_threeTadpoleFormConst L hL hk hloop, fun hB ↦ ?_⟩
  refine ⟨fun hloop ↦ ?_, div_ne_zero (hk 2) (hL 2).ne'⟩
  obtain ⟨ψ, hψ0, hsol⟩ := exists_ne_zero_threeTadpole_of_loop_resonant L hL hloop
  obtain ⟨_, _, huniq⟩ := hB.existsUnique_forall_eq 0
  have hzero : IsThreeTadpoleWeakSolution L hL k 0 (0 : ThreeTadpoleH10 L hL) := fun φ ↦ by
    rw [threeTadpoleFormConst_apply, zero_apply, Finset.sum_eq_zero fun j _ ↦ by
      rw [Submodule.coe_zero, PiLp.zero_apply, (edgeDerivL2 (L j)).map_zero,
        inner_zero_left, mul_zero]]
  exact hψ0 ((huniq ψ hsol).trans (huniq 0 hzero).symm)

/-- **Theorem 4.3 (`\label{th_tadpole_weird}`, Three-Phase Equilateral Tadpole Well-Posedness)**:
on the unit-length three-edge tadpole with conductivities `(k⁻, k⁺, k⁺)` (`k⁺ > 0 > k⁻`), if
`|k⁻| / k⁺ ≠ 1`, then every `f ∈ H⁻¹(𝒯̃)` admits a unique weak solution. -/
theorem existsUnique_threeTadpole_equilateral {kMinus kPlus : ℝ} (hkPlus : 0 < kPlus)
    (hkMinus : kMinus < 0) (hratio : |kMinus| / kPlus ≠ 1)
    (f : ThreeTadpoleHMinus1 (fun _ ↦ 1) (fun _ ↦ zero_lt_one)) :
    ∃! ψ : ThreeTadpoleH10 (fun _ ↦ 1) (fun _ ↦ zero_lt_one),
      IsThreeTadpoleWeakSolution (fun _ ↦ 1) (fun _ ↦ zero_lt_one) ![kMinus, kPlus, kPlus] f ψ := by
  have hk : ∀ j : Fin 3, (![kMinus, kPlus, kPlus] : Fin 3 → ℝ) j ≠ 0 := fun j ↦ by
    fin_cases j <;> simp [hkMinus.ne, hkPlus.ne']
  have hloop : (![kMinus, kPlus, kPlus] : Fin 3 → ℝ) 0 / 1 +
      (![kMinus, kPlus, kPlus] : Fin 3 → ℝ) 1 / 1 ≠ 0 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_one]
    intro hsum
    apply hratio
    rw [abs_of_neg hkMinus, div_eq_one_iff_eq hkPlus.ne']
    linarith
  exact (isTCoercive_threeTadpoleFormConst (fun _ ↦ 1) (fun _ ↦ zero_lt_one) hk
    hloop).existsUnique_forall_eq f

/-- **Corollary 4.4 (`\label{th_tadpole_weirdbis}`, General Three-Edge Tadpole Well-Posedness)**:
for arbitrary edge lengths `L j > 0` and nonzero conductivities `k j ≠ 0`, if `-k₀ / k₁ ≠ L₀ / L₁`,
then every `f ∈ H⁻¹(𝒯̃)` admits a unique weak solution. -/
theorem existsUnique_threeTadpole_general (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) {k : Fin 3 → ℝ}
    (hk : ∀ j, k j ≠ 0) (hratio : -k 0 / k 1 ≠ L 0 / L 1) (f : ThreeTadpoleHMinus1 L hL) :
    ∃! ψ : ThreeTadpoleH10 L hL, IsThreeTadpoleWeakSolution L hL k f ψ := by
  have hloop : k 0 / L 0 + k 1 / L 1 ≠ 0 := by
    intro hsum
    apply hratio
    rw [div_eq_div_iff (hk 1) (hL 1).ne']
    have hmul := congrArg (fun x ↦ x * (L 0 * L 1)) hsum
    simp only [add_mul, zero_mul] at hmul
    have h0 : k 0 / L 0 * (L 0 * L 1) = k 0 * L 1 := by field_simp [(hL 0).ne']
    have h1 : k 1 / L 1 * (L 0 * L 1) = k 1 * L 0 := by field_simp [(hL 1).ne']
    linarith
  exact (isTCoercive_threeTadpoleFormConst L hL hk hloop).existsUnique_forall_eq f

/-- Pure-Neumann bilinear form on `ThreeTadpoleH1 L hL` for constant conductivities `k`. -/
def threeTadpoleNeumannFormConst (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) (k : Fin 3 → ℝ) :
    ThreeTadpoleH1 L hL →L[ℝ] ThreeTadpoleH1 L hL →L[ℝ] ℝ :=
  ∑ j : Fin 3, k j •
    ((((innerSL ℝ).comp ((edgeDerivL2 (L j)).comp ((starH1HatProj L j).comp
      (threeTadpoleH1Submodule L hL).subtypeL))).flip.comp
      ((edgeDerivL2 (L j)).comp ((starH1HatProj L j).comp
        (threeTadpoleH1Submodule L hL).subtypeL))).flip)

@[simp]
theorem threeTadpoleNeumannFormConst_apply (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) (k : Fin 3 → ℝ)
    (ψ φ : ThreeTadpoleH1 L hL) :
    threeTadpoleNeumannFormConst L hL k ψ φ =
      ∑ j : Fin 3, k j * ⟪edgeDerivL2 (L j) (ψ.val j), edgeDerivL2 (L j) (φ.val j)⟫_ℝ := by
  simp only [threeTadpoleNeumannFormConst, sum_apply, smul_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, Submodule.subtypeL_apply,
    starH1HatProj_apply, smul_eq_mul]

/-- Constant-one state `(1, 1, 1)` in the pure-Neumann space `ThreeTadpoleH1 L hL`. -/
def threeTadpoleConstOneState (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) : ThreeTadpoleH1 L hL :=
  ⟨WithLp.toLp 2 fun _ : Fin 3 ↦ TauCeti.W1p.const 1,
    mem_threeTadpoleH1Submodule_iff.mpr ⟨by simp, by simp, by simp⟩⟩

@[simp]
theorem threeTadpoleConstOneState_coe_apply (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) (j : Fin 3) :
    (threeTadpoleConstOneState L hL).val j = TauCeti.W1p.const 1 := (rfl)

/-- Total integral functional `ψ ↦ ∑ j, ∫_0^{L_j} ψ_j` on `ThreeTadpoleH1 L hL`. -/
def threeTadpoleTotalIntegral (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) :
    ThreeTadpoleH1 L hL →L[ℝ] ℝ :=
  ∑ j : Fin 3, (innerSL ℝ (Lp.const 2 (volume.restrict (Ioo 0 (L j))) (1 : ℝ))).comp
    ((edgeValueL2 (L j)).comp ((starH1HatProj L j).comp (threeTadpoleH1Submodule L hL).subtypeL))

@[simp]
theorem threeTadpoleTotalIntegral_apply (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j)
    (ψ : ThreeTadpoleH1 L hL) :
    threeTadpoleTotalIntegral L hL ψ =
      ∑ j : Fin 3, ∫ x in (0 : ℝ)..(L j), edgeValueL2 (L j) (ψ.val j) x := by
  simp only [threeTadpoleTotalIntegral, sum_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, starH1HatProj_apply, innerSL_apply_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_edgeL2_eq_intervalIntegral (hL j).le, intervalIntegral.integral_of_le (hL j).le,
    intervalIntegral.integral_of_le (hL j).le, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae <|
    (Lp.coeFn_const 2 (volume.restrict (Ioo 0 (L j))) (1 : ℝ)).mono fun _ hx ↦ by
      dsimp only
      rw [hx, Function.const_apply, one_mul]

private theorem threeTadpoleTotalIntegral_constOne (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) :
    threeTadpoleTotalIntegral L hL (threeTadpoleConstOneState L hL) = ∑ j : Fin 3, L j := by
  rw [threeTadpoleTotalIntegral_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [threeTadpoleConstOneState_coe_apply, edgeValueL2_const,
    intervalIntegral.integral_of_le (hL j).le, integral_Ioc_eq_integral_Ioo,
    integral_congr_ae (Lp.coeFn_const 2 (volume.restrict (Ioo 0 (L j))) (1 : ℝ))]
  simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (hL j).le]

private def threeTadpoleIncl (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) :
    ThreeTadpoleH10 L hL →L[ℝ] ThreeTadpoleH1 L hL :=
  (threeTadpoleH10Submodule L hL).subtypeL.codRestrict
    (threeTadpoleH1Submodule L hL) fun ψ ↦
      mem_threeTadpoleH1Submodule_iff.mpr (mem_threeTadpoleH10Submodule_iff.mp ψ.property).2

private theorem threeTadpoleIncl_coe (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j)
    (ψ : ThreeTadpoleH10 L hL) :
    (threeTadpoleIncl L hL ψ).val = ψ.val := (rfl)

private def threeTadpoleTailLeftTrace (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) :
    ThreeTadpoleH1 L hL →L[ℝ] ℝ :=
  (edgeTrace0 (hL 2)).comp ((starH1HatProj L 2).comp (threeTadpoleH1Submodule L hL).subtypeL)

private theorem threeTadpoleTailLeftTrace_apply (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j)
    (ψ : ThreeTadpoleH1 L hL) :
    threeTadpoleTailLeftTrace L hL ψ = edgeTrace0 (hL 2) (ψ.val 2) := by
  simp only [threeTadpoleTailLeftTrace, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, starH1HatProj_apply]

private def threeTadpoleRetract (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) :
    ThreeTadpoleH1 L hL →L[ℝ] ThreeTadpoleH10 L hL :=
  ((threeTadpoleH1Submodule L hL).subtypeL.comp
    (ContinuousLinearMap.id ℝ (ThreeTadpoleH1 L hL) -
      (threeTadpoleTailLeftTrace L hL).smulRight (threeTadpoleConstOneState L hL))).codRestrict
    (threeTadpoleH10Submodule L hL) fun φ ↦ by
      obtain ⟨h01, hL01, hL12⟩ := mem_threeTadpoleH1Submodule_iff.mp φ.property
      have hcoe : ∀ j : Fin 3,
          (((threeTadpoleH1Submodule L hL).subtypeL.comp
            (ContinuousLinearMap.id ℝ (ThreeTadpoleH1 L hL) -
              (threeTadpoleTailLeftTrace L hL).smulRight
                (threeTadpoleConstOneState L hL))) φ) j =
            φ.val j - threeTadpoleTailLeftTrace L hL φ • TauCeti.W1p.const 1 := fun j ↦ by
        rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, sub_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
          Submodule.coe_sub, Submodule.coe_smul_of_tower, PiLp.sub_apply, PiLp.smul_apply,
          threeTadpoleConstOneState_coe_apply]
      refine mem_threeTadpoleH10Submodule_iff.mpr ⟨?_, ?_, ?_, ?_⟩
      · rw [hcoe 2, map_sub, map_smul, edgeTrace0_const, smul_eq_mul, mul_one,
          threeTadpoleTailLeftTrace_apply, sub_self]
      · rw [hcoe 0, hcoe 1, map_sub, map_sub, map_smul, map_smul, edgeTrace0_const,
          edgeTrace0_const, h01]
      · rw [hcoe 0, hcoe 1, map_sub, map_sub, map_smul, map_smul, edgeTraceL_const,
          edgeTraceL_const, hL01]
      · rw [hcoe 1, hcoe 2, map_sub, map_sub, map_smul, map_smul, edgeTraceL_const,
          edgeTraceL_const, hL12]

private theorem threeTadpoleRetract_coe_apply (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j)
    (ψ : ThreeTadpoleH1 L hL) (j : Fin 3) :
    (threeTadpoleRetract L hL ψ).val j =
      ψ.val j - threeTadpoleTailLeftTrace L hL ψ • TauCeti.W1p.const 1 := (rfl)

private theorem threeTadpoleIncl_retract (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j)
    (φ : ThreeTadpoleH1 L hL) :
    threeTadpoleIncl L hL (threeTadpoleRetract L hL φ) =
      φ - threeTadpoleTailLeftTrace L hL φ • threeTadpoleConstOneState L hL :=
  Subtype.ext rfl

private theorem threeTadpoleRetract_incl (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j)
    (ψ : ThreeTadpoleH10 L hL) :
    threeTadpoleRetract L hL (threeTadpoleIncl L hL ψ) = ψ := by
  obtain ⟨h20, _, _, _⟩ := mem_threeTadpoleH10Submodule_iff.mp ψ.property
  apply Subtype.ext; apply PiLp.ext; intro j
  rw [threeTadpoleRetract_coe_apply]
  have htr : threeTadpoleTailLeftTrace L hL (threeTadpoleIncl L hL ψ) = 0 := by
    rw [threeTadpoleTailLeftTrace_apply, threeTadpoleIncl_coe]; exact h20
  rw [htr, zero_smul, sub_zero, threeTadpoleIncl_coe]

private theorem threeTadpoleRetract_constOne (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) :
    threeTadpoleRetract L hL (threeTadpoleConstOneState L hL) = 0 := by
  apply Subtype.ext; apply PiLp.ext; intro j
  rw [threeTadpoleRetract_coe_apply, threeTadpoleTailLeftTrace_apply,
    threeTadpoleConstOneState_coe_apply, threeTadpoleConstOneState_coe_apply, edgeTrace0_const,
    one_smul, sub_self, Submodule.coe_zero, PiLp.zero_apply]

private theorem threeTadpoleNeumannFormConst_eq_retract (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j)
    (k : Fin 3 → ℝ) (ψ φ : ThreeTadpoleH1 L hL) :
    threeTadpoleNeumannFormConst L hL k ψ φ =
      threeTadpoleFormConst L hL k (threeTadpoleRetract L hL ψ) (threeTadpoleRetract L hL φ) := by
  rw [threeTadpoleNeumannFormConst_apply, threeTadpoleFormConst_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [threeTadpoleRetract_coe_apply, threeTadpoleRetract_coe_apply, map_sub, map_sub, map_smul,
    map_smul, edgeDerivL2_const, smul_zero, sub_zero, smul_zero, sub_zero]

/-- Counterexample to conductivity-independent pure-Neumann uniqueness on `ThreeTadpoleH1`:
whenever `k₀ / L₀ + k₁ / L₁ = 0` (for instance `L = ![1, 1, 1]` and `k = ![-1, 1, 1]`), there
exists a nonzero zero-mean state solving the homogeneous (`f = 0`) pure-Neumann problem. -/
theorem exists_ne_zero_threeTadpoleNeumann_zeroMean_of_loop_resonant (L : Fin 3 → ℝ)
    (hL : ∀ j, 0 < L j) {k : Fin 3 → ℝ} (hloop : k 0 / L 0 + k 1 / L 1 = 0) :
    ∃ ψ : ThreeTadpoleH1 L hL, ψ ≠ 0 ∧ threeTadpoleTotalIntegral L hL ψ = 0 ∧
      ∀ φ : ThreeTadpoleH1 L hL, threeTadpoleNeumannFormConst L hL k ψ φ = 0 := by
  obtain ⟨ψD, hψD0, hsolD⟩ := exists_ne_zero_threeTadpole_of_loop_resonant L hL hloop
  have hLsum : (∑ j : Fin 3, L j) ≠ 0 :=
    (Finset.sum_pos (fun j _ ↦ hL j) Finset.univ_nonempty).ne'
  let c : ℝ := -threeTadpoleTotalIntegral L hL (threeTadpoleIncl L hL ψD) / ∑ j : Fin 3, L j
  let ψ : ThreeTadpoleH1 L hL := threeTadpoleIncl L hL ψD + c • threeTadpoleConstOneState L hL
  have hret : threeTadpoleRetract L hL ψ = ψD := by
    dsimp only [ψ]
    rw [(threeTadpoleRetract L hL).map_add, (threeTadpoleRetract L hL).map_smul,
      threeTadpoleRetract_incl, threeTadpoleRetract_constOne, smul_zero, add_zero]
  refine ⟨ψ, ?_, ?_, fun φ ↦ ?_⟩
  · intro h0
    exact hψD0 (by rw [← hret, h0, (threeTadpoleRetract L hL).map_zero])
  · dsimp only [ψ, c]
    rw [(threeTadpoleTotalIntegral L hL).map_add, (threeTadpoleTotalIntegral L hL).map_smul,
      threeTadpoleTotalIntegral_constOne, smul_eq_mul]
    field_simp [hLsum]; ring
  · rw [threeTadpoleNeumannFormConst_eq_retract, hret]
    have hsol := hsolD (threeTadpoleRetract L hL φ)
    rw [zero_apply] at hsol
    exact hsol

/-- Sharp pure-Neumann three-edge tadpole solvability: for `∀ j, k j ≠ 0` and
`k₀ / L₀ + k₁ / L₁ ≠ 0`, the pure-Neumann problem admits a weak solution iff
`f (threeTadpoleConstOneState L hL) = 0`, in which case there is a unique zero-mean weak
solution. -/
theorem existsUnique_threeTadpoleNeumann_zeroMean (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j)
    {k : Fin 3 → ℝ} (hk : ∀ j, k j ≠ 0) (hloop : k 0 / L 0 + k 1 / L 1 ≠ 0)
    (f : StrongDual ℝ (ThreeTadpoleH1 L hL)) :
    ((∃ ψ : ThreeTadpoleH1 L hL,
        ∀ φ : ThreeTadpoleH1 L hL, threeTadpoleNeumannFormConst L hL k ψ φ = f φ) ↔
      f (threeTadpoleConstOneState L hL) = 0) ∧
    (f (threeTadpoleConstOneState L hL) = 0 →
      ∃! ψ : ThreeTadpoleH1 L hL, threeTadpoleTotalIntegral L hL ψ = 0 ∧
        ∀ φ : ThreeTadpoleH1 L hL, threeTadpoleNeumannFormConst L hL k ψ φ = f φ) := by
  have hmain : f (threeTadpoleConstOneState L hL) = 0 →
      ∃! ψ : ThreeTadpoleH1 L hL, threeTadpoleTotalIntegral L hL ψ = 0 ∧
        ∀ φ : ThreeTadpoleH1 L hL, threeTadpoleNeumannFormConst L hL k ψ φ = f φ := by
    intro hf0
    obtain ⟨ψD, hψD, huniqD⟩ :=
      (isTCoercive_threeTadpoleFormConst L hL hk hloop).existsUnique_forall_eq
        (f.comp (threeTadpoleIncl L hL))
    have hLsum : (∑ j : Fin 3, L j) ≠ 0 :=
      (Finset.sum_pos (fun j _ ↦ hL j) Finset.univ_nonempty).ne'
    have hex : ∃ ψ : ThreeTadpoleH1 L hL,
        threeTadpoleTotalIntegral L hL ψ = 0 ∧ threeTadpoleRetract L hL ψ = ψD := by
      let c : ℝ := -threeTadpoleTotalIntegral L hL (threeTadpoleIncl L hL ψD) / ∑ j : Fin 3, L j
      refine ⟨threeTadpoleIncl L hL ψD + c • threeTadpoleConstOneState L hL, ?_, ?_⟩
      · dsimp only [c]
        rw [(threeTadpoleTotalIntegral L hL).map_add, (threeTadpoleTotalIntegral L hL).map_smul,
          threeTadpoleTotalIntegral_constOne, smul_eq_mul]
        field_simp [hLsum]; ring
      · rw [(threeTadpoleRetract L hL).map_add, (threeTadpoleRetract L hL).map_smul,
          threeTadpoleRetract_incl, threeTadpoleRetract_constOne, smul_zero, add_zero]
    obtain ⟨ψ, hmean_ψ, hπψ⟩ := hex
    refine ⟨ψ, ⟨hmean_ψ, fun φ ↦ ?_⟩, fun ψ' ⟨hmean', hsol'⟩ ↦ ?_⟩
    · have hform1 := threeTadpoleNeumannFormConst_eq_retract L hL k ψ φ
      rw [hπψ, hψD (threeTadpoleRetract L hL φ), ContinuousLinearMap.comp_apply,
        threeTadpoleIncl_retract, f.map_sub, f.map_smul, smul_eq_mul, hf0, mul_zero,
        sub_zero] at hform1
      exact hform1
    · have hπ_eq : threeTadpoleRetract L hL ψ' = ψD :=
        huniqD (threeTadpoleRetract L hL ψ') fun φD ↦ by
          have hstep :=
            threeTadpoleNeumannFormConst_eq_retract L hL k ψ' (threeTadpoleIncl L hL φD)
          rw [threeTadpoleRetract_incl, hsol' (threeTadpoleIncl L hL φD)] at hstep
          exact hstep.symm.trans
            (ContinuousLinearMap.comp_apply f (threeTadpoleIncl L hL) φD).symm
      have h := congrArg (threeTadpoleIncl L hL) (hπ_eq.trans hπψ.symm)
      rw [threeTadpoleIncl_retract, threeTadpoleIncl_retract] at h
      have hI := congrArg (threeTadpoleTotalIntegral L hL) h
      rw [(threeTadpoleTotalIntegral L hL).map_sub, (threeTadpoleTotalIntegral L hL).map_sub,
        (threeTadpoleTotalIntegral L hL).map_smul, (threeTadpoleTotalIntegral L hL).map_smul,
        hmean', hmean_ψ, threeTadpoleTotalIntegral_constOne, smul_eq_mul, smul_eq_mul,
        zero_sub, zero_sub, neg_inj] at hI
      have htr_eq : threeTadpoleTailLeftTrace L hL ψ' = threeTadpoleTailLeftTrace L hL ψ :=
        mul_right_cancel₀ hLsum hI
      rw [htr_eq] at h
      exact sub_left_inj.mp h
  refine ⟨⟨fun ⟨ψ, hψ⟩ ↦ ?_, fun hf0 ↦
    let ⟨ψ, ⟨_, hsol⟩, _⟩ := hmain hf0; ⟨ψ, hsol⟩⟩, hmain⟩
  rw [← hψ (threeTadpoleConstOneState L hL), threeTadpoleNeumannFormConst_apply]
  simp only [threeTadpoleConstOneState_coe_apply, edgeDerivL2_const, inner_zero_right, mul_zero,
    Finset.sum_const_zero]

end Papers.arxiv_2407_06661
