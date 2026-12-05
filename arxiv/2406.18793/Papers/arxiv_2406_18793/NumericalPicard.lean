module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Nina Mollisaca, Mauricio Sepúlveda
   Cortés, Rodfigo Véjar Asém, Octavio Vera Villagrán, "Higher order nonlinear Schrödinger
   equation in domains with moving boundaries", arXiv:2406.18793,
   https://arxiv.org/abs/2406.18793, DOI: https://doi.org/10.1002/mma.11000. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2406_18793.NumericalOperators

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Skew-Hermitian Coercivity and Picard Contraction for Crank–Nicolson (`arXiv:2406.18793`)

Adjoint identity and skew-Hermitian coercivity for `1 + B` (`discreteInner_mulVec_left`,
`discreteInner_skewHermitian_re_zero`, `discreteL2Sq_one_add_skew`), invertibility and unitary
boundedness of `cnLinearOp` and `(cnLinearOp)⁻¹ * cnRhsLinearOp`, and Banach fixed-point Picard
contraction on `EuclideanSpace ℂ (Fin (M + 1))` (`picardStepMap`,
`dist_picardStepMap_le_on_closedBall`, `mapsTo_picardStepMap_closedBall`,
`contractingWith_picardStepMap_closedBall`, `isCrankNicolsonStep_of_picardFixedPt`,
`isFixedPt_picardStepMap_iff_isCrankNicolsonStep`,
`existsUnique_crankNicolson_and_picard_convergence`), verified under standard Lean axioms.
Because zero-extended Toeplitz operators do not leave `X_M` invariant under `(cnLinearOp)⁻¹`,
the Picard contraction acts on all of `EuclideanSpace ℂ (Fin (M + 1))` (`ℂ^{M+1}`).
-/

public section
namespace Papers.arxiv_2406_18793
open Set
open scoped Matrix NNReal ENNReal

section CrankNicolsonAndPicard
variable {α β : ℝ → ℝ} {M : ℕ} {dxStep dtStep χ γ t R : ℝ}

/-- Adjoint relation `⟨P u, w⟩ = ⟨u, Pᴴ w⟩` for the discrete inner product. -/
theorem discreteInner_mulVec_left (P : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ)
    (u w : Fin (M + 1) → ℂ) : discreteInner (P *ᵥ u) w = discreteInner u (Pᴴ *ᵥ w) := by
  simp only [discreteInner_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    Finset.sum_mul, Complex.star_def, map_sum, map_mul, Complex.conj_conj, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Real part vanishing `Re ⟨B v, v⟩ = Re ⟨v, B v⟩ = 0` for skew-Hermitian `Bᴴ = -B`. -/
theorem discreteInner_skewHermitian_re_zero {B : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ}
    (hB : Bᴴ = -B) (v : Fin (M + 1) → ℂ) :
    (discreteInner (B *ᵥ v) v).re = 0 ∧ (discreteInner v (B *ᵥ v)).re = 0 := by
  have h1 : discreteInner (B *ᵥ v) v = -star (discreteInner (B *ᵥ v) v) := by
    rw [star_discreteInner, discreteInner_mulVec_left, hB, Matrix.neg_mulVec]
    simp only [discreteInner_apply, Pi.neg_apply, Complex.star_def, map_neg, mul_neg,
      Finset.sum_neg_distrib]
  have hre : (discreteInner (B *ᵥ v) v).re = 0 := by
    have := congrArg Complex.re h1
    simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at this; linarith
  exact ⟨hre, by rw [← star_discreteInner, Complex.star_def, Complex.conj_re, hre]⟩

/-- Pythagorean norm identity `‖(1 + B) v‖² = ‖v‖² + ‖B v‖²` for skew-Hermitian `Bᴴ = -B`. -/
theorem discreteL2Sq_one_add_skew {B : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ}
    (hB : Bᴴ = -B) (v : Fin (M + 1) → ℂ) :
    discreteL2Sq ((1 + B) *ᵥ v) = discreteL2Sq v + discreteL2Sq (B *ᵥ v) := by
  have hskew := discreteInner_skewHermitian_re_zero hB v
  rw [← discreteInner_self_re, Matrix.add_mulVec, Matrix.one_mulVec, discreteInner_add_left,
    discreteInner_add_right, discreteInner_add_right]
  simp only [Complex.add_re, discreteInner_self_re, hskew.1, hskew.2]; ring

private noncomputable def cnSkewPart (M : ℕ) (dxStep dtStep χ γ pVal : ℝ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  ((dtStep * χ * pVal ^ 3 / 2 : ℝ) : ℂ) • (matD3 M dxStep).map Complex.ofReal -
    (Complex.I * ((dtStep * γ * pVal ^ 2 / 2 : ℝ) : ℂ)) • (matD2 M dxStep).map Complex.ofReal

private lemma cnSkewPart_conjTranspose (M : ℕ) (dxStep dtStep χ γ pVal : ℝ) :
    (cnSkewPart M dxStep dtStep χ γ pVal)ᴴ = -cnSkewPart M dxStep dtStep χ γ pVal := by
  ext i j
  have hd3 := congrArg (fun A ↦ A i j) (matD3_transpose M dxStep)
  have hd2 := congrArg (fun A ↦ A i j) (matD2_transpose M dxStep)
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at hd3 hd2
  simp only [cnSkewPart, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.map_apply, Matrix.neg_apply, smul_eq_mul, Complex.star_def, map_sub, map_mul,
    Complex.conj_ofReal, Complex.conj_I, hd3, hd2, Complex.ofReal_neg, map_neg]; ring

/-- Lower norm bound `‖v‖² ≤ ‖cnLinearOp v‖²` from skew-Hermitian decomposition. -/
theorem discreteL2Sq_le_cnLinearOp_mulVec (dxStep dtStep χ γ pVal : ℝ) (v : Fin (M + 1) → ℂ) :
    discreteL2Sq v ≤ discreteL2Sq (cnLinearOp M dxStep dtStep χ γ pVal *ᵥ v) := by
  have hA : cnLinearOp M dxStep dtStep χ γ pVal = 1 + cnSkewPart M dxStep dtStep χ γ pVal := by
    simp only [cnLinearOp_def, cnSkewPart, add_sub_assoc]
  rw [hA, discreteL2Sq_one_add_skew (cnSkewPart_conjTranspose M dxStep dtStep χ γ pVal)]
  linarith [discreteL2Sq_nonneg (cnSkewPart M dxStep dtStep χ γ pVal *ᵥ v)]

/-- Injectivity of matrix-vector multiplication by `cnLinearOp`. -/
theorem cnLinearOp_mulVec_injective (M : ℕ) (dxStep dtStep χ γ pVal : ℝ) :
    Function.Injective (cnLinearOp M dxStep dtStep χ γ pVal).mulVec := fun u w h ↦ by
  have hsub : cnLinearOp M dxStep dtStep χ γ pVal *ᵥ (u - w) = 0 := by
    rw [Matrix.mulVec_sub, h, sub_self]
  have hle := discreteL2Sq_le_cnLinearOp_mulVec dxStep dtStep χ γ pVal (u - w)
  rw [hsub, discreteL2Sq_zero] at hle
  exact sub_eq_zero.1 (discreteL2Sq_eq_zero_iff.1 (le_antisymm hle (discreteL2Sq_nonneg _)))

/-- Non-singularity of `cnLinearOp` for all real mesh/equation parameters. -/
theorem isUnit_det_cnLinearOp (M : ℕ) (dxStep dtStep χ γ pVal : ℝ) :
    IsUnit (cnLinearOp M dxStep dtStep χ γ pVal).det := by
  rw [isUnit_iff_ne_zero]; intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  exact hv_ne (cnLinearOp_mulVec_injective M dxStep dtStep χ γ pVal
    (hv0.trans (Matrix.mulVec_zero _).symm))

/-- Non-expansiveness `‖(cnLinearOp)⁻¹ y‖² ≤ ‖y‖²`. -/
theorem discreteL2Sq_cnLinearOp_inv_mulVec_le (dxStep dtStep χ γ pVal : ℝ)
    (y : Fin (M + 1) → ℂ) :
    discreteL2Sq ((cnLinearOp M dxStep dtStep χ γ pVal)⁻¹ *ᵥ y) ≤ discreteL2Sq y := by
  have hdet := isUnit_det_cnLinearOp M dxStep dtStep χ γ pVal
  have hAy : cnLinearOp M dxStep dtStep χ γ pVal *ᵥ
      ((cnLinearOp M dxStep dtStep χ γ pVal)⁻¹ *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have h := discreteL2Sq_le_cnLinearOp_mulVec dxStep dtStep χ γ pVal
    ((cnLinearOp M dxStep dtStep χ γ pVal)⁻¹ *ᵥ y)
  rwa [hAy] at h

/-- Exact discrete `ℓ²` isometry `‖(cnLinearOp)⁻¹ (cnRhsLinearOp v)‖² = ‖v‖²`. -/
theorem discreteL2Sq_cnLinearOp_inv_cnRhsLinearOp_mulVec (dxStep dtStep χ γ pVal : ℝ)
    (v : Fin (M + 1) → ℂ) : discreteL2Sq ((cnLinearOp M dxStep dtStep χ γ pVal)⁻¹ *ᵥ
      (cnRhsLinearOp M dxStep dtStep χ γ pVal *ᵥ v)) = discreteL2Sq v := by
  have hB := cnSkewPart_conjTranspose M dxStep dtStep χ γ pVal
  have hdet := isUnit_det_cnLinearOp M dxStep dtStep χ γ pVal
  set B := cnSkewPart M dxStep dtStep χ γ pVal; set A := cnLinearOp M dxStep dtStep χ γ pVal
  have hA : A = 1 + B := by simp only [A, cnLinearOp_def, B, cnSkewPart, add_sub_assoc]
  have hR : cnRhsLinearOp M dxStep dtStep χ γ pVal = 1 + (-B) := by
    ext i j; simp only [cnRhsLinearOp_apply, Matrix.add_apply, Matrix.neg_apply, B, cnSkewPart,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]; ring
  have hcomm : A⁻¹ * (1 + (-B)) = (1 + (-B)) * A⁻¹ := by
    have h1 : A * (1 + (-B)) = (1 + (-B)) * A := by rw [hA]; noncomm_ring
    calc A⁻¹ * (1 + (-B)) = A⁻¹ * ((1 + (-B)) * A) * A⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv A hdet, Matrix.mul_one]
      _ = (1 + (-B)) * A⁻¹ := by
          rw [← h1, ← Matrix.mul_assoc A⁻¹, Matrix.nonsing_inv_mul A hdet, Matrix.one_mul]
  set q := A⁻¹ *ᵥ v
  have hAq : A *ᵥ q = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  have hnegB : (-B)ᴴ = -(-B) := by rw [Matrix.conjTranspose_neg, hB]
  have hnegSq : discreteL2Sq ((-B) *ᵥ q) = discreteL2Sq (B *ᵥ q) := by
    simp [discreteL2Sq_apply, Matrix.neg_mulVec]
  rw [hR, Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, discreteL2Sq_one_add_skew hnegB,
    hnegSq, ← discreteL2Sq_one_add_skew hB, ← hA, hAq]

/-- Picard fixed-point operator `\label{pto_fijo}` on `EuclideanSpace ℂ (Fin (M + 1))`. -/
noncomputable def picardStepMap (α β : ℝ → ℝ) (M : ℕ) (dxStep dtStep χ γ t : ℝ)
    (uCurr JMid z : EuclideanSpace ℂ (Fin (M + 1))) : EuclideanSpace ℂ (Fin (M + 1)) :=
  let e := EuclideanSpace.equiv (Fin (M + 1)) ℂ
  e.symm ((cnLinearOp M dxStep dtStep χ γ (widthInv α β t))⁻¹ *ᵥ
    (cnRhsLinearOp M dxStep dtStep χ γ (widthInv α β t) *ᵥ e uCurr -
      (dtStep : ℂ) • driftCenteredVec α β dxStep t (e uCurr) -
      (Complex.I * (dtStep : ℂ)) • cubicVec (midpointVec (e z) (e uCurr)) +
      (dtStep : ℂ) • e JMid))
theorem picardStepMap_def (α β : ℝ → ℝ) (M : ℕ) (dxStep dtStep χ γ t : ℝ)
    (uCurr JMid z : EuclideanSpace ℂ (Fin (M + 1))) :
    picardStepMap α β M dxStep dtStep χ γ t uCurr JMid z =
      (EuclideanSpace.equiv (Fin (M + 1)) ℂ).symm
        ((cnLinearOp M dxStep dtStep χ γ (widthInv α β t))⁻¹ *ᵥ
          (cnRhsLinearOp M dxStep dtStep χ γ (widthInv α β t) *ᵥ
              EuclideanSpace.equiv (Fin (M + 1)) ℂ uCurr -
            (dtStep : ℂ) • driftCenteredVec α β dxStep t
              (EuclideanSpace.equiv (Fin (M + 1)) ℂ uCurr) -
            (Complex.I * (dtStep : ℂ)) • cubicVec (midpointVec
              (EuclideanSpace.equiv (Fin (M + 1)) ℂ z)
              (EuclideanSpace.equiv (Fin (M + 1)) ℂ uCurr)) +
            (dtStep : ℂ) • EuclideanSpace.equiv (Fin (M + 1)) ℂ JMid)) := by rfl
@[simp, grind =] theorem picardStepMap_apply (α β : ℝ → ℝ) (M : ℕ) (dxStep dtStep χ γ t : ℝ)
    (uCurr JMid z : EuclideanSpace ℂ (Fin (M + 1))) (j : Fin (M + 1)) :
    picardStepMap α β M dxStep dtStep χ γ t uCurr JMid z j =
      ((cnLinearOp M dxStep dtStep χ γ (widthInv α β t))⁻¹ *ᵥ
        (cnRhsLinearOp M dxStep dtStep χ γ (widthInv α β t) *ᵥ
            EuclideanSpace.equiv (Fin (M + 1)) ℂ uCurr -
          (dtStep : ℂ) • driftCenteredVec α β dxStep t
            (EuclideanSpace.equiv (Fin (M + 1)) ℂ uCurr) -
          (Complex.I * (dtStep : ℂ)) • cubicVec (midpointVec
            (EuclideanSpace.equiv (Fin (M + 1)) ℂ z)
            (EuclideanSpace.equiv (Fin (M + 1)) ℂ uCurr)) +
          (dtStep : ℂ) • EuclideanSpace.equiv (Fin (M + 1)) ℂ JMid)) j := by rfl

private lemma norm_cubic_sub_le {a b : ℂ} {B : ℝ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) :
    ‖((‖a‖ ^ 2 : ℝ) : ℂ) * a - ((‖b‖ ^ 2 : ℝ) : ℂ) * b‖ ≤ 3 * B ^ 2 * ‖a - b‖ := by
  have hB : 0 ≤ B := le_trans (norm_nonneg a) ha
  have hid : ((‖a‖ ^ 2 : ℝ) : ℂ) * a - ((‖b‖ ^ 2 : ℝ) : ℂ) * b =
      ((‖a‖ ^ 2 : ℝ) : ℂ) * (a - b) + (((‖a‖ + ‖b‖) * (‖a‖ - ‖b‖) : ℝ) : ℂ) * b := by
    push_cast; ring
  rw [hid]
  calc _ ≤ ‖((‖a‖ ^ 2 : ℝ) : ℂ) * (a - b)‖ + ‖(((‖a‖ + ‖b‖) * (‖a‖ - ‖b‖) : ℝ) : ℂ) * b‖ :=
        norm_add_le _ _
    _ = ‖a‖ ^ 2 * ‖a - b‖ + (‖a‖ + ‖b‖) * |‖a‖ - ‖b‖| * ‖b‖ := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sq,
          abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b))]
    _ ≤ ‖a‖ ^ 2 * ‖a - b‖ + (‖a‖ + ‖b‖) * ‖a - b‖ * ‖b‖ := by
        gcongr; exact abs_norm_sub_norm_le a b
    _ = (‖a‖ ^ 2 + ‖a‖ * ‖b‖ + ‖b‖ ^ 2) * ‖a - b‖ := by ring
    _ ≤ 3 * B ^ 2 * ‖a - b‖ := by gcongr; nlinarith [norm_nonneg a, norm_nonneg b]

private lemma norm_coord_le_euclidean (x : EuclideanSpace ℂ (Fin (M + 1))) (j : Fin (M + 1)) :
    ‖x j‖ ≤ ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (x j)), EuclideanSpace.norm_eq]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖x i‖) (Finset.mem_univ j))

private lemma norm_midpoint_coord_le (z uCurr : EuclideanSpace ℂ (Fin (M + 1)))
    (hz : ‖z‖ ≤ R) (j : Fin (M + 1)) :
    ‖midpointVec (EuclideanSpace.equiv (Fin (M + 1)) ℂ z)
        (EuclideanSpace.equiv (Fin (M + 1)) ℂ uCurr) j‖ ≤ (R + ‖uCurr‖) / 2 := by
  rw [midpointVec_apply]
  calc ‖(z j + uCurr j) / 2‖ = ‖z j + uCurr j‖ / 2 := by simp
    _ ≤ (‖z j‖ + ‖uCurr j‖) / 2 := by gcongr; exact norm_add_le _ _
    _ ≤ (R + ‖uCurr‖) / 2 := by
      gcongr; · exact le_trans (norm_coord_le_euclidean z j) hz
      · exact norm_coord_le_euclidean uCurr j

private lemma norm_symm_cnLinearOp_inv_le (dxStep dtStep χ γ pVal : ℝ) (y : Fin (M + 1) → ℂ) :
    ‖(EuclideanSpace.equiv (Fin (M + 1)) ℂ).symm
      ((cnLinearOp M dxStep dtStep χ γ pVal)⁻¹ *ᵥ y)‖ ≤
      ‖(EuclideanSpace.equiv (Fin (M + 1)) ℂ).symm y‖ := by
  have hsq := discreteL2Sq_cnLinearOp_inv_mulVec_le dxStep dtStep χ γ pVal y
  rw [← norm_sq_euclideanSpace_symm_eq, ← norm_sq_euclideanSpace_symm_eq] at hsq
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Lipschitz estimate for `picardStepMap` on `Metric.closedBall 0 R`. -/
theorem dist_picardStepMap_le_on_closedBall
    (uCurr JMid : EuclideanSpace ℂ (Fin (M + 1))) {z₁ z₂ : EuclideanSpace ℂ (Fin (M + 1))}
    (hz₁ : z₁ ∈ Metric.closedBall 0 R) (hz₂ : z₂ ∈ Metric.closedBall 0 R) :
    dist (picardStepMap α β M dxStep dtStep χ γ t uCurr JMid z₁)
      (picardStepMap α β M dxStep dtStep χ γ t uCurr JMid z₂) ≤
      |dtStep| * ((3 / 8) * (R + ‖uCurr‖) ^ 2) * dist z₁ z₂ := by
  set e := EuclideanSpace.equiv (Fin (M + 1)) ℂ
  set diff := cubicVec (midpointVec (e z₁) (e uCurr)) - cubicVec (midpointVec (e z₂) (e uCurr))
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : picardStepMap α β M dxStep dtStep χ γ t uCurr JMid z₁ -
      picardStepMap α β M dxStep dtStep χ γ t uCurr JMid z₂ =
      e.symm ((cnLinearOp M dxStep dtStep χ γ (widthInv α β t))⁻¹ *ᵥ
        (-(Complex.I * (dtStep : ℂ)) • diff)) := by
    rw [picardStepMap_def, picardStepMap_def, ← map_sub, ← Matrix.mulVec_sub]
    congr 2; ext j
    simp only [diff, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hz₁' : ‖z₁‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz₁
  have hz₂' : ‖z₂‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz₂
  have hcoord : ∀ j : Fin (M + 1),
      ‖diff j‖ ≤ (3 / 8) * (R + ‖uCurr‖) ^ 2 * ‖e (z₁ - z₂) j‖ := fun j ↦ by
    have hms : midpointVec (e z₁) (e uCurr) j - midpointVec (e z₂) (e uCurr) j =
        e (z₁ - z₂) j / 2 := by rw [map_sub]; simp only [midpointVec_apply, Pi.sub_apply]; ring
    have hdiff_j : diff j = ((‖midpointVec (e z₁) (e uCurr) j‖ ^ 2 : ℝ) : ℂ) *
          midpointVec (e z₁) (e uCurr) j -
        ((‖midpointVec (e z₂) (e uCurr) j‖ ^ 2 : ℝ) : ℂ) * midpointVec (e z₂) (e uCurr) j := by
      dsimp only [diff]; rw [Pi.sub_apply, cubicVec_apply, cubicVec_apply]
    calc ‖diff j‖ ≤ 3 * ((R + ‖uCurr‖) / 2) ^ 2 *
            ‖midpointVec (e z₁) (e uCurr) j - midpointVec (e z₂) (e uCurr) j‖ := by
          rw [hdiff_j]
          exact norm_cubic_sub_le (norm_midpoint_coord_le z₁ uCurr hz₁' j)
            (norm_midpoint_coord_le z₂ uCurr hz₂' j)
      _ = (3 / 8) * (R + ‖uCurr‖) ^ 2 * ‖e (z₁ - z₂) j‖ := by
          rw [hms, norm_div, Complex.norm_ofNat]; ring
  have hdiff_norm : ‖e.symm diff‖ ≤ (3 / 8) * (R + ‖uCurr‖) ^ 2 * ‖z₁ - z₂‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_sq_euclideanSpace_symm_eq, discreteL2Sq_apply, mul_pow, mul_pow,
      norm_sq_euclideanSpace_eq, discreteL2Sq_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hcoord j) 2
  rw [hsub]; refine (norm_symm_cnLinearOp_inv_le _ _ _ _ _ _).trans ?_
  rw [map_smul, norm_smul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left hdiff_norm (abs_nonneg _)

/-- Self-mapping of `Metric.closedBall 0 R` under `picardStepMap` for sufficiently small `Δt`. -/
theorem mapsTo_picardStepMap_closedBall (hR : 0 ≤ R) (hdt : 0 ≤ dtStep)
    (uCurr JMid : EuclideanSpace ℂ (Fin (M + 1)))
    (hball : ‖uCurr‖ + dtStep *
      (‖(EuclideanSpace.equiv (Fin (M + 1)) ℂ).symm
          (driftCenteredVec α β dxStep t (EuclideanSpace.equiv (Fin (M + 1)) ℂ uCurr))‖ +
        (1 / 8) * (R + ‖uCurr‖) ^ 3 + ‖JMid‖) ≤ R) :
    MapsTo (picardStepMap α β M dxStep dtStep χ γ t uCurr JMid)
      (Metric.closedBall 0 R) (Metric.closedBall 0 R) := fun z hz ↦ by
  set e := EuclideanSpace.equiv (Fin (M + 1)) ℂ
  set cub := cubicVec (midpointVec (e z) (e uCurr))
  rw [Metric.mem_closedBall, dist_zero_right]
  have hz' : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hsplit : picardStepMap α β M dxStep dtStep χ γ t uCurr JMid z =
      e.symm ((cnLinearOp M dxStep dtStep χ γ (widthInv α β t))⁻¹ *ᵥ
        (cnRhsLinearOp M dxStep dtStep χ γ (widthInv α β t) *ᵥ e uCurr)) +
      e.symm ((cnLinearOp M dxStep dtStep χ γ (widthInv α β t))⁻¹ *ᵥ
        (-(dtStep : ℂ) • driftCenteredVec α β dxStep t (e uCurr) -
          (Complex.I * (dtStep : ℂ)) • cub + (dtStep : ℂ) • e JMid)) := by
    rw [picardStepMap_def, ← map_add, ← Matrix.mulVec_add]; congr 2; ext j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, neg_mul]; ring
  have hlin : ‖e.symm ((cnLinearOp M dxStep dtStep χ γ (widthInv α β t))⁻¹ *ᵥ
      (cnRhsLinearOp M dxStep dtStep χ γ (widthInv α β t) *ᵥ e uCurr))‖ = ‖uCurr‖ := by
    have hsq := discreteL2Sq_cnLinearOp_inv_cnRhsLinearOp_mulVec dxStep dtStep χ γ
      (widthInv α β t) (e uCurr)
    rw [← norm_sq_euclideanSpace_symm_eq, ← norm_sq_euclideanSpace_eq] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  have hcub : ‖e.symm cub‖ ≤ (1 / 8) * (R + ‖uCurr‖) ^ 3 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_sq_euclideanSpace_symm_eq, discreteL2Sq_apply]
    have hsum : ∑ j, ‖cub j‖ ^ 2 ≤ ((R + ‖uCurr‖) / 2) ^ 4 *
        ‖e.symm (midpointVec (e z) (e uCurr))‖ ^ 2 := by
      rw [norm_sq_euclideanSpace_symm_eq, discreteL2Sq_apply, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hm4 := pow_le_pow_left₀ (norm_nonneg _) (norm_midpoint_coord_le z uCurr hz' j) 4
      have hc : ‖cub j‖ ^ 2 = ‖midpointVec (e z) (e uCurr) j‖ ^ 4 *
          ‖midpointVec (e z) (e uCurr) j‖ ^ 2 := by
        dsimp only [cub]; rw [cubicVec_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_sq]; ring
      rw [hc]; exact mul_le_mul_of_nonneg_right hm4 (sq_nonneg _)
    have hmid_norm : ‖e.symm (midpointVec (e z) (e uCurr))‖ ≤ (R + ‖uCurr‖) / 2 := by
      have hmidE : e.symm (midpointVec (e z) (e uCurr)) = ((1 / 2 : ℝ) : ℂ) • (z + uCurr) := by
        apply e.injective; rw [e.apply_symm_apply, map_smul, map_add]; ext j
        simp only [midpointVec_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; push_cast; ring
      rw [hmidE, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      calc (1 / 2 : ℝ) * ‖z + uCurr‖ ≤ (1 / 2) * (‖z‖ + ‖uCurr‖) := by gcongr; exact norm_add_le _ _
        _ ≤ (R + ‖uCurr‖) / 2 := by linarith
    calc ∑ j, ‖cub j‖ ^ 2 ≤ ((R + ‖uCurr‖) / 2) ^ 4 * ((R + ‖uCurr‖) / 2) ^ 2 :=
          hsum.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hmid_norm 2)
            (by positivity))
      _ = ((1 / 8) * (R + ‖uCurr‖) ^ 3) ^ 2 := by ring
  have hrem : ‖e.symm ((cnLinearOp M dxStep dtStep χ γ (widthInv α β t))⁻¹ *ᵥ
      (-(dtStep : ℂ) • driftCenteredVec α β dxStep t (e uCurr) -
        (Complex.I * (dtStep : ℂ)) • cub + (dtStep : ℂ) • e JMid))‖ ≤
      dtStep * (‖e.symm (driftCenteredVec α β dxStep t (e uCurr))‖ +
        (1 / 8) * (R + ‖uCurr‖) ^ 3 + ‖JMid‖) := by
    refine (norm_symm_cnLinearOp_inv_le _ _ _ _ _ _).trans ?_
    simp only [map_add, map_sub, map_smul]; rw [e.symm_apply_apply]
    calc ‖(-(dtStep : ℂ)) • e.symm (driftCenteredVec α β dxStep t (e uCurr)) -
            (Complex.I * (dtStep : ℂ)) • e.symm cub + (dtStep : ℂ) • JMid‖
        ≤ ‖(-(dtStep : ℂ)) • e.symm (driftCenteredVec α β dxStep t (e uCurr)) -
            (Complex.I * (dtStep : ℂ)) • e.symm cub‖ + ‖(dtStep : ℂ) • JMid‖ := norm_add_le _ _
      _ ≤ ‖(-(dtStep : ℂ)) • e.symm (driftCenteredVec α β dxStep t (e uCurr))‖ +
            ‖(Complex.I * (dtStep : ℂ)) • e.symm cub‖ + ‖(dtStep : ℂ) • JMid‖ := by
          gcongr; exact norm_sub_le _ _
      _ = dtStep * (‖e.symm (driftCenteredVec α β dxStep t (e uCurr))‖ + ‖e.symm cub‖ +
            ‖JMid‖) := by
          simp only [norm_smul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg hdt]; ring
      _ ≤ _ := by gcongr
  rw [hsplit]; exact (norm_add_le _ _).trans (by linarith [hlin, hrem, hball])

/-- Banach contraction witness `ContractingWith` for `picardStepMap` on `Metric.closedBall 0 R`. -/
theorem contractingWith_picardStepMap_closedBall (hdt : 0 ≤ dtStep)
    (uCurr JMid : EuclideanSpace ℂ (Fin (M + 1)))
    (hsf : MapsTo (picardStepMap α β M dxStep dtStep χ γ t uCurr JMid)
      (Metric.closedBall 0 R) (Metric.closedBall 0 R))
    (hK : dtStep * ((3 / 8) * (R + ‖uCurr‖) ^ 2) < 1) :
    ContractingWith ⟨dtStep * ((3 / 8) * (R + ‖uCurr‖) ^ 2), by positivity⟩
      (hsf.restrict (picardStepMap α β M dxStep dtStep χ γ t uCurr JMid)
        (Metric.closedBall 0 R) (Metric.closedBall 0 R)) := by
  refine ⟨by exact_mod_cast hK, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
  have hd := dist_picardStepMap_le_on_closedBall (α := α) (β := β) (dxStep := dxStep)
    (dtStep := dtStep) (χ := χ) (γ := γ) (t := t) uCurr JMid z₁.2 z₂.2
  rwa [abs_of_nonneg hdt] at hd

/-- Every fixed point of `picardStepMap` solves the Crank–Nicolson step `IsCrankNicolsonStep`. -/
theorem isCrankNicolsonStep_of_picardFixedPt (hdt : dtStep ≠ 0)
    {uCurr JMid uNext : EuclideanSpace ℂ (Fin (M + 1))}
    (hfp : Function.IsFixedPt (picardStepMap α β M dxStep dtStep χ γ t uCurr JMid) uNext) :
    IsCrankNicolsonStep α β M dxStep dtStep χ γ t
      (EuclideanSpace.equiv (Fin (M + 1)) ℂ uCurr)
      (EuclideanSpace.equiv (Fin (M + 1)) ℂ uNext)
      (EuclideanSpace.equiv (Fin (M + 1)) ℂ JMid) := by
  rw [isCrankNicolsonStep_iff_cnLinearOp hdt]
  set e := EuclideanSpace.equiv (Fin (M + 1)) ℂ
  set A := cnLinearOp M dxStep dtStep χ γ (widthInv α β t)
  have hdet := isUnit_det_cnLinearOp M dxStep dtStep χ γ (widthInv α β t)
  have heq : e uNext = e (picardStepMap α β M dxStep dtStep χ γ t uCurr JMid uNext) :=
    congrArg e hfp.eq.symm
  rw [picardStepMap_def, e.apply_symm_apply] at heq
  calc A *ᵥ e uNext = A *ᵥ (A⁻¹ *ᵥ _) := congrArg (A *ᵥ ·) heq
    _ = _ := by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]

/-- Fixed points of `picardStepMap` coincide with solutions of `IsCrankNicolsonStep` when
`dtStep ≠ 0`. -/
theorem isFixedPt_picardStepMap_iff_isCrankNicolsonStep (hdt : dtStep ≠ 0)
    {uCurr JMid uNext : EuclideanSpace ℂ (Fin (M + 1))} :
    Function.IsFixedPt (picardStepMap α β M dxStep dtStep χ γ t uCurr JMid) uNext ↔
      IsCrankNicolsonStep α β M dxStep dtStep χ γ t
        (EuclideanSpace.equiv (Fin (M + 1)) ℂ uCurr)
        (EuclideanSpace.equiv (Fin (M + 1)) ℂ uNext)
        (EuclideanSpace.equiv (Fin (M + 1)) ℂ JMid) := by
  refine ⟨isCrankNicolsonStep_of_picardFixedPt hdt, fun hcn ↦ ?_⟩
  rw [isCrankNicolsonStep_iff_cnLinearOp hdt] at hcn
  set e := EuclideanSpace.equiv (Fin (M + 1)) ℂ
  set A := cnLinearOp M dxStep dtStep χ γ (widthInv α β t)
  have hdet := isUnit_det_cnLinearOp M dxStep dtStep χ γ (widthInv α β t)
  have heq : e uNext = A⁻¹ *ᵥ
      (cnRhsLinearOp M dxStep dtStep χ γ (widthInv α β t) *ᵥ e uCurr -
        (dtStep : ℂ) • driftCenteredVec α β dxStep t (e uCurr) -
        (Complex.I * (dtStep : ℂ)) • cubicVec (midpointVec (e uNext) (e uCurr)) +
        (dtStep : ℂ) • e JMid) := by
    calc e uNext = (A⁻¹ * A) *ᵥ e uNext := by
          rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
      _ = A⁻¹ *ᵥ (A *ᵥ e uNext) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = _ := congrArg (A⁻¹ *ᵥ ·) hcn
  rw [Function.IsFixedPt, picardStepMap_def]
  exact (e.injective (by rw [e.apply_symm_apply]; exact heq)).symm

end CrankNicolsonAndPicard

/-- Explicit time-step threshold `dtMax > 0` for the Picard iteration `\label{pto_fijo}`: for
all `0 < dtStep < dtMax`, there exists a unique fixed point `uNext` in
`Metric.closedBall 0 (‖uCurr‖ + 1)` solving `IsCrankNicolsonStep`, and the iterates from any
initial point `z₀` in that ball remain inside it and converge linearly to `uNext`. -/
theorem existsUnique_crankNicolson_and_picard_convergence
    (α β : ℝ → ℝ) (M : ℕ) (dxStep χ γ t : ℝ)
    (uCurr JMid : EuclideanSpace ℂ (Fin (M + 1))) :
    let e := EuclideanSpace.equiv (Fin (M + 1)) ℂ
    let dtMax : ℝ := 1 / (‖e.symm (driftCenteredVec α β dxStep t (e uCurr))‖ +
      (1 / 8) * (2 * ‖uCurr‖ + 1) ^ 3 + (3 / 8) * (2 * ‖uCurr‖ + 1) ^ 2 + ‖JMid‖ + 1)
    0 < dtMax ∧ ∀ dtStep : ℝ, 0 < dtStep → dtStep < dtMax →
      let K : ℝ := dtStep * ((3 / 8) * (2 * ‖uCurr‖ + 1) ^ 2)
      0 ≤ K ∧ K < 1 ∧
      ∃ uNext ∈ Metric.closedBall 0 (‖uCurr‖ + 1),
        Function.IsFixedPt (picardStepMap α β M dxStep dtStep χ γ t uCurr JMid) uNext ∧
        IsCrankNicolsonStep α β M dxStep dtStep χ γ t (e uCurr) (e uNext) (e JMid) ∧
        (∀ y ∈ Metric.closedBall 0 (‖uCurr‖ + 1),
          (Function.IsFixedPt (picardStepMap α β M dxStep dtStep χ γ t uCurr JMid) y ∨
            IsCrankNicolsonStep α β M dxStep dtStep χ γ t (e uCurr) (e y) (e JMid)) →
          y = uNext) ∧
        (∀ z₀ ∈ Metric.closedBall 0 (‖uCurr‖ + 1),
          (∀ p : ℕ, (picardStepMap α β M dxStep dtStep χ γ t uCurr JMid)^[p] z₀ ∈
            Metric.closedBall 0 (‖uCurr‖ + 1)) ∧
          Filter.Tendsto
            (fun p : ℕ ↦ (picardStepMap α β M dxStep dtStep χ γ t uCurr JMid)^[p] z₀)
            Filter.atTop (nhds uNext) ∧
          dist (picardStepMap α β M dxStep dtStep χ γ t uCurr JMid z₀) uNext ≤
            K * dist z₀ uNext ∧
          ∀ p : ℕ,
            dist ((picardStepMap α β M dxStep dtStep χ γ t uCurr JMid)^[p] z₀) uNext ≤
              K ^ p / (1 - K) * dist z₀
                (picardStepMap α β M dxStep dtStep χ γ t uCurr JMid z₀)) := by
  intro e dtMax
  set R : ℝ := ‖uCurr‖ + 1
  set D : ℝ := ‖e.symm (driftCenteredVec α β dxStep t (e uCurr))‖ +
    (1 / 8) * (2 * ‖uCurr‖ + 1) ^ 3 + (3 / 8) * (2 * ‖uCurr‖ + 1) ^ 2 + ‖JMid‖ + 1
  have hDpos : 0 < D := by positivity
  have hdtMax : 0 < dtMax := one_div_pos.2 hDpos
  refine ⟨hdtMax, fun dtStep hdt hlt ↦ ?_⟩
  set f := picardStepMap α β M dxStep dtStep χ γ t uCurr JMid
  set K : ℝ := dtStep * ((3 / 8) * (2 * ‖uCurr‖ + 1) ^ 2)
  have hdt_mul_D : dtStep * D < 1 := by
    calc dtStep * D < dtMax * D := mul_lt_mul_of_pos_right hlt hDpos
      _ = 1 := one_div_mul_cancel hDpos.ne'
  have hK0 : 0 ≤ K := by positivity
  have hK1 : K < 1 := by
    have hK_le : K ≤ dtStep * D := mul_le_mul_of_nonneg_left (by
      have h1 : 0 ≤ ‖e.symm (driftCenteredVec α β dxStep t (e uCurr))‖ := norm_nonneg _
      have h2 : 0 ≤ (1 / 8 : ℝ) * (2 * ‖uCurr‖ + 1) ^ 3 := by positivity
      have h3 : 0 ≤ ‖JMid‖ := norm_nonneg _
      dsimp only [D]; linarith) hdt.le
    exact hK_le.trans_lt hdt_mul_D
  have hR0 : 0 ≤ R := by dsimp only [R]; positivity
  have hball : ‖uCurr‖ + dtStep *
      (‖e.symm (driftCenteredVec α β dxStep t (e uCurr))‖ +
        (1 / 8) * (R + ‖uCurr‖) ^ 3 + ‖JMid‖) ≤ R := by
    have hR2 : R + ‖uCurr‖ = 2 * ‖uCurr‖ + 1 := by dsimp only [R]; ring
    have hsub_le : dtStep * (‖e.symm (driftCenteredVec α β dxStep t (e uCurr))‖ +
        (1 / 8) * (2 * ‖uCurr‖ + 1) ^ 3 + ‖JMid‖) ≤ dtStep * D :=
      mul_le_mul_of_nonneg_left (by
        have hsq : 0 ≤ (3 / 8 : ℝ) * (2 * ‖uCurr‖ + 1) ^ 2 := by positivity
        dsimp only [D]; linarith) hdt.le
    rw [hR2]; dsimp only [R]; linarith [hsub_le, hdt_mul_D]
  have hsf : MapsTo f (Metric.closedBall 0 R) (Metric.closedBall 0 R) :=
    mapsTo_picardStepMap_closedBall hR0 hdt.le uCurr JMid hball
  have hKR : dtStep * ((3 / 8) * (R + ‖uCurr‖) ^ 2) < 1 := by
    simpa only [show R + ‖uCurr‖ = 2 * ‖uCurr‖ + 1 by dsimp only [R]; ring] using hK1
  have hcon := contractingWith_picardStepMap_closedBall hdt.le uCurr JMid hsf hKR
  set F := hsf.restrict f (Metric.closedBall 0 R) (Metric.closedBall 0 R)
  have hsc : IsComplete (Metric.closedBall (0 : EuclideanSpace ℂ (Fin (M + 1))) R) :=
    Metric.isClosed_closedBall.isComplete
  obtain ⟨uNext, huNext_mem, huNext_fp, _, _⟩ := hcon.exists_fixedPoint' hsc hsf
    (Metric.mem_closedBall_self hR0) (edist_ne_top _ _)
  have huNext_cn : IsCrankNicolsonStep α β M dxStep dtStep χ γ t
      (e uCurr) (e uNext) (e JMid) :=
    (isFixedPt_picardStepMap_iff_isCrankNicolsonStep hdt.ne').1 huNext_fp
  have huniq : ∀ y ∈ Metric.closedBall 0 R,
      (Function.IsFixedPt f y ∨
        IsCrankNicolsonStep α β M dxStep dtStep χ γ t (e uCurr) (e y) (e JMid)) →
      y = uNext := fun y hy hor ↦ by
    have hy_fp : Function.IsFixedPt f y := hor.elim id
      ((isFixedPt_picardStepMap_iff_isCrankNicolsonStep hdt.ne').2)
    have hR2 : R + ‖uCurr‖ = 2 * ‖uCurr‖ + 1 := by dsimp only [R]; ring
    have hd := dist_picardStepMap_le_on_closedBall (α := α) (β := β) (dxStep := dxStep)
      (dtStep := dtStep) (χ := χ) (γ := γ) (t := t) uCurr JMid hy huNext_mem
    change dist (f y) (f uNext) ≤ |dtStep| * ((3 / 8) * (R + ‖uCurr‖) ^ 2) * dist y uNext at hd
    rw [abs_of_pos hdt, hR2, hy_fp.eq, huNext_fp.eq] at hd
    change dist y uNext ≤ K * dist y uNext at hd
    have hle0 : (1 - K) * dist y uNext ≤ 0 := by
      calc (1 - K) * dist y uNext = dist y uNext - K * dist y uNext := by ring
        _ ≤ 0 := sub_nonpos.2 hd
    exact dist_le_zero.1 (nonpos_of_mul_nonpos_right hle0 (sub_pos.2 hK1))
  refine ⟨hK0, hK1, uNext, huNext_mem, huNext_fp, huNext_cn, huniq, fun z₀ hz₀ ↦ ?_⟩
  have hmaps_iter : ∀ p : ℕ, f^[p] z₀ ∈ Metric.closedBall 0 R := fun p ↦ hsf.iterate p hz₀
  obtain ⟨uZ, huZ_mem, huZ_fp, htendZ, hedZ⟩ := hcon.exists_fixedPoint' hsc hsf hz₀
    (edist_ne_top _ _)
  have huZ_eq : uZ = uNext := huniq uZ huZ_mem (Or.inl huZ_fp)
  rw [huZ_eq] at htendZ hedZ
  have hone : dist (f z₀) uNext ≤ K * dist z₀ uNext := by
    have hR2 : R + ‖uCurr‖ = 2 * ‖uCurr‖ + 1 := by dsimp only [R]; ring
    have hd := dist_picardStepMap_le_on_closedBall (α := α) (β := β) (dxStep := dxStep)
      (dtStep := dtStep) (χ := χ) (γ := γ) (t := t) uCurr JMid hz₀ huNext_mem
    change dist (f z₀) (f uNext) ≤ |dtStep| * ((3 / 8) * (R + ‖uCurr‖) ^ 2) * dist z₀ uNext at hd
    rw [abs_of_pos hdt, hR2, huNext_fp.eq] at hd
    exact hd
  have hapr : ∀ p : ℕ, dist (f^[p] z₀) uNext ≤ K ^ p / (1 - K) * dist z₀ (f z₀) := fun p ↦ by
    have hR2 : R + ‖uCurr‖ = 2 * ‖uCurr‖ + 1 := by dsimp only [R]; ring
    let Knn : ℝ≥0 := ⟨dtStep * ((3 / 8) * (R + ‖uCurr‖) ^ 2), by positivity⟩
    have hK_nn : (Knn : ℝ) = K := by
      change dtStep * ((3 / 8) * (R + ‖uCurr‖) ^ 2) = K; dsimp only [K]; rw [hR2]
    have hKnn_lt1 : Knn < 1 := NNReal.coe_lt_coe.1 (hK_nn.symm ▸ hK1)
    have hKnn_lt : (Knn : ℝ≥0∞) < 1 := ENNReal.coe_lt_one_iff.mpr hKnn_lt1
    have hden_ne0 : (1 - (Knn : ℝ≥0∞)) ≠ 0 := (tsub_pos_of_lt hKnn_lt).ne'
    have hrhs_ne_top : edist z₀ (f z₀) * (Knn : ℝ≥0∞) ^ p / (1 - (Knn : ℝ≥0∞)) ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.mul_ne_top (edist_ne_top _ _) (ENNReal.pow_ne_top
        ENNReal.coe_ne_top)) hden_ne0
    have hed_eq : edist (f^[p] z₀) uNext ≤
        edist z₀ (f z₀) * (Knn : ℝ≥0∞) ^ p / (1 - (Knn : ℝ≥0∞)) := hedZ p
    have hto := ENNReal.toReal_mono hrhs_ne_top hed_eq
    rw [← dist_edist, ENNReal.toReal_div, ENNReal.toReal_mul, ← dist_edist, ENNReal.toReal_pow,
      ENNReal.toReal_sub_of_le (le_of_lt hKnn_lt) ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.coe_toReal, hK_nn] at hto
    calc dist (f^[p] z₀) uNext ≤ dist z₀ (f z₀) * K ^ p / (1 - K) := hto
      _ = K ^ p / (1 - K) * dist z₀ (f z₀) := by ring
  exact ⟨hmaps_iter, htendZ, hone, hapr⟩

/-- Existence and uniqueness (`∃!`) of the Crank–Nicolson solution in
`Metric.closedBall 0 (‖uCurr‖ + 1)` below the explicit Picard step-size threshold `dtMax`. -/
theorem existsUnique_crankNicolsonStep_on_closedBall
    (α β : ℝ → ℝ) (M : ℕ) (dxStep χ γ t : ℝ)
    (uCurr JMid : EuclideanSpace ℂ (Fin (M + 1))) :
    let e := EuclideanSpace.equiv (Fin (M + 1)) ℂ
    let dtMax : ℝ := 1 / (‖e.symm (driftCenteredVec α β dxStep t (e uCurr))‖ +
      (1 / 8) * (2 * ‖uCurr‖ + 1) ^ 3 + (3 / 8) * (2 * ‖uCurr‖ + 1) ^ 2 + ‖JMid‖ + 1)
    ∀ dtStep : ℝ, 0 < dtStep → dtStep < dtMax →
      ∃! uNext : EuclideanSpace ℂ (Fin (M + 1)),
        uNext ∈ Metric.closedBall 0 (‖uCurr‖ + 1) ∧
          Function.IsFixedPt (picardStepMap α β M dxStep dtStep χ γ t uCurr JMid) uNext ∧
          IsCrankNicolsonStep α β M dxStep dtStep χ γ t (e uCurr) (e uNext) (e JMid) := by
  intro e dtMax dtStep hdt hlt
  obtain ⟨_, hmain⟩ := existsUnique_crankNicolson_and_picard_convergence
    α β M dxStep χ γ t uCurr JMid
  obtain ⟨_, _, uNext, huMem, huFp, huCn, huniq, _⟩ := hmain dtStep hdt hlt
  exact ⟨uNext, ⟨huMem, huFp, huCn⟩, fun y ⟨hyMem, hyFp, _⟩ ↦ huniq y hyMem (Or.inl hyFp)⟩

end Papers.arxiv_2406_18793
