module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syamantak Kumar, Purnamrita Sarkar, Peter
   Bickel, Derek Bean, "Nonparametric Evaluation of Noisy ICA Solutions", arXiv:2401.08468,
   https://arxiv.org/abs/2401.08468, DOI: https://doi.org/10.52202/079017-4217. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.Defs
public import Papers.arxiv_2401_08468.Model

import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Latent Power-Iteration Operators and Local Taylor/Radius Bounds

Latent-coordinate pseudo-Euclidean power-iteration operators and local differential/Taylor estimates
(`arXiv:2401.08468`, Section 4.2 and Appendix A.1.2, Lemmas A.8–A.11), proved under standard Lean
axioms.

## Main declarations
- `Papers.arxiv_2401_08468.frobeniusNorm`,
  `Papers.arxiv_2401_08468.frobeniusNorm_eq_frobeniusSeminorm`,
  `Papers.arxiv_2401_08468.l2OpNorm_le_frobeniusNorm`, `Papers.arxiv_2401_08468.icaLatentGrad`,
  `Papers.arxiv_2401_08468.icaLatentVec`, `Papers.arxiv_2401_08468.icaLatentStep`,
  `Papers.arxiv_2401_08468.icaLatentIter`, `Papers.arxiv_2401_08468.icaCornerTarget`,
  `Papers.arxiv_2401_08468.icaCornerTarget_eq_single_of_norm_eq_one`.
- `Papers.arxiv_2401_08468.hasFDerivAt_icaLatentStep_apply`,
  `Papers.arxiv_2401_08468.icaLatentGrad_sub_corner_bounds`,
  `Papers.arxiv_2401_08468.icaLatentGrad_origin_taylor_bounds`,
  `Papers.arxiv_2401_08468.icaLocalConvEps`, `Papers.arxiv_2401_08468.norm_icaLatentDelta_le`,
  `Papers.arxiv_2401_08468.norm_mulVec_icaLatentVec_bounds`,
  `Papers.arxiv_2401_08468.icaLatentProjRatio_zero_bounds`,
  `Papers.arxiv_2401_08468.icaLatentProjRatio_abs_le`.

## Source correspondence
`contrast_background.tex` `\eqref{eq:power}`; `main_neurips.tex` `\label{lemma:grad_g_i}`,
`\label{lemma:normvy_i_bounds}`.

## Source correspondence notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2401_08468

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Matrix RealInnerProductSpace Topology

section MatrixNormBounds

/-- Frobenius (`ℓ²`) norm `√(∑ i, ∑ j, (B i j) ^ 2)` of a real matrix `B`. -/
noncomputable def frobeniusNorm {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) : ℝ :=
  √(∑ i, ∑ j, (B i j) ^ 2)

theorem frobeniusNorm_def {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    frobeniusNorm B = √(∑ i, ∑ j, (B i j) ^ 2) := rfl

@[simp] theorem frobeniusNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    0 ≤ frobeniusNorm B := Real.sqrt_nonneg _

/-- Squared Frobenius norm `frobeniusNorm B ^ 2 = ∑ i, ∑ j, (B i j) ^ 2`. -/
theorem frobeniusNorm_sq {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    frobeniusNorm B ^ 2 = ∑ i, ∑ j, (B i j) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `frobeniusNorm B` agrees with Mathlib's `Matrix.frobeniusSeminormedAddCommGroup` norm. -/
theorem frobeniusNorm_eq_frobeniusSeminorm {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) :
    frobeniusNorm B =
      @Norm.norm (Matrix m n ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm B := by
  rw [frobeniusNorm_def, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  simp [Real.norm_eq_abs, sq_abs]

/-- Euclidean norm bound `‖B *ᵥ v‖₂ ≤ frobeniusNorm B * ‖v‖₂`. -/
theorem norm_mulVec_le_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) (v : n → ℝ) :
    ‖WithLp.toLp 2 (B *ᵥ v)‖ ≤ frobeniusNorm B * ‖WithLp.toLp 2 v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (frobeniusNorm_nonneg B) (norm_nonneg _))).mp ?_
  rw [mul_pow, frobeniusNorm_sq, Finset.sum_mul, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hinner : (B *ᵥ v) i = ⟪WithLp.toLp 2 (B i), WithLp.toLp 2 v⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
      mul_comm]
  have hsq := sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr
    (hinner ▸ abs_real_inner_le_norm (WithLp.toLp 2 (B i)) (WithLp.toLp 2 v))
  rw [sq_abs, mul_pow, EuclideanSpace.norm_sq_eq] at hsq
  calc ‖(WithLp.toLp 2 (B *ᵥ v)).ofLp i‖ ^ 2 = ((B *ᵥ v) i) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    _ ≤ (∑ j, (B i j) ^ 2) * ‖WithLp.toLp 2 v‖ ^ 2 := by
        simpa only [Real.norm_eq_abs, sq_abs] using hsq

/-- Euclidean operator-norm bound `‖B *ᵥ v‖₂ ≤ B.l2OpNorm * ‖v‖₂`. -/
theorem norm_mulVec_le_l2OpNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) (v : n → ℝ) :
    ‖WithLp.toLp 2 (B *ᵥ v)‖ ≤ B.l2OpNorm * ‖WithLp.toLp 2 v‖ :=
  B.toEuclideanRectCLM.le_opNorm (WithLp.toLp 2 v)

/-- The Euclidean operator norm of a real matrix is bounded by its Frobenius norm. -/
theorem l2OpNorm_le_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) : B.l2OpNorm ≤ frobeniusNorm B :=
  ContinuousLinearMap.opNorm_le_bound B.toEuclideanRectCLM (frobeniusNorm_nonneg B) fun x ↦
    norm_mulVec_le_frobeniusNorm B x.ofLp

private lemma norm_toLp_single_one {n : Type*} [Fintype n] [DecidableEq n] (j : n) :
    ‖WithLp.toLp 2 (Pi.single j (1 : ℝ) : n → ℝ)‖ = 1 := by
  have heq : WithLp.toLp 2 (Pi.single j (1 : ℝ) : n → ℝ) = PiLp.single 2 j (1 : ℝ) := by
    ext i; simp only [PiLp.ofLp_single]
  rw [heq, PiLp.norm_single, norm_one]

private lemma inv_mulVec_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : IsUnit B) (v : n → ℝ) : B⁻¹ *ᵥ (B *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hB),
    Matrix.one_mulVec]

/-- Every column norm `‖B *ᵥ e_j‖₂` is bounded above by `frobeniusNorm B`. -/
theorem norm_mulVec_single_le_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) (j : n) : ‖WithLp.toLp 2 (B *ᵥ Pi.single j 1)‖ ≤ frobeniusNorm B := by
  simpa only [norm_toLp_single_one, mul_one] using
    norm_mulVec_le_frobeniusNorm B (Pi.single j (1 : ℝ) : n → ℝ)

/-- For an invertible square matrix `B`, every column `B *ᵥ e_j` has strictly positive `ℓ²` norm. -/
theorem col_norm_pos_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : IsUnit B) (j : n) : 0 < ‖WithLp.toLp 2 (B *ᵥ Pi.single j 1)‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ zero_ne_one (α := ℝ) ?_
  have hz : B *ᵥ Pi.single j (1 : ℝ) = 0 := congr_arg WithLp.ofLp h0
  have h1 := congr_fun (inv_mulVec_mulVec hB (Pi.single j (1 : ℝ))) j
  rwa [hz, Matrix.mulVec_zero, Pi.zero_apply, Pi.single_eq_same] at h1

/-- An invertible matrix on a nonempty finite index type has strictly positive Frobenius norm. -/
theorem frobeniusNorm_pos_of_isUnit {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {B : Matrix n n ℝ} (hB : IsUnit B) : 0 < frobeniusNorm B :=
  let ⟨j⟩ := ‹Nonempty n›
  (col_norm_pos_of_isUnit hB j).trans_le (norm_mulVec_single_le_frobeniusNorm B j)

/-- Inverse column-norm bound `‖B *ᵥ e_j‖₂⁻¹ ≤ B⁻¹.l2OpNorm` for invertible `B`. -/
theorem inv_col_norm_le_l2OpNorm_inv {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : IsUnit B) (j : n) :
    (‖WithLp.toLp 2 (B *ᵥ Pi.single j 1)‖)⁻¹ ≤ B⁻¹.l2OpNorm := by
  have hle := norm_mulVec_le_l2OpNorm B⁻¹ (B *ᵥ Pi.single j 1)
  rw [inv_mulVec_mulVec hB, norm_toLp_single_one] at hle
  rwa [inv_eq_one_div, div_le_iff₀ (col_norm_pos_of_isUnit hB j)]

/-- Any latent vector `α` with `‖B *ᵥ α‖₂ = 1` satisfies `‖α‖₂ ≤ B⁻¹.l2OpNorm`. -/
theorem norm_le_l2OpNorm_inv_of_norm_mulVec_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : IsUnit B) {α : n → ℝ} (hu : ‖WithLp.toLp 2 (B *ᵥ α)‖ = 1) :
    ‖WithLp.toLp 2 α‖ ≤ B⁻¹.l2OpNorm := by
  have hle := norm_mulVec_le_l2OpNorm B⁻¹ (B *ᵥ α); rwa [inv_mulVec_mulVec hB, hu, mul_one] at hle

end MatrixNormBounds

section LatentPowerOperators

/-- Coordinate latent contrast derivative `q_i(t) = (h i)'(t / d i)`. -/
noncomputable def icaLatentGrad {k : ℕ} (d : Fin k → ℝ) (h : Fin k → ℝ → ℝ) (i : Fin k) (t : ℝ) :
    ℝ := deriv (h i) (t / d i)

theorem icaLatentGrad_def {k : ℕ} (d : Fin k → ℝ) (h : Fin k → ℝ → ℝ) (i : Fin k) (t : ℝ) :
    icaLatentGrad d h i t = deriv (h i) (t / d i) := rfl

/-- Coordinatewise latent gradient map `q(y)_i = icaLatentGrad d h i (y i)`. -/
noncomputable def icaLatentVec {k : ℕ} (d : Fin k → ℝ) (h : Fin k → ℝ → ℝ) (y : Fin k → ℝ) :
    Fin k → ℝ := fun i ↦ icaLatentGrad d h i (y i)

theorem icaLatentVec_def {k : ℕ} (d : Fin k → ℝ) (h : Fin k → ℝ → ℝ) (y : Fin k → ℝ) :
    icaLatentVec d h y = fun i ↦ icaLatentGrad d h i (y i) := rfl

@[simp, grind =] theorem icaLatentVec_apply {k : ℕ} (d : Fin k → ℝ) (h : Fin k → ℝ → ℝ)
    (y : Fin k → ℝ) (i : Fin k) : icaLatentVec d h y i = icaLatentGrad d h i (y i) := rfl

/-- Single latent-coordinate power-iteration step `y ↦ ‖B *ᵥ q(y)‖₂⁻¹ • q(y)`. -/
noncomputable def icaLatentStep {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (d : Fin k → ℝ)
    (h : Fin k → ℝ → ℝ) (y : Fin k → ℝ) : Fin k → ℝ :=
  (‖WithLp.toLp 2 (B *ᵥ icaLatentVec d h y)‖)⁻¹ • icaLatentVec d h y

theorem icaLatentStep_def {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (d : Fin k → ℝ)
    (h : Fin k → ℝ → ℝ) (y : Fin k → ℝ) :
    icaLatentStep B d h y = (‖WithLp.toLp 2 (B *ᵥ icaLatentVec d h y)‖)⁻¹ • icaLatentVec d h y :=
  rfl

@[simp, grind =] theorem icaLatentStep_apply {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ)
    (d : Fin k → ℝ) (h : Fin k → ℝ → ℝ) (y : Fin k → ℝ) (i : Fin k) : icaLatentStep B d h y i =
      (‖WithLp.toLp 2 (B *ᵥ icaLatentVec d h y)‖)⁻¹ * icaLatentGrad d h i (y i) := rfl

/-- `t`-step latent power-iteration trajectory starting at `α₀`. -/
noncomputable def icaLatentIter {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (d : Fin k → ℝ)
    (h : Fin k → ℝ → ℝ) (α₀ : Fin k → ℝ) : ℕ → Fin k → ℝ
  | 0 => α₀
  | t + 1 => icaLatentStep B d h (icaLatentIter B d h α₀ t)

@[simp, grind =] theorem icaLatentIter_zero {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ)
    (d : Fin k → ℝ) (h : Fin k → ℝ → ℝ) (α₀ : Fin k → ℝ) : icaLatentIter B d h α₀ 0 = α₀ := rfl

@[simp, grind =] theorem icaLatentIter_succ {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ)
    (d : Fin k → ℝ) (h : Fin k → ℝ → ℝ) (α₀ : Fin k → ℝ) (t : ℕ) :
    icaLatentIter B d h α₀ (t + 1) = icaLatentStep B d h (icaLatentIter B d h α₀ t) := rfl

/-- `icaLatentIter B d h α₀ t` equals the `t`-fold function iterate
`(icaLatentStep B d h)^[t] α₀`. -/
theorem icaLatentIter_eq_iterate {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (d : Fin k → ℝ)
    (h : Fin k → ℝ → ℝ) (α₀ : Fin k → ℝ) (t : ℕ) :
    icaLatentIter B d h α₀ t = (icaLatentStep B d h)^[t] α₀ := by
  induction t with
  | zero => rfl | succ t ih => rw [icaLatentIter_succ, ih, Function.iterate_succ_apply']

/-- Ground-truth first-corner latent target `α* = ‖B *ᵥ e_0‖₂⁻¹ • e_0`. -/
noncomputable def icaCornerTarget {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    Fin (k + 1) → ℝ := (‖WithLp.toLp 2 (B *ᵥ Pi.single 0 1)‖)⁻¹ • Pi.single 0 1

theorem icaCornerTarget_def {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    icaCornerTarget B = (‖WithLp.toLp 2 (B *ᵥ Pi.single 0 1)‖)⁻¹ • Pi.single 0 1 := rfl

@[simp, grind =] theorem icaCornerTarget_apply {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (i : Fin (k + 1)) : icaCornerTarget B i =
      (‖WithLp.toLp 2 (B *ᵥ Pi.single 0 1)‖)⁻¹ * (Pi.single 0 (1 : ℝ) : Fin (k + 1) → ℝ) i := rfl

/-- Applying `B` to `icaCornerTarget B` recovers `colNormalizeVec B 0`. -/
theorem mulVec_icaCornerTarget {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    B *ᵥ icaCornerTarget B = colNormalizeVec B 0 := by
  have hcol : B *ᵥ (Pi.single 0 (1 : ℝ) : Fin (k + 1) → ℝ) = fun i ↦ B i 0 := by
    ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [icaCornerTarget_def, Matrix.mulVec_smul, hcol, colNormalizeVec_def]

/-- Pseudo-Euclidean contrast gradient identity `∇ f(C⁻¹ u | P) = B *ᵥ q(B⁻¹ *ᵥ u)`. -/
theorem IsNoisyICAModel.fderiv_vecContrast_quasiOrth_inv_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k : ℕ} {B : Matrix (Fin k) (Fin k) ℝ} {z g x : Ω → Fin k → ℝ}
    {V : Matrix (Fin k) (Fin k) ℝ} {Φ : Measure ℝ → ℝ} {𝓜 : Set (Measure ℝ)}
    (hM : IsNoisyICAModel P B z g x V) (hΦ : HasContrastProperties Φ 𝓜)
    (hz𝓜 : ∀ i, P.map (fun ω ↦ z ω i) ∈ 𝓜) {d : Fin k → ℝ} (hd : ∀ i, d i ≠ 0) (u : Fin k → ℝ)
    (hdiff : ∀ i, DifferentiableAt ℝ (scalarContrast Φ (P.map (fun ω ↦ z ω i)))
      ((B⁻¹ *ᵥ u) i / d i)) :
    (fun j ↦ fderiv ℝ (vecContrast Φ P x)
        ((B * Matrix.diagonal d * Bᵀ)⁻¹ *ᵥ u) (Pi.single j 1)) =
      B *ᵥ icaLatentVec d (fun i ↦ scalarContrast Φ (P.map (fun ω ↦ z ω i))) (B⁻¹ *ᵥ u) := by
  let h : Fin k → ℝ → ℝ := fun i ↦ scalarContrast Φ (P.map (fun ω ↦ z ω i))
  let w₀ : Fin k → ℝ := (B * Matrix.diagonal d * Bᵀ)⁻¹ *ᵥ u
  have hfun : vecContrast Φ P x = fun w ↦ ∑ i : Fin k, h i ((Bᵀ *ᵥ w) i) :=
    funext fun w ↦ hM.vecContrast_eq_sum_scalarContrast hΦ hz𝓜 w
  have hw₀ : ∀ i, (Bᵀ *ᵥ w₀) i = (B⁻¹ *ᵥ u) i / d i := fun i ↦ by
    simp only [w₀]; rw [Matrix.mulVec_mulVec,
      transpose_mul_mul_diagonal_mul_transpose_inv hM.2.1 hd, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_diagonal, div_eq_inv_mul]
  have hterm : ∀ i : Fin k, HasFDerivAt (fun w : Fin k → ℝ ↦ h i ((Bᵀ *ᵥ w) i))
      (deriv (h i) ((B⁻¹ *ᵥ u) i / d i) •
        (LinearMap.proj i ∘ₗ Matrix.mulVecLin Bᵀ).toContinuousLinearMap) w₀ := fun i ↦ by
    let L : (Fin k → ℝ) →L[ℝ] ℝ := (LinearMap.proj i ∘ₗ Matrix.mulVecLin Bᵀ).toContinuousLinearMap
    have hhd : HasDerivAt (h i) (deriv (h i) ((B⁻¹ *ᵥ u) i / d i)) (L w₀) := by
      change HasDerivAt (h i) _ ((Bᵀ *ᵥ w₀) i); rw [hw₀ i]; exact (hdiff i).hasDerivAt
    exact hhd.comp_hasFDerivAt w₀ L.hasFDerivAt
  have hsum : HasFDerivAt (vecContrast Φ P x)
      (∑ i : Fin k, deriv (h i) ((B⁻¹ *ᵥ u) i / d i) •
        (LinearMap.proj i ∘ₗ Matrix.mulVecLin Bᵀ).toContinuousLinearMap) w₀ := by
    rw [hfun]; simpa only [Finset.sum_fn] using HasFDerivAt.sum fun i _ ↦ hterm i
  ext j; rw [hsum.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearMap.proj_apply,
    Matrix.mulVecLin_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcol : (Bᵀ *ᵥ (Pi.single j (1 : ℝ) : Fin k → ℝ)) i = B j i := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hcol, icaLatentVec_apply, icaLatentGrad_def, mul_comm]

/-- Observation-space unit-norm invariance `‖B *ᵥ icaLatentStep B d h y‖₂ = 1`. -/
theorem norm_mulVec_icaLatentStep {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (d : Fin k → ℝ)
    (h : Fin k → ℝ → ℝ) {y : Fin k → ℝ} (hne : B *ᵥ icaLatentVec d h y ≠ 0) :
    ‖WithLp.toLp 2 (B *ᵥ icaLatentStep B d h y)‖ = 1 := by
  have hn : ‖WithLp.toLp 2 (B *ᵥ icaLatentVec d h y)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr fun h0 ↦ hne (congr_arg WithLp.ofLp h0)
  rw [icaLatentStep_def, Matrix.mulVec_smul, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_norm, inv_mul_cancel₀ hn]

/-- Every non-degenerate latent step satisfies `‖icaLatentStep B d h y‖₂ ≤ B⁻¹.l2OpNorm`. -/
theorem norm_icaLatentStep_le_l2OpNorm_inv {k : ℕ} {B : Matrix (Fin k) (Fin k) ℝ} (hB : IsUnit B)
    (d : Fin k → ℝ) (h : Fin k → ℝ → ℝ) {y : Fin k → ℝ} (hne : B *ᵥ icaLatentVec d h y ≠ 0) :
    ‖WithLp.toLp 2 (icaLatentStep B d h y)‖ ≤ B⁻¹.l2OpNorm :=
  norm_le_l2OpNorm_inv_of_norm_mulVec_eq_one hB (norm_mulVec_icaLatentStep B d h hne)

/-- The corner target `icaCornerTarget B` has unit observation norm `‖B *ᵥ α*‖₂ = 1`. -/
theorem norm_mulVec_icaCornerTarget {k : ℕ} {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hB : IsUnit B) : ‖WithLp.toLp 2 (B *ᵥ icaCornerTarget B)‖ = 1 := by
  rw [icaCornerTarget_def, Matrix.mulVec_smul, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_norm, inv_mul_cancel₀ (col_norm_pos_of_isUnit hB 0).ne']

/-- Norm of `icaCornerTarget B` equals `‖B *ᵥ e_0‖₂⁻¹`. -/
@[simp] theorem norm_icaCornerTarget {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    ‖WithLp.toLp 2 (icaCornerTarget B)‖ = (‖WithLp.toLp 2 (B *ᵥ Pi.single 0 1)‖)⁻¹ := by
  rw [icaCornerTarget_def, WithLp.toLp_smul, norm_smul, norm_toLp_single_one (0 : Fin (k + 1)),
    mul_one, Real.norm_eq_abs, abs_inv, abs_norm]

/-- The corner target lies inside the `B⁻¹.l2OpNorm` Euclidean ball. -/
theorem norm_icaCornerTarget_le_l2OpNorm_inv {k : ℕ} {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hB : IsUnit B) : ‖WithLp.toLp 2 (icaCornerTarget B)‖ ≤ B⁻¹.l2OpNorm :=
  norm_le_l2OpNorm_inv_of_norm_mulVec_eq_one hB (norm_mulVec_icaCornerTarget hB)

/-- Coordinate `0` of `icaCornerTarget B` lies in `[-B⁻¹.l2OpNorm, B⁻¹.l2OpNorm]`. -/
theorem icaCornerTarget_zero_mem_Icc {k : ℕ} {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hB : IsUnit B) : icaCornerTarget B 0 ∈ Set.Icc (-B⁻¹.l2OpNorm) B⁻¹.l2OpNorm := by
  rw [Set.mem_Icc, ← abs_le]
  have h1 : |icaCornerTarget B 0| ≤ ‖WithLp.toLp 2 (icaCornerTarget B)‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 (icaCornerTarget B)) 0
  exact h1.trans (norm_icaCornerTarget_le_l2OpNorm_inv hB)

/-- Whenever `‖B *ᵥ e_0‖₂ ≠ 1`, `icaCornerTarget B ≠ Pi.single 0 1`. -/
theorem icaCornerTarget_ne_single_of_norm_ne_one {k : ℕ} {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hne : ‖WithLp.toLp 2 (B *ᵥ Pi.single 0 1)‖ ≠ 1) : icaCornerTarget B ≠ Pi.single 0 1 :=
  fun heq ↦ hne (inv_eq_one.mp (by simpa [icaCornerTarget_apply] using congr_fun heq 0))

/-- When the first column of `B` has unit Euclidean norm, `icaCornerTarget B` equals `e_0`
(`Pi.single 0 1`), matching the unit-column normalization in Theorem 4 (`main_neurips.tex:790`). -/
theorem icaCornerTarget_eq_single_of_norm_eq_one {k : ℕ}
    {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hnorm : ‖WithLp.toLp 2 (B *ᵥ Pi.single 0 1)‖ = 1) :
    icaCornerTarget B = Pi.single 0 1 := by
  rw [icaCornerTarget_def, hnorm, inv_one, one_smul]

/-- Evenness of `h i` makes `icaLatentGrad d h i` odd. -/
theorem icaLatentGrad_neg_of_even {k : ℕ} (d : Fin k → ℝ) {h : Fin k → ℝ → ℝ}
    (heven : ∀ i u, h i (-u) = h i u) (i : Fin k) (t : ℝ) :
    icaLatentGrad d h i (-t) = -icaLatentGrad d h i t := by
  have hodd : ∀ u : ℝ, deriv (h i) (-u) = -deriv (h i) u := fun u ↦ by
    have hd := deriv_comp_neg (h i) (-u); rw [neg_neg, funext (heven i)] at hd; linarith
  rw [icaLatentGrad_def, icaLatentGrad_def, neg_div, hodd]

/-- Evenness of `h` makes `icaLatentStep B d h` odd under negation. -/
theorem icaLatentStep_neg_of_even {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (d : Fin k → ℝ)
    {h : Fin k → ℝ → ℝ} (heven : ∀ i u, h i (-u) = h i u) (y : Fin k → ℝ) :
    icaLatentStep B d h (-y) = -icaLatentStep B d h y := by
  rw [icaLatentStep_def, icaLatentStep_def,
    show icaLatentVec d h (-y) = -icaLatentVec d h y from
      funext fun i ↦ icaLatentGrad_neg_of_even d heven i (y i),
    Matrix.mulVec_neg, WithLp.toLp_neg, norm_neg, smul_neg]

/-- Sign equivariance `icaLatentStep B d h (s • y) = s • icaLatentStep B d h y` (`s ∈ {1, -1}`). -/
theorem icaLatentStep_smul_sign_of_even {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (d : Fin k → ℝ)
    {h : Fin k → ℝ → ℝ} (heven : ∀ i u, h i (-u) = h i u) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (y : Fin k → ℝ) : icaLatentStep B d h (s • y) = s • icaLatentStep B d h y := by
  rcases hs with rfl | rfl <;> simp [icaLatentStep_neg_of_even B d heven]

private lemma icaLatentVec_icaCornerTarget {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (d : Fin (k + 1) → ℝ) (h : Fin (k + 1) → ℝ → ℝ)
    (hq0 : ∀ i : Fin (k + 1), i ≠ 0 → icaLatentGrad d h i 0 = 0) :
    icaLatentVec d h (icaCornerTarget B) =
      icaLatentGrad d h 0 (icaCornerTarget B 0) • Pi.single 0 1 := by
  ext i; by_cases hi : i = 0
  · subst hi; simp
  · simp [icaLatentVec_apply, icaCornerTarget_apply, Pi.single_eq_of_ne hi, hq0 i hi]

/-- Fixed-point property at `α* = icaCornerTarget B` when `0 < q_0(α*_0)`. -/
theorem icaLatentStep_icaCornerTarget_of_pos {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (d : Fin (k + 1) → ℝ) (h : Fin (k + 1) → ℝ → ℝ)
    (hq0 : ∀ i : Fin (k + 1), i ≠ 0 → icaLatentGrad d h i 0 = 0)
    (hpos : 0 < icaLatentGrad d h 0 (icaCornerTarget B 0)) :
    icaLatentStep B d h (icaCornerTarget B) = icaCornerTarget B := by
  rw [icaLatentStep_def, icaLatentVec_icaCornerTarget B d h hq0, Matrix.mulVec_smul,
    WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, mul_inv, smul_smul,
    mul_right_comm, inv_mul_cancel₀ hpos.ne', one_mul]; rfl

/-- Sign-flip property at `α* = icaCornerTarget B` when `q_0(α*_0) < 0`. -/
theorem icaLatentStep_icaCornerTarget_of_neg {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (d : Fin (k + 1) → ℝ) (h : Fin (k + 1) → ℝ → ℝ)
    (hq0 : ∀ i : Fin (k + 1), i ≠ 0 → icaLatentGrad d h i 0 = 0)
    (hneg : icaLatentGrad d h 0 (icaCornerTarget B 0) < 0) :
    icaLatentStep B d h (icaCornerTarget B) = -icaCornerTarget B := by
  rw [icaLatentStep_def, icaLatentVec_icaCornerTarget B d h hq0, Matrix.mulVec_smul,
    WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_neg hneg, mul_inv, smul_smul,
    inv_neg, neg_mul, neg_mul, mul_right_comm, inv_mul_cancel₀ hneg.ne, one_mul, neg_smul]; rfl

end LatentPowerOperators

section TaylorAndRadiusBounds

private lemma inner_mulVec_single {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℝ)
    (j : Fin k) :
    ⟪WithLp.toLp 2 (B *ᵥ v), WithLp.toLp 2 (B *ᵥ Pi.single j 1)⟫ = ((Bᵀ * B) *ᵥ v) j := by
  rw [← Matrix.mulVec_mulVec]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Fréchet derivative of the `i`-th coordinate map `y ↦ icaLatentStep B d h y i`. -/
theorem hasFDerivAt_icaLatentStep_apply {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (d : Fin k → ℝ)
    (h : Fin k → ℝ → ℝ) {y : Fin k → ℝ}
    (hq : ∀ j, DifferentiableAt ℝ (icaLatentGrad d h j) (y j))
    (hBq : B *ᵥ icaLatentVec d h y ≠ 0) (i : Fin k) :
    HasFDerivAt (fun z ↦ icaLatentStep B d h z i)
      (∑ j : Fin k,
        (if j = i then
          (deriv (icaLatentGrad d h i) (y i) / ‖WithLp.toLp 2 (B *ᵥ icaLatentVec d h y)‖) *
            (1 - icaLatentGrad d h i (y i) * ((Bᵀ * B) *ᵥ icaLatentVec d h y) i /
              ‖WithLp.toLp 2 (B *ᵥ icaLatentVec d h y)‖ ^ 2)
        else
          -(deriv (icaLatentGrad d h j) (y j) / ‖WithLp.toLp 2 (B *ᵥ icaLatentVec d h y)‖) *
            (icaLatentGrad d h i (y i) * ((Bᵀ * B) *ᵥ icaLatentVec d h y) j /
              ‖WithLp.toLp 2 (B *ᵥ icaLatentVec d h y)‖ ^ 2)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j) y := by
  let Pj := fun j : Fin k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j
  let Q' : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) :=
    ContinuousLinearMap.pi fun j : Fin k ↦ deriv (icaLatentGrad d h j) (y j) • Pj j
  have hcoord : ∀ j : Fin k, HasFDerivAt (fun z : Fin k → ℝ ↦ icaLatentGrad d h j (z j))
      (deriv (icaLatentGrad d h j) (y j) • Pj j) y := fun j ↦ by
    have hj_at : HasDerivAt (icaLatentGrad d h j) (deriv (icaLatentGrad d h j) (y j)) (Pj j y) :=
      (hq j).hasDerivAt
    exact hj_at.comp_hasFDerivAt y (Pj j).hasFDerivAt
  let T : (Fin k → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    ((WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toLinearMap.comp
      (Matrix.mulVecLin B)).toContinuousLinearMap
  set x₀ := WithLp.toLp 2 (B *ᵥ icaLatentVec d h y)
  have hx₀ : x₀ ≠ 0 := fun h0 ↦ hBq (congr_arg WithLp.ofLp h0)
  have hnorm_ne : ‖x₀‖ ≠ 0 := norm_ne_zero_iff.mpr hx₀
  have hN : HasFDerivAt (fun z ↦ ‖WithLp.toLp 2 (B *ᵥ icaLatentVec d h z)‖)
      ((‖x₀‖⁻¹ • innerSL ℝ x₀).comp (T.comp Q')) y :=
    (TauCeti.hasFDerivAt_norm_of_ne hx₀).comp y
      (T.hasFDerivAt.comp y (hasFDerivAt_pi.mpr hcoord))
  have hprod := ((hasDerivAt_inv hnorm_ne).comp_hasFDerivAt y hN).fun_mul (hcoord i)
  refine (hprod.congr_fderiv ?_); ext v
  have hinner_Q : innerSL ℝ x₀ (T (Q' v)) =
      ∑ j : Fin k, v j * (deriv (icaLatentGrad d h j) (y j) *
        ((Bᵀ * B) *ᵥ icaLatentVec d h y) j) := by
    have hQv : Q' v = ∑ j : Fin k, (v j * deriv (icaLatentGrad d h j) (y j)) • Pi.single j 1 := by
      ext r; simp [Q', Pj, Finset.sum_apply, Pi.single_apply, mul_comm]
    change ⟪x₀, WithLp.toLp 2 (B *ᵥ Q' v)⟫ = _
    rw [hQv, Matrix.mulVec_sum, WithLp.toLp_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec_smul, WithLp.toLp_smul, inner_smul_right, inner_mulVec_single]; ring
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, FunLike.coe_add, Pi.add_apply,
    ContinuousLinearMap.comp_apply, Function.comp_apply, Pi.smul_apply, Pj,
    ContinuousLinearMap.proj_apply, smul_eq_mul, hinner_Q]
  have hvi : v i = ∑ j : Fin k, if j = i then v j else 0 := by simp [Finset.sum_ite_eq']
  rw [hvi, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j = i
  · subst hj; simp only [↓reduceIte, show WithLp.toLp 2 (B *ᵥ icaLatentVec d h y) = x₀ from rfl]
    field_simp; ring
  · simp only [hj, ↓reduceIte, mul_zero, zero_add]; field_simp

/-- Diagonal coordinate partial derivative of `icaLatentStep B d h` in direction `e_i`. -/
theorem fderiv_icaLatentStep_single_eq {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (d : Fin k → ℝ)
    (h : Fin k → ℝ → ℝ) {y : Fin k → ℝ}
    (hq : ∀ j, DifferentiableAt ℝ (icaLatentGrad d h j) (y j))
    (hBq : B *ᵥ icaLatentVec d h y ≠ 0) (i : Fin k) :
    fderiv ℝ (fun z ↦ icaLatentStep B d h z i) y (Pi.single i 1) =
      (deriv (icaLatentGrad d h i) (y i) / ‖WithLp.toLp 2 (B *ᵥ icaLatentVec d h y)‖) *
        (1 - icaLatentGrad d h i (y i) * ((Bᵀ * B) *ᵥ icaLatentVec d h y) i /
          ‖WithLp.toLp 2 (B *ᵥ icaLatentVec d h y)‖ ^ 2) := by
  rw [(hasFDerivAt_icaLatentStep_apply B d h hq hBq i).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Off-diagonal coordinate partial derivative of `icaLatentStep B d h` in direction `e_j`
(`j ≠ i`). -/
theorem fderiv_icaLatentStep_single_ne {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (d : Fin k → ℝ)
    (h : Fin k → ℝ → ℝ) {y : Fin k → ℝ}
    (hq : ∀ r, DifferentiableAt ℝ (icaLatentGrad d h r) (y r))
    (hBq : B *ᵥ icaLatentVec d h y ≠ 0) {i j : Fin k} (hij : j ≠ i) :
    fderiv ℝ (fun z ↦ icaLatentStep B d h z i) y (Pi.single j 1) =
      -(deriv (icaLatentGrad d h j) (y j) / ‖WithLp.toLp 2 (B *ᵥ icaLatentVec d h y)‖) *
        (icaLatentGrad d h i (y i) * ((Bᵀ * B) *ᵥ icaLatentVec d h y) j /
          ‖WithLp.toLp 2 (B *ᵥ icaLatentVec d h y)‖ ^ 2) := by
  rw [(hasFDerivAt_icaLatentStep_apply B d h hq hBq i).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hij]

private lemma contDiffAt_deriv_of_succ {f : ℝ → ℝ} {x : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ (n + 1 : ℕ) f x) : ContDiffAt ℝ n (deriv f) x := by
  obtain ⟨f', ⟨u, hu, hf'⟩, hc⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hf
  have hev : (fun y ↦ f' y 1) =ᶠ[𝓝 x] deriv f := by
    filter_upwards [hu] with y hy using (hf' y hy).hasDerivAt.deriv.symm
  exact (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt).comp x
    hc).congr_of_eventuallyEq hev.symm

private lemma deriv_deriv_eq_iteratedDeriv_two (f : ℝ → ℝ) (x : ℝ) :
    deriv (deriv f) x = iteratedDeriv 2 f x := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

private lemma abs_quad_bound_nonneg {g : ℝ → ℝ} {c₃ t : ℝ} (ht : 0 ≤ t) (hg0 : g 0 = 0)
    (hdiff : ∀ s ∈ Set.Icc 0 t, DifferentiableAt ℝ g s)
    (hd : ∀ s ∈ Set.Icc 0 t, |deriv g s| ≤ c₃ * s) : |g t| ≤ c₃ * t ^ 2 / 2 := by
  have one_side : ∀ {f : ℝ → ℝ}, f 0 = 0 → (∀ s ∈ Set.Icc 0 t, DifferentiableAt ℝ f s) →
      (∀ s ∈ Set.Icc 0 t, deriv f s ≤ c₃ * s) → f t ≤ c₃ * t ^ 2 / 2 :=
    fun {f} hf0 hfd hfb ↦ by
      let φ : ℝ → ℝ := fun s ↦ f s - c₃ * s ^ 2 / 2
      have hφ : ∀ s ∈ Set.Icc 0 t, HasDerivAt φ (deriv f s - c₃ * s) s := fun s hs ↦ by
        have hp := (hasDerivAt_pow 2 s).const_mul (c₃ / 2)
        have hfn : (fun x : ℝ ↦ c₃ / 2 * x ^ 2) = fun x : ℝ ↦ c₃ * x ^ 2 / 2 := by ext x; ring
        have hval : c₃ / 2 * ((2 : ℕ) * s ^ (2 - 1)) = c₃ * s := by norm_num; ring
        rw [hfn, hval] at hp; exact (hfd s hs).hasDerivAt.sub hp
      have hant := antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
        (fun s hs ↦ (hφ s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hφ s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [(hφ s (interior_subset hs)).deriv]; linarith [hfb s (interior_subset hs)])
        (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
      simp only [φ, hf0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_div, sub_zero] at hant; linarith
  have h1 := one_side hg0 hdiff fun s hs ↦ (abs_le.mp (hd s hs)).2
  have h2 := one_side (f := fun s ↦ -g s) (by simp [hg0]) (fun s hs ↦ (hdiff s hs).neg)
    fun s hs ↦ by rw [deriv.fun_neg]; linarith [(abs_le.mp (hd s hs)).1]
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- Corner Taylor bounds for `q_0` and `q_0'` around `α*_0` on `[-B⁻¹.l2OpNorm, B⁻¹.l2OpNorm]`. -/
theorem icaLatentGrad_sub_corner_bounds {k : ℕ} {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hB : IsUnit B) (d : Fin (k + 1) → ℝ) (h : Fin (k + 1) → ℝ → ℝ) {c₂ c₃ : ℝ}
    (hq_reg : ∀ x ∈ Set.Icc (-B⁻¹.l2OpNorm) B⁻¹.l2OpNorm,
      ContDiffAt ℝ 2 (icaLatentGrad d h 0) x)
    (hq2 : ∀ x ∈ Set.Icc (-B⁻¹.l2OpNorm) B⁻¹.l2OpNorm, |deriv (icaLatentGrad d h 0) x| ≤ c₂)
    (hq3 : ∀ x ∈ Set.Icc (-B⁻¹.l2OpNorm) B⁻¹.l2OpNorm,
      |iteratedDeriv 2 (icaLatentGrad d h 0) x| ≤ c₃)
    {t : ℝ} (ht : t ∈ Set.Icc (-B⁻¹.l2OpNorm) B⁻¹.l2OpNorm) :
    |icaLatentGrad d h 0 t - icaLatentGrad d h 0 (icaCornerTarget B 0)| ≤
        c₂ * |t - icaCornerTarget B 0| ∧
      |deriv (icaLatentGrad d h 0) t - deriv (icaLatentGrad d h 0) (icaCornerTarget B 0)| ≤
        c₃ * |t - icaCornerTarget B 0| := by
  have hα := icaCornerTarget_zero_mem_Icc hB
  refine ⟨?_, ?_⟩
  · simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x hx ↦ (hq_reg x hx).differentiableAt (by simp))
      (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hq2 x hx) (convex_Icc _ _) hα ht
  · simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x hx ↦ (contDiffAt_deriv_of_succ (n := 1) (hq_reg x hx)).differentiableAt (by simp))
      (fun x hx ↦ by rw [Real.norm_eq_abs, deriv_deriv_eq_iteratedDeriv_two]; exact hq3 x hx)
      (convex_Icc _ _) hα ht

/-- Origin Taylor bounds `|q_i(t)| ≤ c₃ t² / 2` and `|q_i'(t)| ≤ c₃ |t|` on
`[-B⁻¹.l2OpNorm, B⁻¹.l2OpNorm]`. -/
theorem icaLatentGrad_origin_taylor_bounds {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ)
    (d : Fin k → ℝ) (h : Fin k → ℝ → ℝ) {c₃ : ℝ} (i : Fin k)
    (hq0 : icaLatentGrad d h i 0 = 0) (hq'0 : deriv (icaLatentGrad d h i) 0 = 0)
    (hq_reg : ∀ x ∈ Set.Icc (-B⁻¹.l2OpNorm) B⁻¹.l2OpNorm,
      ContDiffAt ℝ 2 (icaLatentGrad d h i) x)
    (hq3 : ∀ x ∈ Set.Icc (-B⁻¹.l2OpNorm) B⁻¹.l2OpNorm,
      |iteratedDeriv 2 (icaLatentGrad d h i) x| ≤ c₃)
    {t : ℝ} (ht : t ∈ Set.Icc (-B⁻¹.l2OpNorm) B⁻¹.l2OpNorm) :
    |icaLatentGrad d h i t| ≤ c₃ * t ^ 2 / 2 ∧
      |deriv (icaLatentGrad d h i) t| ≤ c₃ * |t| := by
  have h0s : (0 : ℝ) ∈ Set.Icc (-B⁻¹.l2OpNorm) B⁻¹.l2OpNorm :=
    ⟨by linarith [Matrix.l2OpNorm_nonneg B⁻¹], Matrix.l2OpNorm_nonneg B⁻¹⟩
  have hdiff1 : ∀ x ∈ Set.Icc (-B⁻¹.l2OpNorm) B⁻¹.l2OpNorm,
      DifferentiableAt ℝ (icaLatentGrad d h i) x :=
    fun x hx ↦ (hq_reg x hx).differentiableAt (by simp)
  have hd_le : ∀ x ∈ Set.Icc (-B⁻¹.l2OpNorm) B⁻¹.l2OpNorm,
      |deriv (icaLatentGrad d h i) x| ≤ c₃ * |x| := fun x hx ↦ by
    simpa only [Real.norm_eq_abs, hq'0, sub_zero] using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z hz ↦ (contDiffAt_deriv_of_succ (n := 1) (hq_reg z hz)).differentiableAt (by simp))
      (fun z hz ↦ by rw [Real.norm_eq_abs, deriv_deriv_eq_iteratedDeriv_two]; exact hq3 z hz)
      (convex_Icc _ _) h0s hx
  refine ⟨?_, hd_le t ht⟩
  rcases ht with ⟨ht_lo, ht_hi⟩
  rcases le_or_gt 0 t with htnn | htneg
  · have hsub : ∀ x ∈ Set.Icc 0 t, x ∈ Set.Icc (-B⁻¹.l2OpNorm) B⁻¹.l2OpNorm :=
      fun x hx ↦ ⟨by linarith [hx.1], le_trans hx.2 ht_hi⟩
    exact abs_quad_bound_nonneg htnn hq0 (fun x hx ↦ hdiff1 x (hsub x hx))
      fun x hx ↦ by simpa [abs_of_nonneg hx.1] using hd_le x (hsub x hx)
  · have hsub : ∀ x ∈ Set.Icc 0 (-t), -x ∈ Set.Icc (-B⁻¹.l2OpNorm) B⁻¹.l2OpNorm :=
      fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hneg := abs_quad_bound_nonneg (g := fun x ↦ icaLatentGrad d h i (-x)) (by linarith)
      (by simp [hq0]) (fun x hx ↦ (hdiff1 (-x) (hsub x hx)).comp x differentiableAt_id.neg)
      fun x hx ↦ by
        rw [deriv_comp_neg, abs_neg]; simpa [abs_of_nonneg hx.1] using hd_le (-x) (hsub x hx)
    simpa [neg_sq] using hneg

/-- Local convergence contraction parameter `ε` for `icaLatentStep` around `icaCornerTarget B`. -/
noncomputable def icaLocalConvEps {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (d : Fin (k + 1) → ℝ) (h : Fin (k + 1) → ℝ → ℝ) (c₂ c₃ : ℝ) : ℝ :=
  let n₀ := ‖WithLp.toLp 2 (B *ᵥ Pi.single 0 1)‖
  let q₀ := |icaLatentGrad d h 0 (icaCornerTarget B 0)|
  let q₀' := |deriv (icaLatentGrad d h 0) (icaCornerTarget B 0)|
  (frobeniusNorm B / n₀ ^ 2) * max (max ((c₃ + c₂ * n₀) / q₀) (c₂ ^ 2 / q₀ ^ 2)) (c₃ * n₀ / q₀')

theorem icaLocalConvEps_def {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (d : Fin (k + 1) → ℝ) (h : Fin (k + 1) → ℝ → ℝ) (c₂ c₃ : ℝ) :
    icaLocalConvEps B d h c₂ c₃ = (frobeniusNorm B / ‖WithLp.toLp 2 (B *ᵥ Pi.single 0 1)‖ ^ 2) *
      max (max ((c₃ + c₂ * ‖WithLp.toLp 2 (B *ᵥ Pi.single 0 1)‖) /
          |icaLatentGrad d h 0 (icaCornerTarget B 0)|)
        (c₂ ^ 2 / |icaLatentGrad d h 0 (icaCornerTarget B 0)| ^ 2))
        (c₃ * ‖WithLp.toLp 2 (B *ᵥ Pi.single 0 1)‖ /
          |deriv (icaLatentGrad d h 0) (icaCornerTarget B 0)|) := rfl

/-- `icaLocalConvEps` is strictly positive when `B` is invertible, `c₂, c₃ > 0`, `q_0(α*_0) ≠ 0`. -/
theorem icaLocalConvEps_pos {k : ℕ} {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hB : IsUnit B) (d : Fin (k + 1) → ℝ) (h : Fin (k + 1) → ℝ → ℝ) {c₂ c₃ : ℝ}
    (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hq0 : icaLatentGrad d h 0 (icaCornerTarget B 0) ≠ 0) :
    0 < icaLocalConvEps B d h c₂ c₃ := by
  rw [icaLocalConvEps_def]; have hq_pos : 0 < |icaLatentGrad d h 0 (icaCornerTarget B 0)| :=
    abs_pos.mpr hq0
  exact mul_pos
    (div_pos (frobeniusNorm_pos_of_isUnit hB) (sq_pos_of_pos (col_norm_pos_of_isUnit hB 0)))
    (lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans (le_max_left _ _)))

/-- Upper bound `frobeniusNorm B * c₂ ≤ icaLocalConvEps B d h c₂ c₃ * |q_0(α*_0)| * ‖B e_0‖₂`. -/
theorem frobenius_c2_le_icaLocalConvEps {k : ℕ} {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hB : IsUnit B) (d : Fin (k + 1) → ℝ) (h : Fin (k + 1) → ℝ → ℝ) {c₂ c₃ : ℝ}
    (hc₃ : 0 ≤ c₃) (hq0 : icaLatentGrad d h 0 (icaCornerTarget B 0) ≠ 0) :
    frobeniusNorm B * c₂ ≤ icaLocalConvEps B d h c₂ c₃ *
      |icaLatentGrad d h 0 (icaCornerTarget B 0)| * ‖WithLp.toLp 2 (B *ᵥ Pi.single 0 1)‖ := by
  set n₀ := ‖WithLp.toLp 2 (B *ᵥ Pi.single 0 1)‖
  set q₀ := |icaLatentGrad d h 0 (icaCornerTarget B 0)|
  have hn₀ := col_norm_pos_of_isUnit hB 0
  have h1 : (frobeniusNorm B / n₀ ^ 2) * ((c₃ + c₂ * n₀) / q₀) * q₀ * n₀ ≤
      icaLocalConvEps B d h c₂ c₃ * q₀ * n₀ := by
    rw [icaLocalConvEps_def]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_left _ _))
        (div_nonneg (frobeniusNorm_nonneg B) (sq_nonneg _))) (abs_nonneg _)) hn₀.le
  have hident : (frobeniusNorm B / n₀ ^ 2) * ((c₃ + c₂ * n₀) / q₀) * q₀ * n₀ =
      frobeniusNorm B * c₃ / n₀ + frobeniusNorm B * c₂ := by
    have hq₀ : q₀ ≠ 0 := abs_ne_zero.mpr hq0; have hn₀_ne : n₀ ≠ 0 := hn₀.ne'; field_simp
  linarith [div_nonneg (mul_nonneg (frobeniusNorm_nonneg B) hc₃) hn₀.le]

/-- Residual vector `δ(y) = q(y) - q_0(α*_0) • e_0` around the first-corner target. -/
noncomputable def icaLatentDelta {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (d : Fin (k + 1) → ℝ) (h : Fin (k + 1) → ℝ → ℝ) (y : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ :=
  icaLatentVec d h y - icaLatentGrad d h 0 (icaCornerTarget B 0) • Pi.single 0 1

theorem icaLatentDelta_def {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (d : Fin (k + 1) → ℝ) (h : Fin (k + 1) → ℝ → ℝ) (y : Fin (k + 1) → ℝ) :
    icaLatentDelta B d h y =
      icaLatentVec d h y - icaLatentGrad d h 0 (icaCornerTarget B 0) • Pi.single 0 1 := rfl

section RadiusEstimates

variable {k : ℕ} {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hB : IsUnit B)
  (d : Fin (k + 1) → ℝ) (h : Fin (k + 1) → ℝ → ℝ) {c₂ c₃ R : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
  (hq_ne : icaLatentGrad d h 0 (icaCornerTarget B 0) ≠ 0)
  (hq0 : ∀ i : Fin (k + 1), i ≠ 0 → icaLatentGrad d h i 0 = 0)
  (hq'0 : ∀ i : Fin (k + 1), i ≠ 0 → deriv (icaLatentGrad d h i) 0 = 0)
  (hq_reg : ∀ i, ∀ x ∈ Set.Icc (-B⁻¹.l2OpNorm) B⁻¹.l2OpNorm, ContDiffAt ℝ 2 (icaLatentGrad d h i) x)
  (hq2 : ∀ x ∈ Set.Icc (-B⁻¹.l2OpNorm) B⁻¹.l2OpNorm, |deriv (icaLatentGrad d h 0) x| ≤ c₂)
  (hq3 : ∀ i, ∀ x ∈ Set.Icc (-B⁻¹.l2OpNorm) B⁻¹.l2OpNorm,
    |iteratedDeriv 2 (icaLatentGrad d h i) x| ≤ c₃)
  {y : Fin (k + 1) → ℝ} (hy_box : ∀ i, y i ∈ Set.Icc (-B⁻¹.l2OpNorm) B⁻¹.l2OpNorm)
  (hyR : ‖WithLp.toLp 2 (y - icaCornerTarget B)‖ ≤ R) (hR_c : R ≤ c₂ / c₃)

include hB hc₂ hc₃ hq0 hq'0 hq_reg hq2 hq3 hy_box hyR hR_c in
/-- Residual norm bound `‖δ(y)‖₂ ≤ c₂ ‖y - α*‖₂` inside `R ≤ c₂ / c₃`. -/
theorem norm_icaLatentDelta_le :
    ‖WithLp.toLp 2 (icaLatentDelta B d h y)‖ ≤ c₂ * ‖WithLp.toLp 2 (y - icaCornerTarget B)‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc₂.le (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcoord : |icaLatentDelta B d h y i| ≤ c₂ * |y i - icaCornerTarget B i| := by
    by_cases hi : i = 0
    · subst hi; simpa [icaLatentDelta_def] using
        (icaLatentGrad_sub_corner_bounds hB d h (hq_reg 0) hq2 (hq3 0) (hy_box 0)).1
    · have hαi : icaCornerTarget B i = 0 := by simp [Pi.single_eq_of_ne hi]
      have htay := (icaLatentGrad_origin_taylor_bounds B d h i (hq0 i hi) (hq'0 i hi)
        (hq_reg i) (hq3 i) (hy_box i)).1
      have hy_le : |y i| ≤ R := by
        have h1 : |y i - icaCornerTarget B i| ≤ ‖WithLp.toLp 2 (y - icaCornerTarget B)‖ := by
          simpa only [Real.norm_eq_abs, Pi.sub_apply] using PiLp.norm_apply_le
            (WithLp.toLp 2 (y - icaCornerTarget B)) i
        rw [hαi, sub_zero] at h1; exact h1.trans hyR
      have hc3R : c₃ * R ≤ c₂ := (le_div_iff₀' hc₃).mp hR_c
      have hc3_nn : 0 ≤ c₃ := hc₃.le
      calc |icaLatentDelta B d h y i| = |icaLatentGrad d h i (y i)| := by
            simp [icaLatentDelta_def, Pi.single_eq_of_ne hi]
        _ ≤ c₃ * (y i) ^ 2 / 2 := htay
        _ = (c₃ * |y i| / 2) * |y i| := by rw [← sq_abs (y i)]; ring
        _ ≤ (c₃ * R / 2) * |y i| := by gcongr
        _ ≤ c₂ * |y i - icaCornerTarget B i| := by
            rw [hαi, sub_zero]; exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hsq := sq_le_sq₀ (abs_nonneg _) (mul_nonneg hc₂.le (abs_nonneg _)) |>.mpr hcoord
  calc ‖(WithLp.toLp 2 (icaLatentDelta B d h y)).ofLp i‖ ^ 2
      = |icaLatentDelta B d h y i| ^ 2 := by rw [Real.norm_eq_abs]
    _ ≤ c₂ ^ 2 * ‖(WithLp.toLp 2 (y - icaCornerTarget B)).ofLp i‖ ^ 2 := by
        rw [Real.norm_eq_abs]; change _ ≤ c₂ ^ 2 * |y i - icaCornerTarget B i| ^ 2; linarith [hsq]

include hB hc₂ hc₃ hq_ne hq0 hq'0 hq_reg hq2 hq3 hy_box hyR hR_c

private lemma norm_mulVec_icaLatentDelta_le :
    ‖WithLp.toLp 2 (B *ᵥ icaLatentDelta B d h y)‖ ≤
      icaLocalConvEps B d h c₂ c₃ * |icaLatentGrad d h 0 (icaCornerTarget B 0)| *
        ‖WithLp.toLp 2 (B *ᵥ Pi.single 0 1)‖ * ‖WithLp.toLp 2 (y - icaCornerTarget B)‖ := by
  have hd := norm_icaLatentDelta_le hB d h hc₂ hc₃ hq0 hq'0 hq_reg hq2 hq3 hy_box hyR hR_c
  calc ‖WithLp.toLp 2 (B *ᵥ icaLatentDelta B d h y)‖
      ≤ (frobeniusNorm B * c₂) * ‖WithLp.toLp 2 (y - icaCornerTarget B)‖ :=
        (norm_mulVec_le_frobeniusNorm B _).trans (by nlinarith [frobeniusNorm_nonneg B])
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (frobenius_c2_le_icaLocalConvEps hB d h hc₃.le hq_ne) (norm_nonneg _)

/-- Two-sided approximation `(1 ∓ ε ‖y - α*‖₂) |q_0(α*_0)| ‖B e_0‖₂` for `‖B *ᵥ q(y)‖₂`. -/
theorem norm_mulVec_icaLatentVec_bounds :
    let ε := icaLocalConvEps B d h c₂ c₃
    let M := |icaLatentGrad d h 0 (icaCornerTarget B 0)| * ‖WithLp.toLp 2 (B *ᵥ Pi.single 0 1)‖
    (1 - ε * ‖WithLp.toLp 2 (y - icaCornerTarget B)‖) * M ≤
        ‖WithLp.toLp 2 (B *ᵥ icaLatentVec d h y)‖ ∧
      ‖WithLp.toLp 2 (B *ᵥ icaLatentVec d h y)‖ ≤
        (1 + ε * ‖WithLp.toLp 2 (y - icaCornerTarget B)‖) * M := by
  intro ε M
  have hBdel : ‖WithLp.toLp 2 (B *ᵥ icaLatentDelta B d h y)‖ ≤
      ε * M * ‖WithLp.toLp 2 (y - icaCornerTarget B)‖ := by
    simpa only [ε, M, mul_assoc] using
      norm_mulVec_icaLatentDelta_le hB d h hc₂ hc₃ hq_ne hq0 hq'0 hq_reg hq2 hq3 hy_box hyR hR_c
  let u₀ := WithLp.toLp 2 (B *ᵥ (icaLatentGrad d h 0 (icaCornerTarget B 0) • Pi.single 0 1))
  let w := WithLp.toLp 2 (B *ᵥ icaLatentDelta B d h y)
  have hu₀_norm : ‖u₀‖ = M := by
    simp only [u₀, M, Matrix.mulVec_smul, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
  have hsum : WithLp.toLp 2 (B *ᵥ icaLatentVec d h y) = u₀ + w := by
    simp only [u₀, w, ← WithLp.toLp_add, ← Matrix.mulVec_add, icaLatentDelta_def, add_sub_cancel]
  have htri_up := norm_add_le u₀ w
  have htri_lo : ‖u₀‖ - ‖w‖ ≤ ‖u₀ + w‖ := by simpa using norm_add_le (u₀ + w) (-w)
  rw [hsum]; rw [hu₀_norm] at htri_up htri_lo; exact ⟨by linarith, by linarith⟩

/-- First-corner projection-ratio bounds `1 ± 5 ε ‖y - α*‖₂` when `ε R ≤ 1 / 5`. -/
theorem icaLatentProjRatio_zero_bounds (hR_eps : icaLocalConvEps B d h c₂ c₃ * R ≤ 1 / 5) :
    let ε := icaLocalConvEps B d h c₂ c₃
    let ratio := icaLatentGrad d h 0 (icaCornerTarget B 0) *
      (((Bᵀ * B) *ᵥ icaLatentVec d h y) 0 / ‖WithLp.toLp 2 (B *ᵥ icaLatentVec d h y)‖ ^ 2)
    1 - 5 * ε * ‖WithLp.toLp 2 (y - icaCornerTarget B)‖ ≤ ratio ∧
      ratio ≤ 1 + 5 * ε * ‖WithLp.toLp 2 (y - icaCornerTarget B)‖ := by
  intro ε ratio
  set θ := ε * ‖WithLp.toLp 2 (y - icaCornerTarget B)‖
  rw [show 5 * ε * ‖WithLp.toLp 2 (y - icaCornerTarget B)‖ = 5 * θ by ring]
  have hε_pos := icaLocalConvEps_pos hB d h hc₂ hc₃ hq_ne
  have hθ_nn : 0 ≤ θ := mul_nonneg hε_pos.le (norm_nonneg _)
  have hθ_le : θ ≤ 1 / 5 := (mul_le_mul_of_nonneg_left hyR hε_pos.le).trans hR_eps
  set a := icaLatentGrad d h 0 (icaCornerTarget B 0)
  set b := ‖WithLp.toLp 2 (B *ᵥ Pi.single 0 1)‖
  have hab_pos : 0 < |a| * b := mul_pos (abs_pos.mpr hq_ne) (col_norm_pos_of_isUnit hB 0)
  have hab2_pos : 0 < a ^ 2 * b ^ 2 :=
    mul_pos (sq_pos_of_ne_zero hq_ne) (sq_pos_of_pos (col_norm_pos_of_isUnit hB 0))
  have hBq := norm_mulVec_icaLatentVec_bounds hB d h hc₂ hc₃ hq_ne hq0 hq'0 hq_reg hq2 hq3
    hy_box hyR hR_c
  set N := ‖WithLp.toLp 2 (B *ᵥ icaLatentVec d h y)‖
  have hN_lo : (1 - θ) * (|a| * b) ≤ N := by linarith [hBq.1]
  have hN_hi : N ≤ (1 + θ) * (|a| * b) := by linarith [hBq.2]
  have hN_pos : 0 < N := lt_of_lt_of_le (mul_pos (by linarith) hab_pos) hN_lo
  have hBdel : ‖WithLp.toLp 2 (B *ᵥ icaLatentDelta B d h y)‖ ≤ θ * (|a| * b) := by
    have hd := norm_mulVec_icaLatentDelta_le hB d h hc₂ hc₃ hq_ne hq0 hq'0 hq_reg hq2 hq3
      hy_box hyR hR_c
    linarith [show ε * |a| * b * ‖WithLp.toLp 2 (y - icaCornerTarget B)‖ = θ * (|a| * b) by ring]
  have hnum_eq : a * ((Bᵀ * B) *ᵥ icaLatentVec d h y) 0 =
      a ^ 2 * b ^ 2 + a * ⟪WithLp.toLp 2 (B *ᵥ icaLatentDelta B d h y),
        WithLp.toLp 2 (B *ᵥ Pi.single 0 1)⟫ := by
    have hvec : icaLatentVec d h y = a • Pi.single 0 1 + icaLatentDelta B d h y := by
      rw [icaLatentDelta_def, add_sub_cancel]
    have h00 : ((Bᵀ * B) *ᵥ (Pi.single 0 1 : Fin (k + 1) → ℝ)) 0 = b ^ 2 := by
      rw [← inner_mulVec_single, real_inner_self_eq_norm_sq]
    rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      h00, ← inner_mulVec_single]; ring
  have hpert : |a * ⟪WithLp.toLp 2 (B *ᵥ icaLatentDelta B d h y),
      WithLp.toLp 2 (B *ᵥ Pi.single 0 1)⟫| ≤ θ * (a ^ 2 * b ^ 2) := by
    rw [abs_mul, ← sq_abs a]
    calc |a| * |⟪WithLp.toLp 2 (B *ᵥ icaLatentDelta B d h y),
            WithLp.toLp 2 (B *ᵥ Pi.single 0 1)⟫|
        ≤ |a| * (‖WithLp.toLp 2 (B *ᵥ icaLatentDelta B d h y)‖ * b) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg a)
      _ ≤ |a| * (θ * (|a| * b) * b) := by gcongr
      _ = θ * (|a| ^ 2 * b ^ 2) := by ring
  have hN2_lo : (1 - θ) ^ 2 * (a ^ 2 * b ^ 2) ≤ N ^ 2 := by
    have hsq := sq_le_sq₀ (mul_nonneg (by linarith) hab_pos.le) hN_pos.le |>.mpr hN_lo
    rwa [mul_pow, mul_pow, sq_abs] at hsq
  have hN2_hi : N ^ 2 ≤ (1 + θ) ^ 2 * (a ^ 2 * b ^ 2) := by
    have hsq := sq_le_sq₀ hN_pos.le (mul_nonneg (by linarith) hab_pos.le) |>.mpr hN_hi
    rwa [mul_pow, mul_pow, sq_abs] at hsq
  rw [show ratio = (a * ((Bᵀ * B) *ᵥ icaLatentVec d h y) 0) / N ^ 2 from (mul_div_assoc a _ _).symm,
    hnum_eq]
  have hpert_bounds := abs_le.mp hpert
  refine ⟨(le_div_iff₀ (sq_pos_of_pos hN_pos)).mpr ?_, (div_le_iff₀ (sq_pos_of_pos hN_pos)).mpr ?_⟩
  · rcases le_or_gt (1 - 5 * θ) 0 with h15 | h15
    · linarith [mul_nonpos_of_nonpos_of_nonneg h15 (sq_nonneg N),
        mul_nonneg (show 0 ≤ 1 - θ by linarith) hab2_pos.le, hpert_bounds.1]
    · have hpoly : (1 - 5 * θ) * (1 + θ) ^ 2 ≤ 1 - θ := by
        nlinarith [sq_nonneg θ, mul_nonneg hθ_nn (sq_nonneg θ)]
      have h1 := mul_le_mul_of_nonneg_left hN2_hi h15.le
      have h2 := mul_le_mul_of_nonneg_right hpoly hab2_pos.le
      linarith [hpert_bounds.1]
  · have hpoly : 1 + θ ≤ (1 + 5 * θ) * (1 - θ) ^ 2 := by
      nlinarith [sq_nonneg θ, mul_nonneg hθ_nn (sq_nonneg θ)]
    have h1 := mul_le_mul_of_nonneg_right hpoly hab2_pos.le
    have h2 := mul_le_mul_of_nonneg_left hN2_lo (show 0 ≤ 1 + 5 * θ by linarith)
    linarith [hpert_bounds.2]

/-- General coordinate projection-ratio bound `(1 + 5 ε ‖y - α*‖₂) (‖B e_i‖₂ / ‖B e_0‖₂)`. -/
theorem icaLatentProjRatio_abs_le (hR_eps : icaLocalConvEps B d h c₂ c₃ * R ≤ 1 / 5)
    (i : Fin (k + 1)) :
    |icaLatentGrad d h 0 (icaCornerTarget B 0) *
        (((Bᵀ * B) *ᵥ icaLatentVec d h y) i / ‖WithLp.toLp 2 (B *ᵥ icaLatentVec d h y)‖ ^ 2)| ≤
      (1 + 5 * icaLocalConvEps B d h c₂ c₃ * ‖WithLp.toLp 2 (y - icaCornerTarget B)‖) *
        (‖WithLp.toLp 2 (B *ᵥ Pi.single i 1)‖ / ‖WithLp.toLp 2 (B *ᵥ Pi.single 0 1)‖) := by
  set ε := icaLocalConvEps B d h c₂ c₃
  set θ := ε * ‖WithLp.toLp 2 (y - icaCornerTarget B)‖
  have hε_pos := icaLocalConvEps_pos hB d h hc₂ hc₃ hq_ne
  have hθ_le : θ ≤ 1 / 5 := (mul_le_mul_of_nonneg_left hyR hε_pos.le).trans hR_eps
  set a := |icaLatentGrad d h 0 (icaCornerTarget B 0)|
  set b₀ := ‖WithLp.toLp 2 (B *ᵥ Pi.single 0 1)‖
  set bᵢ := ‖WithLp.toLp 2 (B *ᵥ Pi.single i 1)‖
  have ha_pos : 0 < a := abs_pos.mpr hq_ne
  have hb₀_pos : 0 < b₀ := col_norm_pos_of_isUnit hB 0
  have hBq := norm_mulVec_icaLatentVec_bounds hB d h hc₂ hc₃ hq_ne hq0 hq'0 hq_reg hq2 hq3
    hy_box hyR hR_c
  set N := ‖WithLp.toLp 2 (B *ᵥ icaLatentVec d h y)‖
  have hN_lo : (1 - θ) * (a * b₀) ≤ N := by linarith [hBq.1]
  have hN_pos : 0 < N := lt_of_lt_of_le (mul_pos (by linarith) (mul_pos ha_pos hb₀_pos)) hN_lo
  have hcs : |((Bᵀ * B) *ᵥ icaLatentVec d h y) i| ≤ N * bᵢ := by
    rw [← inner_mulVec_single]; exact abs_real_inner_le_norm _ _
  rw [abs_mul, abs_div, abs_sq]
  calc a * (|((Bᵀ * B) *ᵥ icaLatentVec d h y) i| / N ^ 2) ≤ a * ((N * bᵢ) / N ^ 2) := by gcongr
    _ = (a * bᵢ) / N := by field_simp
    _ ≤ (a * bᵢ) / ((1 - θ) * (a * b₀)) :=
        div_le_div_of_nonneg_left (mul_nonneg ha_pos.le (norm_nonneg _))
          (mul_pos (by linarith) (mul_pos ha_pos hb₀_pos)) hN_lo
    _ = (1 / (1 - θ)) * (bᵢ / b₀) := by field_simp
    _ ≤ (1 + 5 * θ) * (bᵢ / b₀) := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ (by linarith)).mpr (by nlinarith [mul_nonneg hε_pos.le (norm_nonneg
          (WithLp.toLp 2 (y - icaCornerTarget B)))])) (div_nonneg (norm_nonneg _) hb₀_pos.le)
    _ = (1 + 5 * ε * ‖WithLp.toLp 2 (y - icaCornerTarget B)‖) * (bᵢ / b₀) := by ring

end RadiusEstimates

end TaylorAndRadiusBounds

end Papers.arxiv_2401_08468
