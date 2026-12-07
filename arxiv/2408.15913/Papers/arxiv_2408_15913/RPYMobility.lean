module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondrej Maxian, Aleksandar Donev, "A
   simulation platform for slender, semiflexible, and inextensible fibers with Brownian
   hydrodynamics and steric repulsion", arXiv:2408.15913 (v2; initial submission v1),
   https://arxiv.org/abs/2408.15913v3.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Papers.arxiv_2408_15913.RPYMobility.PosDef

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuum RPY Mobility, Oversampled Reference Mobility, Special Quadrature, and Fat Splitting

This module re-exports `Papers.arxiv_2408_15913.RPYMobility.PosDef` (transitively exporting
`RPYMobility.Tensor`, `RPYMobility.Convolution`, and `SpectralSaddlePoint`) and formalizes the
remaining hydrodynamic mobility theory of Section 3 of Maxian and Donev (`arXiv:2408.15913v3`)
under standard Lean axioms:

1. **Continuum multi-fiber RPY velocity and slender-body radius matching** (Section 3.1): the
   continuum integral mobility operator with distinct self and nonlocal radii, its linearity and
   equal-radius unification, the slender-body asymptotic radius matching
   $\hat{a} = \frac{e^{3/2}}{4} a > a$, and aspect ratio identities.
2. **Oversampled reference mobility and square-root factorization** (Section 3.2): the general
   and single- and multi-fiber oversampled reference mobility
   $\widetilde{\mathbf{M}}_{\mathrm{os}} = \widetilde{\mathbf{W}}^{-1}\mathbf{E}_u^T \mathbf{W}_u
   \widetilde{\mathbf{M}}_{\mathrm{RPY},u}\mathbf{W}_u \mathbf{E}_u \widetilde{\mathbf{W}}^{-1}$,
   its symmetry, unconditional positive-semidefiniteness, strict positive-definiteness for
   pairwise-distinct upsampled blobs with $N_x \le N_u$, and exact square-root/CFC factorization.
3. **Symmetrized eigenvalue-truncated special quadrature mobility** (Section 3.3): matrix
   symmetrization, spectral eigenvalue floor truncation $[\cdot]_{\lambda^*}$, its Loewner lower
   bound $\lambda^* \mathbf{I} \le [A]_{\lambda^*}$, invariance above threshold, and unconditional
   strict positive-definiteness of $\widetilde{\mathbf{M}}_{\mathrm{SQS}}$ for $\lambda^* > 0$.
4. **Mobility splitting, noise covariance, fat-corrected nonlocal mobility, and doublet error
   bounds** (Sections 3.0 & 3.4): fiberwise block-diagonal extraction, naive splitting and a
   concrete single-blob sphere-limit negative-eigenvalue sharpness witness, the fat-corrected
   nonlocal mobility and its unconditionally SPD eigenvalue-truncated variant, the split-noise
   fluctuation--dissipation covariance identity, and the sharp $\mathcal{O}((\hat{\epsilon}^*)^2)$
   well-separated doublet error bound.

## Main declarations

- **Re-exported RPY kernel and SPD foundations**: all declarations from
  `Papers.arxiv_2408_15913.RPYMobility.{Tensor,Convolution,PosDef}`.
- **Continuum RPY velocity & SBT radius**: `continuumRPYVelocity`, `continuumRPYVelocity_add`,
  `continuumRPYVelocity_smul`, `continuumRPYVelocity_eq_sum_of_eq_radius`, `rpyRadius`,
  `rpyRadius_pos`, `rpyRadius_gt_trueRadius`, `fiberAspectRatio`, `rpyAspectRatio`,
  `rpyAspectRatio_rpyRadius`.
- **Oversampled mobility & Cholesky/CFC square root**: `oversampledMobility`,
  `isSymm_oversampledMobility`, `posSemidef_oversampledMobility`, `posDef_oversampledMobility`,
  `oversampledMobilitySqrt`, `oversampledMobilitySqrt_mul_transpose`,
  `oversampledMobilitySqrtCFC`, `oversampledMobilitySqrtCFC_mul_transpose`,
  `posDef_oversampledMobility_singleFiber`, `multiFiberBlockMatrix`, `multiFiberUpsampleMatrix`,
  `multiFiberUpsampleWeights`, `multiFiberL2Weights`, `multiFiberOversampledMobility`,
  `posDef_multiFiberOversampledMobility`.
- **Special quadrature mobility**: `symmetrizeMatrix`, `truncateEigenvalues`,
  `isSymm_truncateEigenvalues`, `posDef_truncateEigenvalues`, `truncateEigenvalues_ge_smul_one`,
  `truncateEigenvalues_eq_self_of_le_eigenvalues`, `sqsMobility`, `isSymm_sqsMobility`,
  `posDef_sqsMobility`.
- **Splitting, noise covariance, and doublet bounds**: `fiberBlockDiag`, `naiveSplitMobility`,
  `naiveSplitCorrection_quadratic_neg_of_sphereLimit`,
  `exists_naiveSplitCorrection_not_posSemidef`, `fatCorrectedMobility`,
  `fatCorrectedMobility_eq_add_correction`, `posDef_fatCorrectedMobility`,
  `fatCorrectedSafeMobility`, `posDef_fatCorrectedSafeMobility`, `splitNoise`,
  `integral_splitNoise_mul_eq`, `rpyTensor_sub_of_wellSeparated`, `norm_doubletTensor_mulVec_le`,
  `norm_rpyTensor_sub_mulVec_le`, `norm_rpyTensor_sub_mulVec_le_aspectRatio`,
  `continuumRPYVelocity_fat_sub`, `norm_continuumRPYVelocity_fat_sub_le`,
  `exists_wellSeparated_straightFibers_fat_sub_bound`.

## Source correspondence

Corresponds to `NonLocalHydroTemporal.tex` (`arXiv:2408.15913v3`),
Section 3 (`\label{sec:Mob}`, Equations `\eqref{eq:MforSpl}`--`\eqref{eq:MNew}`, lines 409--513).

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix MeasureTheory
open scoped Kronecker MatrixOrder InnerProductSpace RealInnerProductSpace Finset

namespace Papers.arxiv_2408_15913

/-! ### 1. Continuum Multi-Fiber RPY Velocity and Slender-Body Radius Matching -/

section ContinuumMobility

/-- Continuum multi-fiber RPY hydrodynamic velocity on fiber `i` at arclength `s` (Eq. (28)):
$$\mathbf{U}^{(i)}(s) = \int_0^L \mathbf{M}_{\mathrm{RPY}}(\mathbf{X}^{(i)}(s),
\mathbf{X}^{(i)}(s'); a_{\mathrm{self}})\,\mathbf{f}^{(i)}(s')\,ds' + \sum_{j \ne i}
\int_0^L \mathbf{M}_{\mathrm{RPY}}(\mathbf{X}^{(i)}(s), \mathbf{X}^{(j)}(s'); a_{\mathrm{NL}})\,
\mathbf{f}^{(j)}(s')\,ds'.$$ -/
def continuumRPYVelocity {F : ℕ} (μ aSelf aNL L : ℝ)
    (X f : Fin F → ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin F) (s : ℝ) : Fin 3 → ℝ :=
  (∫ s' in (0 : ℝ)..L, rpyTensor μ aSelf (X i s) (X i s') *ᵥ (f i s').ofLp) +
    ∑ j ∈ Finset.univ.erase i,
      ∫ s' in (0 : ℝ)..L, rpyTensor μ aNL (X i s) (X j s') *ᵥ (f j s').ofLp

/-- Definitional unfolding of `continuumRPYVelocity`. -/
theorem continuumRPYVelocity_def {F : ℕ} (μ aSelf aNL L : ℝ)
    (X f : Fin F → ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin F) (s : ℝ) :
    continuumRPYVelocity μ aSelf aNL L X f i s =
      (∫ s' in (0 : ℝ)..L, rpyTensor μ aSelf (X i s) (X i s') *ᵥ (f i s').ofLp) +
        ∑ j ∈ Finset.univ.erase i,
          ∫ s' in (0 : ℝ)..L, rpyTensor μ aNL (X i s) (X j s') *ᵥ (f j s').ofLp := by
  rfl

/-- Under zero force density, `continuumRPYVelocity` vanishes identically. -/
@[simp] theorem continuumRPYVelocity_zero_force {F : ℕ} (μ aSelf aNL L : ℝ)
    (X : Fin F → ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin F) (s : ℝ) :
    continuumRPYVelocity μ aSelf aNL L X 0 i s = 0 := by
  simp [continuumRPYVelocity_def]

/-- When the nonlocal radius equals the self radius (`aNL = aSelf`), `continuumRPYVelocity`
collapses to a single sum over all `F` fibers. -/
theorem continuumRPYVelocity_eq_sum_of_eq_radius {F : ℕ} (μ a L : ℝ)
    (X f : Fin F → ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin F) (s : ℝ) :
    continuumRPYVelocity μ a a L X f i s =
      ∑ j : Fin F, ∫ s' in (0 : ℝ)..L, rpyTensor μ a (X i s) (X j s') *ᵥ (f j s').ofLp := by
  rw [continuumRPYVelocity_def,
    Finset.add_sum_erase Finset.univ
      (fun j ↦ ∫ s' in (0 : ℝ)..L, rpyTensor μ a (X i s) (X j s') *ᵥ (f j s').ofLp)
      (Finset.mem_univ i)]

/-- For a single fiber (`F = 1`), `continuumRPYVelocity` reduces to the self-interaction
integral. -/
theorem continuumRPYVelocity_singleFiber (μ aSelf aNL L : ℝ)
    (X f : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    continuumRPYVelocity μ aSelf aNL L X f 0 s =
      ∫ s' in (0 : ℝ)..L, rpyTensor μ aSelf (X 0 s) (X 0 s') *ᵥ (f 0 s').ofLp := by
  have herase : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
  rw [continuumRPYVelocity_def, herase, Finset.sum_empty, add_zero]

/-- Scalar homogeneity of `continuumRPYVelocity` in the force density `f`. -/
theorem continuumRPYVelocity_smul {F : ℕ} (μ aSelf aNL L c : ℝ)
    (X f : Fin F → ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin F) (s : ℝ) :
    continuumRPYVelocity μ aSelf aNL L X (c • f) i s =
      c • continuumRPYVelocity μ aSelf aNL L X f i s := by
  simp only [continuumRPYVelocity_def, Pi.smul_apply, WithLp.ofLp_smul, mulVec_smul,
    intervalIntegral.integral_smul, Finset.smul_sum, smul_add]

/-- Additivity of `continuumRPYVelocity` in the force density `f` for interval-integrable
force densities. -/
theorem continuumRPYVelocity_add {F : ℕ} (μ aSelf aNL L : ℝ)
    (X f₁ f₂ : Fin F → ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin F) (s : ℝ)
    (hself₁ : IntervalIntegrable
      (fun s' ↦ rpyTensor μ aSelf (X i s) (X i s') *ᵥ (f₁ i s').ofLp) volume 0 L)
    (hself₂ : IntervalIntegrable
      (fun s' ↦ rpyTensor μ aSelf (X i s) (X i s') *ᵥ (f₂ i s').ofLp) volume 0 L)
    (hnl₁ : ∀ j ∈ Finset.univ.erase i, IntervalIntegrable
      (fun s' ↦ rpyTensor μ aNL (X i s) (X j s') *ᵥ (f₁ j s').ofLp) volume 0 L)
    (hnl₂ : ∀ j ∈ Finset.univ.erase i, IntervalIntegrable
      (fun s' ↦ rpyTensor μ aNL (X i s) (X j s') *ᵥ (f₂ j s').ofLp) volume 0 L) :
    continuumRPYVelocity μ aSelf aNL L X (f₁ + f₂) i s =
      continuumRPYVelocity μ aSelf aNL L X f₁ i s +
        continuumRPYVelocity μ aSelf aNL L X f₂ i s := by
  simp only [continuumRPYVelocity_def, Pi.add_apply, WithLp.ofLp_add, mulVec_add]
  rw [intervalIntegral.integral_add hself₁ hself₂]
  have hsum : (∑ j ∈ Finset.univ.erase i, ∫ s' in (0 : ℝ)..L,
        (rpyTensor μ aNL (X i s) (X j s') *ᵥ (f₁ j s').ofLp +
          rpyTensor μ aNL (X i s) (X j s') *ᵥ (f₂ j s').ofLp)) =
      (∑ j ∈ Finset.univ.erase i,
        ∫ s' in (0 : ℝ)..L, rpyTensor μ aNL (X i s) (X j s') *ᵥ (f₁ j s').ofLp) +
      (∑ j ∈ Finset.univ.erase i,
        ∫ s' in (0 : ℝ)..L, rpyTensor μ aNL (X i s) (X j s') *ᵥ (f₂ j s').ofLp) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ intervalIntegral.integral_add (hnl₁ j hj) (hnl₂ j hj)
  rw [hsum]; abel

/-- Slender-body-matched RPY regularized blob radius $\hat{a} = \frac{e^{3/2}}{4} a$
(Eq. `eq:RadR`, Section 3.1). -/
def rpyRadius (a : ℝ) : ℝ := Real.exp (3 / 2) / 4 * a

/-- Definitional unfolding of `rpyRadius`. -/
theorem rpyRadius_def (a : ℝ) : rpyRadius a = Real.exp (3 / 2) / 4 * a := by rfl

/-- True fiber aspect ratio $\epsilon = a / L$. -/
def fiberAspectRatio (a L : ℝ) : ℝ := a / L

/-- Definitional unfolding of `fiberAspectRatio`. -/
theorem fiberAspectRatio_def (a L : ℝ) : fiberAspectRatio a L = a / L := by rfl

/-- Regularized RPY aspect ratio $\hat{\epsilon} = \hat{a} / L$. -/
def rpyAspectRatio (aHat L : ℝ) : ℝ := aHat / L

/-- Definitional unfolding of `rpyAspectRatio`. -/
theorem rpyAspectRatio_def (aHat L : ℝ) : rpyAspectRatio aHat L = aHat / L := by rfl

/-- Positivity of `rpyRadius a` for `0 < a`. -/
theorem rpyRadius_pos {a : ℝ} (ha : 0 < a) : 0 < rpyRadius a := by
  rw [rpyRadius_def]; positivity

/-- Strict monotonicity of `rpyRadius`. -/
theorem rpyRadius_strictMono : StrictMono rpyRadius := fun a b hab ↦ by
  rw [rpyRadius_def, rpyRadius_def]
  exact mul_lt_mul_of_pos_left hab (by positivity)

/-- Positivity of `fiberAspectRatio a L` for `0 < a` and `0 < L`. -/
theorem fiberAspectRatio_pos {a L : ℝ} (ha : 0 < a) (hL : 0 < L) :
    0 < fiberAspectRatio a L := div_pos ha hL

/-- Positivity of `rpyAspectRatio aHat L` for `0 < aHat` and `0 < L`. -/
theorem rpyAspectRatio_pos {aHat L : ℝ} (ha : 0 < aHat) (hL : 0 < L) :
    0 < rpyAspectRatio aHat L := div_pos ha hL

/-- Exact aspect-ratio conversion identity under slender-body radius matching:
$\hat{\epsilon} = \frac{e^{3/2}}{4}\epsilon$. -/
theorem rpyAspectRatio_rpyRadius (a L : ℝ) :
    rpyAspectRatio (rpyRadius a) L = Real.exp (3 / 2) / 4 * fiberAspectRatio a L := by
  rw [rpyAspectRatio_def, rpyRadius_def, fiberAspectRatio_def]; ring

/-- The slender-body-matched RPY radius strictly exceeds the true fiber radius:
$a < \frac{e^{3/2}}{4} a$ for all $0 < a$ (since $e^3 > 16.375 > 16 = 4^2$). -/
theorem rpyRadius_gt_trueRadius {a : ℝ} (ha : 0 < a) : a < rpyRadius a := by
  have hexp3 : (16 : ℝ) < Real.exp 3 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 5
    have hval : (∑ k ∈ Finset.range 5, (3 : ℝ) ^ k / (k.factorial : ℝ)) = 131 / 8 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hsq : Real.exp (3 / 2) ^ 2 = Real.exp 3 := by
    rw [sq, ← Real.exp_add]; norm_num
  have h4lt : (4 : ℝ) < Real.exp (3 / 2) := by
    nlinarith [Real.exp_pos (3 / 2)]
  have hratio : (1 : ℝ) < Real.exp (3 / 2) / 4 := by linarith
  rw [rpyRadius_def]
  nlinarith

end ContinuumMobility

/-! ### 2. Oversampled Reference Mobility and Square-Root Factorization -/

section OversampledMobility

/-- Oversampled reference mobility matrix (Eq. `eq:Mref`, Section 3.2):
$$\widetilde{\mathbf{M}}_{\mathrm{os}} = \widetilde{\mathbf{W}}^{-1} \mathbf{E}_u^T
\mathbf{W}_u \widetilde{\mathbf{M}}_{\mathrm{RPY},u} \mathbf{W}_u \mathbf{E}_u
\widetilde{\mathbf{W}}^{-1}.$$ -/
def oversampledMobility {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
    (μ a : ℝ) (x_u : ι → EuclideanSpace ℝ (Fin 3))
    (W_u : Matrix (ι × Fin 3) (ι × Fin 3) ℝ) (E_u : Matrix (ι × Fin 3) m ℝ)
    (Wt : Matrix m m ℝ) : Matrix m m ℝ :=
  Wt⁻¹ * E_uᵀ * W_u * grandRPYMatrix μ a x_u * W_u * E_u * Wt⁻¹

/-- Definitional unfolding of `oversampledMobility`. -/
theorem oversampledMobility_def {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
    (μ a : ℝ) (x_u : ι → EuclideanSpace ℝ (Fin 3))
    (W_u : Matrix (ι × Fin 3) (ι × Fin 3) ℝ) (E_u : Matrix (ι × Fin 3) m ℝ)
    (Wt : Matrix m m ℝ) :
    oversampledMobility μ a x_u W_u E_u Wt =
      Wt⁻¹ * E_uᵀ * W_u * grandRPYMatrix μ a x_u * W_u * E_u * Wt⁻¹ := by rfl

/-- Symmetric congruence rewriting of `oversampledMobility` whenever `Wt` and `W_u` are
symmetric: $\widetilde{\mathbf{M}}_{\mathrm{os}} = \mathbf{A}^T
\widetilde{\mathbf{M}}_{\mathrm{RPY},u} \mathbf{A}$ with
$\mathbf{A} = \mathbf{W}_u \mathbf{E}_u \widetilde{\mathbf{W}}^{-1}$. -/
theorem oversampledMobility_eq_conj {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
    (μ a : ℝ) (x_u : ι → EuclideanSpace ℝ (Fin 3))
    {W_u : Matrix (ι × Fin 3) (ι × Fin 3) ℝ} (hWu : W_u.IsSymm)
    (E_u : Matrix (ι × Fin 3) m ℝ) {Wt : Matrix m m ℝ} (hWt : Wt.IsSymm) :
    oversampledMobility μ a x_u W_u E_u Wt =
      (W_u * E_u * Wt⁻¹)ᵀ * grandRPYMatrix μ a x_u * (W_u * E_u * Wt⁻¹) := by
  have hWtInv : (Wt⁻¹)ᵀ = Wt⁻¹ := by rw [Matrix.transpose_nonsing_inv, hWt.eq]
  rw [oversampledMobility_def, transpose_mul, transpose_mul, hWtInv, hWu.eq]
  simp only [Matrix.mul_assoc]

/-- Symmetry of `oversampledMobility` whenever `Wt` and `W_u` are symmetric. -/
theorem isSymm_oversampledMobility {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
    (μ a : ℝ) (x_u : ι → EuclideanSpace ℝ (Fin 3))
    {W_u : Matrix (ι × Fin 3) (ι × Fin 3) ℝ} (hWu : W_u.IsSymm)
    (E_u : Matrix (ι × Fin 3) m ℝ) {Wt : Matrix m m ℝ} (hWt : Wt.IsSymm) :
    (oversampledMobility μ a x_u W_u E_u Wt).IsSymm := by
  rw [Matrix.IsSymm, oversampledMobility_eq_conj μ a x_u hWu E_u hWt]
  simp only [transpose_mul, transpose_transpose, (isSymm_grandRPYMatrix μ a x_u).eq,
    Matrix.mul_assoc]

/-- Unconditional positive-semidefiniteness of `oversampledMobility` whenever `0 < μ`, `0 < a`,
and `Wt`, `W_u` are symmetric (even if blobs overlap or `E_u` is rank-deficient). -/
theorem posSemidef_oversampledMobility {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
    {μ a : ℝ} (hμ : 0 < μ) (ha : 0 < a) (x_u : ι → EuclideanSpace ℝ (Fin 3))
    {W_u : Matrix (ι × Fin 3) (ι × Fin 3) ℝ} (hWu : W_u.IsSymm)
    (E_u : Matrix (ι × Fin 3) m ℝ) {Wt : Matrix m m ℝ} (hWt : Wt.IsSymm) :
    (oversampledMobility μ a x_u W_u E_u Wt).PosSemidef := by
  rw [oversampledMobility_eq_conj μ a x_u hWu E_u hWt, ← conjTranspose_eq_transpose_of_trivial]
  exact (posSemidef_grandRPYMatrix hμ ha x_u).conjTranspose_mul_mul_same (W_u * E_u * Wt⁻¹)

/-- Strict positive-definiteness of `oversampledMobility` whenever `0 < μ`, `0 < a`,
the upsampled blob centers `x_u` are pairwise distinct, `Wt` is SPD, `W_u` is symmetric with
injective action, and `E_u` has full column rank (`Function.Injective E_u.mulVec`). -/
theorem posDef_oversampledMobility {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
    {μ a : ℝ} (hμ : 0 < μ) (ha : 0 < a) {x_u : ι → EuclideanSpace ℝ (Fin 3)}
    (hx : Function.Injective x_u) {W_u : Matrix (ι × Fin 3) (ι × Fin 3) ℝ} (hWu : W_u.IsSymm)
    (hWu_inj : Function.Injective W_u.mulVec) {E_u : Matrix (ι × Fin 3) m ℝ}
    (hEu_inj : Function.Injective E_u.mulVec) {Wt : Matrix m m ℝ} (hWt : Wt.PosDef) :
    (oversampledMobility μ a x_u W_u E_u Wt).PosDef := by
  have hWt_symm : Wt.IsSymm := isHermitian_iff_isSymm.mp hWt.isHermitian
  have hWt_det : IsUnit Wt.det := (isUnit_iff_isUnit_det Wt).mp hWt.isUnit
  have hWtInv_inj : Function.Injective Wt⁻¹.mulVec := fun u v huv ↦ by
    have := congrArg Wt.mulVec huv
    simpa only [mulVec_mulVec, Matrix.mul_nonsing_inv Wt hWt_det, one_mulVec] using this
  have hA_inj : Function.Injective (W_u * E_u * Wt⁻¹).mulVec := fun u v huv ↦ by
    simp only [Matrix.mul_assoc, ← mulVec_mulVec] at huv
    exact hWtInv_inj (hEu_inj (hWu_inj huv))
  rw [oversampledMobility_eq_conj μ a x_u hWu E_u hWt_symm, ← conjTranspose_eq_transpose_of_trivial]
  exact (posDef_grandRPYMatrix hμ ha hx).conjTranspose_mul_mul_same hA_inj

/-- Oversampled reference mobility square-root factor (Eq. `eq:MrefCh`, Section 3.2):
$\widetilde{\mathbf{M}}_{\mathrm{os}}^{1/2} = \widetilde{\mathbf{W}}^{-1}\mathbf{E}_u^T
\mathbf{W}_u \mathbf{S}_{\mathrm{RPY},u}$ for any factor $\mathbf{S}_{\mathrm{RPY},u}$ of
the upsampled grand RPY matrix. -/
def oversampledMobilitySqrt {m ι q : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
    (W_u : Matrix (ι × Fin 3) (ι × Fin 3) ℝ) (E_u : Matrix (ι × Fin 3) m ℝ)
    (Wt : Matrix m m ℝ) (S_RPY : Matrix (ι × Fin 3) q ℝ) : Matrix m q ℝ :=
  Wt⁻¹ * E_uᵀ * W_u * S_RPY

/-- Definitional unfolding of `oversampledMobilitySqrt`. -/
theorem oversampledMobilitySqrt_def {m ι q : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
    (W_u : Matrix (ι × Fin 3) (ι × Fin 3) ℝ) (E_u : Matrix (ι × Fin 3) m ℝ)
    (Wt : Matrix m m ℝ) (S_RPY : Matrix (ι × Fin 3) q ℝ) :
    oversampledMobilitySqrt W_u E_u Wt S_RPY = Wt⁻¹ * E_uᵀ * W_u * S_RPY := by rfl

/-- Exact Cholesky/square-root factorization identity: whenever `S_RPY * S_RPYᵀ = grandRPYMatrix`
and `W_u`, `Wt` are symmetric, `oversampledMobilitySqrt * (oversampledMobilitySqrt)ᵀ` equals
`oversampledMobility`. -/
theorem oversampledMobilitySqrt_mul_transpose {m ι q : Type*} [Fintype m] [DecidableEq m]
    [Fintype ι] [Fintype q] (μ a : ℝ) (x_u : ι → EuclideanSpace ℝ (Fin 3))
    {W_u : Matrix (ι × Fin 3) (ι × Fin 3) ℝ} (hWu : W_u.IsSymm)
    (E_u : Matrix (ι × Fin 3) m ℝ) {Wt : Matrix m m ℝ} (hWt : Wt.IsSymm)
    {S_RPY : Matrix (ι × Fin 3) q ℝ} (hS : S_RPY * S_RPYᵀ = grandRPYMatrix μ a x_u) :
    oversampledMobilitySqrt W_u E_u Wt S_RPY *
        (oversampledMobilitySqrt W_u E_u Wt S_RPY)ᵀ =
      oversampledMobility μ a x_u W_u E_u Wt := by
  have hWtInv : (Wt⁻¹)ᵀ = Wt⁻¹ := by rw [Matrix.transpose_nonsing_inv, hWt.eq]
  calc oversampledMobilitySqrt W_u E_u Wt S_RPY *
          (oversampledMobilitySqrt W_u E_u Wt S_RPY)ᵀ
      = Wt⁻¹ * E_uᵀ * W_u * (S_RPY * S_RPYᵀ) * W_u * E_u * Wt⁻¹ := by
          simp only [oversampledMobilitySqrt_def, transpose_mul, transpose_transpose, hWtInv,
            hWu.eq, Matrix.mul_assoc]
    _ = oversampledMobility μ a x_u W_u E_u Wt := by
          rw [hS, oversampledMobility_def]

/-- Canonical spectral square-root factor of `oversampledMobility` using
`CFC.sqrt (grandRPYMatrix μ a x_u)`. -/
def oversampledMobilitySqrtCFC {m ι : Type*} [Fintype m] [DecidableEq m]
    [Fintype ι] [DecidableEq ι] (μ a : ℝ) (x_u : ι → EuclideanSpace ℝ (Fin 3))
    (W_u : Matrix (ι × Fin 3) (ι × Fin 3) ℝ) (E_u : Matrix (ι × Fin 3) m ℝ)
    (Wt : Matrix m m ℝ) : Matrix m (ι × Fin 3) ℝ :=
  oversampledMobilitySqrt W_u E_u Wt (CFC.sqrt (grandRPYMatrix μ a x_u))

/-- Definitional unfolding of `oversampledMobilitySqrtCFC`. -/
theorem oversampledMobilitySqrtCFC_def {m ι : Type*} [Fintype m] [DecidableEq m]
    [Fintype ι] [DecidableEq ι] (μ a : ℝ) (x_u : ι → EuclideanSpace ℝ (Fin 3))
    (W_u : Matrix (ι × Fin 3) (ι × Fin 3) ℝ) (E_u : Matrix (ι × Fin 3) m ℝ)
    (Wt : Matrix m m ℝ) :
    oversampledMobilitySqrtCFC μ a x_u W_u E_u Wt =
      oversampledMobilitySqrt W_u E_u Wt (CFC.sqrt (grandRPYMatrix μ a x_u)) := by rfl

/-- Exact square-root factorization identity for `oversampledMobilitySqrtCFC` for `0 < μ`,
`0 < a`, and symmetric `W_u`, `Wt`. -/
theorem oversampledMobilitySqrtCFC_mul_transpose {m ι : Type*} [Fintype m] [DecidableEq m]
    [Fintype ι] [DecidableEq ι] {μ a : ℝ} (hμ : 0 < μ) (ha : 0 < a)
    (x_u : ι → EuclideanSpace ℝ (Fin 3)) {W_u : Matrix (ι × Fin 3) (ι × Fin 3) ℝ}
    (hWu : W_u.IsSymm) (E_u : Matrix (ι × Fin 3) m ℝ) {Wt : Matrix m m ℝ} (hWt : Wt.IsSymm) :
    oversampledMobilitySqrtCFC μ a x_u W_u E_u Wt *
        (oversampledMobilitySqrtCFC μ a x_u W_u E_u Wt)ᵀ =
      oversampledMobility μ a x_u W_u E_u Wt :=
  oversampledMobilitySqrt_mul_transpose μ a x_u hWu E_u hWt
    (posSemidef_grandRPYMatrix hμ ha x_u).sqrt_mul_transpose_sqrt

private lemma diagonal_mulVec_injective {α : Type*} [Fintype α] [DecidableEq α] {d : α → ℝ}
    (hd : ∀ p, d p ≠ 0) : Function.Injective (Matrix.diagonal d).mulVec := fun u v huv ↦ by
  ext p
  have hp := congrFun huv p
  simp only [mulVec_diagonal] at hp
  exact mul_left_cancel₀ (hd p) hp

/-- Strict positive-definiteness of the single-fiber oversampled reference mobility on
`NodeIdx Nx` using `upsampleMatrix3D`, positive upsampled weights `w_u`, and `l2Weights3D`. -/
theorem posDef_oversampledMobility_singleFiber {Nx Nu NL2 : ℕ} {μ a : ℝ} (hμ : 0 < μ)
    (ha : 0 < a) (hNu : Nx ≤ Nu) (hNL2 : Nx ≤ NL2) {nodesIn : Fin Nx → ℝ}
    {nodesOut : Fin Nu → ℝ} {nodesL2 : Fin NL2 → ℝ} (hinjIn : Function.Injective nodesIn)
    (hinjOut : Function.Injective nodesOut) (hinjL2 : Function.Injective nodesL2)
    {w_u : Fin Nu → ℝ} (hwu : ∀ j, 0 < w_u j) {wL2 : Fin NL2 → ℝ} (hwL2 : ∀ j, 0 < wL2 j)
    {x_u : Fin Nu → EuclideanSpace ℝ (Fin 3)} (hx : Function.Injective x_u) :
    (oversampledMobility μ a x_u (Matrix.diagonal fun p : NodeIdx Nu ↦ w_u p.1)
      (upsampleMatrix3D nodesIn nodesOut) (l2Weights3D nodesIn nodesL2 wL2)).PosDef :=
  posDef_oversampledMobility hμ ha hx (diagonal_transpose _)
    (diagonal_mulVec_injective fun p ↦ (hwu p.1).ne')
    (upsampleMatrix3D_mulVec_injective hNu hinjIn hinjOut)
    (posDef_l2Weights3D hNL2 hinjIn hinjL2 hwL2)

/-- Fiberwise block-diagonal assembly of a family of single-fiber matrices
`B : Fin F → Matrix m k ℝ` into `Matrix (Fin F × m) (Fin F × k) ℝ`. -/
def multiFiberBlockMatrix {F : ℕ} {m k : Type*} (B : Fin F → Matrix m k ℝ) :
    Matrix (Fin F × m) (Fin F × k) ℝ :=
  Matrix.of fun (i, p) (j, q) ↦ if i = j then B i p q else 0

/-- Definitional unfolding of `multiFiberBlockMatrix`. -/
theorem multiFiberBlockMatrix_def {F : ℕ} {m k : Type*} (B : Fin F → Matrix m k ℝ) :
    multiFiberBlockMatrix B = Matrix.of fun (i, p) (j, q) ↦ if i = j then B i p q else 0 := by
  rfl

/-- Entrywise evaluation of `multiFiberBlockMatrix`. -/
@[simp, grind =] theorem multiFiberBlockMatrix_apply {F : ℕ} {m k : Type*}
    (B : Fin F → Matrix m k ℝ) (i : Fin F) (p : m) (j : Fin F) (q : k) :
    multiFiberBlockMatrix B (i, p) (j, q) = if i = j then B i p q else 0 := by rfl

/-- Action of `multiFiberBlockMatrix B` on a multi-fiber vector `v`. -/
@[simp] theorem multiFiberBlockMatrix_mulVec {F : ℕ} {m k : Type*} [Fintype k]
    (B : Fin F → Matrix m k ℝ) (v : Fin F × k → ℝ) (i : Fin F) (p : m) :
    (multiFiberBlockMatrix B *ᵥ v) (i, p) = (B i *ᵥ fun q ↦ v (i, q)) p := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, multiFiberBlockMatrix_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Symmetry of `multiFiberBlockMatrix B` when each fiber block `B i` is symmetric. -/
theorem isSymm_multiFiberBlockMatrix {F : ℕ} {m : Type*} {B : Fin F → Matrix m m ℝ}
    (hB : ∀ i, (B i).IsSymm) : (multiFiberBlockMatrix B).IsSymm := by
  ext ⟨i, p⟩ ⟨j, q⟩
  simp only [transpose_apply, multiFiberBlockMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp [(hB i).apply q p]
  · simp [hij, Ne.symm hij]

/-- Strict positive-definiteness of `multiFiberBlockMatrix B` when each fiber block `B i` is
strictly positive definite. -/
theorem posDef_multiFiberBlockMatrix {F : ℕ} {m : Type*} [Finite m] {B : Fin F → Matrix m m ℝ}
    (hB : ∀ i, (B i).PosDef) : (multiFiberBlockMatrix B).PosDef := by
  classical
  cases nonempty_fintype m
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_iff_isSymm.mpr
    (isSymm_multiFiberBlockMatrix fun i ↦ isHermitian_iff_isSymm.mp (hB i).isHermitian),
    fun v hv ↦ ?_⟩
  have hsum : star v ⬝ᵥ (multiFiberBlockMatrix B *ᵥ v) =
      ∑ i : Fin F, (fun p ↦ v (i, p)) ⬝ᵥ (B i *ᵥ fun p ↦ v (i, p)) := by
    simp only [star_trivial, dotProduct, Fintype.sum_prod_type, multiFiberBlockMatrix_mulVec]
  rw [hsum]
  obtain ⟨⟨i₀, p₀⟩, hp₀⟩ := Function.ne_iff.mp hv
  have hne : (fun p ↦ v (i₀, p)) ≠ 0 := fun h ↦ hp₀ (congrFun h p₀)
  exact Finset.sum_pos'
    (fun i _ ↦ by simpa only [star_trivial] using (hB i).posSemidef.dotProduct_mulVec_nonneg _)
    ⟨i₀, Finset.mem_univ i₀, by simpa only [star_trivial] using (hB i₀).dotProduct_mulVec_pos hne⟩

/-- Multi-fiber block-diagonal upsampling matrix mapping collocation vectors on
`Fin F × NodeIdx Nx` to upsampled blob vectors on `(Fin F × Fin Nu) × Fin 3`. -/
def multiFiberUpsampleMatrix {F Nx Nu : ℕ} (nodesIn : Fin F → Fin Nx → ℝ)
    (nodesOut : Fin F → Fin Nu → ℝ) :
    Matrix ((Fin F × Fin Nu) × Fin 3) (Fin F × NodeIdx Nx) ℝ :=
  Matrix.of fun ((i, p), a) (j, (q, b)) ↦
    if i = j then upsampleMatrix3D (nodesIn i) (nodesOut i) (p, a) (q, b) else 0

/-- Definitional unfolding of `multiFiberUpsampleMatrix`. -/
theorem multiFiberUpsampleMatrix_def {F Nx Nu : ℕ} (nodesIn : Fin F → Fin Nx → ℝ)
    (nodesOut : Fin F → Fin Nu → ℝ) :
    multiFiberUpsampleMatrix nodesIn nodesOut =
      Matrix.of fun ((i, p), a) (j, (q, b)) ↦
        if i = j then upsampleMatrix3D (nodesIn i) (nodesOut i) (p, a) (q, b) else 0 := by rfl

/-- Fiberwise action of `multiFiberUpsampleMatrix`. -/
@[simp] theorem multiFiberUpsampleMatrix_mulVec {F Nx Nu : ℕ} (nodesIn : Fin F → Fin Nx → ℝ)
    (nodesOut : Fin F → Fin Nu → ℝ) (v : Fin F × NodeIdx Nx → ℝ) (i : Fin F) (p : Fin Nu)
    (a : Fin 3) :
    (multiFiberUpsampleMatrix nodesIn nodesOut *ᵥ v) ((i, p), a) =
      (upsampleMatrix3D (nodesIn i) (nodesOut i) *ᵥ fun qb ↦ v (i, qb)) (p, a) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, multiFiberUpsampleMatrix_def,
    Matrix.of_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Injectivity of `multiFiberUpsampleMatrix.mulVec` whenever `Nx ≤ Nu` and each fiber has
distinct input and output nodes. -/
theorem multiFiberUpsampleMatrix_mulVec_injective {F Nx Nu : ℕ} (hN : Nx ≤ Nu)
    {nodesIn : Fin F → Fin Nx → ℝ} {nodesOut : Fin F → Fin Nu → ℝ}
    (hinjIn : ∀ i, Function.Injective (nodesIn i))
    (hinjOut : ∀ i, Function.Injective (nodesOut i)) :
    Function.Injective (multiFiberUpsampleMatrix nodesIn nodesOut).mulVec := by
  intro v₁ v₂ hv
  ext ⟨i, q, b⟩
  have hi : upsampleMatrix3D (nodesIn i) (nodesOut i) *ᵥ (fun qb ↦ v₁ (i, qb)) =
      upsampleMatrix3D (nodesIn i) (nodesOut i) *ᵥ (fun qb ↦ v₂ (i, qb)) := by
    ext ⟨p, a⟩
    simpa only [multiFiberUpsampleMatrix_mulVec] using congrFun hv ((i, p), a)
  exact congrFun (upsampleMatrix3D_mulVec_injective hN (hinjIn i) (hinjOut i) hi) (q, b)

/-- Diagonal upsampled quadrature weights matrix on `(Fin F × Fin Nu) × Fin 3`. -/
def multiFiberUpsampleWeights {F Nu : ℕ} (w_u : Fin F → Fin Nu → ℝ) :
    Matrix ((Fin F × Fin Nu) × Fin 3) ((Fin F × Fin Nu) × Fin 3) ℝ :=
  Matrix.diagonal fun ((i, p), _) ↦ w_u i p

/-- Definitional unfolding of `multiFiberUpsampleWeights`. -/
theorem multiFiberUpsampleWeights_def {F Nu : ℕ} (w_u : Fin F → Fin Nu → ℝ) :
    multiFiberUpsampleWeights w_u = Matrix.diagonal fun ((i, p), _) ↦ w_u i p := by rfl

/-- Multi-fiber block-diagonal discrete $L^2$ inner-product weights matrix on
`Fin F × NodeIdx Nx`. -/
def multiFiberL2Weights {F Nx NL2 : ℕ} (nodesIn : Fin F → Fin Nx → ℝ)
    (nodesL2 : Fin F → Fin NL2 → ℝ) (wL2 : Fin F → Fin NL2 → ℝ) :
    Matrix (Fin F × NodeIdx Nx) (Fin F × NodeIdx Nx) ℝ :=
  multiFiberBlockMatrix fun i ↦ l2Weights3D (nodesIn i) (nodesL2 i) (wL2 i)

/-- Definitional unfolding of `multiFiberL2Weights`. -/
theorem multiFiberL2Weights_def {F Nx NL2 : ℕ} (nodesIn : Fin F → Fin Nx → ℝ)
    (nodesL2 : Fin F → Fin NL2 → ℝ) (wL2 : Fin F → Fin NL2 → ℝ) :
    multiFiberL2Weights nodesIn nodesL2 wL2 =
      multiFiberBlockMatrix fun i ↦ l2Weights3D (nodesIn i) (nodesL2 i) (wL2 i) := by rfl

/-- Strict positive-definiteness of `multiFiberL2Weights`. -/
theorem posDef_multiFiberL2Weights {F Nx NL2 : ℕ} (hNL2 : Nx ≤ NL2)
    {nodesIn : Fin F → Fin Nx → ℝ} {nodesL2 : Fin F → Fin NL2 → ℝ}
    (hinjIn : ∀ i, Function.Injective (nodesIn i))
    (hinjL2 : ∀ i, Function.Injective (nodesL2 i)) {wL2 : Fin F → Fin NL2 → ℝ}
    (hwL2 : ∀ i j, 0 < wL2 i j) :
    (multiFiberL2Weights nodesIn nodesL2 wL2).PosDef :=
  posDef_multiFiberBlockMatrix fun i ↦ posDef_l2Weights3D hNL2 (hinjIn i) (hinjL2 i) (hwL2 i)

/-- Multi-fiber oversampled reference mobility matrix on `Fin F × NodeIdx Nx`, coupling all
`Fin F × Fin Nu` upsampled blobs via `grandRPYMatrix`. -/
def multiFiberOversampledMobility {F Nx Nu NL2 : ℕ} (μ a : ℝ)
    (x_u : Fin F × Fin Nu → EuclideanSpace ℝ (Fin 3))
    (nodesIn : Fin F → Fin Nx → ℝ) (nodesOut : Fin F → Fin Nu → ℝ)
    (w_u : Fin F → Fin Nu → ℝ) (nodesL2 : Fin F → Fin NL2 → ℝ)
    (wL2 : Fin F → Fin NL2 → ℝ) :
    Matrix (Fin F × NodeIdx Nx) (Fin F × NodeIdx Nx) ℝ :=
  oversampledMobility μ a x_u (multiFiberUpsampleWeights w_u)
    (multiFiberUpsampleMatrix nodesIn nodesOut)
    (multiFiberL2Weights nodesIn nodesL2 wL2)

/-- Definitional unfolding of `multiFiberOversampledMobility`. -/
theorem multiFiberOversampledMobility_def {F Nx Nu NL2 : ℕ} (μ a : ℝ)
    (x_u : Fin F × Fin Nu → EuclideanSpace ℝ (Fin 3))
    (nodesIn : Fin F → Fin Nx → ℝ) (nodesOut : Fin F → Fin Nu → ℝ)
    (w_u : Fin F → Fin Nu → ℝ) (nodesL2 : Fin F → Fin NL2 → ℝ)
    (wL2 : Fin F → Fin NL2 → ℝ) :
    multiFiberOversampledMobility μ a x_u nodesIn nodesOut w_u nodesL2 wL2 =
      oversampledMobility μ a x_u (multiFiberUpsampleWeights w_u)
        (multiFiberUpsampleMatrix nodesIn nodesOut)
        (multiFiberL2Weights nodesIn nodesL2 wL2) := by rfl

/-- Strict positive-definiteness of `multiFiberOversampledMobility` across a suspension of `F`
fibers with pairwise-distinct upsampled blobs, `Nx ≤ Nu`, `Nx ≤ NL2`, and positive weights. -/
theorem posDef_multiFiberOversampledMobility {F Nx Nu NL2 : ℕ} {μ a : ℝ} (hμ : 0 < μ)
    (ha : 0 < a) (hNu : Nx ≤ Nu) (hNL2 : Nx ≤ NL2)
    {x_u : Fin F × Fin Nu → EuclideanSpace ℝ (Fin 3)} (hx : Function.Injective x_u)
    {nodesIn : Fin F → Fin Nx → ℝ} {nodesOut : Fin F → Fin Nu → ℝ}
    {nodesL2 : Fin F → Fin NL2 → ℝ} (hinjIn : ∀ i, Function.Injective (nodesIn i))
    (hinjOut : ∀ i, Function.Injective (nodesOut i))
    (hinjL2 : ∀ i, Function.Injective (nodesL2 i)) {w_u : Fin F → Fin Nu → ℝ}
    (hwu : ∀ i j, 0 < w_u i j) {wL2 : Fin F → Fin NL2 → ℝ} (hwL2 : ∀ i j, 0 < wL2 i j) :
    (multiFiberOversampledMobility μ a x_u nodesIn nodesOut w_u nodesL2 wL2).PosDef :=
  posDef_oversampledMobility hμ ha hx (diagonal_transpose _)
    (diagonal_mulVec_injective fun p ↦ (hwu p.1.1 p.1.2).ne')
    (multiFiberUpsampleMatrix_mulVec_injective hNu hinjIn hinjOut)
    (posDef_multiFiberL2Weights hNL2 hinjIn hinjL2 hwL2)

end OversampledMobility

/-! ### 3. Symmetrized Eigenvalue-Truncated Special Quadrature Mobility -/

section SpecialQuadratureMobility

/-- Symmetric part of a real square matrix: $\mathrm{sym}(A) = \frac{1}{2}(A + A^T)$. -/
def symmetrizeMatrix {n : Type*} (A : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (A + Aᵀ)

/-- Definitional unfolding of `symmetrizeMatrix`. -/
theorem symmetrizeMatrix_def {n : Type*} (A : Matrix n n ℝ) :
    symmetrizeMatrix A = (1 / 2 : ℝ) • (A + Aᵀ) := by rfl

/-- `symmetrizeMatrix A` is unconditionally symmetric. -/
theorem isSymm_symmetrizeMatrix {n : Type*} (A : Matrix n n ℝ) :
    (symmetrizeMatrix A).IsSymm := by
  rw [Matrix.IsSymm, symmetrizeMatrix_def, transpose_smul, transpose_add, transpose_transpose,
    add_comm]

/-- `symmetrizeMatrix A` is unconditionally Hermitian. -/
theorem isHermitian_symmetrizeMatrix {n : Type*} (A : Matrix n n ℝ) :
    (symmetrizeMatrix A).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_symmetrizeMatrix A)

/-- `symmetrizeMatrix` acts as the identity on already-symmetric matrices. -/
theorem symmetrizeMatrix_eq_self {n : Type*} {A : Matrix n n ℝ} (hA : A.IsSymm) :
    symmetrizeMatrix A = A := by
  ext i j
  simp only [symmetrizeMatrix_def, Matrix.smul_apply, Matrix.add_apply, hA.eq, smul_eq_mul]
  ring

/-- For symmetric `Wt`, `symmetrizeMatrix (M * Wt⁻¹)` equals
$\frac{1}{2}(\mathbf{M}\widetilde{\mathbf{W}}^{-1} + \widetilde{\mathbf{W}}^{-1}\mathbf{M}^T)$
as written in Eq. `eq:Msqs` (Section 3.3). -/
theorem symmetrizeMatrix_mul_inv_eq {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) {Wt : Matrix n n ℝ} (hWt : Wt.IsSymm) :
    symmetrizeMatrix (M * Wt⁻¹) = (1 / 2 : ℝ) • (M * Wt⁻¹ + Wt⁻¹ * Mᵀ) := by
  rw [symmetrizeMatrix_def, transpose_mul, Matrix.transpose_nonsing_inv, hWt.eq]

/-- Spectral eigenvalue-floor truncation $[A]_{\lambda^*}$ of a symmetric matrix `A`, replacing
every eigenvalue $\lambda_i$ with $\max(\lambda^*, \lambda_i)$ (and `0` if `A` is not
Hermitian). -/
def truncateEigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    (lamStar : ℝ) (A : Matrix n n ℝ) : Matrix n n ℝ :=
  if hA : A.IsHermitian then
    Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hA.eigenvectorUnitary
      (Matrix.diagonal fun i ↦ max lamStar (hA.eigenvalues i))
  else 0

/-- Definitional unfolding of `truncateEigenvalues`. -/
theorem truncateEigenvalues_def {n : Type*} [Fintype n] [DecidableEq n]
    (lamStar : ℝ) (A : Matrix n n ℝ) :
    truncateEigenvalues lamStar A =
      if hA : A.IsHermitian then
        Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hA.eigenvectorUnitary
          (Matrix.diagonal fun i ↦ max lamStar (hA.eigenvalues i))
      else 0 := by rfl

/-- Explicit orthogonal-conjugation formula for `truncateEigenvalues` on a Hermitian matrix. -/
theorem truncateEigenvalues_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    (lamStar : ℝ) {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    truncateEigenvalues lamStar A =
      (hA.eigenvectorUnitary : Matrix n n ℝ) *
        Matrix.diagonal (fun i ↦ max lamStar (hA.eigenvalues i)) *
        (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  simp only [truncateEigenvalues_def, hA, ↓reduceDIte, Unitary.conjStarAlgAut_apply,
    star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

/-- Equivalence between `truncateEigenvalues` and Mathlib's continuous functional calculus
`cfc (fun t ↦ max lamStar t) A` for Hermitian `A`. -/
theorem truncateEigenvalues_eq_cfc {n : Type*} [Fintype n] [DecidableEq n]
    (lamStar : ℝ) {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    truncateEigenvalues lamStar A = cfc (fun t : ℝ ↦ max lamStar t) A := by
  simp only [truncateEigenvalues_def, hA, ↓reduceDIte]
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc]
  rfl

/-- `truncateEigenvalues lamStar A` is unconditionally symmetric. -/
theorem isSymm_truncateEigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    (lamStar : ℝ) (A : Matrix n n ℝ) : (truncateEigenvalues lamStar A).IsSymm := by
  by_cases hA : A.IsHermitian
  · rw [Matrix.IsSymm, truncateEigenvalues_of_isHermitian lamStar hA, transpose_mul, transpose_mul,
      transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  · simp only [truncateEigenvalues_def, hA, ↓reduceDIte]; exact Matrix.isSymm_zero

/-- Strict positive-definiteness of `truncateEigenvalues lamStar A` whenever `0 < lamStar` and
`A` is Hermitian. -/
theorem posDef_truncateEigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {lamStar : ℝ} (hlam : 0 < lamStar) {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (truncateEigenvalues lamStar A).PosDef := by
  simp only [truncateEigenvalues_def, hA, ↓reduceDIte, Unitary.conjStarAlgAut_apply]
  exact Unitary.isUnit_coe.posDef_star_right_conjugate_iff.mpr
    (Matrix.PosDef.diagonal fun i ↦ lt_of_lt_of_le hlam (le_max_left _ _))

/-- Spectral Rayleigh-quotient lower bound:
$\lambda^* (\mathbf{v} \cdot \mathbf{v}) \le \mathbf{v} \cdot ([A]_{\lambda^*}\mathbf{v})$
for every Hermitian matrix `A` and vector `v`. -/
theorem truncateEigenvalues_ge_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    (lamStar : ℝ) {A : Matrix n n ℝ} (hA : A.IsHermitian) (v : n → ℝ) :
    lamStar * (v ⬝ᵥ v) ≤ v ⬝ᵥ (truncateEigenvalues lamStar A *ᵥ v) := by
  have hdiff : truncateEigenvalues lamStar A - lamStar • (1 : Matrix n n ℝ) =
      Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hA.eigenvectorUnitary
        (Matrix.diagonal fun i ↦ max lamStar (hA.eigenvalues i) - lamStar) := by
    have hsmul : lamStar • (1 : Matrix n n ℝ) =
        Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hA.eigenvectorUnitary
          (Matrix.diagonal fun _ : n ↦ lamStar) := by
      rw [← smul_one_eq_diagonal, map_smul, map_one]
    simp only [truncateEigenvalues_def, hA, ↓reduceDIte]
    rw [hsmul, ← map_sub]
    congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
  have hpsd : (truncateEigenvalues lamStar A - lamStar • (1 : Matrix n n ℝ)).PosSemidef := by
    rw [hdiff, Unitary.conjStarAlgAut_apply]
    exact Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff.mpr
      (Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (le_max_left _ _))
  have hq : 0 ≤ v ⬝ᵥ ((truncateEigenvalues lamStar A - lamStar • (1 : Matrix n n ℝ)) *ᵥ v) := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg v
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at hq
  linarith

/-- Eigenvalue truncation dominates `A` in the Loewner order: `([A]_{λ*} - A).PosSemidef`. -/
theorem posSemidef_truncateEigenvalues_sub {n : Type*} [Fintype n] [DecidableEq n]
    (lamStar : ℝ) {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (truncateEigenvalues lamStar A - A).PosSemidef := by
  have hdiff : truncateEigenvalues lamStar A - A =
      Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hA.eigenvectorUnitary
        (Matrix.diagonal fun i ↦ max lamStar (hA.eigenvalues i) - hA.eigenvalues i) := by
    have h1 : truncateEigenvalues lamStar A =
        Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hA.eigenvectorUnitary
          (Matrix.diagonal fun i ↦ max lamStar (hA.eigenvalues i)) := by
      simp only [truncateEigenvalues_def, hA, ↓reduceDIte]
    have h2 : A = Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hA.eigenvectorUnitary
        (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) := hA.spectral_theorem
    calc truncateEigenvalues lamStar A - A
        = Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hA.eigenvectorUnitary
            (Matrix.diagonal fun i ↦ max lamStar (hA.eigenvalues i)) -
          Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hA.eigenvectorUnitary
            (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) :=
          congrArg₂ (· - ·) h1 h2
      _ = _ := by
          rw [← map_sub]
          congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiff, Unitary.conjStarAlgAut_apply]
  exact Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff.mpr
    (Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (le_max_right _ _))

/-- If every eigenvalue of a Hermitian matrix `A` is at least `lamStar`, then
`truncateEigenvalues lamStar A = A`. -/
theorem truncateEigenvalues_eq_self_of_le_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {lamStar : ℝ} {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (hle : ∀ i, lamStar ≤ hA.eigenvalues i) :
    truncateEigenvalues lamStar A = A := by
  simp only [truncateEigenvalues_def, hA, ↓reduceDIte]
  have hdiag : (fun i ↦ max lamStar (hA.eigenvalues i)) = RCLike.ofReal ∘ hA.eigenvalues := by
    ext i; exact max_eq_right (hle i)
  rw [hdiag, ← hA.spectral_theorem]

/-- Symmetrized, eigenvalue-truncated special quadrature self-mobility matrix (Eq. `eq:Msqs`,
Section 3.3):
$$\widetilde{\mathbf{M}}_{\mathrm{SQS}} =
\left[\frac{1}{2}\left(\mathbf{M}\widetilde{\mathbf{W}}^{-1} +
\left(\mathbf{M}\widetilde{\mathbf{W}}^{-1}\right)^T\right)\right]_{\lambda^*}.$$ -/
def sqsMobility {n : Type*} [Fintype n] [DecidableEq n]
    (lamStar : ℝ) (M Wt : Matrix n n ℝ) : Matrix n n ℝ :=
  truncateEigenvalues lamStar (symmetrizeMatrix (M * Wt⁻¹))

/-- Definitional unfolding of `sqsMobility`. -/
theorem sqsMobility_def {n : Type*} [Fintype n] [DecidableEq n]
    (lamStar : ℝ) (M Wt : Matrix n n ℝ) :
    sqsMobility lamStar M Wt = truncateEigenvalues lamStar (symmetrizeMatrix (M * Wt⁻¹)) := by
  rfl

/-- `sqsMobility` is unconditionally symmetric. -/
theorem isSymm_sqsMobility {n : Type*} [Fintype n] [DecidableEq n]
    (lamStar : ℝ) (M Wt : Matrix n n ℝ) : (sqsMobility lamStar M Wt).IsSymm :=
  isSymm_truncateEigenvalues lamStar _

/-- `sqsMobility` is unconditionally strictly positive definite for `0 < lamStar`, with no
symmetry or definiteness hypothesis on the raw special quadrature operator `M`. -/
theorem posDef_sqsMobility {n : Type*} [Fintype n] [DecidableEq n]
    {lamStar : ℝ} (hlam : 0 < lamStar) (M Wt : Matrix n n ℝ) :
    (sqsMobility lamStar M Wt).PosDef :=
  posDef_truncateEigenvalues hlam (isHermitian_symmetrizeMatrix _)

/-- Spectral Rayleigh-quotient lower bound for `sqsMobility`. -/
theorem sqsMobility_ge_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    (lamStar : ℝ) (M Wt : Matrix n n ℝ) (v : n → ℝ) :
    lamStar * (v ⬝ᵥ v) ≤ v ⬝ᵥ (sqsMobility lamStar M Wt *ᵥ v) :=
  truncateEigenvalues_ge_smul_one lamStar (isHermitian_symmetrizeMatrix _) v

end SpecialQuadratureMobility

/-! ### 4. Mobility Splitting, Noise Covariance, Fat-Corrected Nonlocal Mobility,
and Well-Separated Doublet Error Bounds -/

section MobilitySplitting

/-- Fiberwise block-diagonal projection $\mathrm{BDiag}\{A\}$ on `Fin F × m`, retaining only
diagonal fiber blocks (`i = j`). -/
def fiberBlockDiag {F : ℕ} {m : Type*} (A : Matrix (Fin F × m) (Fin F × m) ℝ) :
    Matrix (Fin F × m) (Fin F × m) ℝ :=
  Matrix.of fun (i, p) (j, q) ↦ if i = j then A (i, p) (j, q) else 0

/-- Definitional unfolding of `fiberBlockDiag`. -/
theorem fiberBlockDiag_def {F : ℕ} {m : Type*} (A : Matrix (Fin F × m) (Fin F × m) ℝ) :
    fiberBlockDiag A = Matrix.of fun (i, p) (j, q) ↦ if i = j then A (i, p) (j, q) else 0 := by
  rfl

/-- Entrywise evaluation of `fiberBlockDiag`. -/
@[simp, grind =] theorem fiberBlockDiag_apply {F : ℕ} {m : Type*}
    (A : Matrix (Fin F × m) (Fin F × m) ℝ) (i : Fin F) (p : m) (j : Fin F) (q : m) :
    fiberBlockDiag A (i, p) (j, q) = if i = j then A (i, p) (j, q) else 0 := by rfl

/-- Additivity of `fiberBlockDiag`. -/
theorem fiberBlockDiag_add {F : ℕ} {m : Type*} (A B : Matrix (Fin F × m) (Fin F × m) ℝ) :
    fiberBlockDiag (A + B) = fiberBlockDiag A + fiberBlockDiag B := by
  ext ⟨i, p⟩ ⟨j, q⟩; by_cases hij : i = j <;> simp [hij]

/-- Subtractivity of `fiberBlockDiag`. -/
theorem fiberBlockDiag_sub {F : ℕ} {m : Type*} (A B : Matrix (Fin F × m) (Fin F × m) ℝ) :
    fiberBlockDiag (A - B) = fiberBlockDiag A - fiberBlockDiag B := by
  ext ⟨i, p⟩ ⟨j, q⟩; by_cases hij : i = j <;> simp [hij]

/-- Idempotence of `fiberBlockDiag`. -/
@[simp] theorem fiberBlockDiag_idem {F : ℕ} {m : Type*}
    (A : Matrix (Fin F × m) (Fin F × m) ℝ) :
    fiberBlockDiag (fiberBlockDiag A) = fiberBlockDiag A := by
  ext ⟨i, p⟩ ⟨j, q⟩; by_cases hij : i = j <;> simp [hij]

/-- For a single fiber (`F = 1`), `fiberBlockDiag` is the identity map. -/
@[simp] theorem fiberBlockDiag_fin_one {m : Type*}
    (A : Matrix (Fin 1 × m) (Fin 1 × m) ℝ) : fiberBlockDiag A = A := by
  ext ⟨i, p⟩ ⟨j, q⟩
  have hij : i = j := Subsingleton.elim i j
  simp [hij]

/-- `fiberBlockDiag` preserves symmetry. -/
theorem isSymm_fiberBlockDiag {F : ℕ} {m : Type*} {A : Matrix (Fin F × m) (Fin F × m) ℝ}
    (hA : A.IsSymm) : (fiberBlockDiag A).IsSymm := by
  ext ⟨i, p⟩ ⟨j, q⟩
  simp only [transpose_apply, fiberBlockDiag_apply]
  by_cases hij : i = j
  · subst hij; simp [hA.apply (i, q) (i, p)]
  · simp [hij, Ne.symm hij]

private lemma dotProduct_fiberBlockDiag_mulVec {F : ℕ} {m : Type*} [Fintype m]
    (A : Matrix (Fin F × m) (Fin F × m) ℝ) (v : Fin F × m → ℝ) :
    v ⬝ᵥ (fiberBlockDiag A *ᵥ v) =
      ∑ i : Fin F, (fun (j, q) ↦ if j = i then v (j, q) else 0) ⬝ᵥ
        (A *ᵥ fun (j, q) ↦ if j = i then v (j, q) else 0) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, fiberBlockDiag_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  symm
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp_rw [eq_comm (a := i)]
    simp only [↓reduceIte, mul_ite, mul_zero, ite_mul, zero_mul]
  · intro x _ hxi; simp [hxi]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- `fiberBlockDiag` preserves positive-semidefiniteness. -/
theorem posSemidef_fiberBlockDiag {F : ℕ} {m : Type*} [Finite m]
    {A : Matrix (Fin F × m) (Fin F × m) ℝ} (hA : A.PosSemidef) :
    (fiberBlockDiag A).PosSemidef := by
  classical
  cases nonempty_fintype m
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_iff_isSymm.mpr
    (isSymm_fiberBlockDiag (isHermitian_iff_isSymm.mp hA.isHermitian)), fun v ↦ ?_⟩
  simp only [star_trivial, dotProduct_fiberBlockDiag_mulVec]
  exact Finset.sum_nonneg fun i _ ↦ by
    simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg _

/-- `fiberBlockDiag` preserves strict positive-definiteness. -/
theorem posDef_fiberBlockDiag {F : ℕ} {m : Type*} [Finite m]
    {A : Matrix (Fin F × m) (Fin F × m) ℝ} (hA : A.PosDef) :
    (fiberBlockDiag A).PosDef := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_iff_isSymm.mpr
    (isSymm_fiberBlockDiag (isHermitian_iff_isSymm.mp hA.isHermitian)), fun v hv ↦ ?_⟩
  simp only [star_trivial, dotProduct_fiberBlockDiag_mulVec]
  obtain ⟨⟨i₀, p₀⟩, hp₀⟩ := Function.ne_iff.mp hv
  have hblk0 : (fun (j, q) ↦ if j = i₀ then v (j, q) else 0 : Fin F × m → ℝ) ≠ 0 :=
    fun h0 ↦ hp₀ <| by simpa using congrFun h0 (i₀, p₀)
  exact Finset.sum_pos'
    (fun i _ ↦ by simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨i₀, Finset.mem_univ i₀,
      by simpa only [star_trivial] using hA.dotProduct_mulVec_pos hblk0⟩

/-- Naive nonlocal mobility replacing the diagonal fiber blocks of `Mos` with `Msqs`
(Eq. `eq:MFirst`, Section 3.4):
$\widetilde{\mathbf{M}} = \widetilde{\mathbf{M}}_{\mathrm{os}} -
\mathrm{BDiag}\{\widetilde{\mathbf{M}}_{\mathrm{os}}\} +
\mathrm{BDiag}\{\widetilde{\mathbf{M}}_{\mathrm{SQS}}\}$. -/
def naiveSplitMobility {F : ℕ} {m : Type*}
    (Mos Msqs : Matrix (Fin F × m) (Fin F × m) ℝ) : Matrix (Fin F × m) (Fin F × m) ℝ :=
  Mos - fiberBlockDiag Mos + fiberBlockDiag Msqs

/-- Definitional unfolding of `naiveSplitMobility`. -/
theorem naiveSplitMobility_def {F : ℕ} {m : Type*}
    (Mos Msqs : Matrix (Fin F × m) (Fin F × m) ℝ) :
    naiveSplitMobility Mos Msqs = Mos - fiberBlockDiag Mos + fiberBlockDiag Msqs := by rfl

/-- Equivalent split form `naiveSplitMobility Mos Msqs = Mos + fiberBlockDiag (Msqs - Mos)`. -/
theorem naiveSplitMobility_eq_add_correction {F : ℕ} {m : Type*}
    (Mos Msqs : Matrix (Fin F × m) (Fin F × m) ℝ) :
    naiveSplitMobility Mos Msqs = Mos + fiberBlockDiag (Msqs - Mos) := by
  rw [naiveSplitMobility_def, fiberBlockDiag_sub]; abel

/-- Symmetry of `naiveSplitMobility` when `Mos` and `Msqs` are symmetric. -/
theorem isSymm_naiveSplitMobility {F : ℕ} {m : Type*}
    {Mos Msqs : Matrix (Fin F × m) (Fin F × m) ℝ} (hMos : Mos.IsSymm) (hMsqs : Msqs.IsSymm) :
    (naiveSplitMobility Mos Msqs).IsSymm := by
  rw [naiveSplitMobility_def]
  exact (hMos.sub (isSymm_fiberBlockDiag hMos)).add (isSymm_fiberBlockDiag hMsqs)

/-- **Single-blob sphere-limit Rayleigh quotient and failure of SPD for the naive splitting**
(Section 3.4, lines 485--486): for a single fiber (`F = 1`, arbitrary `0 < Nx`) discretized with
`Nu = 1` upsampled blob of weight `L`, a uniform force density vector `v = Wt *ᵥ e_x` yields the
exact Stokes sphere quadratic form $v^T \widetilde{\mathbf{M}}_{\mathrm{os}} v =
L^2 / (6 \pi a \mu)$. Whenever a filament self-mobility `Msqs` has strictly smaller quadratic
form on `v`, the naive correction `fiberBlockDiag Msqs - fiberBlockDiag Mos` has a strictly
negative Rayleigh quotient and is not positive semidefinite. -/
theorem naiveSplitCorrection_quadratic_neg_of_sphereLimit {Nx NL2 : ℕ} (hNx : 0 < Nx)
    {μ a L : ℝ} (ha : 0 < a) (hNL2 : Nx ≤ NL2)
    (x₀ : EuclideanSpace ℝ (Fin 3)) {nodesIn : Fin Nx → ℝ} (hinjIn : Function.Injective nodesIn)
    (sOut : ℝ) {nodesL2 : Fin NL2 → ℝ} (hinjL2 : Function.Injective nodesL2)
    {wL2 : Fin NL2 → ℝ} (hwL2 : ∀ j, 0 < wL2 j)
    (Msqs : Matrix (Fin 1 × NodeIdx Nx) (Fin 1 × NodeIdx Nx) ℝ)
    (hsmall :
      let Wt := multiFiberL2Weights (fun _ : Fin 1 ↦ nodesIn) (fun _ ↦ nodesL2) (fun _ ↦ wL2)
      let v : Fin 1 × NodeIdx Nx → ℝ := Wt *ᵥ fun (_, (_, c)) ↦ if c = 0 then 1 else 0
      v ⬝ᵥ (Msqs *ᵥ v) < L ^ 2 / (6 * Real.pi * a * μ)) :
    let Mos := multiFiberOversampledMobility μ a (fun _ : Fin 1 × Fin 1 ↦ x₀)
      (fun _ ↦ nodesIn) (fun _ _ ↦ sOut) (fun _ _ ↦ L) (fun _ ↦ nodesL2) (fun _ ↦ wL2)
    let Wt := multiFiberL2Weights (fun _ : Fin 1 ↦ nodesIn) (fun _ ↦ nodesL2) (fun _ ↦ wL2)
    let v : Fin 1 × NodeIdx Nx → ℝ := Wt *ᵥ fun (_, (_, c)) ↦ if c = 0 then 1 else 0
    v ⬝ᵥ ((fiberBlockDiag Msqs - fiberBlockDiag Mos) *ᵥ v) < 0 ∧
      ¬ (fiberBlockDiag Msqs - fiberBlockDiag Mos).PosSemidef := by
  intro Mos Wt v
  have hWt_pos : Wt.PosDef :=
    posDef_multiFiberL2Weights hNL2 (fun _ ↦ hinjIn) (fun _ ↦ hinjL2) (fun _ ↦ hwL2)
  have hWt_symm : Wt.IsSymm := isHermitian_iff_isSymm.mp hWt_pos.isHermitian
  have hWt_det : IsUnit Wt.det := (isUnit_iff_isUnit_det Wt).mp hWt_pos.isUnit
  let eX : Fin 1 × NodeIdx Nx → ℝ := fun (_, (_, c)) ↦ if c = 0 then 1 else 0
  have hWtInv_v : Wt⁻¹ *ᵥ v = eX := by
    change Wt⁻¹ *ᵥ (Wt *ᵥ eX) = eX
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul Wt hWt_det, one_mulVec]
  let A : Matrix ((Fin 1 × Fin 1) × Fin 3) (Fin 1 × NodeIdx Nx) ℝ :=
    multiFiberUpsampleWeights (fun _ _ ↦ L) *
      multiFiberUpsampleMatrix (fun _ ↦ nodesIn) (fun _ _ ↦ sOut) * Wt⁻¹
  have hAv : A *ᵥ v = fun (_, c) ↦ if c = 0 then L else 0 := by
    ext ⟨⟨i, p⟩, c⟩
    have h1 : (A *ᵥ v) ((i, p), c) =
        L * (multiFiberUpsampleMatrix (fun _ ↦ nodesIn) (fun _ _ ↦ sOut) *ᵥ eX) ((i, p), c) := by
      simp only [A, Matrix.mul_assoc, ← mulVec_mulVec, hWtInv_v, multiFiberUpsampleWeights_def,
        mulVec_diagonal]
    rw [h1, multiFiberUpsampleMatrix_mulVec, upsampleMatrix3D_mulVec]
    by_cases hc : c = 0
    · subst hc
      have hconst : (fun m : Fin Nx ↦ eX (i, (m, 0))) = Function.const (Fin Nx) 1 := by
        ext m; simp [eX]
      rw [hconst, upsampleMatrix1D_mulVec_const hNx hinjIn _ 1]; simp
    · have hzero : (fun m : Fin Nx ↦ eX (i, (m, c))) = 0 := by ext m; simp [eX, hc]
      rw [hzero, mulVec_zero]; simp [hc]
  have hMos_v : v ⬝ᵥ (Mos *ᵥ v) = L ^ 2 / (6 * Real.pi * a * μ) := by
    have hconj := oversampledMobility_eq_conj μ a (fun _ : Fin 1 × Fin 1 ↦ x₀)
      (W_u := multiFiberUpsampleWeights (fun _ _ ↦ L)) (diagonal_transpose _)
      (multiFiberUpsampleMatrix (fun _ ↦ nodesIn) (fun _ _ ↦ sOut)) hWt_symm
    change v ⬝ᵥ (oversampledMobility μ a _ _ _ Wt *ᵥ v) = _
    rw [hconj, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose]
    change (A *ᵥ v) ⬝ᵥ (grandRPYMatrix μ a (fun _ : Fin 1 × Fin 1 ↦ x₀) *ᵥ (A *ᵥ v)) = _
    rw [hAv]
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, grandRPYMatrix_apply,
      rpyTensor_self μ ha x₀, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Fin.sum_univ_three, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp; ring
  have hneg : v ⬝ᵥ ((fiberBlockDiag Msqs - fiberBlockDiag Mos) *ᵥ v) < 0 := by
    rw [fiberBlockDiag_fin_one, fiberBlockDiag_fin_one, sub_mulVec, dotProduct_sub, hMos_v]
    linarith
  refine ⟨hneg, fun hpsd ↦ not_lt_of_ge ?_ hneg⟩
  simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg v

/-- **Concrete sharpness witness for Section 3.4**: for any `0 < μ`, `0 < a`, and eigenvalue
threshold `0 < lamStar < 1 / (6 * π * a * μ)`, there exist genuinely SPD `Mos` (Eq. `eq:Mref`
with `Nu = 1`) and `Msqs` (Eq. `eq:Msqs`) on a single fiber (`F = 1, Nx = 1`) such that the
naive splitting correction `fiberBlockDiag Msqs - fiberBlockDiag Mos` has a strictly negative
Rayleigh quotient and is not positive semidefinite. -/
theorem exists_naiveSplitCorrection_not_posSemidef (μ a lamStar : ℝ) (hμ : 0 < μ) (ha : 0 < a)
    (hlam : 0 < lamStar) (hlt : lamStar < 1 / (6 * Real.pi * a * μ)) :
    ∃ (Mos Msqs : Matrix (Fin 1 × NodeIdx 1) (Fin 1 × NodeIdx 1) ℝ),
      Mos.PosDef ∧ Msqs.PosDef ∧
      (∃ v, v ⬝ᵥ ((fiberBlockDiag Msqs - fiberBlockDiag Mos) *ᵥ v) < 0) ∧
      ¬ (fiberBlockDiag Msqs - fiberBlockDiag Mos).PosSemidef := by
  let x₀ : EuclideanSpace ℝ (Fin 3) := 0
  let Mos : Matrix (Fin 1 × NodeIdx 1) (Fin 1 × NodeIdx 1) ℝ :=
    multiFiberOversampledMobility (Nx := 1) (NL2 := 1) μ a (fun _ : Fin 1 × Fin 1 ↦ x₀)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 1)
  let Msqs : Matrix (Fin 1 × NodeIdx 1) (Fin 1 × NodeIdx 1) ℝ :=
    sqsMobility lamStar (lamStar • 1) 1
  have hMos_pos : Mos.PosDef :=
    posDef_multiFiberOversampledMobility hμ ha le_rfl le_rfl
      (Function.injective_of_subsingleton _)
      (fun _ ↦ Function.injective_of_subsingleton _)
      (fun _ ↦ Function.injective_of_subsingleton _)
      (fun _ ↦ Function.injective_of_subsingleton _)
      (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)
  have hMsqs_pos : Msqs.PosDef := posDef_sqsMobility hlam _ _
  have hMsqs_eq : Msqs = lamStar • (1 : Matrix (Fin 1 × NodeIdx 1) (Fin 1 × NodeIdx 1) ℝ) := by
    have hsym : symmetrizeMatrix ((lamStar • (1 : Matrix (Fin 1 × NodeIdx 1) _ ℝ)) * 1⁻¹) =
        lamStar • 1 := by
      rw [inv_one, Matrix.mul_one]
      exact symmetrizeMatrix_eq_self ((Matrix.isSymm_one).smul lamStar)
    have hH : (lamStar • (1 : Matrix (Fin 1 × NodeIdx 1) (Fin 1 × NodeIdx 1) ℝ)).IsHermitian :=
      isHermitian_iff_isSymm.mpr ((Matrix.isSymm_one).smul lamStar)
    have heig : ∀ i, lamStar ≤ hH.eigenvalues i := fun i ↦ by
      rw [hH.eigenvalues_eq i, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
        dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, real_inner_self_eq_norm_sq]
      simp [hH.eigenvectorBasis.orthonormal.1 i]
    have hMsqs_tr : Msqs = truncateEigenvalues lamStar (lamStar • 1) := by
      dsimp only [Msqs]; rw [sqsMobility_def, hsym]
    rw [hMsqs_tr]
    exact truncateEigenvalues_eq_self_of_le_eigenvalues hH heig
  let Wt := multiFiberL2Weights (NL2 := 1) (fun _ : Fin 1 ↦ fun _ : Fin 1 ↦ (0 : ℝ))
    (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (1 : ℝ))
  let v : Fin 1 × NodeIdx 1 → ℝ := Wt *ᵥ fun (_, (_, c)) ↦ if c = 0 then 1 else 0
  have hWt_one : Wt = 1 := by
    have h1 : upsampleMatrix1D (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (0 : ℝ)) = 1 :=
      upsampleMatrix1D_self (Function.injective_of_subsingleton _)
    have h2 : l2Weights1D (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1) = 1 := by
      rw [l2Weights1D_def, h1, transpose_one, Matrix.one_mul, Matrix.mul_one, diagonal_one]
    have h3 : l2Weights3D (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1) = 1 := by
      rw [l2Weights3D_def, h2, one_kronecker_one]
    ext ⟨i, p⟩ ⟨j, q⟩
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp [Wt, multiFiberL2Weights_def, h3, Matrix.one_apply]
  have hvv : v ⬝ᵥ v = 1 := by
    simp [v, hWt_one, dotProduct, Fintype.sum_prod_type]
  have hsmall : v ⬝ᵥ (Msqs *ᵥ v) < (1 : ℝ) ^ 2 / (6 * Real.pi * a * μ) := by
    rw [hMsqs_eq, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, hvv, mul_one, one_pow]
    exact hlt
  have hres := naiveSplitCorrection_quadratic_neg_of_sphereLimit Nat.zero_lt_one ha le_rfl x₀
    (Function.injective_of_subsingleton _) 0 (Function.injective_of_subsingleton _)
    (fun _ ↦ zero_lt_one) Msqs hsmall
  exact ⟨Mos, Msqs, hMos_pos, hMsqs_pos, ⟨v, hres.1⟩, hres.2⟩

/-- Fat-corrected nonlocal mobility (Eq. `eq:MNew`, Section 3.4):
$$\widetilde{\mathbf{M}} = \widetilde{\mathbf{M}}_{\mathrm{os}}^{(*)} -
\mathrm{BDiag}\{\widetilde{\mathbf{M}}_{\mathrm{SQS}}^{(*)}\} +
\mathrm{BDiag}\{\widetilde{\mathbf{M}}_{\mathrm{SQS}}\}.$$ -/
def fatCorrectedMobility {F : ℕ} {m : Type*}
    (MosStar MsqsStar Msqs : Matrix (Fin F × m) (Fin F × m) ℝ) :
    Matrix (Fin F × m) (Fin F × m) ℝ :=
  MosStar - fiberBlockDiag MsqsStar + fiberBlockDiag Msqs

/-- Definitional unfolding of `fatCorrectedMobility`. -/
theorem fatCorrectedMobility_def {F : ℕ} {m : Type*}
    (MosStar MsqsStar Msqs : Matrix (Fin F × m) (Fin F × m) ℝ) :
    fatCorrectedMobility MosStar MsqsStar Msqs =
      MosStar - fiberBlockDiag MsqsStar + fiberBlockDiag Msqs := by rfl

/-- Equivalent additive-splitting identity
`fatCorrectedMobility = MosStar + fiberBlockDiag (Msqs - MsqsStar)`. -/
theorem fatCorrectedMobility_eq_add_correction {F : ℕ} {m : Type*}
    (MosStar MsqsStar Msqs : Matrix (Fin F × m) (Fin F × m) ℝ) :
    fatCorrectedMobility MosStar MsqsStar Msqs = MosStar + fiberBlockDiag (Msqs - MsqsStar) := by
  rw [fatCorrectedMobility_def, fiberBlockDiag_sub]; abel

/-- Symmetry of `fatCorrectedMobility`. -/
theorem isSymm_fatCorrectedMobility {F : ℕ} {m : Type*}
    {MosStar MsqsStar Msqs : Matrix (Fin F × m) (Fin F × m) ℝ}
    (hMos : MosStar.IsSymm) (hStar : MsqsStar.IsSymm) (hSqs : Msqs.IsSymm) :
    (fatCorrectedMobility MosStar MsqsStar Msqs).IsSymm := by
  rw [fatCorrectedMobility_eq_add_correction]
  exact hMos.add (isSymm_fiberBlockDiag (hSqs.sub hStar))

/-- Strict positive-definiteness of `fatCorrectedMobility` whenever `MosStar.PosDef` and the
block-diagonal self correction `fiberBlockDiag Msqs - fiberBlockDiag MsqsStar` is positive
semidefinite. -/
theorem posDef_fatCorrectedMobility {F : ℕ} {m : Type*}
    {MosStar MsqsStar Msqs : Matrix (Fin F × m) (Fin F × m) ℝ}
    (hMos : MosStar.PosDef) (hcorr : (fiberBlockDiag Msqs - fiberBlockDiag MsqsStar).PosSemidef) :
    (fatCorrectedMobility MosStar MsqsStar Msqs).PosDef := by
  rw [fatCorrectedMobility_eq_add_correction, fiberBlockDiag_sub]
  exact hMos.add_posSemidef hcorr

/-- Eigenvalue-truncated safe fat-corrected mobility (Section 3.4, lines 511--512):
$$\widetilde{\mathbf{M}}_{\mathrm{safe}} = \widetilde{\mathbf{M}}_{\mathrm{os}}^{(*)} +
\mathrm{BDiag}\bigl\{[\widetilde{\mathbf{M}}_{\mathrm{SQS}} -
\widetilde{\mathbf{M}}_{\mathrm{SQS}}^{(*)}]_{\lambda^*}\bigr\}.$$ -/
def fatCorrectedSafeMobility {F : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (lamStar : ℝ) (MosStar MsqsStar Msqs : Matrix (Fin F × m) (Fin F × m) ℝ) :
    Matrix (Fin F × m) (Fin F × m) ℝ :=
  MosStar + fiberBlockDiag (truncateEigenvalues lamStar (Msqs - MsqsStar))

/-- Definitional unfolding of `fatCorrectedSafeMobility`. -/
theorem fatCorrectedSafeMobility_def {F : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (lamStar : ℝ) (MosStar MsqsStar Msqs : Matrix (Fin F × m) (Fin F × m) ℝ) :
    fatCorrectedSafeMobility lamStar MosStar MsqsStar Msqs =
      MosStar + fiberBlockDiag (truncateEigenvalues lamStar (Msqs - MsqsStar)) := by rfl

/-- Symmetry of `fatCorrectedSafeMobility` whenever `MosStar` is symmetric. -/
theorem isSymm_fatCorrectedSafeMobility {F : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (lamStar : ℝ) {MosStar : Matrix (Fin F × m) (Fin F × m) ℝ} (hMos : MosStar.IsSymm)
    (MsqsStar Msqs : Matrix (Fin F × m) (Fin F × m) ℝ) :
    (fatCorrectedSafeMobility lamStar MosStar MsqsStar Msqs).IsSymm := by
  rw [fatCorrectedSafeMobility_def]
  exact hMos.add (isSymm_fiberBlockDiag (isSymm_truncateEigenvalues lamStar _))

/-- Unconditional strict positive-definiteness of `fatCorrectedSafeMobility` whenever
`MosStar.PosDef`, `0 < lamStar`, and `(Msqs - MsqsStar).IsSymm`. -/
theorem posDef_fatCorrectedSafeMobility {F : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {lamStar : ℝ} (hlam : 0 < lamStar)
    {MosStar MsqsStar Msqs : Matrix (Fin F × m) (Fin F × m) ℝ}
    (hMos : MosStar.PosDef) (hdiff : (Msqs - MsqsStar).IsSymm) :
    (fatCorrectedSafeMobility lamStar MosStar MsqsStar Msqs).PosDef := by
  rw [fatCorrectedSafeMobility_def]
  have htrunc : (truncateEigenvalues lamStar (Msqs - MsqsStar)).PosDef :=
    posDef_truncateEigenvalues hlam (isHermitian_iff_isSymm.mpr hdiff)
  exact hMos.add (posDef_fiberBlockDiag htrunc)

/-- When every eigenvalue of `Msqs - MsqsStar` is already at least `lamStar`,
`fatCorrectedSafeMobility` coincides identically with `fatCorrectedMobility`. -/
theorem fatCorrectedSafeMobility_eq_fatCorrectedMobility {F : ℕ} {m : Type*}
    [Fintype m] [DecidableEq m] {lamStar : ℝ}
    (MosStar : Matrix (Fin F × m) (Fin F × m) ℝ)
    {MsqsStar Msqs : Matrix (Fin F × m) (Fin F × m) ℝ}
    (hdiff : (Msqs - MsqsStar).IsHermitian) (hle : ∀ i, lamStar ≤ hdiff.eigenvalues i) :
    fatCorrectedSafeMobility lamStar MosStar MsqsStar Msqs =
      fatCorrectedMobility MosStar MsqsStar Msqs := by
  rw [fatCorrectedSafeMobility_def, truncateEigenvalues_eq_self_of_le_eigenvalues hdiff hle,
    fatCorrectedMobility_eq_add_correction]

/-- Split Brownian noise vector $\mathbf{S}_1 \mathbf{W}_1 + \mathbf{S}_2 \mathbf{W}_2$ for an
additive mobility splitting $\widetilde{\mathbf{M}} = \widetilde{\mathbf{M}}_1 +
\widetilde{\mathbf{M}}_2$ (Eqs. `eq:MforSpl` and (36), Sections 3.0 & 3.4, lines 411--414 &
507--509). -/
def splitNoise {m q₁ q₂ : Type*} [Fintype q₁] [Fintype q₂]
    (S₁ : Matrix m q₁ ℝ) (S₂ : Matrix m q₂ ℝ) (W₁ : q₁ → ℝ) (W₂ : q₂ → ℝ) : m → ℝ :=
  S₁ *ᵥ W₁ + S₂ *ᵥ W₂

/-- Definitional unfolding of `splitNoise`. -/
theorem splitNoise_def {m q₁ q₂ : Type*} [Fintype q₁] [Fintype q₂]
    (S₁ : Matrix m q₁ ℝ) (S₂ : Matrix m q₂ ℝ) (W₁ : q₁ → ℝ) (W₂ : q₂ → ℝ) :
    splitNoise S₁ S₂ W₁ W₂ = S₁ *ᵥ W₁ + S₂ *ᵥ W₂ := by rfl

/-- Coordinate evaluation of `splitNoise`. -/
@[simp, grind =] theorem splitNoise_apply {m q₁ q₂ : Type*} [Fintype q₁] [Fintype q₂]
    (S₁ : Matrix m q₁ ℝ) (S₂ : Matrix m q₂ ℝ) (W₁ : q₁ → ℝ) (W₂ : q₂ → ℝ) (i : m) :
    splitNoise S₁ S₂ W₁ W₂ i = (S₁ *ᵥ W₁) i + (S₂ *ᵥ W₂) i := by rfl

private lemma integrable_mul_of_memLp_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ f ω * g ω) μ := by
  refine Integrable.mono' ((hf.integrable_sq.add hg.integrable_sq).div_const 2)
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply, abs_mul]
  nlinarith [sq_abs (f ω), sq_abs (g ω), sq_nonneg (|f ω| - |g ω|)]

private lemma integral_rect_mulVec_mul_eq {Ω m q₁ q₂ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype q₁] [Fintype q₂] {W₁ : Ω → q₁ → ℝ} {W₂ : Ω → q₂ → ℝ}
    (hL2₁ : ∀ a, MemLp (fun ω ↦ W₁ ω a) 2 μ) (hL2₂ : ∀ b, MemLp (fun ω ↦ W₂ ω b) 2 μ)
    (A : Matrix m q₁ ℝ) (B : Matrix m q₂ ℝ) (i j : m) :
    ∫ ω, (A *ᵥ W₁ ω) i * (B *ᵥ W₂ ω) j ∂μ =
      ∑ a : q₁, ∑ b : q₂, (A i a * B j b) * ∫ ω, W₁ ω a * W₂ ω b ∂μ := by
  have hsum_eq : (fun ω ↦ (A *ᵥ W₁ ω) i * (B *ᵥ W₂ ω) j) =
      fun ω ↦ ∑ a : q₁, ∑ b : q₂, (A i a * B j b) * (W₁ ω a * W₂ ω b) := by
    ext ω
    simp only [mulVec, dotProduct]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hsum_eq, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    (integrable_mul_of_memLp_two (hL2₁ a) (hL2₂ b)).const_mul _]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum _ fun b _ ↦
    (integrable_mul_of_memLp_two (hL2₁ a) (hL2₂ b)).const_mul _]
  exact Finset.sum_congr rfl fun b _ ↦ integral_const_mul _ _

private lemma integrable_rect_mulVec_mul {Ω m r₁ r₂ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype r₁] [Fintype r₂] {U : Ω → r₁ → ℝ} {V : Ω → r₂ → ℝ}
    (hU : ∀ a, MemLp (fun ω ↦ U ω a) 2 μ) (hV : ∀ b, MemLp (fun ω ↦ V ω b) 2 μ)
    (A : Matrix m r₁ ℝ) (B : Matrix m r₂ ℝ) (p q : m) :
    Integrable (fun ω ↦ (A *ᵥ U ω) p * (B *ᵥ V ω) q) μ := by
  have hsum : (fun ω ↦ (A *ᵥ U ω) p * (B *ᵥ V ω) q) =
      fun ω ↦ ∑ a, ∑ b, (A p a * B q b) * (U ω a * V ω b) := by
    ext ω; simp only [mulVec, dotProduct]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hsum]
  exact integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    (integrable_mul_of_memLp_two (hU a) (hV b)).const_mul _

/-- **Noise covariance splitting theorem** (Eqs. `eq:MforSpl` and (36), Sections 3.0 & 3.4, lines
411--414 & 507--509): if $\mathbf{S}_1 \mathbf{S}_1^T = \mathbf{M}_1$,
$\mathbf{S}_2 \mathbf{S}_2^T = \mathbf{M}_2$, and $\mathbf{W}_1, \mathbf{W}_2$ are uncorrelated
unit-covariance $L^2(\mu)$ random vectors, then the combined split noise
$\mathbf{S}_1\mathbf{W}_1 + \mathbf{S}_2\mathbf{W}_2$ has exact covariance
$\mathbf{M}_1 + \mathbf{M}_2$. -/
theorem integral_splitNoise_mul_eq {Ω m q₁ q₂ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype q₁] [DecidableEq q₁] [Fintype q₂] [DecidableEq q₂]
    {M₁ M₂ : Matrix m m ℝ} {S₁ : Matrix m q₁ ℝ} {S₂ : Matrix m q₂ ℝ}
    (hS₁ : S₁ * S₁ᵀ = M₁) (hS₂ : S₂ * S₂ᵀ = M₂)
    {W₁ : Ω → q₁ → ℝ} {W₂ : Ω → q₂ → ℝ}
    (hL2₁ : ∀ a, MemLp (fun ω ↦ W₁ ω a) 2 μ) (hL2₂ : ∀ b, MemLp (fun ω ↦ W₂ ω b) 2 μ)
    (hcov₁ : ∀ a b, ∫ ω, W₁ ω a * W₁ ω b ∂μ = if a = b then 1 else 0)
    (hcov₂ : ∀ a b, ∫ ω, W₂ ω a * W₂ ω b ∂μ = if a = b then 1 else 0)
    (hcross : ∀ a b, ∫ ω, W₁ ω a * W₂ ω b ∂μ = 0) (i j : m) :
    ∫ ω, splitNoise S₁ S₂ (W₁ ω) (W₂ ω) i * splitNoise S₁ S₂ (W₁ ω) (W₂ ω) j ∂μ =
      (M₁ + M₂) i j := by
  have hi11 := integrable_rect_mulVec_mul hL2₁ hL2₁ S₁ S₁ i j
  have hi12 := integrable_rect_mulVec_mul hL2₁ hL2₂ S₁ S₂ i j
  have hi21 := integrable_rect_mulVec_mul hL2₂ hL2₁ S₂ S₁ i j
  have hi22 := integrable_rect_mulVec_mul hL2₂ hL2₂ S₂ S₂ i j
  have hint_eq : ∫ ω, splitNoise S₁ S₂ (W₁ ω) (W₂ ω) i * splitNoise S₁ S₂ (W₁ ω) (W₂ ω) j ∂μ =
      ∫ ω, (((S₁ *ᵥ W₁ ω) i * (S₁ *ᵥ W₁ ω) j + (S₁ *ᵥ W₁ ω) i * (S₂ *ᵥ W₂ ω) j) +
        ((S₂ *ᵥ W₂ ω) i * (S₁ *ᵥ W₁ ω) j + (S₂ *ᵥ W₂ ω) i * (S₂ *ᵥ W₂ ω) j)) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp only [splitNoise_apply]; ring)
  have hint_sum :
      ∫ ω, (((S₁ *ᵥ W₁ ω) i * (S₁ *ᵥ W₁ ω) j + (S₁ *ᵥ W₁ ω) i * (S₂ *ᵥ W₂ ω) j) +
        ((S₂ *ᵥ W₂ ω) i * (S₁ *ᵥ W₁ ω) j + (S₂ *ᵥ W₂ ω) i * (S₂ *ᵥ W₂ ω) j)) ∂μ =
      (∫ ω, (S₁ *ᵥ W₁ ω) i * (S₁ *ᵥ W₁ ω) j ∂μ + ∫ ω, (S₁ *ᵥ W₁ ω) i * (S₂ *ᵥ W₂ ω) j ∂μ) +
        (∫ ω, (S₂ *ᵥ W₂ ω) i * (S₁ *ᵥ W₁ ω) j ∂μ + ∫ ω, (S₂ *ᵥ W₂ ω) i * (S₂ *ᵥ W₂ ω) j ∂μ) := by
    calc ∫ ω, (((S₁ *ᵥ W₁ ω) i * (S₁ *ᵥ W₁ ω) j + (S₁ *ᵥ W₁ ω) i * (S₂ *ᵥ W₂ ω) j) +
          ((S₂ *ᵥ W₂ ω) i * (S₁ *ᵥ W₁ ω) j + (S₂ *ᵥ W₂ ω) i * (S₂ *ᵥ W₂ ω) j)) ∂μ
        = ∫ ω, ((S₁ *ᵥ W₁ ω) i * (S₁ *ᵥ W₁ ω) j + (S₁ *ᵥ W₁ ω) i * (S₂ *ᵥ W₂ ω) j) ∂μ +
            ∫ ω, ((S₂ *ᵥ W₂ ω) i * (S₁ *ᵥ W₁ ω) j + (S₂ *ᵥ W₂ ω) i * (S₂ *ᵥ W₂ ω) j) ∂μ :=
          integral_add (f := fun ω ↦
              (S₁ *ᵥ W₁ ω) i * (S₁ *ᵥ W₁ ω) j + (S₁ *ᵥ W₁ ω) i * (S₂ *ᵥ W₂ ω) j)
            (g := fun ω ↦
              (S₂ *ᵥ W₂ ω) i * (S₁ *ᵥ W₁ ω) j + (S₂ *ᵥ W₂ ω) i * (S₂ *ᵥ W₂ ω) j)
            (hi11.add hi12) (hi21.add hi22)
      _ = (∫ ω, (S₁ *ᵥ W₁ ω) i * (S₁ *ᵥ W₁ ω) j ∂μ +
            ∫ ω, (S₁ *ᵥ W₁ ω) i * (S₂ *ᵥ W₂ ω) j ∂μ) +
          (∫ ω, (S₂ *ᵥ W₂ ω) i * (S₁ *ᵥ W₁ ω) j ∂μ +
            ∫ ω, (S₂ *ᵥ W₂ ω) i * (S₂ *ᵥ W₂ ω) j ∂μ) :=
          congrArg₂ (· + ·) (integral_add hi11 hi12) (integral_add hi21 hi22)
  have h11 : ∫ ω, (S₁ *ᵥ W₁ ω) i * (S₁ *ᵥ W₁ ω) j ∂μ = M₁ i j := by
    rw [integral_rect_mulVec_mul_eq hL2₁ hL2₁ S₁ S₁ i j]
    simp only [hcov₁, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← hS₁]; simp [Matrix.mul_apply, Matrix.transpose_apply]
  have h22 : ∫ ω, (S₂ *ᵥ W₂ ω) i * (S₂ *ᵥ W₂ ω) j ∂μ = M₂ i j := by
    rw [integral_rect_mulVec_mul_eq hL2₂ hL2₂ S₂ S₂ i j]
    simp only [hcov₂, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← hS₂]; simp [Matrix.mul_apply, Matrix.transpose_apply]
  have h12 : ∫ ω, (S₁ *ᵥ W₁ ω) i * (S₂ *ᵥ W₂ ω) j ∂μ = 0 := by
    rw [integral_rect_mulVec_mul_eq hL2₁ hL2₂ S₁ S₂ i j]; simp [hcross]
  have h21 : ∫ ω, (S₂ *ᵥ W₂ ω) i * (S₁ *ᵥ W₁ ω) j ∂μ = 0 := by
    rw [integral_rect_mulVec_mul_eq hL2₂ hL2₁ S₂ S₁ i j]
    have hcross' : ∀ b a, ∫ ω, W₂ ω b * W₁ ω a ∂μ = 0 := fun b a ↦ by
      simpa only [mul_comm] using hcross a b
    simp [hcross']
  rw [hint_eq, hint_sum, h11, h12, h21, h22, Matrix.add_apply]
  ring

/-- **Well-separated RPY radius-fattening difference** (Section 3.4, item 1, line 502):
for `0 < a`, `a ≤ aStar`, and `2 * aStar < ‖x - y‖`, the Stokeslets cancel identically and the
difference is purely $\frac{2(a_*^2 - a^2)}{3}$ times the potential doublet tensor. -/
theorem rpyTensor_sub_of_wellSeparated (μ a aStar : ℝ) {x y : EuclideanSpace ℝ (Fin 3)}
    (ha : 0 < a) (hle : a ≤ aStar) (hR : 2 * aStar < ‖x - y‖) :
    rpyTensor μ aStar x y - rpyTensor μ a x y =
      (2 * (aStar ^ 2 - a ^ 2) / 3) • doubletTensor μ x y := by
  have haStar : 0 < aStar := lt_of_lt_of_le ha hle
  have hR_a : 2 * a < ‖x - y‖ := by
    linarith [mul_pos two_pos ha, mul_pos two_pos haStar]
  rw [rpyTensor_farField μ aStar hR, rpyTensor_farField μ a hR_a]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Sharp Euclidean operator-norm bound for the potential doublet tensor:
$\|\mathbf{D}(\mathbf{x}, \mathbf{y})\mathbf{F}\|_2 \le
\frac{1}{4\pi\mu \|\mathbf{x} - \mathbf{y}\|^3} \|\mathbf{F}\|_2$ for `0 < μ` and `x ≠ y`. -/
theorem norm_doubletTensor_mulVec_le {μ : ℝ} (hμ : 0 < μ) {x y : EuclideanSpace ℝ (Fin 3)}
    (hxy : x ≠ y) (F : Fin 3 → ℝ) :
    ‖WithLp.toLp 2 (doubletTensor μ x y *ᵥ F)‖ ≤
      (1 / (4 * Real.pi * μ * ‖x - y‖ ^ 3)) * ‖WithLp.toLp 2 F‖ := by
  let r : EuclideanSpace ℝ (Fin 3) := x - y
  have hr : r ≠ 0 := sub_ne_zero.mpr hxy
  have hR : 0 < ‖r‖ := norm_pos_iff.mpr hr
  let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 F
  have hdot : WithLp.ofLp r ⬝ᵥ F = ⟪r, v⟫_ℝ := by
    rw [PiLp.inner_apply]; dsimp only [dotProduct, v]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hvec : WithLp.toLp 2 (doubletTensor μ x y *ᵥ F) =
      (1 / (8 * Real.pi * μ * ‖r‖ ^ 3)) • (v - ((3 * ⟪r, v⟫_ℝ) / ‖r‖ ^ 2) • r) := by
    have hRxy : ‖x - y‖ ≠ 0 := hR.ne'
    have hdotxy : (x.ofLp - y.ofLp) ⬝ᵥ F = ⟪r, v⟫_ℝ := by
      rw [← WithLp.ofLp_sub]; exact hdot
    ext i
    simp only [doubletTensor_def, smul_mulVec, sub_mulVec, one_mulVec, unitDirOuter_mulVec,
      hRxy, ↓reduceIte, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, hdotxy]
    dsimp only [r, v]
    rw [WithLp.ofLp_sub, Pi.sub_apply]
    ring
  have hinner_norm : ‖v - ((3 * ⟪r, v⟫_ℝ) / ‖r‖ ^ 2) • r‖ ≤ 2 * ‖v‖ := by
    have hcs : ⟪r, v⟫_ℝ ^ 2 ≤ ‖r‖ ^ 2 * ‖v‖ ^ 2 := by
      have h1 := real_inner_mul_inner_self_le r v
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
      simpa only [sq] using h1
    have hsq : ‖v - ((3 * ⟪r, v⟫_ℝ) / ‖r‖ ^ 2) • r‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm r v]
      simp only [starRingEnd_apply, star_trivial]
      have hR2 : ‖r‖ ^ 2 ≠ 0 := (sq_pos_of_pos hR).ne'
      have hexp : ‖v‖ ^ 2 - 3 * ⟪r, v⟫_ℝ / ‖r‖ ^ 2 * ⟪r, v⟫_ℝ -
          (3 * ⟪r, v⟫_ℝ / ‖r‖ ^ 2 * ⟪r, v⟫_ℝ -
            3 * ⟪r, v⟫_ℝ / ‖r‖ ^ 2 * (3 * ⟪r, v⟫_ℝ / ‖r‖ ^ 2 * ‖r‖ ^ 2)) =
          ‖v‖ ^ 2 + 3 * (⟪r, v⟫_ℝ ^ 2 / ‖r‖ ^ 2) := by
        field_simp; ring
      rw [hexp]
      have hdiv : ⟪r, v⟫_ℝ ^ 2 / ‖r‖ ^ 2 ≤ ‖v‖ ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos hR)).mpr (by linarith)
      nlinarith
    nlinarith [norm_nonneg (v - ((3 * ⟪r, v⟫_ℝ) / ‖r‖ ^ 2) • r), norm_nonneg v]
  rw [hvec, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (1 / (8 * Real.pi * μ * ‖r‖ ^ 3)) * ‖v - ((3 * ⟪r, v⟫_ℝ) / ‖r‖ ^ 2) • r‖
      ≤ (1 / (8 * Real.pi * μ * ‖r‖ ^ 3)) * (2 * ‖v‖) :=
        mul_le_mul_of_nonneg_left hinner_norm (by positivity)
    _ = (1 / (4 * Real.pi * μ * ‖x - y‖ ^ 3)) * ‖WithLp.toLp 2 F‖ := by
        dsimp only [r, v]; ring

/-- **Well-separated RPY fattening error bound** (Section 3.4, item 1, line 502):
for `0 < μ`, `0 < a`, `a ≤ aStar`, and `2 * aStar < ‖x - y‖`,
$$\|(\mathbf{M}_{\mathrm{RPY}}(\mathbf{x}, \mathbf{y}; a_*) -
\mathbf{M}_{\mathrm{RPY}}(\mathbf{x}, \mathbf{y}; a))\mathbf{F}\|_2 \le
\frac{a_*^2 - a^2}{6\pi\mu \|\mathbf{x} - \mathbf{y}\|^3}\|\mathbf{F}\|_2.$$ -/
theorem norm_rpyTensor_sub_mulVec_le (μ a aStar : ℝ) (hμ : 0 < μ) (ha : 0 < a)
    (hle : a ≤ aStar) {x y : EuclideanSpace ℝ (Fin 3)} (hR : 2 * aStar < ‖x - y‖)
    (F : Fin 3 → ℝ) :
    ‖WithLp.toLp 2 ((rpyTensor μ aStar x y - rpyTensor μ a x y) *ᵥ F)‖ ≤
      ((aStar ^ 2 - a ^ 2) / (6 * Real.pi * μ * ‖x - y‖ ^ 3)) * ‖WithLp.toLp 2 F‖ := by
  have hxy : x ≠ y := fun h ↦ by subst h; simp at hR; linarith
  have hcoeff_nonneg : 0 ≤ 2 * (aStar ^ 2 - a ^ 2) / 3 := by nlinarith
  have hvec : WithLp.toLp 2 ((rpyTensor μ aStar x y - rpyTensor μ a x y) *ᵥ F) =
      (2 * (aStar ^ 2 - a ^ 2) / 3) • WithLp.toLp 2 (doubletTensor μ x y *ᵥ F) := by
    rw [rpyTensor_sub_of_wellSeparated μ a aStar ha hle hR, smul_mulVec]; rfl
  rw [hvec, norm_smul, Real.norm_of_nonneg hcoeff_nonneg]
  calc (2 * (aStar ^ 2 - a ^ 2) / 3) * ‖WithLp.toLp 2 (doubletTensor μ x y *ᵥ F)‖
      ≤ (2 * (aStar ^ 2 - a ^ 2) / 3) *
          ((1 / (4 * Real.pi * μ * ‖x - y‖ ^ 3)) * ‖WithLp.toLp 2 F‖) :=
        mul_le_mul_of_nonneg_left (norm_doubletTensor_mulVec_le hμ hxy F) hcoeff_nonneg
    _ = ((aStar ^ 2 - a ^ 2) / (6 * Real.pi * μ * ‖x - y‖ ^ 3)) * ‖WithLp.toLp 2 F‖ := by
        ring

/-- **Dimensionless $\mathcal{O}((\hat{\epsilon}^*)^2)$ fattening error bound** (Section 3.4,
item 1, line 502) in terms of the thickened aspect ratio $\hat{\epsilon}^* = a_* / L$:
for `0 < μ`, `0 < a`, `a ≤ aStar`, `0 < L`, and `2 * aStar < ‖x - y‖`,
$$\|(\mathbf{M}_{\mathrm{RPY}}(\mathbf{x}, \mathbf{y}; a_*) -
\mathbf{M}_{\mathrm{RPY}}(\mathbf{x}, \mathbf{y}; a))\mathbf{F}\|_2 \le
\frac{(\hat{\epsilon}^*)^2 L^2}{6\pi\mu \|\mathbf{x} - \mathbf{y}\|^3}\|\mathbf{F}\|_2.$$ -/
theorem norm_rpyTensor_sub_mulVec_le_aspectRatio (μ a aStar L : ℝ) (hμ : 0 < μ) (ha : 0 < a)
    (hle : a ≤ aStar) (hL : 0 < L) {x y : EuclideanSpace ℝ (Fin 3)} (hR : 2 * aStar < ‖x - y‖)
    (F : Fin 3 → ℝ) :
    ‖WithLp.toLp 2 ((rpyTensor μ aStar x y - rpyTensor μ a x y) *ᵥ F)‖ ≤
      ((rpyAspectRatio aStar L ^ 2 * L ^ 2) / (6 * Real.pi * μ * ‖x - y‖ ^ 3)) *
        ‖WithLp.toLp 2 F‖ := by
  have hden : 0 < 6 * Real.pi * μ * ‖x - y‖ ^ 3 := by
    have hRpos : 0 < ‖x - y‖ := by linarith
    positivity
  have hnum : aStar ^ 2 - a ^ 2 ≤ rpyAspectRatio aStar L ^ 2 * L ^ 2 := by
    rw [rpyAspectRatio_def, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hL.ne')]
    nlinarith
  exact (norm_rpyTensor_sub_mulVec_le μ a aStar hμ ha hle hR F).trans <|
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum hden.le) (norm_nonneg _)

/-- Continuum multi-fiber nonlocal fattening identity: changing the nonlocal radius in
`continuumRPYVelocity` from `a` to `aStar ≥ a` for well-separated fibers
(`∀ j ≠ i, ∀ s' ∈ Set.uIcc 0 L, 2 * aStar < ‖X i s - X j s'‖`) alters the velocity solely by
the $\frac{2(a_*^2 - a^2)}{3}$-scaled doublet integrals. -/
theorem continuumRPYVelocity_fat_sub {F : ℕ} {μ a aStar L : ℝ} (ha : 0 < a) (hle : a ≤ aStar)
    (X f : Fin F → ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin F) (s : ℝ)
    (hsep : ∀ j ∈ Finset.univ.erase i, ∀ s' ∈ Set.uIcc 0 L, 2 * aStar < ‖X i s - X j s'‖)
    (hintStar : ∀ j ∈ Finset.univ.erase i, IntervalIntegrable
      (fun s' ↦ rpyTensor μ aStar (X i s) (X j s') *ᵥ (f j s').ofLp) volume 0 L)
    (hintA : ∀ j ∈ Finset.univ.erase i, IntervalIntegrable
      (fun s' ↦ rpyTensor μ a (X i s) (X j s') *ᵥ (f j s').ofLp) volume 0 L) :
    continuumRPYVelocity μ a aStar L X f i s - continuumRPYVelocity μ a a L X f i s =
      ∑ j ∈ Finset.univ.erase i, ∫ s' in (0 : ℝ)..L,
        ((2 * (aStar ^ 2 - a ^ 2) / 3) • doubletTensor μ (X i s) (X j s')) *ᵥ (f j s').ofLp := by
  rw [continuumRPYVelocity_def, continuumRPYVelocity_def, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← intervalIntegral.integral_sub (hintStar j hj) (hintA j hj)]
  refine intervalIntegral.integral_congr fun s' hs' ↦ ?_
  rw [← sub_mulVec, rpyTensor_sub_of_wellSeparated μ a aStar ha hle (hsep j hj s' hs')]

/-- **Well-separated continuum RPY velocity fattening bound** (Section 3.4, item 1, line 502):
for `F` fibers of length `L > 0` with self radius `a > 0` and thickened nonlocal radius
`aStar ≥ a`, if fiber `i` at arclength `s` is separated from every other fiber `j ≠ i` by at least
`d > 2 * aStar` and the nonlocal force densities satisfy `‖f j s'‖ ≤ Mf` on `[0, L]`, then
replacing `a` by `aStar` in the nonlocal integrals incurs an $\mathcal{O}((\hat{\epsilon}^*)^2)$
Euclidean velocity error bounded by
$$\frac{(F - 1) L^3 M_f}{6\pi\mu d^3} (\hat{\epsilon}^*)^2, \qquad
\hat{\epsilon}^* = \frac{a_*}{L}.$$ -/
theorem norm_continuumRPYVelocity_fat_sub_le {F : ℕ} (μ a aStar L d Mf : ℝ)
    (hμ : 0 < μ) (ha : 0 < a) (hle : a ≤ aStar) (hL : 0 < L) (hd : 2 * aStar < d)
    (X f : Fin F → ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin F) (s : ℝ)
    (hsep : ∀ j ∈ Finset.univ.erase i, ∀ s' ∈ Set.Icc 0 L, d ≤ ‖X i s - X j s'‖)
    (hf : ∀ j ∈ Finset.univ.erase i, ∀ s' ∈ Set.Icc 0 L, ‖f j s'‖ ≤ Mf)
    (hintStar : ∀ j ∈ Finset.univ.erase i, IntervalIntegrable
      (fun s' ↦ rpyTensor μ aStar (X i s) (X j s') *ᵥ (f j s').ofLp) volume 0 L)
    (hintA : ∀ j ∈ Finset.univ.erase i, IntervalIntegrable
      (fun s' ↦ rpyTensor μ a (X i s) (X j s') *ᵥ (f j s').ofLp) volume 0 L) :
    ‖WithLp.toLp 2
        (continuumRPYVelocity μ a aStar L X f i s - continuumRPYVelocity μ a a L X f i s)‖ ≤
      (((F - 1 : ℕ) : ℝ) * L ^ 3 * Mf / (6 * Real.pi * μ * d ^ 3)) *
        (rpyAspectRatio aStar L) ^ 2 := by
  have hd_pos : 0 < d := by linarith
  let toE : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.toContinuousLinearMap
  let C : ℝ := ((rpyAspectRatio aStar L ^ 2 * L ^ 2) / (6 * Real.pi * μ * d ^ 3)) * Mf
  have htoE : WithLp.toLp 2
        (continuumRPYVelocity μ a aStar L X f i s - continuumRPYVelocity μ a a L X f i s) =
      ∑ j ∈ Finset.univ.erase i, ∫ s' in (0 : ℝ)..L,
        toE (rpyTensor μ aStar (X i s) (X j s') *ᵥ (f j s').ofLp -
          rpyTensor μ a (X i s) (X j s') *ᵥ (f j s').ofLp) := by
    change toE _ = _
    rw [continuumRPYVelocity_def, continuumRPYVelocity_def, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib, map_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [← intervalIntegral.integral_sub (hintStar j hj) (hintA j hj),
        toE.intervalIntegral_comp_comm ((hintStar j hj).sub (hintA j hj))]
  have hterm : ∀ j ∈ Finset.univ.erase i,
      ‖∫ s' in (0 : ℝ)..L,
        toE (rpyTensor μ aStar (X i s) (X j s') *ᵥ (f j s').ofLp -
          rpyTensor μ a (X i s) (X j s') *ᵥ (f j s').ofLp)‖ ≤ C * L := by
    intro j hj
    have hpt : ∀ s' ∈ Set.uIoc 0 L,
        ‖toE (rpyTensor μ aStar (X i s) (X j s') *ᵥ (f j s').ofLp -
          rpyTensor μ a (X i s) (X j s') *ᵥ (f j s').ofLp)‖ ≤ C := by
      intro s' hs'
      rw [Set.uIoc_of_le hL.le] at hs'
      have hsIcc : s' ∈ Set.Icc 0 L := Set.Ioc_subset_Icc_self hs'
      have hdist : d ≤ ‖X i s - X j s'‖ := hsep j hj s' hsIcc
      have hR : 2 * aStar < ‖X i s - X j s'‖ := lt_of_lt_of_le hd hdist
      have h1 : ‖toE (rpyTensor μ aStar (X i s) (X j s') *ᵥ (f j s').ofLp -
          rpyTensor μ a (X i s) (X j s') *ᵥ (f j s').ofLp)‖ ≤
          ((rpyAspectRatio aStar L ^ 2 * L ^ 2) / (6 * Real.pi * μ * ‖X i s - X j s'‖ ^ 3)) *
            ‖WithLp.toLp 2 (f j s').ofLp‖ := by
        change ‖WithLp.toLp 2 (_ - _)‖ ≤ _
        rw [← sub_mulVec]
        exact norm_rpyTensor_sub_mulVec_le_aspectRatio μ a aStar L hμ ha hle hL hR (f j s').ofLp
      have hfrac_le :
          (rpyAspectRatio aStar L ^ 2 * L ^ 2) / (6 * Real.pi * μ * ‖X i s - X j s'‖ ^ 3) ≤
            (rpyAspectRatio aStar L ^ 2 * L ^ 2) / (6 * Real.pi * μ * d ^ 3) := by
        gcongr
      have hf_le : ‖WithLp.toLp 2 (f j s').ofLp‖ ≤ Mf := by simpa using hf j hj s' hsIcc
      exact h1.trans (mul_le_mul hfrac_le hf_le (norm_nonneg _) (by positivity))
    simpa [sub_zero, abs_of_pos hL] using intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [htoE]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]
  dsimp only [C]
  ring_nf
  exact le_rfl

/-- Concrete non-vacuity witness for `norm_continuumRPYVelocity_fat_sub_le` on two explicit
unit-length straight parallel fibers separated by unit distance `d = 1` with `a = 1 / 100`,
`aStar = 1 / 10`, `μ = 1`, and unit axial force density. -/
theorem exists_wellSeparated_straightFibers_fat_sub_bound :
    let X : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) := fun j s ↦ WithLp.toLp 2 ![s, (j : ℝ), 0]
    let f : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) := fun _ _ ↦ WithLp.toLp 2 ![1, 0, 0]
    ‖WithLp.toLp 2
        (continuumRPYVelocity 1 (1 / 100) (1 / 10) 1 X f 0 0 -
          continuumRPYVelocity 1 (1 / 100) (1 / 100) 1 X f 0 0)‖ ≤
      (1 / (6 * Real.pi)) * (rpyAspectRatio (1 / 10) 1) ^ 2 := by
  intro X f
  have hint : ∀ (r : ℝ) (hr : 0 < r) (j : Fin 2),
      IntervalIntegrable (fun s' ↦ rpyTensor 1 r (X 0 0) (X j s') *ᵥ (f j s').ofLp) volume 0 1 := by
    intro r hr j
    refine Continuous.intervalIntegrable ?_ 0 1
    have hX : Continuous (X j) :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous.comp
        (continuous_pi fun k ↦ by fin_cases k <;> dsimp <;> fun_prop)
    have hM : Continuous fun s' ↦ rpyTensor 1 r (X 0 0) (X j s') :=
      (continuous_rpyTensor 1 hr).comp (continuous_const.prodMk hX)
    refine continuous_pi fun a ↦ ?_
    have hcomp (b : Fin 3) : Continuous fun s' ↦ rpyTensor 1 r (X 0 0) (X j s') a b :=
      (continuous_apply b).comp ((continuous_apply a).comp hM)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, f]
    exact (((hcomp 0).mul continuous_const).add ((hcomp 1).mul continuous_const)).add
      ((hcomp 2).mul continuous_const)
  have hsep : ∀ j ∈ Finset.univ.erase (0 : Fin 2), ∀ s' ∈ Set.Icc (0 : ℝ) 1,
      (1 : ℝ) ≤ ‖X 0 0 - X j s'‖ := by
    intro j hj s' _
    have hj1 : j = 1 := by fin_cases j <;> simp_all
    subst hj1
    simpa [X] using PiLp.norm_apply_le (X 0 0 - X 1 s') (1 : Fin 3)
  have hf : ∀ j ∈ Finset.univ.erase (0 : Fin 2), ∀ s' ∈ Set.Icc (0 : ℝ) 1,
      ‖f j s'‖ ≤ (1 : ℝ) := by
    intro j _ s' _
    have hsq : ‖f j s'‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [f, Fin.sum_univ_three]
    nlinarith [norm_nonneg (f j s')]
  have hbound := norm_continuumRPYVelocity_fat_sub_le 1 (1 / 100) (1 / 10) 1 1 1
    zero_lt_one (by norm_num) (by norm_num) zero_lt_one (by norm_num)
    X f 0 0 hsep hf (fun j _ ↦ hint (1 / 10) (by norm_num) j)
    (fun j _ ↦ hint (1 / 100) (by norm_num) j)
  convert hbound using 2
  norm_num

end MobilitySplitting

end Papers.arxiv_2408_15913
