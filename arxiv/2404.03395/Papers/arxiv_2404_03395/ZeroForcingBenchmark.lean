module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guojie Hu, Qingqing Wu, Donghui Xu, Kui Xu,
   Jiangbo Si, Yunlong Cai, Naofal Al-Dhahir, "Movable Antennas-Assisted Secure Transmission
   Without Eavesdroppers' Instantaneous CSI", arXiv:2404.03395 (v1),
   https://arxiv.org/abs/2404.03395. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2404_03395.OptimizationFramework

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

/-!
# Section V Zero-Forcing Benchmark, Corollary 2, and Repaired PGD

This module formalizes Section V of `arXiv:2404.03395v1` (*Movable Antennas-Assisted Secure
Transmission Without Eavesdroppers' Instantaneous CSI*) under standard Lean axioms.

## Main declarations

- `eavesMat`, `zfGramMat`, `eavesCouplingRow`, `zfLoss`, `zfUnnormBeam`, `zfBeamformer`:
  zero-forcing matrix $\mathbf{H}(\mathbf{x})$, Gram matrix $\mathbf{H}^H\mathbf{H}$, coupling
  row $\mathbf{h}(\mathbf{x}) = \mathbf{h}_0(\mathbf{x})\mathbf{H}(\mathbf{x})$, leakage loss
  $\Theta(\mathbf{x})$, and zero-forcing beamformer $\mathbf{w}_{\mathrm{ZF}}(\mathbf{x})$
  (Eqs. 37–38, 41).
- `zfGramMat_posDef_iff_linearIndependent`, `zfGramMat_posDef_iff_isUnit_det`,
  `zfGramMat_inv_posDef`, `beamGain_steeringVec_zfBeamformer`, `norm_sq_zfUnnormBeam`,
  `beamGain_mainChannel_zfBeamformer`, `approxOutageProb_zfBeamformer_le_iff_zfLoss_le`:
  invertibility, exact LoS nulling, Eq. (38), and order equivalence with (P4).
- `zfBenchmark_nonvacuity_witness`, `zfBenchmark_joint_nonvacuity_witness`: explicit $N = 2, M = 1$
  and joint $N = 3, M = 2$ witnesses in `movingRegion` with invertible Gram matrix,
  `zfLoss < beta0 * N`, and `0 ≤ outageThreshold`.
- `eavesCouplingRowDeriv`, `eavesMatDeriv`, `hasDerivAt_matrix_inv`, `partialZfLoss`,
  `gradXZfLoss`, `hasGradientAt_zfLoss`, `isOpen_isUnit_det_zfGramMat`, `contDiffAt_gradXZfLoss`:
  Corollary 2 closed-form derivatives, Euclidean gradient $\nabla_{\mathbf{x}}\Theta(\mathbf{x})$
  (Eqs. 42–47), openness of the nonsingular locus, and local $C^1$ regularity.
- `pgdQuadModel`, `pgdQuadModel_le_of_proj`: repaired PGD quadratic majorant
  (`+(1 / delta) * ‖y - x‖ ^ 2`, repairing Eq. (40) and Algorithm 3) and projection variational
  inequality descent lemma.

## Formalization Notes

- Eq. (40) and Algorithm 3 write `-(1 / delta) * ‖x^{(t+1)} - x^{(t)}‖^2` with acceptance
  `Theta(x^{(t+1)}) ≥ Q_delta`, reversing the descent majorant sign from Algorithm 2. Using the
  convex majorant `pgdQuadModel` with `+(1 / delta) * ‖y - x‖ ^ 2` and acceptance
  `Theta(x^{(t+1)}) ≤ Q_delta` recovers monotone descent `Theta(x^{(t+1)}) ≤ Theta(x^{(t)})`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_03395

open Filter Real Set
open scoped BigOperators ComplexOrder Matrix Topology

/-! ### Zero-forcing matrices, coupling row, loss, and beamformers (Eqs. 37, 41) -/

/-- Zero-forcing wiretap LoS matrix $\mathbf{H}(\mathbf{x}) \in \mathbb{C}^{N \times M}$
(Eq. (37)). -/
def eavesMat {N M : ℕ} (lam : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : Matrix (Fin N) (Fin M) ℂ :=
  Matrix.of fun n i ↦ star (steeringVec lam (theta i) x n)

/-- Definitional unfolding of `eavesMat`. -/
theorem eavesMat_def {N M : ℕ} (lam : ℝ) (theta : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    eavesMat lam theta x = Matrix.of fun n i ↦ star (steeringVec lam (theta i) x n) := rfl

/-- Entrywise evaluation of `eavesMat`. -/
@[simp, grind =]
theorem eavesMat_apply {N M : ℕ} (lam : ℝ) (theta : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin N))
    (n : Fin N) (i : Fin M) :
    eavesMat lam theta x n i = star (steeringVec lam (theta i) x n) := rfl

/-- Entrywise evaluation of `(eavesMat lam theta x)ᴴ`. -/
theorem conjTranspose_eavesMat_apply {N M : ℕ} (lam : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (i : Fin M) (n : Fin N) :
    (eavesMat lam theta x)ᴴ i n = steeringVec lam (theta i) x n := by
  simp [Matrix.conjTranspose_apply]

/-- Zero-forcing Gram matrix $\mathbf{H}^H(\mathbf{x})\mathbf{H}(\mathbf{x}) \in
\mathbb{C}^{M \times M}$. -/
def zfGramMat {N M : ℕ} (lam : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : Matrix (Fin M) (Fin M) ℂ :=
  (eavesMat lam theta x)ᴴ * eavesMat lam theta x

/-- Definitional unfolding of `zfGramMat`. -/
theorem zfGramMat_def {N M : ℕ} (lam : ℝ) (theta : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    zfGramMat lam theta x = (eavesMat lam theta x)ᴴ * eavesMat lam theta x := rfl

/-- `zfGramMat` is always Hermitian. -/
theorem zfGramMat_isHermitian {N M : ℕ} (lam : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : (zfGramMat lam theta x).IsHermitian :=
  Matrix.isHermitian_conjTranspose_mul_self (eavesMat lam theta x)

/-- `zfGramMat` is always positive semidefinite. -/
theorem zfGramMat_posSemidef {N M : ℕ} (lam : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : (zfGramMat lam theta x).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self (eavesMat lam theta x)

/-- `(zfGramMat lam theta x)⁻¹` is always positive semidefinite. -/
theorem zfGramMat_inv_posSemidef {N M : ℕ} (lam : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ((zfGramMat lam theta x)⁻¹).PosSemidef :=
  (zfGramMat_posSemidef lam theta x).inv

/-- `(zfGramMat lam theta x)⁻¹` is always Hermitian. -/
theorem zfGramMat_inv_isHermitian {N M : ℕ} (lam : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ((zfGramMat lam theta x)⁻¹).IsHermitian :=
  (zfGramMat_inv_posSemidef lam theta x).isHermitian

/-- Coupling row vector $\mathbf{h}(\mathbf{x}) = \mathbf{h}_0(\mathbf{x})\mathbf{H}(\mathbf{x})
\in \mathbb{C}^{1 \times M}$ (Eq. (41)). -/
def eavesCouplingRow {N M : ℕ} (beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : Matrix (Fin 1) (Fin M) ℂ :=
  Matrix.of (fun _ n ↦ mainChannel beta0 lam theta0 x n) * eavesMat lam theta x

/-- Definitional unfolding of `eavesCouplingRow`. -/
theorem eavesCouplingRow_def {N M : ℕ} (beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    eavesCouplingRow beta0 lam theta0 theta x =
      Matrix.of (fun _ n ↦ mainChannel beta0 lam theta0 x n) * eavesMat lam theta x := rfl

/-- Closed-form exponential sum expansion of `eavesCouplingRow` (Eq. (41)). -/
theorem eavesCouplingRow_apply {N M : ℕ} (beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (j : Fin 1) (i : Fin M) :
    eavesCouplingRow beta0 lam theta0 theta x j i =
      (Real.sqrt beta0 : ℂ) * ∑ n : Fin N, Complex.exp
        (Complex.I * ↑(2 * Real.pi / lam * x n * (Real.sin theta0 - Real.sin (theta i)))) := by
  rw [eavesCouplingRow_def, Matrix.mul_apply]
  simp only [Matrix.of_apply, eavesMat_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mainChannel_apply, steeringVec_apply, steeringVec_apply, mul_assoc]
  congr 1
  rw [← starRingEnd_apply, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private theorem conjTranspose_eavesCouplingRow_apply {N M : ℕ} (beta0 lam theta0 : ℝ)
    (theta : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin N)) (i : Fin M) (j : Fin 1) :
    (eavesCouplingRow beta0 lam theta0 theta x)ᴴ i j =
      ((eavesMat lam theta x)ᴴ *ᵥ (fun n ↦ star (mainChannel beta0 lam theta0 x n))) i := by
  rw [Matrix.conjTranspose_apply, eavesCouplingRow_def, Matrix.mul_apply, star_sum]
  simp only [Matrix.of_apply, star_mul, Matrix.mulVec, dotProduct, conjTranspose_eavesMat_apply]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [eavesMat_apply, star_star, mul_comm]

/-- Zero-forcing main-channel gain loss $\Theta(\mathbf{x}) =
\mathbf{h}(\mathbf{x})(\mathbf{H}^H(\mathbf{x})\mathbf{H}(\mathbf{x}))^{-1}
\mathbf{h}^H(\mathbf{x})$ (Eqs. 38, 41). -/
def zfLoss {N M : ℕ} (beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ((eavesCouplingRow beta0 lam theta0 theta x * (zfGramMat lam theta x)⁻¹ *
    (eavesCouplingRow beta0 lam theta0 theta x)ᴴ) 0 0).re

/-- Definitional unfolding of `zfLoss`. -/
theorem zfLoss_def {N M : ℕ} (beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    zfLoss beta0 lam theta0 theta x =
      ((eavesCouplingRow beta0 lam theta0 theta x * (zfGramMat lam theta x)⁻¹ *
        (eavesCouplingRow beta0 lam theta0 theta x)ᴴ) 0 0).re := rfl

/-- Complex embedding of `zfLoss` equals the exact $1 \times 1$ matrix quadratic form. -/
theorem ofReal_zfLoss {N M : ℕ} (beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    ((zfLoss beta0 lam theta0 theta x : ℝ) : ℂ) =
      (eavesCouplingRow beta0 lam theta0 theta x * (zfGramMat lam theta x)⁻¹ *
        (eavesCouplingRow beta0 lam theta0 theta x)ᴴ) 0 0 := by
  have hherm := Matrix.isHermitian_mul_mul_conjTranspose
    (eavesCouplingRow beta0 lam theta0 theta x) (zfGramMat_inv_isHermitian lam theta x)
  have him : ((eavesCouplingRow beta0 lam theta0 theta x * (zfGramMat lam theta x)⁻¹ *
      (eavesCouplingRow beta0 lam theta0 theta x)ᴴ) 0 0).im = 0 :=
    Complex.conj_eq_iff_im.mp (hherm.apply 0 0)
  apply Complex.ext <;> simp [zfLoss_def, him]

/-- `zfLoss` is always nonnegative. -/
theorem zfLoss_nonneg {N M : ℕ} (beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : 0 ≤ zfLoss beta0 lam theta0 theta x := by
  have hpsd : (eavesCouplingRow beta0 lam theta0 theta x * (zfGramMat lam theta x)⁻¹ *
      (eavesCouplingRow beta0 lam theta0 theta x)ᴴ).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      (zfGramMat_inv_posSemidef lam theta x).mul_mul_conjTranspose_same
        (eavesCouplingRow beta0 lam theta0 theta x)
  exact (Complex.nonneg_iff.mp hpsd.diag_nonneg).1

/-- Orthogonal projector $\mathbf{I}_N - \mathbf{H}(\mathbf{x})
(\mathbf{H}^H(\mathbf{x})\mathbf{H}(\mathbf{x}))^{-1}\mathbf{H}^H(\mathbf{x})$. -/
def zfProjector {N M : ℕ} (lam : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  (1 : Matrix (Fin N) (Fin N) ℂ) -
    eavesMat lam theta x * (zfGramMat lam theta x)⁻¹ * (eavesMat lam theta x)ᴴ

/-- Definitional unfolding of `zfProjector`. -/
theorem zfProjector_def {N M : ℕ} (lam : ℝ) (theta : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    zfProjector lam theta x = (1 : Matrix (Fin N) (Fin N) ℂ) -
      eavesMat lam theta x * (zfGramMat lam theta x)⁻¹ * (eavesMat lam theta x)ᴴ := rfl

/-- Unnormalized zero-forcing beamformer $\mathbf{w}(\mathbf{x}) = (\mathbf{I}_N -
\mathbf{H}(\mathbf{x})(\mathbf{H}^H(\mathbf{x})\mathbf{H}(\mathbf{x}))^{-1}
\mathbf{H}^H(\mathbf{x}))\mathbf{h}_0^H(\mathbf{x})$ (Eq. (37)). -/
def zfUnnormBeam {N M : ℕ} (beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (zfProjector lam theta x *ᵥ (fun n ↦ star (mainChannel beta0 lam theta0 x n)))

/-- Definitional unfolding of `zfUnnormBeam`. -/
theorem zfUnnormBeam_def {N M : ℕ} (beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    zfUnnormBeam beta0 lam theta0 theta x = WithLp.toLp 2
      (zfProjector lam theta x *ᵥ (fun n ↦ star (mainChannel beta0 lam theta0 x n))) := rfl

/-- Coordinate evaluation of `zfUnnormBeam`. -/
@[simp]
theorem zfUnnormBeam_apply {N M : ℕ} (beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    zfUnnormBeam beta0 lam theta0 theta x n =
      (zfProjector lam theta x *ᵥ (fun k ↦ star (mainChannel beta0 lam theta0 x k))) n := rfl

/-- Normalized zero-forcing transmit beamformer
$\mathbf{w}_{\mathrm{ZF}}(\mathbf{x}) = \mathbf{w}(\mathbf{x}) / \|\mathbf{w}(\mathbf{x})\|$.
-/
def zfBeamformer {N M : ℕ} (beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℂ (Fin N) :=
  ((‖zfUnnormBeam beta0 lam theta0 theta x‖⁻¹ : ℝ) : ℂ) • zfUnnormBeam beta0 lam theta0 theta x

/-- Definitional unfolding of `zfBeamformer`. -/
theorem zfBeamformer_def {N M : ℕ} (beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    zfBeamformer beta0 lam theta0 theta x =
      ((‖zfUnnormBeam beta0 lam theta0 theta x‖⁻¹ : ℝ) : ℂ) •
        zfUnnormBeam beta0 lam theta0 theta x := rfl

/-- When `zfUnnormBeam ≠ 0`, `zfBeamformer` has unit norm (`‖w_ZF‖ = 1`). -/
theorem norm_zfBeamformer {N M : ℕ} {beta0 lam theta0 : ℝ} {theta : Fin M → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hw : zfUnnormBeam beta0 lam theta0 theta x ≠ 0) :
    ‖zfBeamformer beta0 lam theta0 theta x‖ = 1 := by
  rw [zfBeamformer_def, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)

/-! ### Invertibility, zero-forcing nulling, Eq. (38), and (P4) reduction -/

/-- `zfGramMat` is positive definite when the columns of `eavesMat` are linearly independent. -/
theorem zfGramMat_posDef_of_linearIndependent {N M : ℕ} {lam : ℝ} {theta : Fin M → ℝ}
    {x : EuclideanSpace ℝ (Fin N)}
    (hli : LinearIndependent ℂ (fun i : Fin M ↦ fun n : Fin N ↦ eavesMat lam theta x n i)) :
    (zfGramMat lam theta x).PosDef :=
  Matrix.PosDef.conjTranspose_mul_self (eavesMat lam theta x)
    (Matrix.mulVec_injective_iff.mpr hli)

/-- `zfGramMat` is positive definite iff the columns of `eavesMat` are linearly independent. -/
theorem zfGramMat_posDef_iff_linearIndependent {N M : ℕ} (lam : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    (zfGramMat lam theta x).PosDef ↔
      LinearIndependent ℂ (fun i : Fin M ↦ fun n : Fin N ↦ eavesMat lam theta x n i) := by
  refine ⟨fun hpd ↦ Matrix.mulVec_injective_iff.mp fun v₁ v₂ hv ↦ hpd.mulVec_injective ?_,
    zfGramMat_posDef_of_linearIndependent⟩
  have hv' : eavesMat lam theta x *ᵥ v₁ = eavesMat lam theta x *ᵥ v₂ := hv
  simp only [zfGramMat_def, ← Matrix.mulVec_mulVec, hv']

/-- `zfGramMat` is positive definite iff its determinant is a unit. -/
theorem zfGramMat_posDef_iff_isUnit_det {N M : ℕ} (lam : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    (zfGramMat lam theta x).PosDef ↔ IsUnit (zfGramMat lam theta x).det :=
  (zfGramMat_posSemidef lam theta x).posDef_iff_isUnit.trans
    (Matrix.isUnit_iff_isUnit_det (zfGramMat lam theta x))

/-- Linear independence of the columns of `eavesMat` implies
`IsUnit (zfGramMat lam theta x).det`. -/
theorem isUnit_det_zfGramMat_of_linearIndependent {N M : ℕ} {lam : ℝ} {theta : Fin M → ℝ}
    {x : EuclideanSpace ℝ (Fin N)}
    (hli : LinearIndependent ℂ (fun i : Fin M ↦ fun n : Fin N ↦ eavesMat lam theta x n i)) :
    IsUnit (zfGramMat lam theta x).det :=
  (zfGramMat_posDef_iff_isUnit_det lam theta x).1 (zfGramMat_posDef_of_linearIndependent hli)

/-- `(zfGramMat lam theta x)⁻¹` is positive definite whenever
`IsUnit (zfGramMat lam theta x).det`. -/
theorem zfGramMat_inv_posDef {N M : ℕ} {lam : ℝ} {theta : Fin M → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hdet : IsUnit (zfGramMat lam theta x).det) :
    ((zfGramMat lam theta x)⁻¹).PosDef :=
  ((zfGramMat_posDef_iff_isUnit_det lam theta x).2 hdet).inv

/-- The unnormalized ZF beamformer lies in the kernel of `Hᴴ`. -/
theorem conjTranspose_eavesMat_mulVec_zfUnnormBeam {N M : ℕ} (beta0 lam theta0 : ℝ)
    {theta : Fin M → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hdet : IsUnit (zfGramMat lam theta x).det) :
    (eavesMat lam theta x)ᴴ *ᵥ (zfUnnormBeam beta0 lam theta0 theta x : Fin N → ℂ) = 0 := by
  have hcoe : (zfUnnormBeam beta0 lam theta0 theta x : Fin N → ℂ) =
      zfProjector lam theta x *ᵥ (fun n ↦ star (mainChannel beta0 lam theta0 x n)) := rfl
  rw [hcoe, Matrix.mulVec_mulVec, zfProjector_def, Matrix.mul_sub, Matrix.mul_one]
  have hmul : (eavesMat lam theta x)ᴴ *
      (eavesMat lam theta x * (zfGramMat lam theta x)⁻¹ * (eavesMat lam theta x)ᴴ) =
      (eavesMat lam theta x)ᴴ := by
    calc (eavesMat lam theta x)ᴴ *
          (eavesMat lam theta x * (zfGramMat lam theta x)⁻¹ * (eavesMat lam theta x)ᴴ)
        = zfGramMat lam theta x * (zfGramMat lam theta x)⁻¹ * (eavesMat lam theta x)ᴴ := by
            simp only [zfGramMat_def, Matrix.mul_assoc]
      _ = (eavesMat lam theta x)ᴴ := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  rw [hmul, sub_self, Matrix.zero_mulVec]

/-- Exact zero-forcing nulling of each eavesdropper LoS steering vector for `zfUnnormBeam`. -/
theorem steeringVec_dotProduct_zfUnnormBeam {N M : ℕ} (beta0 lam theta0 : ℝ)
    {theta : Fin M → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hdet : IsUnit (zfGramMat lam theta x).det) (i : Fin M) :
    steeringVec lam (theta i) x ⬝ᵥ (zfUnnormBeam beta0 lam theta0 theta x : Fin N → ℂ) = 0 := by
  have hi := congrFun (conjTranspose_eavesMat_mulVec_zfUnnormBeam beta0 lam theta0 hdet) i
  rw [Matrix.mulVec, Pi.zero_apply] at hi
  simpa only [dotProduct, conjTranspose_eavesMat_apply] using hi

/-- Exact zero-forcing nulling of each eavesdropper LoS steering vector for `zfBeamformer`. -/
theorem steeringVec_dotProduct_zfBeamformer {N M : ℕ} (beta0 lam theta0 : ℝ)
    {theta : Fin M → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hdet : IsUnit (zfGramMat lam theta x).det) (i : Fin M) :
    steeringVec lam (theta i) x ⬝ᵥ (zfBeamformer beta0 lam theta0 theta x : Fin N → ℂ) = 0 := by
  have hcoe : (zfBeamformer beta0 lam theta0 theta x : Fin N → ℂ) =
      ((‖zfUnnormBeam beta0 lam theta0 theta x‖⁻¹ : ℝ) : ℂ) •
        (zfUnnormBeam beta0 lam theta0 theta x : Fin N → ℂ) := rfl
  rw [hcoe, dotProduct_smul, steeringVec_dotProduct_zfUnnormBeam beta0 lam theta0 hdet i,
    smul_zero]

/-- Exact zero-forcing LoS gain nulling $|\overline{\mathbf{h}}_i(\mathbf{x})
\mathbf{w}_{\mathrm{ZF}}(\mathbf{x})|^2 = 0$ for all $i$. -/
theorem beamGain_steeringVec_zfBeamformer {N M : ℕ} (beta0 lam theta0 : ℝ)
    {theta : Fin M → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hdet : IsUnit (zfGramMat lam theta x).det) (i : Fin M) :
    beamGain (steeringVec lam (theta i) x) (zfBeamformer beta0 lam theta0 theta x) = 0 := by
  rw [beamGain_def, steeringVec_dotProduct_zfBeamformer beta0 lam theta0 hdet i, norm_zero,
    sq_eq_zero_iff]

/-- Complex inner pairing $\mathbf{h}_0(\mathbf{x})\mathbf{w}(\mathbf{x}) = \beta_0 N -
\Theta(\mathbf{x})$. -/
theorem mainChannel_dotProduct_zfUnnormBeam {N M : ℕ} {beta0 : ℝ} (hb0 : 0 ≤ beta0)
    (lam theta0 : ℝ) (theta : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    mainChannel beta0 lam theta0 x ⬝ᵥ
        (zfUnnormBeam beta0 lam theta0 theta x : Fin N → ℂ) =
      ((beta0 * (N : ℝ) - zfLoss beta0 lam theta0 theta x : ℝ) : ℂ) := by
  let h0 : Fin N → ℂ := mainChannel beta0 lam theta0 x
  let h0Star : Fin N → ℂ := fun n ↦ star (h0 n)
  have hcoe : (zfUnnormBeam beta0 lam theta0 theta x : Fin N → ℂ) =
      zfProjector lam theta x *ᵥ h0Star := rfl
  have hid : h0 ⬝ᵥ h0Star = ((beta0 * (N : ℝ) : ℝ) : ℂ) := by
    have hsum : h0 ⬝ᵥ h0Star = ∑ n : Fin N, ((‖h0 n‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      change h0 n * star (h0 n) = ((‖h0 n‖ ^ 2 : ℝ) : ℂ)
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, ← Complex.star_def,
        mul_comm]
    rw [hsum, ← Complex.ofReal_sum, sum_normSq_mainChannel hb0]
  have hproj : h0 ⬝ᵥ ((eavesMat lam theta x * (zfGramMat lam theta x)⁻¹ *
      (eavesMat lam theta x)ᴴ) *ᵥ h0Star) = ((zfLoss beta0 lam theta0 theta x : ℝ) : ℂ) := by
    rw [ofReal_zfLoss, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hv : (h0 ᵥ* eavesMat lam theta x) i = eavesCouplingRow beta0 lam theta0 theta x 0 i :=
      rfl
    have hr : ((zfGramMat lam theta x)⁻¹ *ᵥ ((eavesMat lam theta x)ᴴ *ᵥ h0Star)) i =
        ((zfGramMat lam theta x)⁻¹ * (eavesCouplingRow beta0 lam theta0 theta x)ᴴ) i 0 := by
      rw [Matrix.mulVec, dotProduct, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [conjTranspose_eavesCouplingRow_apply]
    rw [hv, hr]
  rw [hcoe, zfProjector_def, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hid, hproj,
    Complex.ofReal_sub]

/-- Squared norm of the unnormalized ZF beamformer equals $\beta_0 N - \Theta(\mathbf{x})$ when
$\mathbf{H}^H\mathbf{H}$ is invertible. -/
theorem norm_sq_zfUnnormBeam {N M : ℕ} {beta0 : ℝ} (hb0 : 0 ≤ beta0) (lam theta0 : ℝ)
    {theta : Fin M → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hdet : IsUnit (zfGramMat lam theta x).det) :
    ‖zfUnnormBeam beta0 lam theta0 theta x‖ ^ 2 =
      beta0 * (N : ℝ) - zfLoss beta0 lam theta0 theta x := by
  let w := zfUnnormBeam beta0 lam theta0 theta x
  let P := zfProjector lam theta x
  let h0 : Fin N → ℂ := mainChannel beta0 lam theta0 x
  let h0Star : Fin N → ℂ := fun n ↦ star (h0 n)
  have hPherm : P.IsHermitian :=
    Matrix.isHermitian_one.sub (Matrix.isHermitian_mul_mul_conjTranspose _
      (zfGramMat_inv_isHermitian lam theta x))
  have hPidem : P * P = P := by
    let H := eavesMat lam theta x; let G := zfGramMat lam theta x
    have hQ : (H * G⁻¹ * Hᴴ) * (H * G⁻¹ * Hᴴ) = H * G⁻¹ * Hᴴ := by
      calc (H * G⁻¹ * Hᴴ) * (H * G⁻¹ * Hᴴ)
          = H * (G⁻¹ * ((Hᴴ * H) * G⁻¹)) * Hᴴ := by simp only [Matrix.mul_assoc]
        _ = H * (G⁻¹ * (G * G⁻¹)) * Hᴴ := rfl
        _ = H * G⁻¹ * Hᴴ := by rw [Matrix.mul_nonsing_inv G hdet, Matrix.mul_one]
    rw [show P = 1 - H * G⁻¹ * Hᴴ from rfl]
    calc (1 - H * G⁻¹ * Hᴴ) * (1 - H * G⁻¹ * Hᴴ)
        = 1 - H * G⁻¹ * Hᴴ - H * G⁻¹ * Hᴴ + (H * G⁻¹ * Hᴴ) * (H * G⁻¹ * Hᴴ) := by noncomm_ring
      _ = 1 - H * G⁻¹ * Hᴴ := by rw [hQ]; noncomm_ring
  have hnorm : ((‖w‖ ^ 2 : ℝ) : ℂ) = star (w : Fin N → ℂ) ⬝ᵥ (w : Fin N → ℂ) := by
    rw [EuclideanSpace.norm_sq_eq (𝕜 := ℂ), Complex.ofReal_sum, dotProduct]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    change ((‖w n‖ ^ 2 : ℝ) : ℂ) = star (w n) * w n
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  have hdot : star (w : Fin N → ℂ) ⬝ᵥ (w : Fin N → ℂ) = h0 ⬝ᵥ (w : Fin N → ℂ) := by
    have hcoe : (w : Fin N → ℂ) = P *ᵥ h0Star := rfl
    have hsh : star h0Star = h0 := by ext n; simp [h0Star]
    rw [hcoe, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hsh, hPherm.eq,
      hPidem, ← Matrix.dotProduct_mulVec]
  have hre := congrArg Complex.re
    (hnorm.trans (hdot.trans (mainChannel_dotProduct_zfUnnormBeam hb0 lam theta0 theta x)))
  simpa only [Complex.ofReal_re] using hre

/-- Upper bound $\Theta(\mathbf{x}) \le \beta_0 N$ for $0 \le \beta_0$ and invertible Gram
matrix. -/
theorem zfLoss_le {N M : ℕ} {beta0 : ℝ} (hb0 : 0 ≤ beta0) (lam theta0 : ℝ)
    {theta : Fin M → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hdet : IsUnit (zfGramMat lam theta x).det) :
    zfLoss beta0 lam theta0 theta x ≤ beta0 * (N : ℝ) := by
  have hsq : 0 ≤ beta0 * (N : ℝ) - zfLoss beta0 lam theta0 theta x := by
    rw [← norm_sq_zfUnnormBeam hb0 lam theta0 hdet]; exact sq_nonneg _
  linarith

/-- Characterization `zfUnnormBeam ≠ 0 ↔ zfLoss < beta0 * N` under `0 ≤ beta0` and invertible
Gram matrix. -/
theorem zfUnnormBeam_ne_zero_iff {N M : ℕ} {beta0 : ℝ} (hb0 : 0 ≤ beta0) (lam theta0 : ℝ)
    {theta : Fin M → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hdet : IsUnit (zfGramMat lam theta x).det) :
    zfUnnormBeam beta0 lam theta0 theta x ≠ 0 ↔
      zfLoss beta0 lam theta0 theta x < beta0 * (N : ℝ) := by
  rw [norm_pos_iff.symm]
  have hsq : 0 < ‖zfUnnormBeam beta0 lam theta0 theta x‖ ↔
      0 < ‖zfUnnormBeam beta0 lam theta0 theta x‖ ^ 2 :=
    ⟨fun h ↦ sq_pos_of_pos h,
      fun h ↦ by nlinarith [norm_nonneg (zfUnnormBeam beta0 lam theta0 theta x)]⟩
  rw [hsq, norm_sq_zfUnnormBeam hb0 lam theta0 hdet, sub_pos]

/-- Eq. (38): main-channel beamforming gain of `zfBeamformer` equals
$\beta_0 N - \Theta(\mathbf{x})$. -/
theorem beamGain_mainChannel_zfBeamformer {N M : ℕ} {beta0 : ℝ} (hb0 : 0 ≤ beta0)
    (lam theta0 : ℝ) {theta : Fin M → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hdet : IsUnit (zfGramMat lam theta x).det)
    (hw : zfUnnormBeam beta0 lam theta0 theta x ≠ 0) :
    beamGain (mainChannel beta0 lam theta0 x) (zfBeamformer beta0 lam theta0 theta x) =
      beta0 * (N : ℝ) - zfLoss beta0 lam theta0 theta x := by
  let w := zfUnnormBeam beta0 lam theta0 theta x
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hcoe : (zfBeamformer beta0 lam theta0 theta x : Fin N → ℂ) =
      ((‖w‖⁻¹ : ℝ) : ℂ) • (w : Fin N → ℂ) := rfl
  rw [beamGain_def, hcoe, dotProduct_smul, smul_eq_mul,
    mainChannel_dotProduct_zfUnnormBeam hb0 lam theta0 theta x,
    ← norm_sq_zfUnnormBeam hb0 lam theta0 hdet]
  have hprod : ((‖w‖⁻¹ : ℝ) : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ) = ((‖w‖ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1; field_simp [hw_pos.ne']
  rw [hprod, Complex.norm_real, Real.norm_of_nonneg hw_pos.le,
    norm_sq_zfUnnormBeam hb0 lam theta0 hdet]

/-- Eq. (38) under `zfLoss < beta0 * N`. -/
theorem beamGain_mainChannel_zfBeamformer_of_lt {N M : ℕ} {beta0 : ℝ} (hb0 : 0 ≤ beta0)
    (lam theta0 : ℝ) {theta : Fin M → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hdet : IsUnit (zfGramMat lam theta x).det)
    (hlt : zfLoss beta0 lam theta0 theta x < beta0 * (N : ℝ)) :
    beamGain (mainChannel beta0 lam theta0 x) (zfBeamformer beta0 lam theta0 theta x) =
      beta0 * (N : ℝ) - zfLoss beta0 lam theta0 theta x :=
  beamGain_mainChannel_zfBeamformer hb0 lam theta0 hdet
    ((zfUnnormBeam_ne_zero_iff hb0 lam theta0 hdet).2 hlt)

private theorem eavesTotalPower_zfBeamformer {N M : ℕ} (beta0 lam theta0 : ℝ) (K beta : Fin M → ℝ)
    {theta : Fin M → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hdet : IsUnit (zfGramMat lam theta x).det) (i : Fin M) :
    eavesTotalPower K beta lam theta (zfBeamformer beta0 lam theta0 theta x) x i =
      beta i / (K i + 1) := by
  change beta i / (K i + 1) *
      (K i * beamGain (steeringVec lam (theta i) x) (zfBeamformer beta0 lam theta0 theta x) + 1) =
    beta i / (K i + 1)
  rw [beamGain_steeringVec_zfBeamformer beta0 lam theta0 hdet i]; ring

/-- Under ZF nulling, `gammaShape` reduces to the constant $\psi_1$. -/
theorem gammaShape_zfBeamformer {N M : ℕ} (beta0 lam theta0 : ℝ) (K beta : Fin M → ℝ)
    {theta : Fin M → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hdet : IsUnit (zfGramMat lam theta x).det) :
    gammaShape K beta lam theta (zfBeamformer beta0 lam theta0 theta x) x =
      (∑ i : Fin M, beta i / (K i + 1)) ^ 2 / ∑ i : Fin M, (beta i / (K i + 1)) ^ 2 := by
  change (∑ i : Fin M, eavesTotalPower K beta lam theta
      (zfBeamformer beta0 lam theta0 theta x) x i) ^ 2 /
      (∑ i : Fin M, (beta i / (K i + 1)) ^ 2 *
        (2 * K i * beamGain (steeringVec lam (theta i) x)
          (zfBeamformer beta0 lam theta0 theta x) + 1)) = _
  simp_rw [eavesTotalPower_zfBeamformer beta0 lam theta0 K beta hdet,
    beamGain_steeringVec_zfBeamformer beta0 lam theta0 hdet, mul_zero, zero_add, mul_one]

private theorem outageThreshold_zfBeamformer {N M : ℕ} {beta0 : ℝ} (hb0 : 0 ≤ beta0)
    (Pa sigmaSq Rs theta0 lam : ℝ) {theta : Fin M → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hdet : IsUnit (zfGramMat lam theta x).det)
    (hlt : zfLoss beta0 lam theta0 theta x < beta0 * (N : ℝ)) :
    outageThreshold Pa sigmaSq Rs beta0 lam theta0 (zfBeamformer beta0 lam theta0 theta x) x =
      (sigmaSq / Pa) * (Pa * (beta0 * (N : ℝ) - zfLoss beta0 lam theta0 theta x) /
        (sigmaSq * (2 : ℝ) ^ Rs) + 1 / (2 : ℝ) ^ Rs - 1) := by
  change (sigmaSq / Pa) * (Pa * beamGain (mainChannel beta0 lam theta0 x)
      (zfBeamformer beta0 lam theta0 theta x) / (sigmaSq * (2 : ℝ) ^ Rs) + 1 / (2 : ℝ) ^ Rs - 1) =
    _
  rw [beamGain_mainChannel_zfBeamformer_of_lt hb0 lam theta0 hdet hlt]

/-- Under ZF nulling and `zfLoss < beta0 * N`, `gammaArg` reduces to an affine strictly
decreasing function of `zfLoss`. -/
theorem gammaArg_zfBeamformer {N M : ℕ} {beta0 : ℝ} (hb0 : 0 ≤ beta0)
    (Pa sigmaSq Rs theta0 lam : ℝ) (K beta : Fin M → ℝ) {theta : Fin M → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hdet : IsUnit (zfGramMat lam theta x).det)
    (hlt : zfLoss beta0 lam theta0 theta x < beta0 * (N : ℝ)) :
    gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta
        (zfBeamformer beta0 lam theta0 theta x) x =
      ((∑ i : Fin M, beta i / (K i + 1)) / ∑ i : Fin M, (beta i / (K i + 1)) ^ 2) *
        ((sigmaSq / Pa) * (Pa * (beta0 * (N : ℝ) - zfLoss beta0 lam theta0 theta x) /
          (sigmaSq * (2 : ℝ) ^ Rs) + 1 / (2 : ℝ) ^ Rs - 1)) := by
  change (∑ i : Fin M, eavesTotalPower K beta lam theta
      (zfBeamformer beta0 lam theta0 theta x) x i) /
      (∑ i : Fin M, (beta i / (K i + 1)) ^ 2 *
        (2 * K i * beamGain (steeringVec lam (theta i) x)
          (zfBeamformer beta0 lam theta0 theta x) + 1)) *
      outageThreshold Pa sigmaSq Rs beta0 lam theta0
        (zfBeamformer beta0 lam theta0 theta x) x = _
  simp_rw [eavesTotalPower_zfBeamformer beta0 lam theta0 K beta hdet,
    beamGain_steeringVec_zfBeamformer beta0 lam theta0 hdet, mul_zero, zero_add, mul_one]
  rw [outageThreshold_zfBeamformer hb0 Pa sigmaSq Rs theta0 lam hdet hlt]

private theorem zfGammaScale_pos {M : ℕ} (hM : 0 < M) {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i) :
    0 < (∑ i : Fin M, beta i / (K i + 1)) / ∑ i : Fin M, (beta i / (K i + 1)) ^ 2 := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  exact div_pos (Finset.sum_pos (fun i _ ↦ div_pos (hb i) (by linarith [hK i]))
      Finset.univ_nonempty)
    (Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (div_pos (hb i) (by linarith [hK i])))
      Finset.univ_nonempty)

private theorem gammaArg_zfBeamformer_le_iff {N M : ℕ} {Pa sigmaSq Rs beta0 : ℝ}
    (hPa : 0 < Pa) (hsig : 0 < sigmaSq) (hM : 0 < M) {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i) (hb0 : 0 ≤ beta0) (theta0 lam : ℝ)
    {theta : Fin M → ℝ} {x x' : EuclideanSpace ℝ (Fin N)}
    (hx : IsUnit (zfGramMat lam theta x).det) (hx' : IsUnit (zfGramMat lam theta x').det)
    (hlx : zfLoss beta0 lam theta0 theta x < beta0 * (N : ℝ))
    (hlx' : zfLoss beta0 lam theta0 theta x' < beta0 * (N : ℝ)) :
    gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta
        (zfBeamformer beta0 lam theta0 theta x') x' ≤
      gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta
        (zfBeamformer beta0 lam theta0 theta x) x ↔
      zfLoss beta0 lam theta0 theta x ≤ zfLoss beta0 lam theta0 theta x' := by
  rw [gammaArg_zfBeamformer hb0 Pa sigmaSq Rs theta0 lam K beta hx' hlx',
    gammaArg_zfBeamformer hb0 Pa sigmaSq Rs theta0 lam K beta hx hlx]
  have hden : 0 < sigmaSq * (2 : ℝ) ^ Rs := mul_pos hsig (Real.rpow_pos_of_pos two_pos Rs)
  rw [mul_le_mul_iff_right₀ (zfGammaScale_pos hM hK hb),
    mul_le_mul_iff_right₀ (div_pos hsig hPa)]
  constructor <;> intro h
  · have h1 : Pa * (beta0 * (N : ℝ) - zfLoss beta0 lam theta0 theta x') /
          (sigmaSq * (2 : ℝ) ^ Rs) ≤
        Pa * (beta0 * (N : ℝ) - zfLoss beta0 lam theta0 theta x) / (sigmaSq * (2 : ℝ) ^ Rs) :=
      by linarith
    rw [div_le_div_iff_of_pos_right hden, mul_le_mul_iff_right₀ hPa] at h1; linarith
  · have h1 : Pa * (beta0 * (N : ℝ) - zfLoss beta0 lam theta0 theta x') /
          (sigmaSq * (2 : ℝ) ^ Rs) ≤
        Pa * (beta0 * (N : ℝ) - zfLoss beta0 lam theta0 theta x) / (sigmaSq * (2 : ℝ) ^ Rs) := by
      rw [div_le_div_iff_of_pos_right hden, mul_le_mul_iff_right₀ hPa]; linarith
    linarith

/-- Minimizing `zfLoss` implies non-strict ordering of the ZF-evaluated `approxOutageProb`. -/
theorem approxOutageProb_zfBeamformer_le_of_zfLoss_le {N M : ℕ} {Pa sigmaSq Rs beta0 : ℝ}
    (hPa : 0 < Pa) (hsig : 0 < sigmaSq) (hM : 0 < M) {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i) (hb0 : 0 ≤ beta0) (theta0 lam : ℝ)
    {theta : Fin M → ℝ} {x x' : EuclideanSpace ℝ (Fin N)}
    (hx : IsUnit (zfGramMat lam theta x).det) (hx' : IsUnit (zfGramMat lam theta x').det)
    (hlx : zfLoss beta0 lam theta0 theta x < beta0 * (N : ℝ))
    (hlx' : zfLoss beta0 lam theta0 theta x' < beta0 * (N : ℝ))
    (hle : zfLoss beta0 lam theta0 theta x ≤ zfLoss beta0 lam theta0 theta x') :
    approxOutageProb Pa sigmaSq Rs beta0 theta0 lam K beta theta
        (zfBeamformer beta0 lam theta0 theta x) x ≤
      approxOutageProb Pa sigmaSq Rs beta0 theta0 lam K beta theta
        (zfBeamformer beta0 lam theta0 theta x') x' := by
  rw [approxOutageProb_le_iff, gammaShape_zfBeamformer beta0 lam theta0 K beta hx,
    gammaShape_zfBeamformer beta0 lam theta0 K beta hx']
  exact TauCeti.regularizedGamma_monotone _
    ((gammaArg_zfBeamformer_le_iff hPa hsig hM hK hb hb0 theta0 lam hx hx' hlx hlx').2 hle)

/-- Exact (P4) order equivalence between minimizing `approxOutageProb` with `zfBeamformer` and
minimizing `zfLoss` on the positive-threshold region (`0 ≤ outageThreshold`). -/
theorem approxOutageProb_zfBeamformer_le_iff_zfLoss_le {N M : ℕ} {Pa sigmaSq Rs beta0 : ℝ}
    (hPa : 0 < Pa) (hsig : 0 < sigmaSq) (hM : 0 < M) {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i) (hb0 : 0 ≤ beta0) (theta0 lam : ℝ)
    {theta : Fin M → ℝ} {x x' : EuclideanSpace ℝ (Fin N)}
    (hx : IsUnit (zfGramMat lam theta x).det) (hx' : IsUnit (zfGramMat lam theta x').det)
    (hlx : zfLoss beta0 lam theta0 theta x < beta0 * (N : ℝ))
    (hlx' : zfLoss beta0 lam theta0 theta x' < beta0 * (N : ℝ))
    (htx : 0 ≤ outageThreshold Pa sigmaSq Rs beta0 lam theta0
      (zfBeamformer beta0 lam theta0 theta x) x)
    (htx' : 0 ≤ outageThreshold Pa sigmaSq Rs beta0 lam theta0
      (zfBeamformer beta0 lam theta0 theta x') x') :
    approxOutageProb Pa sigmaSq Rs beta0 theta0 lam K beta theta
        (zfBeamformer beta0 lam theta0 theta x) x ≤
      approxOutageProb Pa sigmaSq Rs beta0 theta0 lam K beta theta
        (zfBeamformer beta0 lam theta0 theta x') x' ↔
      zfLoss beta0 lam theta0 theta x ≤ zfLoss beta0 lam theta0 theta x' := by
  have hs : 0 < (∑ i : Fin M, beta i / (K i + 1)) ^ 2 /
      ∑ i : Fin M, (beta i / (K i + 1)) ^ 2 :=
    (gammaShape_zfBeamformer beta0 lam theta0 K beta hx) ▸
      gammaShape_pos hM hK hb lam theta (zfBeamformer beta0 lam theta0 theta x) x
  have ha1 : 0 ≤ gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta
      (zfBeamformer beta0 lam theta0 theta x) x := by
    rw [gammaArg_zfBeamformer hb0 Pa sigmaSq Rs theta0 lam K beta hx hlx]
    exact mul_nonneg (zfGammaScale_pos hM hK hb).le
      ((outageThreshold_zfBeamformer hb0 Pa sigmaSq Rs theta0 lam hx hlx) ▸ htx)
  have ha2 : 0 ≤ gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta
      (zfBeamformer beta0 lam theta0 theta x') x' := by
    rw [gammaArg_zfBeamformer hb0 Pa sigmaSq Rs theta0 lam K beta hx' hlx']
    exact mul_nonneg (zfGammaScale_pos hM hK hb).le
      ((outageThreshold_zfBeamformer hb0 Pa sigmaSq Rs theta0 lam hx' hlx') ▸ htx')
  rw [approxOutageProb_le_iff, gammaShape_zfBeamformer beta0 lam theta0 K beta hx,
    gammaShape_zfBeamformer beta0 lam theta0 K beta hx',
    (TauCeti.strictMonoOn_regularizedGamma hs).le_iff_le ha2 ha1]
  exact gammaArg_zfBeamformer_le_iff hPa hsig hM hK hb hb0 theta0 lam hx hx' hlx hlx'

/-- Every minimizer of `zfLoss` over a ZF-valid set minimizes the ZF-evaluated `approxOutageProb`.
-/
theorem isMinOn_zfLoss_implies_isMinOn_approxOutageProb {N M : ℕ} {Pa sigmaSq Rs beta0 : ℝ}
    (hPa : 0 < Pa) (hsig : 0 < sigmaSq) (hM : 0 < M) {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i) (hb0 : 0 ≤ beta0) (theta0 lam : ℝ)
    (theta : Fin M → ℝ) (S : Set (EuclideanSpace ℝ (Fin N)))
    (hvalid : ∀ y ∈ S, IsUnit (zfGramMat lam theta y).det ∧
      zfLoss beta0 lam theta0 theta y < beta0 * (N : ℝ))
    {x : EuclideanSpace ℝ (Fin N)} (hxS : x ∈ S)
    (hmin : IsMinOn (zfLoss beta0 lam theta0 theta) S x) :
    IsMinOn (fun y ↦ approxOutageProb Pa sigmaSq Rs beta0 theta0 lam K beta theta
      (zfBeamformer beta0 lam theta0 theta y) y) S x := fun y hy ↦
  approxOutageProb_zfBeamformer_le_of_zfLoss_le hPa hsig hM hK hb hb0 theta0 lam
    (hvalid x hxS).1 (hvalid y hy).1 (hvalid x hxS).2 (hvalid y hy).2 (hmin hy)

/-- Problem (P4) minimizer equivalence on a ZF-valid positive-threshold region. -/
theorem isMinOn_approxOutageProb_iff_isMinOn_zfLoss {N M : ℕ} {Pa sigmaSq Rs beta0 : ℝ}
    (hPa : 0 < Pa) (hsig : 0 < sigmaSq) (hM : 0 < M) {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i) (hb0 : 0 ≤ beta0) (theta0 lam : ℝ)
    (theta : Fin M → ℝ) (S : Set (EuclideanSpace ℝ (Fin N)))
    (hvalid : ∀ y ∈ S, IsUnit (zfGramMat lam theta y).det ∧
      zfLoss beta0 lam theta0 theta y < beta0 * (N : ℝ) ∧
      0 ≤ outageThreshold Pa sigmaSq Rs beta0 lam theta0
        (zfBeamformer beta0 lam theta0 theta y) y)
    {x : EuclideanSpace ℝ (Fin N)} (hxS : x ∈ S) :
    IsMinOn (fun y ↦ approxOutageProb Pa sigmaSq Rs beta0 theta0 lam K beta theta
        (zfBeamformer beta0 lam theta0 theta y) y) S x ↔
      IsMinOn (zfLoss beta0 lam theta0 theta) S x :=
  ⟨fun h y hy ↦ (approxOutageProb_zfBeamformer_le_iff_zfLoss_le hPa hsig hM hK hb hb0 theta0 lam
      (hvalid x hxS).1 (hvalid y hy).1 (hvalid x hxS).2.1 (hvalid y hy).2.1
      (hvalid x hxS).2.2 (hvalid y hy).2.2).1 (h hy),
    fun h y hy ↦ (approxOutageProb_zfBeamformer_le_iff_zfLoss_le hPa hsig hM hK hb hb0 theta0 lam
      (hvalid x hxS).1 (hvalid y hy).1 (hvalid x hxS).2.1 (hvalid y hy).2.1
      (hvalid x hxS).2.2 (hvalid y hy).2.2).2 (h hy)⟩

/-! ### Non-vacuity witness (`N = 2, M = 1`) -/

/-- Concrete non-vacuity witness: at $N = 2, M = 1$, `beta0 = 1`, `lam = 1`,
`x = [0, 1] ∈ movingRegion 1 (1 / 2)`, `theta0 = π / 4`, `theta 0 = 0`, the Gram matrix is
invertible and `zfUnnormBeam ≠ 0`. -/
theorem zfBenchmark_nonvacuity_witness :
    ∃ (beta0 lam theta0 : ℝ) (theta : Fin 1 → ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      0 ≤ beta0 ∧ x ∈ movingRegion 1 (1 / 2) ∧
        IsUnit (zfGramMat lam theta x).det ∧
        zfUnnormBeam beta0 lam theta0 theta x ≠ 0 := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let theta : Fin 1 → ℝ := fun _ ↦ 0
  have hgram : zfGramMat 1 theta x = Matrix.of (fun _ _ : Fin 1 ↦ (2 : ℂ)) := by
    ext i j; fin_cases i; fin_cases j
    rw [zfGramMat_def, Matrix.mul_apply]
    simp [steeringVec_apply, theta]
  have hdet : IsUnit (zfGramMat 1 theta x).det := by
    rw [hgram, Matrix.det_fin_one]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  refine ⟨1, 1, Real.pi / 4, theta, x, zero_le_one, ?_, hdet, ?_⟩
  · rw [mem_movingRegion_iff]
    have h0l : movingLower (N := 2) 1 (1 / 2) 0 = 0 := movingLower_zero 1 (1 / 2)
    have h1u : movingUpper (N := 2) 1 (1 / 2) 1 = 1 := movingUpper_last (by norm_num) 1 (1 / 2)
    have h0w := movingUpper_sub_movingLower (N := 2) 1 (1 / 2) 0
    have hgap : movingLower (N := 2) 1 (1 / 2) 1 - movingUpper (N := 2) 1 (1 / 2) 0 = 1 / 2 := by
      simpa using movingLower_succ_sub_movingUpper (N := 2) 1 (1 / 2) 0 (by norm_num)
    intro i; fin_cases i
    · change movingLower (N := 2) 1 (1 / 2) 0 ≤ (0 : ℝ) ∧
        (0 : ℝ) ≤ movingUpper (N := 2) 1 (1 / 2) 0
      constructor <;> linarith
    · change movingLower (N := 2) 1 (1 / 2) 1 ≤ (1 : ℝ) ∧
        (1 : ℝ) ≤ movingUpper (N := 2) 1 (1 / 2) 1
      constructor <;> linarith
  · rw [zfUnnormBeam_ne_zero_iff zero_le_one 1 (Real.pi / 4) hdet]
    have hgramInv : (zfGramMat 1 theta x)⁻¹ =
        Matrix.of (fun _ _ : Fin 1 ↦ ((1 / 2 : ℝ) : ℂ)) := by
      ext i j; fin_cases i; fin_cases j
      rw [Matrix.inv_def, hgram]; simp [Matrix.adjugate_fin_one]
    let phi : ℝ := 2 * Real.pi * Real.sin (Real.pi / 4)
    have hphi : phi = Real.pi * Real.sqrt 2 := by dsimp [phi]; rw [Real.sin_pi_div_four]; ring
    have hcos : Real.cos phi ≤ 0 := by
      rw [hphi]
      have h1 : (1 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      have h2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [Real.pi_pos, h1])
        (by nlinarith [Real.pi_pos, h2])
    have hrow : eavesCouplingRow 1 1 (Real.pi / 4) theta x 0 0 =
        1 + Complex.exp (Complex.I * ↑phi) := by
      rw [eavesCouplingRow_apply]; simp [Fin.sum_univ_two, x, theta, phi]
    have hloss : zfLoss 1 1 (Real.pi / 4) theta x = 1 + Real.cos phi := by
      rw [zfLoss_def]
      simp only [Matrix.mul_apply, Fin.sum_univ_one, hgramInv, Matrix.of_apply,
        Matrix.conjTranspose_apply, hrow]
      have hnorm : (1 + Complex.exp (Complex.I * ↑phi)) * ((1 / 2 : ℝ) : ℂ) *
          star (1 + Complex.exp (Complex.I * ↑phi)) =
          ((1 / 2 : ℝ) : ℂ) * ((‖1 + Complex.exp (Complex.I * ↑phi)‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm _ ((1 / 2 : ℝ) : ℂ), mul_assoc]
        congr 1; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
          Complex.star_def, mul_comm]
      have hsq : ‖1 + Complex.exp (Complex.I * ↑phi)‖ ^ 2 = 2 + 2 * Real.cos phi := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
        rw [show (Complex.exp (Complex.I * ↑phi)).re = Real.cos phi by
            rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re],
          show (Complex.exp (Complex.I * ↑phi)).im = Real.sin phi by
            rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]]
        nlinarith [Real.cos_sq_add_sin_sq phi]
      rw [hnorm, ← Complex.ofReal_mul, Complex.ofReal_re, hsq]; ring
    rw [hloss]; norm_num; linarith

/-- Joint $N = 3, M = 2$ non-vacuity witness satisfying all standing system hypotheses and all
three validity conditions of `isMinOn_approxOutageProb_iff_isMinOn_zfLoss` simultaneously. -/
theorem zfBenchmark_joint_nonvacuity_witness :
    let theta : Fin 2 → ℝ := ![Real.pi / 2, 0]
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 3 / 2, 5 / 2]
    let K : Fin 2 → ℝ := ![1, 1]
    let beta : Fin 2 → ℝ := ![1, 1]
    (2 + 1 ≤ (3 : ℕ)) ∧ ((3 : ℝ) - 1) * (1 / 2 : ℝ) < 3 ∧
      (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧
      (∀ i : Fin 2, 0 ≤ K i) ∧ (∀ i : Fin 2, 0 < beta i) ∧ theta 0 ≠ theta 1 ∧
      x ∈ movingRegion (N := 3) 3 (1 / 2) ∧ IsUnit (zfGramMat 1 theta x).det ∧
      zfLoss 1 1 (Real.pi / 6) theta x < (1 : ℝ) * 3 ∧
      0 ≤ outageThreshold 1 1 1 1 1 (Real.pi / 6)
        (zfBeamformer 1 1 (Real.pi / 6) theta x) x := by
  intro theta x K beta
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hx : x ∈ movingRegion (N := 3) 3 (1 / 2) := by
    rw [mem_movingRegion_iff]
    intro i; fin_cases i <;> simp only [movingLower_def, movingUpper_def, x] <;> norm_num
  have hexp_odd : ∀ k : ℕ, Odd k → Complex.exp (Complex.I * ↑((k : ℝ) * Real.pi)) = -1 := by
    intro k hk
    rw [show Complex.I * ↑((k : ℝ) * Real.pi) = (k : ℕ) * (↑Real.pi * Complex.I) by
        push_cast; ring,
      Complex.exp_nat_mul, Complex.exp_pi_mul_I, hk.neg_one_pow]
  have hexp_p32 : Complex.exp (Complex.I * ↑(3 * Real.pi / 2)) = -Complex.I := by
    rw [show Complex.I * ↑(3 * Real.pi / 2) =
        ↑Real.pi * Complex.I + ↑Real.pi / 2 * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]; ring
  have hexp_n32 : Complex.exp (Complex.I * ↑(-(3 * Real.pi / 2))) = Complex.I := by
    rw [show Complex.I * ↑(-(3 * Real.pi / 2)) = -(Complex.I * ↑(3 * Real.pi / 2)) by
        push_cast; ring,
      Complex.exp_neg, hexp_p32]; simp [Complex.inv_I]
  have hexp_p52 : Complex.exp (Complex.I * ↑(5 * Real.pi / 2)) = Complex.I := by
    rw [show Complex.I * ↑(5 * Real.pi / 2) =
        (2 * ↑Real.pi) * Complex.I + ↑Real.pi / 2 * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, Complex.exp_pi_div_two_mul_I, one_mul]
  have hexp_n52 : Complex.exp (Complex.I * ↑(-(5 * Real.pi / 2))) = -Complex.I := by
    rw [show Complex.I * ↑(-(5 * Real.pi / 2)) = -(Complex.I * ↑(5 * Real.pi / 2)) by
        push_cast; ring,
      Complex.exp_neg, hexp_p52]; simp [Complex.inv_I]
  have hH : eavesMat 1 theta x = !![1, 1; -1, 1; -1, 1] := by
    ext n i; fin_cases n <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, eavesMat_apply,
        steeringVec_apply, theta, x, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.sin_pi_div_two, Real.sin_zero,
        mul_one, mul_zero, div_one, Complex.ofReal_zero, Complex.exp_zero, star_one]
    · rw [show (2 * Real.pi * (3 / 2 : ℝ)) = ((3 : ℕ) : ℝ) * Real.pi by norm_num; ring,
        hexp_odd 3 (by decide)]; simp
    · rw [show (2 * Real.pi * (5 / 2 : ℝ)) = ((5 : ℕ) : ℝ) * Real.pi by norm_num; ring,
        hexp_odd 5 (by decide)]; simp
  have hgram : zfGramMat 1 theta x = !![3, -1; -1, 3] := by
    rw [zfGramMat_def, hH]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hdet_eq : (zfGramMat 1 theta x).det = 8 := by
    rw [hgram, Matrix.det_fin_two]; simp; norm_num
  have hdet : IsUnit (zfGramMat 1 theta x).det := by
    rw [hdet_eq]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hinv : (zfGramMat 1 theta x)⁻¹ = (1 / 8 : ℂ) • !![3, 1; 1, 3] := by
    rw [Matrix.inv_def, hdet_eq, hgram, Ring.inverse_eq_inv']
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
  have hrow : eavesCouplingRow 1 1 (Real.pi / 6) theta x = !![1, 1] := by
    ext j i; fin_cases j; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, eavesCouplingRow_apply, Fin.sum_univ_three,
        theta, x, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Real.sin_pi_div_six, Real.sin_pi_div_two, Real.sin_zero,
        Real.sqrt_one, Complex.ofReal_one, one_mul, mul_zero, zero_mul, div_one,
        Complex.ofReal_zero, Complex.exp_zero, sub_zero]
    · rw [show 2 * Real.pi * (3 / 2 : ℝ) * (1 / 2 - 1) = -(3 * Real.pi / 2) by ring,
        show 2 * Real.pi * (5 / 2 : ℝ) * (1 / 2 - 1) = -(5 * Real.pi / 2) by ring,
        hexp_n32, hexp_n52]; ring
    · rw [show 2 * Real.pi * (3 / 2 : ℝ) * (1 / 2) = 3 * Real.pi / 2 by ring,
        show 2 * Real.pi * (5 / 2 : ℝ) * (1 / 2) = 5 * Real.pi / 2 by ring,
        hexp_p32, hexp_p52]; ring
  have hloss : zfLoss 1 1 (Real.pi / 6) theta x = 1 := by
    rw [zfLoss_def, hrow, hinv]; simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hgain : beamGain (mainChannel 1 1 (Real.pi / 6) x)
      (zfBeamformer 1 1 (Real.pi / 6) theta x) = 2 := by
    rw [beamGain_mainChannel_zfBeamformer_of_lt zero_le_one 1 (Real.pi / 6) hdet
      (by rw [hloss]; norm_num), hloss]; norm_num
  have hth : outageThreshold 1 1 1 1 1 (Real.pi / 6)
      (zfBeamformer 1 1 (Real.pi / 6) theta x) x = 1 / 2 := by
    rw [outageThreshold_def, hgain]; norm_num
  refine ⟨by norm_num, by norm_num, one_pos, one_pos, one_pos,
    fun i ↦ by fin_cases i <;> norm_num [K], fun i ↦ by fin_cases i <;> norm_num [beta],
    ?_, hx, hdet, by rw [hloss]; norm_num, by rw [hth]; norm_num⟩
  simp only [theta, Matrix.cons_val_zero, Matrix.cons_val_one]; exact div_ne_zero hpi two_ne_zero

/-! ### Corollary 2: Coordinate derivatives and closed-form gradient (Eqs. 42–47) -/

/-- Closed-form partial derivative $\partial \mathbf{h}(\mathbf{x}) / \partial x_n \in
\mathbb{C}^{1 \times M}$ (lines 915–920). -/
def eavesCouplingRowDeriv {N M : ℕ} (beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) : Matrix (Fin 1) (Fin M) ℂ :=
  Matrix.of fun _ i ↦ (Real.sqrt beta0 : ℂ) * ((2 * Real.pi / lam : ℝ) : ℂ) *
    ((Real.sin theta0 - Real.sin (theta i) : ℝ) : ℂ) * Complex.exp (Complex.I *
      ↑(2 * Real.pi / lam * x n * (Real.sin theta0 - Real.sin (theta i)) + Real.pi / 2))

/-- Definitional unfolding of `eavesCouplingRowDeriv`. -/
theorem eavesCouplingRowDeriv_def {N M : ℕ} (beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    eavesCouplingRowDeriv beta0 lam theta0 theta x n = Matrix.of fun _ i ↦
      (Real.sqrt beta0 : ℂ) * ((2 * Real.pi / lam : ℝ) : ℂ) *
        ((Real.sin theta0 - Real.sin (theta i) : ℝ) : ℂ) * Complex.exp (Complex.I *
          ↑(2 * Real.pi / lam * x n * (Real.sin theta0 - Real.sin (theta i)) +
            Real.pi / 2)) := rfl

/-- Entrywise evaluation of `eavesCouplingRowDeriv`. -/
@[simp, grind =]
theorem eavesCouplingRowDeriv_apply {N M : ℕ} (beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) (j : Fin 1) (i : Fin M) :
    eavesCouplingRowDeriv beta0 lam theta0 theta x n j i =
      (Real.sqrt beta0 : ℂ) * ((2 * Real.pi / lam : ℝ) : ℂ) *
        ((Real.sin theta0 - Real.sin (theta i) : ℝ) : ℂ) * Complex.exp (Complex.I *
          ↑(2 * Real.pi / lam * x n * (Real.sin theta0 - Real.sin (theta i)) +
            Real.pi / 2)) := rfl

/-- Closed-form partial derivative $\partial \mathbf{H}(\mathbf{x}) / \partial x_n \in
\mathbb{C}^{N \times M}$ (lines 927–945). -/
def eavesMatDeriv {N M : ℕ} (lam : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) : Matrix (Fin N) (Fin M) ℂ :=
  Matrix.of fun k i ↦ if k = n then ((2 * Real.pi / lam : ℝ) : ℂ) *
    ((Real.sin (theta i) : ℝ) : ℂ) * Complex.exp (-(Complex.I *
      ↑(2 * Real.pi / lam * x n * Real.sin (theta i) + Real.pi / 2))) else 0

/-- Definitional unfolding of `eavesMatDeriv`. -/
theorem eavesMatDeriv_def {N M : ℕ} (lam : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    eavesMatDeriv lam theta x n = Matrix.of fun k i ↦ if k = n then
      ((2 * Real.pi / lam : ℝ) : ℂ) * ((Real.sin (theta i) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * ↑(2 * Real.pi / lam * x n * Real.sin (theta i) +
          Real.pi / 2))) else 0 := rfl

/-- Entrywise evaluation of `eavesMatDeriv`. -/
@[simp, grind =]
theorem eavesMatDeriv_apply {N M : ℕ} (lam : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (n k : Fin N) (i : Fin M) :
    eavesMatDeriv lam theta x n k i = if k = n then ((2 * Real.pi / lam : ℝ) : ℂ) *
      ((Real.sin (theta i) : ℝ) : ℂ) * Complex.exp (-(Complex.I *
        ↑(2 * Real.pi / lam * x n * Real.sin (theta i) + Real.pi / 2))) else 0 := rfl

private theorem hasDerivAt_cexp_linear_phase (a b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * ↑(a * t + b)))
      ((a : ℂ) * Complex.exp (Complex.I * ↑(a * 0 + b + Real.pi / 2))) 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a * t + b) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).add_const b
  have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * ↑(a * t + b)) (Complex.I * (a : ℂ)) 0 := by
    simpa only [Function.comp_def, mul_comm, Complex.ofRealCLM_apply] using
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h1).const_mul Complex.I)
  have hexp := (Complex.hasDerivAt_exp (Complex.I * ↑(a * 0 + b))).comp 0 hlin
  change HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * ↑(a * t + b)))
    (Complex.exp (Complex.I * ↑(a * 0 + b)) * (Complex.I * (a : ℂ))) 0 at hexp
  refine hexp.congr_deriv ?_
  have hsum : Complex.I * ↑(a * 0 + b + Real.pi / 2) =
      Complex.I * ↑(a * 0 + b) + Complex.I * ↑(Real.pi / 2) := by push_cast; ring
  have hpi : Complex.exp (Complex.I * ↑(Real.pi / 2)) = Complex.I := by
    push_cast; rw [mul_comm, Complex.exp_pi_div_two_mul_I]
  rw [hsum, Complex.exp_add, hpi]; ring

private theorem hasDerivAt_cexp_neg_linear_phase (a b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (-(Complex.I * ↑(a * t + b))))
      ((a : ℂ) * Complex.exp (-(Complex.I * ↑(a * 0 + b + Real.pi / 2)))) 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a * t + b) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).add_const b
  have hlin0 : HasDerivAt (fun t : ℝ ↦ (-Complex.I) * ↑(a * t + b))
      ((-Complex.I) * (a : ℂ)) 0 := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h1).const_mul (-Complex.I))
  have hlin : HasDerivAt (fun t : ℝ ↦ -(Complex.I * ↑(a * t + b)))
      (-(Complex.I * (a : ℂ))) 0 :=
    (hlin0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by ring)).congr_deriv
      (by ring)
  have hexp := (Complex.hasDerivAt_exp (-(Complex.I * ↑(a * 0 + b)))).comp 0 hlin
  change HasDerivAt (fun t : ℝ ↦ Complex.exp (-(Complex.I * ↑(a * t + b))))
    (Complex.exp (-(Complex.I * ↑(a * 0 + b))) * (-(Complex.I * (a : ℂ)))) 0 at hexp
  refine hexp.congr_deriv ?_
  have hnegpi : Complex.exp (-(Complex.I * ↑(Real.pi / 2))) = -Complex.I := by
    rw [Complex.exp_neg, mul_comm]; push_cast
    rw [Complex.exp_pi_div_two_mul_I, inv_eq_of_mul_eq_one_left (by rw [neg_mul, Complex.I_mul_I,
      neg_neg])]
  have hsum : -(Complex.I * ↑(a * 0 + b + Real.pi / 2)) =
      -(Complex.I * ↑(a * 0 + b)) + -(Complex.I * ↑(Real.pi / 2)) := by push_cast; ring
  rw [hsum, Complex.exp_add, hnegpi]; ring

private theorem coordShift_apply {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (n k : Fin N) (t : ℝ) :
    (x + t • EuclideanSpace.single n (1 : ℝ)) k = if k = n then x n + t else x k := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  split_ifs with hk
  · subst hk; ring
  · ring

section MatrixDeriv

open scoped Matrix.Norms.Elementwise

private def matrixOfCLE (p q : ℕ) : (Fin p → Fin q → ℂ) ≃L[ℝ] Matrix (Fin p) (Fin q) ℂ where
  toFun := Matrix.of
  invFun A i j := A i j
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_matrixOf.mpr continuous_id
  continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply_apply i j).comp continuous_id

private theorem hasDerivAt_matrix_of_entries {p q : ℕ}
    {A : ℝ → Matrix (Fin p) (Fin q) ℂ} {A' : Matrix (Fin p) (Fin q) ℂ} {t₀ : ℝ}
    (hA : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) t₀) : HasDerivAt A A' t₀ :=
  (matrixOfCLE p q).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t₀
    (_root_.hasDerivAt_pi.mpr fun i ↦ _root_.hasDerivAt_pi.mpr fun j ↦ hA i j)

private theorem hasDerivAt_matrix_entry {p q : ℕ}
    {A : ℝ → Matrix (Fin p) (Fin q) ℂ} {A' : Matrix (Fin p) (Fin q) ℂ} {t₀ : ℝ}
    (hA : HasDerivAt A A' t₀) (i : Fin p) (j : Fin q) :
    HasDerivAt (fun t ↦ A t i j) (A' i j) t₀ :=
  _root_.hasDerivAt_pi.mp (_root_.hasDerivAt_pi.mp
    ((matrixOfCLE p q).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t₀ hA) i) j

private theorem hasDerivAt_matrix_conjTranspose {p q : ℕ}
    {A : ℝ → Matrix (Fin p) (Fin q) ℂ} {A' : Matrix (Fin p) (Fin q) ℂ} {t₀ : ℝ}
    (hA : HasDerivAt A A' t₀) : HasDerivAt (fun t ↦ (A t)ᴴ) A'ᴴ t₀ :=
  hasDerivAt_matrix_of_entries fun i j ↦ (hasDerivAt_matrix_entry hA j i).star

private theorem hasDerivAt_matrix_mul {p q r : ℕ}
    {A : ℝ → Matrix (Fin p) (Fin q) ℂ} {A' : Matrix (Fin p) (Fin q) ℂ}
    {B : ℝ → Matrix (Fin q) (Fin r) ℂ} {B' : Matrix (Fin q) (Fin r) ℂ}
    {t₀ : ℝ} (hA : HasDerivAt A A' t₀) (hB : HasDerivAt B B' t₀) :
    HasDerivAt (fun t ↦ A t * B t) (A' * B t₀ + A t₀ * B') t₀ := by
  refine hasDerivAt_matrix_of_entries fun i k ↦ ?_
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib, Pi.mul_apply] using
    HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_matrix_entry hA i j).mul (hasDerivAt_matrix_entry hB j k)

private theorem continuousAt_mul_sub_hasDerivAt_complex {g f : ℝ → ℂ} {f' : ℂ} {t₀ : ℝ}
    (hg : ContinuousAt g t₀) (hf : HasDerivAt f f' t₀) :
    HasDerivAt (fun t ↦ g t * (f t - f t₀)) (g t₀ * f') t₀ := by
  rw [hasDerivAt_iff_isLittleO]
  have hdecomp : (fun t : ℝ ↦ g t * (f t - f t₀) - g t₀ * (f t₀ - f t₀) -
      (t - t₀) • (g t₀ * f')) = (fun t : ℝ ↦ g t * (f t - f t₀ - (t - t₀) • f') +
        (g t - g t₀) * ((t - t₀) • f')) := by
    ext t; simp only [sub_self, mul_zero, sub_zero, Complex.real_smul]; ring
  rw [hdecomp]
  have hg_bo : g =O[𝓝 t₀] (fun _ : ℝ ↦ (1 : ℝ)) :=
    hg.norm.isBoundedUnder_le.isBigO_const one_ne_zero
  have hg_lo : (fun t : ℝ ↦ g t - g t₀) =o[𝓝 t₀] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).2 (sub_self (g t₀) ▸ (hg.tendsto.sub_const (g t₀)))
  have hlin_bo : (fun t : ℝ ↦ (t - t₀) • f') =O[𝓝 t₀] (fun t ↦ t - t₀) :=
    Asymptotics.IsBigO.of_bound ‖f'‖ <| Filter.Eventually.of_forall fun t ↦ by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
  have h1 : (fun t : ℝ ↦ g t * (f t - f t₀ - (t - t₀) • f')) =o[𝓝 t₀] (fun t ↦ t - t₀) := by
    simpa only [one_mul] using hg_bo.mul_isLittleO (hasDerivAt_iff_isLittleO.mp hf)
  have h2 : (fun t : ℝ ↦ (g t - g t₀) * ((t - t₀) • f')) =o[𝓝 t₀] (fun t ↦ t - t₀) := by
    simpa only [one_mul] using hg_lo.mul_isBigO hlin_bo
  exact h1.add h2

/-- Coordinate derivative of `eavesCouplingRow` along `t ↦ x + t • e_n` at `t = 0`. -/
theorem hasDerivAt_eavesCouplingRow_coord {N M : ℕ} (beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    HasDerivAt
      (fun t : ℝ ↦ eavesCouplingRow beta0 lam theta0 theta (x + t • EuclideanSpace.single n 1))
      (eavesCouplingRowDeriv beta0 lam theta0 theta x n) 0 := by
  refine hasDerivAt_matrix_of_entries fun j i ↦ ?_
  let c := 2 * Real.pi / lam * (Real.sin theta0 - Real.sin (theta i))
  have heq : (fun t : ℝ ↦
      eavesCouplingRow beta0 lam theta0 theta (x + t • EuclideanSpace.single n 1) j i) =
      fun t : ℝ ↦ (Real.sqrt beta0 : ℂ) * ∑ k : Fin N, if k = n then
        Complex.exp (Complex.I * ↑(c * t + c * x n))
      else Complex.exp (Complex.I * ↑(c * x k)) := by
    ext t; rw [eavesCouplingRow_apply]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coordShift_apply]; split_ifs <;> · congr 3; simp only [c]; ring
  rw [heq]
  have hsingle : ∀ k : Fin N, HasDerivAt
      (fun t : ℝ ↦ if k = n then Complex.exp (Complex.I * ↑(c * t + c * x n))
        else Complex.exp (Complex.I * ↑(c * x k)))
      (if k = n then (c : ℂ) * Complex.exp (Complex.I * ↑(c * 0 + c * x n + Real.pi / 2))
        else 0) 0 := fun k ↦ by
    by_cases hk : k = n
    · subst hk; simp only [↓reduceIte]; exact hasDerivAt_cexp_linear_phase c (c * x k)
    · simp only [hk, ↓reduceIte]; exact hasDerivAt_const 0 _
  have hsum0 : HasDerivAt (fun t : ℝ ↦ ∑ k : Fin N, if k = n then
      Complex.exp (Complex.I * ↑(c * t + c * x n)) else Complex.exp (Complex.I * ↑(c * x k)))
      (∑ k : Fin N, if k = n then
        (c : ℂ) * Complex.exp (Complex.I * ↑(c * 0 + c * x n + Real.pi / 2)) else 0) 0 :=
    HasDerivAt.fun_sum fun k _ ↦ hsingle k
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ k : Fin N, if k = n then
      Complex.exp (Complex.I * ↑(c * t + c * x n)) else Complex.exp (Complex.I * ↑(c * x k)))
      ((c : ℂ) * Complex.exp (Complex.I * ↑(c * 0 + c * x n + Real.pi / 2))) 0 := by
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hsum0
  refine (hsum.const_mul (Real.sqrt beta0 : ℂ)).congr_deriv ?_
  simp only [eavesCouplingRowDeriv_apply, c]
  rw [← mul_assoc]
  congr 1
  · rw [Complex.ofReal_mul, mul_assoc]
  · congr 3; ring

/-- Coordinate derivative of `eavesMat` along `t ↦ x + t • e_n` at `t = 0`. -/
theorem hasDerivAt_eavesMat_coord {N M : ℕ} (lam : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    HasDerivAt (fun t : ℝ ↦ eavesMat lam theta (x + t • EuclideanSpace.single n 1))
      (eavesMatDeriv lam theta x n) 0 := by
  refine hasDerivAt_matrix_of_entries fun k i ↦ ?_
  by_cases hk : k = n
  · subst hk
    let c := 2 * Real.pi / lam * Real.sin (theta i)
    have heq : (fun t : ℝ ↦ eavesMat lam theta (x + t • EuclideanSpace.single k 1) k i) =
        fun t : ℝ ↦ Complex.exp (-(Complex.I * ↑(c * t + c * x k))) := by
      ext t; rw [eavesMat_apply, steeringVec_apply, ← starRingEnd_apply, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, coordShift_apply, ↓reduceIte,
        neg_mul]
      congr 4; simp only [c]; ring
    rw [heq]
    refine (hasDerivAt_cexp_neg_linear_phase c (c * x k)).congr_deriv ?_
    simp only [eavesMatDeriv_apply, ↓reduceIte, c]
    congr 1
    · exact Complex.ofReal_mul _ _
    · congr 4; ring
  · have hconst : (fun t : ℝ ↦ eavesMat lam theta (x + t • EuclideanSpace.single n 1) k i) =
        fun _ ↦ eavesMat lam theta x k i := by
      ext t; simp only [eavesMat_apply, steeringVec_apply, coordShift_apply, hk, ↓reduceIte]
    rw [hconst]; simpa only [eavesMatDeriv_apply, hk, ↓reduceIte] using hasDerivAt_const (0 : ℝ) _

/-- Derivative of matrix inversion `t ↦ (A t)⁻¹` for `Matrix (Fin M) (Fin M) ℂ` at any point
where `IsUnit (A t₀).det`. -/
theorem hasDerivAt_matrix_inv {M : ℕ} {A : ℝ → Matrix (Fin M) (Fin M) ℂ}
    {A' : Matrix (Fin M) (Fin M) ℂ} {t₀ : ℝ}
    (hA : HasDerivAt A A' t₀) (hdet : IsUnit (A t₀).det) :
    HasDerivAt (fun t ↦ (A t)⁻¹) (-(A t₀)⁻¹ * A' * (A t₀)⁻¹) t₀ := by
  have hA_cont : ContinuousAt A t₀ := hA.continuousAt
  have hinv_cont : ContinuousAt (fun t ↦ (A t)⁻¹) t₀ := by
    have hring : ContinuousAt Ring.inverse (A t₀).det := by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp hdet)
    exact (_root_.continuousAt_matrix_inv (A t₀) hring).comp hA_cont
  have hev_unit : ∀ᶠ t in 𝓝 t₀, IsUnit (A t).det :=
    (((Continuous.matrix_det continuous_id).continuousAt.comp hA_cont).eventually_ne
      (isUnit_iff_ne_zero.mp hdet)).mono fun _ ht ↦ isUnit_iff_ne_zero.mpr ht
  refine hasDerivAt_matrix_of_entries fun i j ↦ ?_
  have heq : (fun t ↦ (A t)⁻¹ i j - (A t₀)⁻¹ i j) =ᶠ[𝓝 t₀]
      fun t ↦ ∑ k : Fin M, ∑ l : Fin M, -((A t)⁻¹ i k) * (A t k l - A t₀ k l) * (A t₀)⁻¹ l j := by
    filter_upwards [hev_unit] with t ht
    have h1 : (A t)⁻¹ - (A t₀)⁻¹ = -((A t)⁻¹ * (A t - A t₀) * (A t₀)⁻¹) := by
      have hid : (A t)⁻¹ * (A t - A t₀) * (A t₀)⁻¹ = (A t₀)⁻¹ - (A t)⁻¹ := by
        calc (A t)⁻¹ * (A t - A t₀) * (A t₀)⁻¹
            = (A t)⁻¹ * A t * (A t₀)⁻¹ - (A t)⁻¹ * (A t₀ * (A t₀)⁻¹) := by noncomm_ring
          _ = (A t₀)⁻¹ - (A t)⁻¹ := by
              rw [Matrix.nonsing_inv_mul _ ht, Matrix.one_mul, Matrix.mul_nonsing_inv _ hdet,
                Matrix.mul_one]
      rw [hid, neg_sub]
    have hij := congrArg (fun X : Matrix (Fin M) (Fin M) ℂ ↦ X i j) h1
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply] at hij
    rw [hij, ← Finset.sum_neg_distrib]
    simp_rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hsum : HasDerivAt (fun t ↦ ∑ k : Fin M, ∑ l : Fin M,
      -((A t)⁻¹ i k) * (A t k l - A t₀ k l) * (A t₀)⁻¹ l j)
      (∑ k : Fin M, ∑ l : Fin M, -((A t₀)⁻¹ i k) * A' k l * (A t₀)⁻¹ l j) t₀ := by
    refine HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun l _ ↦ ?_
    have hinv_kl : ContinuousAt (fun t ↦ -((A t)⁻¹ i k)) t₀ :=
      ((continuous_apply_apply i k).continuousAt.comp hinv_cont).neg
    simpa only [mul_assoc] using
      (continuousAt_mul_sub_hasDerivAt_complex hinv_kl
        (hasDerivAt_matrix_entry hA k l)).mul_const ((A t₀)⁻¹ l j)
  have hfull := (hsum.congr_of_eventuallyEq heq).add_const ((A t₀)⁻¹ i j)
  rw [show (fun t ↦ (A t)⁻¹ i j - (A t₀)⁻¹ i j + (A t₀)⁻¹ i j) = fun t ↦ (A t)⁻¹ i j from
    funext fun _ ↦ by ring] at hfull
  convert hfull using 1
  simp only [Matrix.mul_apply, Matrix.neg_apply, Finset.sum_mul]
  exact Finset.sum_comm.trans
    (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring)

private theorem hasDerivAt_zfLoss_complex_coord {N M : ℕ} (beta0 lam theta0 : ℝ)
    (theta : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin N)) (n : Fin N)
    (hdet : IsUnit (zfGramMat lam theta x).det) :
    HasDerivAt (fun t : ℝ ↦
        (eavesCouplingRow beta0 lam theta0 theta (x + t • EuclideanSpace.single n 1) *
          (zfGramMat lam theta (x + t • EuclideanSpace.single n 1))⁻¹ *
          (eavesCouplingRow beta0 lam theta0 theta
            (x + t • EuclideanSpace.single n 1))ᴴ) 0 0)
      ((eavesCouplingRowDeriv beta0 lam theta0 theta x n * (zfGramMat lam theta x)⁻¹ *
          (eavesCouplingRow beta0 lam theta0 theta x)ᴴ +
        eavesCouplingRow beta0 lam theta0 theta x * (zfGramMat lam theta x)⁻¹ *
          (eavesCouplingRowDeriv beta0 lam theta0 theta x n)ᴴ +
        eavesCouplingRow beta0 lam theta0 theta x * (-(zfGramMat lam theta x)⁻¹ *
          ((eavesMatDeriv lam theta x n)ᴴ * eavesMat lam theta x +
            (eavesMat lam theta x)ᴴ * eavesMatDeriv lam theta x n) *
          (zfGramMat lam theta x)⁻¹) * (eavesCouplingRow beta0 lam theta0 theta x)ᴴ) 0 0) 0 := by
  have hh := hasDerivAt_eavesCouplingRow_coord beta0 lam theta0 theta x n
  have hH := hasDerivAt_eavesMat_coord lam theta x n
  have hG : HasDerivAt (fun t : ℝ ↦ zfGramMat lam theta (x + t • EuclideanSpace.single n 1))
      ((eavesMatDeriv lam theta x n)ᴴ * eavesMat lam theta x +
        (eavesMat lam theta x)ᴴ * eavesMatDeriv lam theta x n) 0 := by
    simpa only [zfGramMat_def, zero_smul, add_zero] using
      hasDerivAt_matrix_mul (hasDerivAt_matrix_conjTranspose hH) hH
  have hGinv : HasDerivAt
      (fun t : ℝ ↦ (zfGramMat lam theta (x + t • EuclideanSpace.single n 1))⁻¹)
      (-(zfGramMat lam theta x)⁻¹ * ((eavesMatDeriv lam theta x n)ᴴ * eavesMat lam theta x +
        (eavesMat lam theta x)ᴴ * eavesMatDeriv lam theta x n) *
          (zfGramMat lam theta x)⁻¹) 0 := by
    simpa only [zero_smul, add_zero] using
      hasDerivAt_matrix_inv hG (by simpa only [zero_smul, add_zero] using hdet)
  have hhGinv := hasDerivAt_matrix_mul hh hGinv
  have hfull := hasDerivAt_matrix_mul hhGinv (hasDerivAt_matrix_conjTranspose hh)
  simp only [zero_smul, add_zero] at hfull
  refine (hasDerivAt_matrix_entry hfull 0 0).congr_deriv ?_
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.add_apply]
  abel

end MatrixDeriv

/-- Closed-form partial derivative $\partial \Theta(\mathbf{x}) / \partial x_n$ (Eq. (42)). -/
def partialZfLoss {N M : ℕ} (beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) : ℝ :=
  ((eavesCouplingRowDeriv beta0 lam theta0 theta x n * (zfGramMat lam theta x)⁻¹ *
      (eavesCouplingRow beta0 lam theta0 theta x)ᴴ +
    eavesCouplingRow beta0 lam theta0 theta x * (zfGramMat lam theta x)⁻¹ *
      (eavesCouplingRowDeriv beta0 lam theta0 theta x n)ᴴ +
    eavesCouplingRow beta0 lam theta0 theta x * (-(zfGramMat lam theta x)⁻¹ *
      ((eavesMatDeriv lam theta x n)ᴴ * eavesMat lam theta x +
        (eavesMat lam theta x)ᴴ * eavesMatDeriv lam theta x n) *
      (zfGramMat lam theta x)⁻¹) * (eavesCouplingRow beta0 lam theta0 theta x)ᴴ) 0 0).re

/-- Definitional unfolding of `partialZfLoss`. -/
theorem partialZfLoss_def {N M : ℕ} (beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    partialZfLoss beta0 lam theta0 theta x n =
      ((eavesCouplingRowDeriv beta0 lam theta0 theta x n * (zfGramMat lam theta x)⁻¹ *
          (eavesCouplingRow beta0 lam theta0 theta x)ᴴ +
        eavesCouplingRow beta0 lam theta0 theta x * (zfGramMat lam theta x)⁻¹ *
          (eavesCouplingRowDeriv beta0 lam theta0 theta x n)ᴴ +
        eavesCouplingRow beta0 lam theta0 theta x * (-(zfGramMat lam theta x)⁻¹ *
          ((eavesMatDeriv lam theta x n)ᴴ * eavesMat lam theta x +
            (eavesMat lam theta x)ᴴ * eavesMatDeriv lam theta x n) *
          (zfGramMat lam theta x)⁻¹) * (eavesCouplingRow beta0 lam theta0 theta x)ᴴ) 0 0).re :=
  rfl

/-- The complex matrix quadratic form in Eq. (42) has zero imaginary part because
`(zfGramMat)⁻¹` is Hermitian. -/
theorem partialZfLoss_im_eq_zero {N M : ℕ} (beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    ((eavesCouplingRowDeriv beta0 lam theta0 theta x n * (zfGramMat lam theta x)⁻¹ *
        (eavesCouplingRow beta0 lam theta0 theta x)ᴴ +
      eavesCouplingRow beta0 lam theta0 theta x * (zfGramMat lam theta x)⁻¹ *
        (eavesCouplingRowDeriv beta0 lam theta0 theta x n)ᴴ +
      eavesCouplingRow beta0 lam theta0 theta x * (-(zfGramMat lam theta x)⁻¹ *
        ((eavesMatDeriv lam theta x n)ᴴ * eavesMat lam theta x +
          (eavesMat lam theta x)ᴴ * eavesMatDeriv lam theta x n) *
        (zfGramMat lam theta x)⁻¹) *
          (eavesCouplingRow beta0 lam theta0 theta x)ᴴ) 0 0).im = 0 := by
  have hGinv := zfGramMat_inv_isHermitian lam theta x
  have h1 : (eavesCouplingRowDeriv beta0 lam theta0 theta x n * (zfGramMat lam theta x)⁻¹ *
        (eavesCouplingRow beta0 lam theta0 theta x)ᴴ +
      eavesCouplingRow beta0 lam theta0 theta x * (zfGramMat lam theta x)⁻¹ *
        (eavesCouplingRowDeriv beta0 lam theta0 theta x n)ᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose, hGinv.eq,
      Matrix.mul_assoc, Matrix.mul_assoc, add_comm]
  have hinner : ((eavesMatDeriv lam theta x n)ᴴ * eavesMat lam theta x +
      (eavesMat lam theta x)ᴴ * eavesMatDeriv lam theta x n).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose, add_comm]
  have hmid : (-(zfGramMat lam theta x)⁻¹ *
      ((eavesMatDeriv lam theta x n)ᴴ * eavesMat lam theta x +
        (eavesMat lam theta x)ᴴ * eavesMatDeriv lam theta x n) *
      (zfGramMat lam theta x)⁻¹).IsHermitian := by
    have hneg := (Matrix.isHermitian_mul_mul_conjTranspose
      (zfGramMat lam theta x)⁻¹ hinner).neg
    simpa only [hGinv.eq, Matrix.neg_mul, Matrix.mul_neg] using hneg
  have h2 := Matrix.isHermitian_mul_mul_conjTranspose
    (eavesCouplingRow beta0 lam theta0 theta x) hmid
  exact Complex.conj_eq_iff_im.mp ((h1.add h2).apply 0 0)

/-- Coordinate directional derivative of `zfLoss` along `t ↦ x + t • e_n` equals `partialZfLoss`.
-/
theorem hasDerivAt_zfLoss_coord {N M : ℕ} (beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) (hdet : IsUnit (zfGramMat lam theta x).det) :
    HasDerivAt (fun t : ℝ ↦ zfLoss beta0 lam theta0 theta (x + t • EuclideanSpace.single n 1))
      (partialZfLoss beta0 lam theta0 theta x n) 0 :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_zfLoss_complex_coord beta0 lam theta0 theta x n hdet)

private theorem contDiff_cexp_affine {N : ℕ} (c : ℂ) (a b : ℝ) (n : Fin N) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin N) ↦
      Complex.exp (c * Complex.ofRealCLM (a * EuclideanSpace.proj (𝕜 := ℝ) n x + b))) :=
  (Complex.contDiff_exp (𝕜 := ℝ)).comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) n).contDiff).add contDiff_const)))

private theorem contDiff_steeringVec_entry {N : ℕ} (lam angle : ℝ) (n : Fin N) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin N) ↦ steeringVec lam angle x n) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin N) ↦ steeringVec lam angle x n) = fun x ↦
      Complex.exp (Complex.I * Complex.ofRealCLM ((2 * Real.pi / lam * Real.sin angle) *
        EuclideanSpace.proj (𝕜 := ℝ) n x + 0)) := by
    ext x; rw [steeringVec_apply, EuclideanSpace.coe_proj]
    simp only [Complex.ofRealCLM_apply, add_zero]; congr 3; ring
  exact heq ▸ contDiff_cexp_affine Complex.I (2 * Real.pi / lam * Real.sin angle) 0 n

private theorem contDiff_matrix_det {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : E → Matrix (Fin M) (Fin M) ℂ}
    (hA : ∀ i j, ContDiff ℝ 1 (fun y ↦ A y i j)) :
    ContDiff ℝ 1 (fun y ↦ (A y).det) := by
  have heq : (fun y ↦ (A y).det) = fun y ↦ ∑ σ : Equiv.Perm (Fin M),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin M, A y (σ i) i := by
    ext y; rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul ?_
  have hp : ContDiff ℝ 1 (∏ i ∈ (Finset.univ : Finset (Fin M)), fun y : E ↦ A y (σ i) i) :=
    Finset.prod_induction (fun i (y : E) ↦ A y (σ i) i) (fun g : E → ℂ ↦ ContDiff ℝ 1 g)
      (fun _ _ ha hb ↦ ha.mul hb) contDiff_const fun i _ ↦ hA (σ i) i
  have heqProd : (∏ i ∈ (Finset.univ : Finset (Fin M)), fun y : E ↦ A y (σ i) i) =
      fun y ↦ ∏ i : Fin M, A y (σ i) i := by ext y; simp only [Finset.prod_apply]
  rwa [heqProd] at hp

private theorem contDiff_matrix_adjugate_entry {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : E → Matrix (Fin M) (Fin M) ℂ}
    (hA : ∀ i j, ContDiff ℝ 1 (fun y ↦ A y i j)) (i j : Fin M) :
    ContDiff ℝ 1 (fun y ↦ (A y).adjugate i j) := by
  rw [show (fun y ↦ (A y).adjugate i j) = fun y ↦ ((A y).updateRow j (Pi.single i 1)).det from
    funext fun y ↦ Matrix.adjugate_apply _ i j]
  refine contDiff_matrix_det fun r c ↦ ?_
  by_cases hr : r = j
  · subst hr; simp only [Matrix.updateRow_self]; exact contDiff_const
  · simp only [Matrix.updateRow_ne hr]; exact hA r c

private theorem contDiffAt_matrix_mul {p q r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : E → Matrix (Fin p) (Fin q) ℂ} {B : E → Matrix (Fin q) (Fin r) ℂ}
    {x : E} (hA : ∀ i j, ContDiffAt ℝ 1 (fun y ↦ A y i j) x)
    (hB : ∀ i j, ContDiffAt ℝ 1 (fun y ↦ B y i j) x) (i : Fin p) (k : Fin r) :
    ContDiffAt ℝ 1 (fun y ↦ (A y * B y) i k) x := by
  simp only [Matrix.mul_apply]; exact ContDiffAt.sum fun j _ ↦ (hA i j).mul (hB j k)

private theorem contDiff_eavesMat_entry {N M : ℕ} (lam : ℝ) (theta : Fin M → ℝ)
    (k : Fin N) (i : Fin M) :
    ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin N) ↦ eavesMat lam theta y k i) :=
  (show (fun y : EuclideanSpace ℝ (Fin N) ↦ eavesMat lam theta y k i) =
      fun y ↦ Complex.conjCLE (steeringVec lam (theta i) y k) by
    ext y; simp [eavesMat_apply]) ▸
    Complex.conjCLE.contDiff.comp (contDiff_steeringVec_entry lam (theta i) k)

private theorem contDiff_zfGramMat_entry {N M : ℕ} (lam : ℝ) (theta : Fin M → ℝ)
    (i j : Fin M) :
    ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin N) ↦ zfGramMat lam theta y i j) := by
  simp only [zfGramMat_def, Matrix.mul_apply, conjTranspose_eavesMat_apply]
  exact ContDiff.sum fun k _ ↦
    (contDiff_steeringVec_entry lam (theta i) k).mul (contDiff_eavesMat_entry lam theta k j)

private theorem contDiffAt_zfGramMat_inv {N M : ℕ} (lam : ℝ) (theta : Fin M → ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hdet : IsUnit (zfGramMat lam theta x).det) (i j : Fin M) :
    ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin N) ↦ (zfGramMat lam theta y)⁻¹ i j) x := by
  have heqInv : (fun y : EuclideanSpace ℝ (Fin N) ↦ (zfGramMat lam theta y)⁻¹ i j) =
      fun y ↦ (zfGramMat lam theta y).det⁻¹ * (zfGramMat lam theta y).adjugate i j := by
    ext y; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact heqInv ▸
    ((contDiff_matrix_det (contDiff_zfGramMat_entry lam theta)).contDiffAt.fun_inv
      (isUnit_iff_ne_zero.mp hdet)).mul
      (contDiff_matrix_adjugate_entry (contDiff_zfGramMat_entry lam theta) i j).contDiffAt

private theorem contDiff_eavesCouplingRow_entry {N M : ℕ} (beta0 lam theta0 : ℝ)
    (theta : Fin M → ℝ) (j : Fin 1) (i : Fin M) :
    ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin N) ↦
      eavesCouplingRow beta0 lam theta0 theta y j i) := by
  simp only [eavesCouplingRow_def, Matrix.mul_apply, Matrix.of_apply]
  refine ContDiff.sum fun k _ ↦ ?_
  have hmc : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin N) ↦
      mainChannel beta0 lam theta0 y k) :=
    (show (fun y : EuclideanSpace ℝ (Fin N) ↦ mainChannel beta0 lam theta0 y k) = fun y ↦
        (Real.sqrt beta0 : ℂ) * steeringVec lam theta0 y k by
      ext y; simp [mainChannel_apply]) ▸
      contDiff_const.mul (contDiff_steeringVec_entry lam theta0 k)
  exact hmc.mul (contDiff_eavesMat_entry lam theta k i)

private theorem contDiffAt_conjTranspose_entry {p q : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : E → Matrix (Fin p) (Fin q) ℂ} {x : E}
    (hA : ∀ i j, ContDiffAt ℝ 1 (fun y ↦ A y i j) x) (i : Fin q) (j : Fin p) :
    ContDiffAt ℝ 1 (fun y ↦ (A y)ᴴ i j) x :=
  Complex.conjCLE.contDiff.comp_contDiffAt x (hA j i)

/-- `zfLoss` is $C^1$ at every `x` where `zfGramMat` is invertible. -/
theorem contDiffAt_zfLoss {N M : ℕ} (beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hdet : IsUnit (zfGramMat lam theta x).det) :
    ContDiffAt ℝ 1 (zfLoss beta0 lam theta0 theta) x := by
  have hh : ∀ j i, ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin N) ↦
      eavesCouplingRow beta0 lam theta0 theta y j i) x :=
    fun j i ↦ (contDiff_eavesCouplingRow_entry beta0 lam theta0 theta j i).contDiffAt
  exact Complex.reCLM.contDiff.comp_contDiffAt x (contDiffAt_matrix_mul
    (fun i j ↦ contDiffAt_matrix_mul hh (contDiffAt_zfGramMat_inv lam theta hdet) i j)
    (contDiffAt_conjTranspose_entry hh) 0 0)

/-- `zfLoss` is real-differentiable at every `x` where `zfGramMat` is invertible. -/
theorem differentiableAt_zfLoss {N M : ℕ} (beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hdet : IsUnit (zfGramMat lam theta x).det) :
    DifferentiableAt ℝ (zfLoss beta0 lam theta0 theta) x :=
  (contDiffAt_zfLoss beta0 lam theta0 theta hdet).differentiableAt one_ne_zero

/-- Closed-form gradient vector $\nabla_{\mathbf{x}}\Theta(\mathbf{x}) \in \mathbb{R}^N$
(Corollary 2). -/
def gradXZfLoss {N M : ℕ} (beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun n ↦ partialZfLoss beta0 lam theta0 theta x n)

/-- Definitional unfolding of `gradXZfLoss`. -/
theorem gradXZfLoss_def {N M : ℕ} (beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    gradXZfLoss beta0 lam theta0 theta x =
      WithLp.toLp 2 (fun n ↦ partialZfLoss beta0 lam theta0 theta x n) := rfl

/-- Coordinate evaluation of `gradXZfLoss`. -/
@[simp, grind =]
theorem gradXZfLoss_apply {N M : ℕ} (beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    gradXZfLoss beta0 lam theta0 theta x n = partialZfLoss beta0 lam theta0 theta x n := rfl

/-- Corollary 2: at every `x` where `zfGramMat` is invertible, `gradXZfLoss` is the exact
Euclidean gradient of `zfLoss`. -/
theorem hasGradientAt_zfLoss {N M : ℕ} (beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (hdet : IsUnit (zfGramMat lam theta x).det) :
    HasGradientAt (zfLoss beta0 lam theta0 theta) (gradXZfLoss beta0 lam theta0 theta x) x := by
  have hgrad := (differentiableAt_zfLoss beta0 lam theta0 theta hdet).hasGradientAt
  have hEq : gradient (zfLoss beta0 lam theta0 theta) x =
      gradXZfLoss beta0 lam theta0 theta x := by
    ext n
    have hcurve : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single n (1 : ℝ))
        (EuclideanSpace.single n (1 : ℝ)) 0 := by
      simpa only [one_smul, id] using
        ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single n (1 : ℝ))).const_add x
    have huniq := (hgrad.hasFDerivAt.comp_hasDerivAt_of_eq 0 hcurve (by simp)).unique
      (hasDerivAt_zfLoss_coord beta0 lam theta0 theta x n hdet)
    rw [InnerProductSpace.toDual_apply_apply] at huniq
    simpa only [EuclideanSpace.inner_single_right, conj_trivial, one_mul,
      gradXZfLoss_apply] using huniq
  rwa [hEq] at hgrad

/-- Continuity of `x ↦ (zfGramMat lam theta x).det`. -/
theorem continuous_det_zfGramMat {N M : ℕ} (lam : ℝ) (theta : Fin M → ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ (zfGramMat lam theta x).det) :=
  (contDiff_matrix_det (contDiff_zfGramMat_entry lam theta)).continuous

/-- The nonsingular locus `{x | IsUnit (zfGramMat lam theta x).det}` is open. -/
theorem isOpen_isUnit_det_zfGramMat {N M : ℕ} (lam : ℝ) (theta : Fin M → ℝ) :
    IsOpen {x : EuclideanSpace ℝ (Fin N) | IsUnit (zfGramMat lam theta x).det} := by
  have heq : {x : EuclideanSpace ℝ (Fin N) | IsUnit (zfGramMat lam theta x).det} =
      (fun x : EuclideanSpace ℝ (Fin N) ↦ (zfGramMat lam theta x).det) ⁻¹' {z : ℂ | z ≠ 0} := by
    ext x; simp [isUnit_iff_ne_zero]
  exact heq ▸ isOpen_ne.preimage (continuous_det_zfGramMat lam theta)

/-- On the nonsingular locus where `IsUnit (zfGramMat lam theta x).det`, `gradXZfLoss` is $C^1$
in a neighborhood of `x`. -/
theorem contDiffAt_gradXZfLoss {N M : ℕ} (beta0 lam theta0 : ℝ) (theta : Fin M → ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hdet : IsUnit (zfGramMat lam theta x).det) :
    ContDiffAt ℝ 1 (gradXZfLoss beta0 lam theta0 theta) x := by
  have hH : ∀ k i, ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin N) ↦
      eavesMat lam theta y k i) x :=
    fun k i ↦ (contDiff_eavesMat_entry lam theta k i).contDiffAt
  have hGinv := contDiffAt_zfGramMat_inv lam theta hdet
  have hh : ∀ j i, ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin N) ↦
      eavesCouplingRow beta0 lam theta0 theta y j i) x :=
    fun j i ↦ (contDiff_eavesCouplingRow_entry beta0 lam theta0 theta j i).contDiffAt
  refine contDiffAt_piLp' 2 (fun n ↦ ?_)
  have hdH : ∀ k i, ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin N) ↦
      eavesMatDeriv lam theta y n k i) x := fun k i ↦ by
    by_cases hk : k = n
    · subst hk
      have heq : (fun y : EuclideanSpace ℝ (Fin N) ↦ eavesMatDeriv lam theta y k k i) =
          fun y ↦ ((2 * Real.pi / lam : ℝ) : ℂ) * ((Real.sin (theta i) : ℝ) : ℂ) *
            Complex.exp ((-Complex.I) * Complex.ofRealCLM
              (2 * Real.pi / lam * Real.sin (theta i) * EuclideanSpace.proj (𝕜 := ℝ) k y +
                Real.pi / 2)) := by
        ext y; simp only [eavesMatDeriv_apply, ↓reduceIte, EuclideanSpace.coe_proj,
          Complex.ofRealCLM_apply]; congr 3; push_cast; ring
      exact heq ▸ contDiffAt_const.mul (contDiff_cexp_affine (-Complex.I)
        (2 * Real.pi / lam * Real.sin (theta i)) (Real.pi / 2) k).contDiffAt
    · exact (show (fun y : EuclideanSpace ℝ (Fin N) ↦ eavesMatDeriv lam theta y n k i) =
          fun _ ↦ 0 by ext y; simp [eavesMatDeriv_apply, hk]) ▸ contDiffAt_const
  have hdh : ∀ j i, ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin N) ↦
      eavesCouplingRowDeriv beta0 lam theta0 theta y n j i) x := fun j i ↦ by
    have heq : (fun y : EuclideanSpace ℝ (Fin N) ↦
        eavesCouplingRowDeriv beta0 lam theta0 theta y n j i) =
        fun y ↦ (Real.sqrt beta0 : ℂ) * ((2 * Real.pi / lam : ℝ) : ℂ) *
          ((Real.sin theta0 - Real.sin (theta i) : ℝ) : ℂ) *
          Complex.exp (Complex.I * Complex.ofRealCLM
            (2 * Real.pi / lam * (Real.sin theta0 - Real.sin (theta i)) *
              EuclideanSpace.proj (𝕜 := ℝ) n y + Real.pi / 2)) := by
      ext y; simp only [eavesCouplingRowDeriv_apply, EuclideanSpace.coe_proj,
        Complex.ofRealCLM_apply]; congr 3; push_cast; ring
    exact heq ▸ contDiffAt_const.mul (contDiff_cexp_affine Complex.I
      (2 * Real.pi / lam * (Real.sin theta0 - Real.sin (theta i))) (Real.pi / 2) n).contDiffAt
  have hdG : ∀ i j, ContDiffAt ℝ 1 (fun y ↦ ((eavesMatDeriv lam theta y n)ᴴ * eavesMat lam theta y +
      (eavesMat lam theta y)ᴴ * eavesMatDeriv lam theta y n) i j) x := fun i j ↦
    (contDiffAt_matrix_mul (contDiffAt_conjTranspose_entry hdH) hH i j).add
      (contDiffAt_matrix_mul (contDiffAt_conjTranspose_entry hH) hdH i j)
  have hmid : ∀ i j, ContDiffAt ℝ 1 (fun y ↦ (-(zfGramMat lam theta y)⁻¹ *
      ((eavesMatDeriv lam theta y n)ᴴ * eavesMat lam theta y +
        (eavesMat lam theta y)ᴴ * eavesMatDeriv lam theta y n) *
      (zfGramMat lam theta y)⁻¹) i j) x := fun i j ↦
    contDiffAt_matrix_mul (fun a b ↦ contDiffAt_matrix_mul (fun u v ↦ (hGinv u v).neg) hdG a b)
      hGinv i j
  exact Complex.reCLM.contDiff.comp_contDiffAt x (((contDiffAt_matrix_mul
    (fun i j ↦ contDiffAt_matrix_mul hdh hGinv i j) (contDiffAt_conjTranspose_entry hh) 0 0).add
    (contDiffAt_matrix_mul (fun i j ↦ contDiffAt_matrix_mul hh hGinv i j)
      (contDiffAt_conjTranspose_entry hdh) 0 0)).add
    (contDiffAt_matrix_mul (fun i j ↦ contDiffAt_matrix_mul hh hmid i j)
      (contDiffAt_conjTranspose_entry hh) 0 0))

/-! ### Repaired PGD quadratic majorant (Eq. 40, Alg. 3) -/

/-- Repaired PGD quadratic majorant model
$Q_\delta^{\mathrm{PGD}}(\mathbf{y}; \mathbf{x}) = f(\mathbf{x}) +
\langle \mathbf{g}, \mathbf{y} - \mathbf{x}\rangle + \frac{1}{\delta}\|\mathbf{y} -
\mathbf{x}\|^2$, repairing the sign reversal in Eq. (40) and Algorithm 3. -/
def pgdQuadModel {N : ℕ} (delta : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (g x y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  f x + inner ℝ g (y - x) + (1 / delta) * ‖y - x‖ ^ 2

/-- Definitional unfolding of `pgdQuadModel`. -/
theorem pgdQuadModel_def {N : ℕ} (delta : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (g x y : EuclideanSpace ℝ (Fin N)) :
    pgdQuadModel delta f g x y = f x + inner ℝ g (y - x) + (1 / delta) * ‖y - x‖ ^ 2 := rfl

/-- Evaluating `pgdQuadModel` at `y = x` equals `f x`. -/
@[simp]
theorem pgdQuadModel_self {N : ℕ} (delta : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (g x : EuclideanSpace ℝ (Fin N)) : pgdQuadModel delta f g x x = f x := by
  simp [pgdQuadModel_def]

/-- Projection variational inequality descent lemma over an arbitrary constraint set `C`. -/
theorem pgdQuadModel_le_of_proj_on {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin N))}
    {delta : ℝ} (hdelta : 0 < delta) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    {g x x' : EuclideanSpace ℝ (Fin N)} (hx : x ∈ C)
    (hvi : ∀ y ∈ C, inner ℝ ((x - delta • g) - x') (y - x') ≤ 0) :
    pgdQuadModel delta f g x x' ≤ f x := by
  have hvi_x := hvi x hx
  rw [sub_right_comm x (delta • g) x', inner_sub_left, inner_smul_left,
    real_inner_self_eq_norm_sq, norm_sub_rev, ← neg_sub x' x, inner_neg_right,
    conj_trivial] at hvi_x
  have hmul := mul_le_mul_of_nonneg_left hvi_x (inv_nonneg.mpr hdelta.le)
  have hdiv : (1 / delta) * ‖x' - x‖ ^ 2 + inner ℝ g (x' - x) ≤ 0 := by
    rw [mul_zero] at hmul; convert hmul using 1; field_simp [hdelta.ne']; ring
  rw [pgdQuadModel_def]; linarith

/-- Projection variational inequality descent lemma on `movingRegion L dMin`. -/
theorem pgdQuadModel_le_of_proj {N : ℕ} {L dMin delta : ℝ} (hdelta : 0 < delta)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) {g x x' : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ movingRegion L dMin)
    (hvi : ∀ y ∈ movingRegion L dMin, inner ℝ ((x - delta • g) - x') (y - x') ≤ 0) :
    pgdQuadModel delta f g x x' ≤ f x :=
  pgdQuadModel_le_of_proj_on hdelta f hx hvi

end Papers.arxiv_2404_03395

end

end
