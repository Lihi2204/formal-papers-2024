module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Gao, Jinxin Xiong, Akang Wang, Qihong
   Duan, Jiang Xue, Qingjiang Shi, "IPM-LSTM: A Learning-Based Interior Point Method for Solving
   Nonlinear Programs", arXiv:2410.15731 (arXiv:2410.15731v1), https://arxiv.org/abs/2410.15731.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15731.ClassicIPM
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Recurrent
public import PaperLib.NumericalAnalysis.LinearAlgebra.RuizScaling
public import PaperLib.Optimization.SteepestDescent.Kantorovich

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# IPM-LSTM Optimizer, Self-Supervised Training Loss, Ruiz Preconditioning, and Two-Stage Framework

Formalization of Sections 3.3–3.4 and Appendix C.5.3 of Gao et al.,
"IPM-LSTM: A Learning-Based Interior Point Method for Solving Nonlinear Programs"
(`arXiv:2410.15731`, `arXiv:2410.15731v1`, `main.tex`,
lines 323–365 and 1295–1308):

1. **Least-squares gradient and coordinate-wise LSTM optimizer (`eq:LSTM`)**:
   Defines `phiGrad J F y = Jᵀ (J y + F)` and proves it equals the Hilbert-space gradient of
   `Optimization.quadLeastSquaresObj J F`, defines `CoordWiseLstmOptimizer hidDim` bundling a
   2-input `NeuralNetwork.LstmCell` and a 1-output `NeuralNetwork.AffineLayer`, proves its
   dimension-independent parameter count `hidDim * (4 * hidDim + 13) + 1`, constructs
   coordinate-wise `stepState`, unrolling `unrollStates`, sequence `evalSeq`, and `solveLS` /
   `ClassicNLP.solveNewtonLS`, and establishes strict `(-1, 1)` hidden-state bounds, uniform
   Euclidean output norm bounds, and `ContDiff ℝ ⊤` smoothness.
2. **Self-supervised training loss (Section 3.3)**:
   Defines the per-instance loss `instanceTrainingLoss` and dataset loss `trainingLoss`, proves
   nonnegativity, and characterizes vanishing (`= 0`) as exactness of every unrolled Newton step.
3. **Symmetric Ruiz preconditioning of the normal equations (Section 3.3)**:
   Defines `ClassicNLP.normalGram`, proves symmetry, positive semidefiniteness, positive
   definiteness under `IsUnit (P.kktJacobian w)`, and `κ(Jᵀ J) = κ(J)^2`, and applies
   `Matrix.symmRuizSeq` to obtain symmetry/PD/unit preservation, exact normal-equation and Newton
   step equivalences, and Van der Sluis diagonal conditioning bounds (`≤ (2 * n + m) * ...`).
4. **Two-stage IPM-LSTM framework (Section 3.4)**:
   Defines `stageOneStep` and `stageOneRun` iterating Stage-1 fraction-to-boundary steps along
   LSTM-generated Newton directions, proves strict positivity preservation `0 < x_i, 0 < z_i` for
   all `K : ℕ`, and establishes valid strictly positive Stage-2 `ClassicIPMFractionStep`
   warm-starts (`stageTwo_warmStart_pos`).
5. **Steepest-descent conditioning rate (Appendix C.5.3, eq. (32))**:
   Proves the exact one-step steepest-descent contraction `(1 - 2 / (κ(J)^2 + 1))^2`, multi-step
   `t`-step decay via `Optimization.cyclicSteepestDescent`, and strict rate `< 1` for invertible
   Newton Jacobians on nonempty KKT spaces.
6. **Concrete non-degenerate witness (`fin2_ipmLstm_witness`)**:
   Instantiates a non-trivial `CoordWiseLstmOptimizer 2` on `fin2ClassicNLP`, verifying
   `paramCount = 43`, normal-Gram positive definiteness and squared conditioning, Van der Sluis
   bounds, strict steepest-descent contraction `< 1`, two-step Stage-1 positivity, valid Stage-2
   warm-starts, and nonnegative finite training loss.

## Main declarations

- `phiGrad`, `phiGrad_def`, `phiGrad_eq_gradient`, `phiGrad_eq_quadGrad`, `contDiff_phiGrad`.
- `CoordWiseLstmOptimizer`, `CoordWiseLstmOptimizer.paramCount`,
  `CoordWiseLstmOptimizer.paramCount_eq`, `CoordWiseLstmOptimizer.stepState`,
  `CoordWiseLstmOptimizer.abs_stepState_hidden_lt_one`,
  `CoordWiseLstmOptimizer.norm_stepState_fst_le`,
  `CoordWiseLstmOptimizer.contDiff_stepState_uncurry`,
  `CoordWiseLstmOptimizer.unrollStates`, `CoordWiseLstmOptimizer.evalSeq`,
  `CoordWiseLstmOptimizer.solveLS`, `ClassicNLP.solveNewtonLS`,
  `ClassicNLP.norm_solveNewtonLS_le`.
- `instanceTrainingLoss`, `trainingLoss`, `instanceTrainingLoss_nonneg`, `trainingLoss_nonneg`,
  `instanceTrainingLoss_eq_zero_iff`, `trainingLoss_eq_zero_iff`.
- `ClassicNLP.normalGram`, `ClassicNLP.normalGram_isSymm`, `ClassicNLP.normalGram_posSemidef`,
  `ClassicNLP.normalGram_posDef_of_isUnit`, `ClassicNLP.l2CondNumber_normalGram`,
  `ClassicNLP.posDef_symmRuizSeq_normalGram`, `ClassicNLP.symmRuizSeq_normalGram_mulVec_eq_iff`,
  `ClassicNLP.isExactNewtonStep_iff_symmRuizSeq_normalGram_mulVec`,
  `ClassicNLP.l2CondNumber_diagEquilibrate_normalGram_le_symmRuizSeq`,
  `ClassicNLP.l2CondNumber_diagEquilibrate_normalGram_le_sq`.
- `stageOneStep`, `stageOneStep_stepSize_bounds`, `stageOneRun`, `stageOneRun_pos`,
  `stageTwo_warmStart_pos`.
- `quadLeastSquaresObj_classicNewton_steepestDescent_le`,
  `quadLeastSquaresObj_classicNewton_csd_le_pow`, `classicNewton_steepestDescent_rate_lt_one`.
- `fin2WitnessLstm`, `fin2_ipmLstm_witness`.

## Source correspondence

- Coordinate-wise LSTM optimizer (`eq:LSTM`, lines 329–345): `phiGrad`, `CoordWiseLstmOptimizer`,
  `CoordWiseLstmOptimizer.paramCount_eq`, `CoordWiseLstmOptimizer.stepState`,
  `CoordWiseLstmOptimizer.unrollStates`, `CoordWiseLstmOptimizer.evalSeq`,
  `CoordWiseLstmOptimizer.solveLS`, `ClassicNLP.solveNewtonLS`.
- Self-supervised training loss (lines 346–356): `instanceTrainingLoss`, `trainingLoss`,
  `trainingLoss_nonneg`, `instanceTrainingLoss_eq_zero_iff`, `trainingLoss_eq_zero_iff`.
- Ruiz preconditioning of the normal equations (lines 357–359): `ClassicNLP.normalGram`,
  `ClassicNLP.l2CondNumber_normalGram`, `ClassicNLP.posDef_symmRuizSeq_normalGram`,
  `ClassicNLP.symmRuizSeq_normalGram_mulVec_eq_iff`,
  `ClassicNLP.isExactNewtonStep_iff_symmRuizSeq_normalGram_mulVec`,
  `ClassicNLP.l2CondNumber_diagEquilibrate_normalGram_le_symmRuizSeq`,
  `ClassicNLP.l2CondNumber_diagEquilibrate_normalGram_le_sq`.
- Two-stage IPM-LSTM framework (lines 360–365): `stageOneStep`, `stageOneStep_stepSize_bounds`,
  `stageOneRun`, `stageOneRun_pos`, `stageTwo_warmStart_pos`.
- Steepest-descent conditioning rate (eq. (32), lines 1295–1308):
  `quadLeastSquaresObj_classicNewton_steepestDescent_le`,
  `quadLeastSquaresObj_classicNewton_csd_le_pow`, `classicNewton_steepestDescent_rate_lt_one`.

## Formalization Notes

None for Sections 3.3–3.4 and Appendix C.5.3.

-/

public section

open scoped BigOperators Matrix ContDiff RealInnerProductSpace Gradient Matrix.Norms.L2Operator

namespace Papers.arxiv_2410_15731

/-! ### 1. Least-Squares Gradient and Coordinate-Wise LSTM Optimizer -/

section LeastSquaresGradient

variable {ι : Type*} [Fintype ι]

/-- Gradient `Jᵀ (J y + F)` of the least-squares objective
`\phi(y) = \frac{1}{2} \| J y + F \|_2^2`. -/
@[expose] noncomputable def phiGrad (J : Matrix ι ι ℝ) (F y : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  Optimization.euclideanLin Jᵀ (Optimization.euclideanLin J y + F)

/-- Definitional unfolding of `phiGrad`. -/
theorem phiGrad_def (J : Matrix ι ι ℝ) (F y : EuclideanSpace ℝ ι) :
    phiGrad J F y = Optimization.euclideanLin Jᵀ (Optimization.euclideanLin J y + F) := rfl

/-- Coordinate representation of `phiGrad J F y` in `.ofLp`. -/
@[simp, grind =]
theorem phiGrad_ofLp (J : Matrix ι ι ℝ) (F y : EuclideanSpace ℝ ι) :
    (phiGrad J F y).ofLp = Jᵀ *ᵥ (J *ᵥ y.ofLp + F.ofLp) := rfl

/-- The Hilbert-space gradient of `Optimization.quadLeastSquaresObj J F` at `y` equals
`phiGrad J F y`. -/
theorem phiGrad_eq_gradient (J : Matrix ι ι ℝ) (F y : EuclideanSpace ℝ ι) :
    ∇ (Optimization.quadLeastSquaresObj J F) y = phiGrad J F y :=
  (Optimization.hasGradientAt_quadLeastSquaresObj J F y).gradient

/-- Fréchet gradient witness for `Optimization.quadLeastSquaresObj J F` with derivative value
`phiGrad J F y`. -/
theorem hasGradientAt_quadLeastSquaresObj_phiGrad (J : Matrix ι ι ℝ) (F y : EuclideanSpace ℝ ι) :
    HasGradientAt (Optimization.quadLeastSquaresObj J F) (phiGrad J F y) y :=
  Optimization.hasGradientAt_quadLeastSquaresObj J F y

/-- Identification of `phiGrad J F y` with the normal quadratic gradient `Optimization.quadGrad`
for `Jᵀ * J` and `-Jᵀ F`. -/
theorem phiGrad_eq_quadGrad (J : Matrix ι ι ℝ) (F y : EuclideanSpace ℝ ι) :
    phiGrad J F y =
      Optimization.quadGrad (Jᵀ * J) (-(Optimization.euclideanLin Jᵀ F)) y :=
  (Optimization.quadGrad_transpose_mul_self_eq J F y).symm

/-- Joint smoothness `ContDiff ℝ k` of `(F, y) ↦ phiGrad J F y` for every regularity `k`. -/
theorem contDiff_phiGrad (J : Matrix ι ι ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ phiGrad J p.1 p.2) := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    (Optimization.euclideanLin J).toContinuousLinearMap
  let LT : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    (Optimization.euclideanLin Jᵀ).toContinuousLinearMap
  have hfun : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ phiGrad J p.1 p.2) =
      fun p ↦ LT (L p.2 + p.1) := by
    ext p i
    simp [phiGrad_def, L, LT]
  rw [hfun]
  exact LT.contDiff.comp ((L.contDiff.comp contDiff_snd).add contDiff_fst)

/-- Smoothness `ContDiff ℝ k` of `y ↦ phiGrad J F y` for fixed `J` and `F`. -/
theorem contDiff_phiGrad_right (J : Matrix ι ι ℝ) (F : EuclideanSpace ℝ ι) {k : WithTop ℕ∞} :
    ContDiff ℝ k (phiGrad J F) :=
  (contDiff_phiGrad J).comp₂ contDiff_const contDiff_id

end LeastSquaresGradient

section CoordWiseLstm

/-- Coordinate-wise LSTM optimizer architecture for solving quadratic least-squares subproblems of
arbitrary dimension by sharing a 2-input `LstmCell` and a 1-output `AffineLayer` across all
coordinates and unrolling steps. -/
@[ext]
structure CoordWiseLstmOptimizer (hidDim : ℕ) where
  /-- Shared LSTM cell taking `(y_i, (∇φ(y))_i) ∈ ℝ^2` and coordinate state `(h_i, c_i)`. -/
  cell : NeuralNetwork.LstmCell 2 hidDim
  /-- Shared affine readout mapping the hidden state `h_i ∈ ℝ^{hidDim}` to `ℝ`. -/
  readout : NeuralNetwork.AffineLayer hidDim 1

namespace CoordWiseLstmOptimizer

/-- Total number of scalar learnable parameters in a `CoordWiseLstmOptimizer hidDim`. -/
@[expose] def paramCount {hidDim : ℕ} (net : CoordWiseLstmOptimizer hidDim) : ℕ :=
  net.cell.paramCount + net.readout.paramCount

/-- Definitional unfolding of `CoordWiseLstmOptimizer.paramCount`. -/
theorem paramCount_def {hidDim : ℕ} (net : CoordWiseLstmOptimizer hidDim) :
    net.paramCount = net.cell.paramCount + net.readout.paramCount := rfl

/-- Dimension-independent parameter count formula: a `CoordWiseLstmOptimizer hidDim` has exactly
`hidDim * (4 * hidDim + 13) + 1` scalar parameters, independent of problem dimension. -/
theorem paramCount_eq {hidDim : ℕ} (net : CoordWiseLstmOptimizer hidDim) :
    net.paramCount = hidDim * (4 * hidDim + 13) + 1 := by
  rw [net.paramCount_def, NeuralNetwork.LstmCell.paramCount_eq,
    NeuralNetwork.AffineLayer.paramCount_eq]
  ring

section Dynamics

variable {hidDim : ℕ} {ι : Type*} [Fintype ι]

/-- Single coordinate-wise LSTM cell step acting across all coordinates `i : ι` on `(y, states)`,
feeding `![y.ofLp i, (phiGrad J F y).ofLp i]` into `net.cell.step` and reading out
`y_next = WithLp.toLp 2 (fun i ↦ net.readout.eval (hc_next i).1 0)`. -/
@[expose] noncomputable def stepState (net : CoordWiseLstmOptimizer hidDim) (J : Matrix ι ι ℝ)
    (F : EuclideanSpace ℝ ι)
    (ys : EuclideanSpace ℝ ι × (ι → (Fin hidDim → ℝ) × (Fin hidDim → ℝ))) :
    EuclideanSpace ℝ ι × (ι → (Fin hidDim → ℝ) × (Fin hidDim → ℝ)) :=
  let g := phiGrad J F ys.1
  let hcNext : ι → (Fin hidDim → ℝ) × (Fin hidDim → ℝ) :=
    fun i ↦ net.cell.step ![ys.1.ofLp i, g.ofLp i] (ys.2 i)
  let yNext : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 fun i ↦ net.readout.eval (hcNext i).1 0
  (yNext, hcNext)

/-- Definitional unfolding of `CoordWiseLstmOptimizer.stepState`. -/
theorem stepState_def (net : CoordWiseLstmOptimizer hidDim) (J : Matrix ι ι ℝ)
    (F : EuclideanSpace ℝ ι)
    (ys : EuclideanSpace ℝ ι × (ι → (Fin hidDim → ℝ) × (Fin hidDim → ℝ))) :
    net.stepState J F ys =
      (WithLp.toLp 2 fun i ↦
          net.readout.eval (net.cell.step ![ys.1.ofLp i, (phiGrad J F ys.1).ofLp i] (ys.2 i)).1 0,
        fun i ↦ net.cell.step ![ys.1.ofLp i, (phiGrad J F ys.1).ofLp i] (ys.2 i)) :=
  rfl

/-- Coordinate output formula for the first component `(net.stepState J F ys).1`. -/
@[simp, grind =]
theorem stepState_fst_ofLp (net : CoordWiseLstmOptimizer hidDim) (J : Matrix ι ι ℝ)
    (F : EuclideanSpace ℝ ι)
    (ys : EuclideanSpace ℝ ι × (ι → (Fin hidDim → ℝ) × (Fin hidDim → ℝ))) (i : ι) :
    (net.stepState J F ys).1.ofLp i =
      net.readout.eval ((net.stepState J F ys).2 i).1 0 := rfl

/-- Hidden/cell state update formula for `(net.stepState J F ys).2`. -/
@[simp, grind =]
theorem stepState_snd_apply (net : CoordWiseLstmOptimizer hidDim) (J : Matrix ι ι ℝ)
    (F : EuclideanSpace ℝ ι)
    (ys : EuclideanSpace ℝ ι × (ι → (Fin hidDim → ℝ) × (Fin hidDim → ℝ))) (i : ι) :
    (net.stepState J F ys).2 i =
      net.cell.step ![ys.1.ofLp i, (phiGrad J F ys.1).ofLp i] (ys.2 i) := rfl

/-- Strict boundedness `|h_{i,j}| < 1` of every hidden coordinate produced by `stepState`. -/
theorem abs_stepState_hidden_lt_one (net : CoordWiseLstmOptimizer hidDim) (J : Matrix ι ι ℝ)
    (F : EuclideanSpace ℝ ι)
    (ys : EuclideanSpace ℝ ι × (ι → (Fin hidDim → ℝ) × (Fin hidDim → ℝ)))
    (i : ι) (j : Fin hidDim) :
    |((net.stepState J F ys).2 i).1 j| < 1 := by
  rw [stepState_snd_apply]
  exact net.cell.abs_step_fst_lt_one _ (ys.2 i) j

private lemma abs_readout_eval_zero_le_of_abs_lt_one (L : NeuralNetwork.AffineLayer hidDim 1)
    {h : Fin hidDim → ℝ} (hh : ∀ j : Fin hidDim, |h j| < 1) :
    |L.eval h 0| ≤ (∑ j : Fin hidDim, |L.weight 0 j|) + |L.bias 0| := by
  rw [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hh j).le

/-- Uniform coordinatewise bound on the output `(net.stepState J F ys).1` depending only on the
readout parameters. -/
theorem abs_stepState_fst_le (net : CoordWiseLstmOptimizer hidDim) (J : Matrix ι ι ℝ)
    (F : EuclideanSpace ℝ ι)
    (ys : EuclideanSpace ℝ ι × (ι → (Fin hidDim → ℝ) × (Fin hidDim → ℝ))) (i : ι) :
    |(net.stepState J F ys).1.ofLp i| ≤
      (∑ j : Fin hidDim, |net.readout.weight 0 j|) + |net.readout.bias 0| := by
  rw [stepState_fst_ofLp]
  exact abs_readout_eval_zero_le_of_abs_lt_one net.readout
    fun j ↦ net.abs_stepState_hidden_lt_one J F ys i j

private lemma norm_toLp_le_sqrt_card_mul_of_abs_le {x : EuclideanSpace ℝ ι} {B : ℝ}
    (hB : 0 ≤ B) (hx : ∀ i : ι, |x.ofLp i| ≤ B) :
    ‖x‖ ≤ Real.sqrt (Fintype.card ι) * B := by
  refine (sq_le_sq₀ (norm_nonneg x) (mul_nonneg (Real.sqrt_nonneg _) hB)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc ∑ i : ι, (x.ofLp i) ^ 2
      ≤ ∑ _i : ι, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs (x.ofLp i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
    _ = (Fintype.card ι : ℝ) * B ^ 2 := by simp

/-- Explicit uniform Euclidean norm bound on the output `(net.stepState J F ys).1`:
`‖y_next‖ ≤ √|ι| * (∑_j |W_{0,j}| + |b_0|)`. -/
theorem norm_stepState_fst_le (net : CoordWiseLstmOptimizer hidDim) (J : Matrix ι ι ℝ)
    (F : EuclideanSpace ℝ ι)
    (ys : EuclideanSpace ℝ ι × (ι → (Fin hidDim → ℝ) × (Fin hidDim → ℝ))) :
    ‖(net.stepState J F ys).1‖ ≤
      Real.sqrt (Fintype.card ι) *
        ((∑ j : Fin hidDim, |net.readout.weight 0 j|) + |net.readout.bias 0|) := by
  refine norm_toLp_le_sqrt_card_mul_of_abs_le ?_ (net.abs_stepState_fst_le J F ys)
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (abs_nonneg _)

private lemma contDiff_affineLayer_eval {d₁ d₂ : ℕ} (L : NeuralNetwork.AffineLayer d₁ d₂) :
    ContDiff ℝ ⊤ L.eval := by
  refine contDiff_pi.mpr fun i ↦ ?_
  simp only [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  exact (ContDiff.sum fun j _ ↦
    contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin d₁ ↦ ℝ) j)).add contDiff_const

/-- Joint `ContDiff ℝ ⊤` smoothness of `(F, ys) ↦ net.stepState J F ys`. -/
theorem contDiff_stepState_uncurry (net : CoordWiseLstmOptimizer hidDim) (J : Matrix ι ι ℝ) :
    ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ ι ×
          (EuclideanSpace ℝ ι × (ι → (Fin hidDim → ℝ) × (Fin hidDim → ℝ))) ↦
        net.stepState J p.1 p.2) := by
  let hcNext :
      EuclideanSpace ℝ ι ×
          (EuclideanSpace ℝ ι × (ι → (Fin hidDim → ℝ) × (Fin hidDim → ℝ))) →
        ι → (Fin hidDim → ℝ) × (Fin hidDim → ℝ) :=
    fun p i ↦ net.cell.step ![p.2.1.ofLp i, (phiGrad J p.1 p.2.1).ofLp i] (p.2.2 i)
  have hy : ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ ι ×
          (EuclideanSpace ℝ ι × (ι → (Fin hidDim → ℝ) × (Fin hidDim → ℝ))) ↦
        p.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hg : ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ ι ×
          (EuclideanSpace ℝ ι × (ι → (Fin hidDim → ℝ) × (Fin hidDim → ℝ))) ↦
        phiGrad J p.1 p.2.1) :=
    (contDiff_phiGrad J).comp₂ contDiff_fst hy
  have hhc : ContDiff ℝ ⊤ hcNext := by
    refine contDiff_pi.mpr fun i ↦ ?_
    have hinp : ContDiff ℝ ⊤
        (fun p : EuclideanSpace ℝ ι ×
            (EuclideanSpace ℝ ι × (ι → (Fin hidDim → ℝ) × (Fin hidDim → ℝ))) ↦
          ![p.2.1.ofLp i, (phiGrad J p.1 p.2.1).ofLp i]) := by
      refine contDiff_pi.mpr fun j ↦ ?_
      fin_cases j
      · exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hy
      · exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hg
    have hst : ContDiff ℝ ⊤
        (fun p : EuclideanSpace ℝ ι ×
            (EuclideanSpace ℝ ι × (ι → (Fin hidDim → ℝ) × (Fin hidDim → ℝ))) ↦
          p.2.2 i) :=
      (contDiff_apply ℝ (fun _ : ι ↦ (Fin hidDim → ℝ) × (Fin hidDim → ℝ)) i).comp
        (contDiff_snd.comp contDiff_snd)
    exact net.cell.contDiff_step_uncurry.comp₂ hinp hst
  have hyn : ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ ι ×
          (EuclideanSpace ℝ ι × (ι → (Fin hidDim → ℝ) × (Fin hidDim → ℝ))) ↦
        WithLp.toLp 2 fun i : ι ↦ net.readout.eval (hcNext p i).1 0) := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.contDiff.comp ?_
    refine contDiff_pi.mpr fun i ↦ ?_
    exact (contDiff_apply ℝ _ 0).comp
      ((contDiff_affineLayer_eval net.readout).comp
        (contDiff_fst.comp ((contDiff_apply ℝ _ i).comp hhc)))
  exact hyn.prodMk hhc

/-- `ContDiff ℝ ⊤` smoothness of `ys ↦ net.stepState J F ys` for fixed `J` and `F`. -/
theorem contDiff_stepState (net : CoordWiseLstmOptimizer hidDim) (J : Matrix ι ι ℝ)
    (F : EuclideanSpace ℝ ι) :
    ContDiff ℝ ⊤ (net.stepState J F) :=
  (net.contDiff_stepState_uncurry J).comp₂ contDiff_const contDiff_id

/-- Continuity of `ys ↦ net.stepState J F ys` for fixed `J` and `F`. -/
theorem continuous_stepState (net : CoordWiseLstmOptimizer hidDim) (J : Matrix ι ι ℝ)
    (F : EuclideanSpace ℝ ι) :
    Continuous (net.stepState J F) :=
  (net.contDiff_stepState J F).continuous

/-- Unroll the coordinate-wise LSTM optimizer for `T` steps starting from zero primal-dual
direction `y₀ = 0` and zero hidden/cell states, returning all `T + 1` state pairs. -/
@[expose] noncomputable def unrollStates (net : CoordWiseLstmOptimizer hidDim) (J : Matrix ι ι ℝ)
    (F : EuclideanSpace ℝ ι) (T : ℕ) :
    Fin (T + 1) → EuclideanSpace ℝ ι × (ι → (Fin hidDim → ℝ) × (Fin hidDim → ℝ)) :=
  Fin.induction (0, fun _ ↦ (0, 0)) (fun _ s ↦ net.stepState J F s)

/-- Initial state (`t = 0`) of `unrollStates` is `(0, fun _ ↦ (0, 0))`. -/
@[simp, grind =]
theorem unrollStates_zero (net : CoordWiseLstmOptimizer hidDim) (J : Matrix ι ι ℝ)
    (F : EuclideanSpace ℝ ι) (T : ℕ) :
    net.unrollStates J F T 0 = (0, fun _ ↦ (0, 0)) := by
  unfold unrollStates
  exact Fin.induction_zero (motive := fun _ ↦
    EuclideanSpace ℝ ι × (ι → (Fin hidDim → ℝ) × (Fin hidDim → ℝ)))
    (0, fun _ ↦ (0, 0)) (fun _ s ↦ net.stepState J F s)

/-- Successor recurrence of `unrollStates` at step `t : Fin T`. -/
@[simp, grind =]
theorem unrollStates_succ (net : CoordWiseLstmOptimizer hidDim) (J : Matrix ι ι ℝ)
    (F : EuclideanSpace ℝ ι) (T : ℕ) (t : Fin T) :
    net.unrollStates J F T t.succ =
      net.stepState J F (net.unrollStates J F T t.castSucc) := by
  unfold unrollStates
  exact Fin.induction_succ (motive := fun _ ↦
    EuclideanSpace ℝ ι × (ι → (Fin hidDim → ℝ) × (Fin hidDim → ℝ)))
    (0, fun _ ↦ (0, 0)) (fun _ s ↦ net.stepState J F s) t

/-- Sequence of `T` least-squares iterate estimates `(y_1, ..., y_T)` produced by `net`. -/
@[expose] noncomputable def evalSeq (net : CoordWiseLstmOptimizer hidDim) (J : Matrix ι ι ℝ)
    (F : EuclideanSpace ℝ ι) (T : ℕ) (t : Fin T) : EuclideanSpace ℝ ι :=
  (net.unrollStates J F T t.succ).1

/-- Definitional unfolding of `CoordWiseLstmOptimizer.evalSeq`. -/
theorem evalSeq_def (net : CoordWiseLstmOptimizer hidDim) (J : Matrix ι ι ℝ)
    (F : EuclideanSpace ℝ ι) (T : ℕ) :
    net.evalSeq J F T = fun t : Fin T ↦ (net.unrollStates J F T t.succ).1 := rfl

/-- Pointwise evaluation formula for `CoordWiseLstmOptimizer.evalSeq`. -/
@[simp, grind =]
theorem evalSeq_apply (net : CoordWiseLstmOptimizer hidDim) (J : Matrix ι ι ℝ)
    (F : EuclideanSpace ℝ ι) (T : ℕ) (t : Fin T) :
    net.evalSeq J F T t = (net.unrollStates J F T t.succ).1 := rfl

/-- Final approximate least-squares solution `y_T` returned after `T` LSTM cells starting from
`y₀ = 0` and zero hidden/cell states. -/
@[expose] noncomputable def solveLS (net : CoordWiseLstmOptimizer hidDim) (J : Matrix ι ι ℝ)
    (F : EuclideanSpace ℝ ι) (T : ℕ) : EuclideanSpace ℝ ι :=
  (net.unrollStates J F T (Fin.last T)).1

/-- Definitional unfolding of `CoordWiseLstmOptimizer.solveLS`. -/
theorem solveLS_def (net : CoordWiseLstmOptimizer hidDim) (J : Matrix ι ι ℝ)
    (F : EuclideanSpace ℝ ι) (T : ℕ) :
    net.solveLS J F T = (net.unrollStates J F T (Fin.last T)).1 := rfl

/-- At `T = 0`, `net.solveLS J F 0` equals the zero initial estimate `0`. -/
@[simp, grind =]
theorem solveLS_zero (net : CoordWiseLstmOptimizer hidDim) (J : Matrix ι ι ℝ)
    (F : EuclideanSpace ℝ ι) :
    net.solveLS J F 0 = 0 := by
  rw [net.solveLS_def, Fin.last_zero, net.unrollStates_zero]

/-- For `0 < T`, `net.solveLS J F T` equals the final entry of `net.evalSeq J F T`. -/
theorem solveLS_eq_last (net : CoordWiseLstmOptimizer hidDim) (J : Matrix ι ι ℝ)
    (F : EuclideanSpace ℝ ι) {T : ℕ} (hT : 0 < T) :
    net.solveLS J F T = net.evalSeq J F T ⟨T - 1, by omega⟩ := by
  rw [solveLS_def, evalSeq_apply]
  have hlast : Fin.last T = (⟨T - 1, by omega⟩ : Fin T).succ := by
    ext; simp; omega
  rw [hlast]

/-- Strict hidden-state bound `|h_{t,i,j}| < 1` at every unrolled time step `t : Fin T`. -/
theorem abs_unrollStates_hidden_lt_one (net : CoordWiseLstmOptimizer hidDim) (J : Matrix ι ι ℝ)
    (F : EuclideanSpace ℝ ι) (T : ℕ) (t : Fin T) (i : ι) (j : Fin hidDim) :
    |((net.unrollStates J F T t.succ).2 i).1 j| < 1 := by
  rw [unrollStates_succ]
  exact net.abs_stepState_hidden_lt_one J F _ i j

/-- Uniform Euclidean norm bound on every unrolled iterate `net.evalSeq J F T t`. -/
theorem norm_evalSeq_le (net : CoordWiseLstmOptimizer hidDim) (J : Matrix ι ι ℝ)
    (F : EuclideanSpace ℝ ι) (T : ℕ) (t : Fin T) :
    ‖net.evalSeq J F T t‖ ≤
      Real.sqrt (Fintype.card ι) *
        ((∑ j : Fin hidDim, |net.readout.weight 0 j|) + |net.readout.bias 0|) := by
  rw [evalSeq_apply, unrollStates_succ]
  exact net.norm_stepState_fst_le J F _

/-- Uniform Euclidean norm bound on the final LSTM output `net.solveLS J F T` for every `T : ℕ`. -/
theorem norm_solveLS_le (net : CoordWiseLstmOptimizer hidDim) (J : Matrix ι ι ℝ)
    (F : EuclideanSpace ℝ ι) (T : ℕ) :
    ‖net.solveLS J F T‖ ≤
      Real.sqrt (Fintype.card ι) *
        ((∑ j : Fin hidDim, |net.readout.weight 0 j|) + |net.readout.bias 0|) := by
  cases T with
  | zero =>
    rw [solveLS_zero, norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _)
      (add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (abs_nonneg _))
  | succ T' =>
    rw [net.solveLS_eq_last J F (Nat.succ_pos T')]
    exact net.norm_evalSeq_le J F (T' + 1) _

/-- `ContDiff ℝ ⊤` smoothness of `F ↦ net.unrollStates J F T` in the residual vector `F`. -/
theorem contDiff_unrollStates (net : CoordWiseLstmOptimizer hidDim) (J : Matrix ι ι ℝ) (T : ℕ) :
    ContDiff ℝ ⊤ (fun F : EuclideanSpace ℝ ι ↦ net.unrollStates J F T) := by
  refine contDiff_pi.mpr fun t ↦ ?_
  refine Fin.induction
    (motive := fun s ↦ ContDiff ℝ ⊤ fun F : EuclideanSpace ℝ ι ↦ net.unrollStates J F T s)
    ?_ (fun s ih ↦ ?_) t
  · simpa only [unrollStates_zero] using contDiff_const
  · simp_rw [unrollStates_succ]
    exact (net.contDiff_stepState_uncurry J).comp₂ contDiff_id ih

/-- `ContDiff ℝ ⊤` smoothness of `F ↦ net.evalSeq J F T`. -/
theorem contDiff_evalSeq (net : CoordWiseLstmOptimizer hidDim) (J : Matrix ι ι ℝ) (T : ℕ) :
    ContDiff ℝ ⊤ (fun F : EuclideanSpace ℝ ι ↦ net.evalSeq J F T) :=
  contDiff_pi.mpr fun t ↦
    contDiff_fst.comp ((contDiff_apply ℝ _ t.succ).comp (net.contDiff_unrollStates J T))

/-- `ContDiff ℝ ⊤` smoothness of `F ↦ net.solveLS J F T`. -/
theorem contDiff_solveLS (net : CoordWiseLstmOptimizer hidDim) (J : Matrix ι ι ℝ) (T : ℕ) :
    ContDiff ℝ ⊤ (fun F : EuclideanSpace ℝ ι ↦ net.solveLS J F T) :=
  contDiff_fst.comp ((contDiff_apply ℝ _ (Fin.last T)).comp (net.contDiff_unrollStates J T))

/-- Continuity of `F ↦ net.solveLS J F T`. -/
theorem continuous_solveLS (net : CoordWiseLstmOptimizer hidDim) (J : Matrix ι ι ℝ) (T : ℕ) :
    Continuous (fun F : EuclideanSpace ℝ ι ↦ net.solveLS J F T) :=
  (net.contDiff_solveLS J T).continuous

end Dynamics

end CoordWiseLstmOptimizer

namespace ClassicNLP

/-- Approximate Newton direction computed by running `T` cells of `net` on the least-squares
problem for `P` at centering parameter `σ` and primal-dual iterate `w`. -/
@[expose] noncomputable def solveNewtonLS {n m hidDim : ℕ} (P : ClassicNLP n m)
    (net : CoordWiseLstmOptimizer hidDim) (T : ℕ) (σ : ℝ) (w : KKTVec n m) : KKTVec n m :=
  net.solveLS (P.kktJacobian w) (P.perturbedResidual σ w) T

/-- Definitional unfolding of `ClassicNLP.solveNewtonLS`. -/
theorem solveNewtonLS_def {n m hidDim : ℕ} (P : ClassicNLP n m)
    (net : CoordWiseLstmOptimizer hidDim) (T : ℕ) (σ : ℝ) (w : KKTVec n m) :
    P.solveNewtonLS net T σ w =
      net.solveLS (P.kktJacobian w) (P.perturbedResidual σ w) T := rfl

/-- Uniform Euclidean norm bound on `P.solveNewtonLS net T σ w` independent of `σ`, `w`, and `T`. -/
theorem norm_solveNewtonLS_le {n m hidDim : ℕ} (P : ClassicNLP n m)
    (net : CoordWiseLstmOptimizer hidDim) (T : ℕ) (σ : ℝ) (w : KKTVec n m) :
    ‖P.solveNewtonLS net T σ w‖ ≤
      Real.sqrt ((2 * n + m : ℕ) : ℝ) *
        ((∑ j : Fin hidDim, |net.readout.weight 0 j|) + |net.readout.bias 0|) := by
  rw [solveNewtonLS_def]
  have hcard : Fintype.card (Fin n ⊕ Fin m ⊕ Fin n) = 2 * n + m := by
    simp [Fintype.card_sum]; ring
  simpa only [hcard] using
    net.norm_solveLS_le (P.kktJacobian w) (P.perturbedResidual σ w) T

end ClassicNLP

end CoordWiseLstm

/-! ### 2. Self-Supervised Training Loss -/

section SelfSupervisedTrainingLoss

variable {n m hidDim : ℕ}

/-- Per-instance self-supervised training loss averaging
`\frac{1}{2} \| J^k y_{k,t} + F^k \|_2^2` over `K` outer iterates `wSeq` and `T` LSTM unrolling
steps (guarded to `0` when `K = 0` or `T = 0`). -/
@[expose] noncomputable def instanceTrainingLoss (P : ClassicNLP n m) (σ : ℝ) {K : ℕ}
    (wSeq : Fin K → KKTVec n m) (net : CoordWiseLstmOptimizer hidDim) (T : ℕ) : ℝ :=
  if K = 0 ∨ T = 0 then 0
  else (1 / (K : ℝ)) * ∑ k : Fin K, (1 / (T : ℝ)) * ∑ t : Fin T,
    Optimization.quadLeastSquaresObj (P.kktJacobian (wSeq k))
      (P.perturbedResidual σ (wSeq k))
      (net.evalSeq (P.kktJacobian (wSeq k)) (P.perturbedResidual σ (wSeq k)) T t)

/-- Definitional unfolding of `instanceTrainingLoss`. -/
theorem instanceTrainingLoss_def (P : ClassicNLP n m) (σ : ℝ) {K : ℕ}
    (wSeq : Fin K → KKTVec n m) (net : CoordWiseLstmOptimizer hidDim) (T : ℕ) :
    instanceTrainingLoss P σ wSeq net T =
      if K = 0 ∨ T = 0 then 0
      else (1 / (K : ℝ)) * ∑ k : Fin K, (1 / (T : ℝ)) * ∑ t : Fin T,
        Optimization.quadLeastSquaresObj (P.kktJacobian (wSeq k))
          (P.perturbedResidual σ (wSeq k))
          (net.evalSeq (P.kktJacobian (wSeq k)) (P.perturbedResidual σ (wSeq k)) T t) := rfl

/-- When `K = 0`, `instanceTrainingLoss` vanishes. -/
@[simp, grind =]
theorem instanceTrainingLoss_zero_outer (P : ClassicNLP n m) (σ : ℝ)
    (wSeq : Fin 0 → KKTVec n m) (net : CoordWiseLstmOptimizer hidDim) (T : ℕ) :
    instanceTrainingLoss P σ wSeq net T = 0 := by
  simp [instanceTrainingLoss_def P σ wSeq net T]

/-- When `T = 0`, `instanceTrainingLoss` vanishes. -/
@[simp, grind =]
theorem instanceTrainingLoss_zero_inner (P : ClassicNLP n m) (σ : ℝ) {K : ℕ}
    (wSeq : Fin K → KKTVec n m) (net : CoordWiseLstmOptimizer hidDim) :
    instanceTrainingLoss P σ wSeq net 0 = 0 := by
  simp [instanceTrainingLoss_def P σ wSeq net 0]

/-- Averaged self-supervised training loss over a dataset `M : Fin N → ClassicNLP n m` of `N`
standard-form NLP instances (guarded to `0` when `N = 0`). -/
@[expose] noncomputable def trainingLoss {N K : ℕ} (M : Fin N → ClassicNLP n m) (σ : ℝ)
    (wSeq : Fin N → Fin K → KKTVec n m) (net : CoordWiseLstmOptimizer hidDim) (T : ℕ) : ℝ :=
  if N = 0 then 0
  else (1 / (N : ℝ)) * ∑ i : Fin N, instanceTrainingLoss (M i) σ (wSeq i) net T

/-- Definitional unfolding of `trainingLoss`. -/
theorem trainingLoss_def {N K : ℕ} (M : Fin N → ClassicNLP n m) (σ : ℝ)
    (wSeq : Fin N → Fin K → KKTVec n m) (net : CoordWiseLstmOptimizer hidDim) (T : ℕ) :
    trainingLoss M σ wSeq net T =
      if N = 0 then 0
      else (1 / (N : ℝ)) * ∑ i : Fin N, instanceTrainingLoss (M i) σ (wSeq i) net T := rfl

/-- When `N = 0`, `trainingLoss` vanishes. -/
@[simp, grind =]
theorem trainingLoss_zero_dataset {K : ℕ} (M : Fin 0 → ClassicNLP n m) (σ : ℝ)
    (wSeq : Fin 0 → Fin K → KKTVec n m) (net : CoordWiseLstmOptimizer hidDim) (T : ℕ) :
    trainingLoss M σ wSeq net T = 0 := by
  simp [trainingLoss_def M σ wSeq net T]

/-- Nonnegativity of `instanceTrainingLoss`. -/
theorem instanceTrainingLoss_nonneg (P : ClassicNLP n m) (σ : ℝ) {K : ℕ}
    (wSeq : Fin K → KKTVec n m) (net : CoordWiseLstmOptimizer hidDim) (T : ℕ) :
    0 ≤ instanceTrainingLoss P σ wSeq net T := by
  rw [instanceTrainingLoss_def P σ wSeq net T]
  split_ifs
  · exact le_rfl
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ ?_)
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun t _ ↦ Optimization.quadLeastSquaresObj_nonneg _ _ _)

/-- Nonnegativity of the dataset self-supervised `trainingLoss`. -/
theorem trainingLoss_nonneg {N K : ℕ} (M : Fin N → ClassicNLP n m) (σ : ℝ)
    (wSeq : Fin N → Fin K → KKTVec n m) (net : CoordWiseLstmOptimizer hidDim) (T : ℕ) :
    0 ≤ trainingLoss M σ wSeq net T := by
  rw [trainingLoss_def]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ instanceTrainingLoss_nonneg (M i) σ (wSeq i) net T)

/-- For `0 < K` and `0 < T`, `instanceTrainingLoss` vanishes iff every unrolled iterate `y_{k,t}`
is an exact Newton step for `P` at `wSeq k`. -/
theorem instanceTrainingLoss_eq_zero_iff (P : ClassicNLP n m) (σ : ℝ) {K T : ℕ}
    (hK : 0 < K) (hT : 0 < T) (wSeq : Fin K → KKTVec n m)
    (net : CoordWiseLstmOptimizer hidDim) :
    instanceTrainingLoss P σ wSeq net T = 0 ↔
      ∀ (k : Fin K) (t : Fin T),
        P.IsExactNewtonStep σ (wSeq k)
          (net.evalSeq (P.kktJacobian (wSeq k)) (P.perturbedResidual σ (wSeq k)) T t) := by
  rw [instanceTrainingLoss_def P σ wSeq net T]
  have hKT : ¬ (K = 0 ∨ T = 0) := by omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hKT]
  have hKpos : (0 : ℝ) < 1 / (K : ℝ) := by positivity
  have hTpos : (0 : ℝ) < 1 / (T : ℝ) := by positivity
  rw [mul_eq_zero, or_iff_right hKpos.ne', Finset.sum_eq_zero_iff_of_nonneg]
  · simp_rw [Finset.mem_univ, true_implies, mul_eq_zero, or_iff_right hTpos.ne']
    constructor
    · intro h k t
      have hsum := Finset.sum_eq_zero_iff_of_nonneg (fun s _ ↦
        Optimization.quadLeastSquaresObj_nonneg _ _ _) |>.mp (h k) t (Finset.mem_univ t)
      exact (P.isExactNewtonStep_iff_quadLeastSquaresObj_eq_zero σ (wSeq k) _).mpr hsum
    · intro h k
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      exact (P.isExactNewtonStep_iff_quadLeastSquaresObj_eq_zero σ (wSeq k) _).mp (h k t)
  · intro k _
    exact mul_nonneg hTpos.le
      (Finset.sum_nonneg fun t _ ↦ Optimization.quadLeastSquaresObj_nonneg _ _ _)

/-- For `0 < N`, `0 < K`, and `0 < T`, the dataset `trainingLoss` vanishes iff every unrolled
iterate `y_{i,k,t}` solves `(M i).IsExactNewtonStep σ (wSeq i k) y_{i,k,t}`. -/
theorem trainingLoss_eq_zero_iff {N K T : ℕ} (hN : 0 < N) (hK : 0 < K) (hT : 0 < T)
    (M : Fin N → ClassicNLP n m) (σ : ℝ) (wSeq : Fin N → Fin K → KKTVec n m)
    (net : CoordWiseLstmOptimizer hidDim) :
    trainingLoss M σ wSeq net T = 0 ↔
      ∀ (i : Fin N) (k : Fin K) (t : Fin T),
        (M i).IsExactNewtonStep σ (wSeq i k)
          (net.evalSeq ((M i).kktJacobian (wSeq i k))
            ((M i).perturbedResidual σ (wSeq i k)) T t) := by
  rw [trainingLoss_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  have hNpos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  rw [mul_eq_zero, or_iff_right hNpos.ne', Finset.sum_eq_zero_iff_of_nonneg]
  · simp_rw [Finset.mem_univ, true_implies, instanceTrainingLoss_eq_zero_iff _ σ hK hT]
  · intro i _
    exact instanceTrainingLoss_nonneg (M i) σ (wSeq i) net T

end SelfSupervisedTrainingLoss

/-! ### 3. Symmetric Ruiz Preconditioning of the Normal Equations -/

section RuizPreconditioning

variable {n m : ℕ}

namespace ClassicNLP

/-- Normal-equation Gram matrix `J(w)ᵀ J(w)` of the KKT Jacobian at `w : KKTVec n m`. -/
@[expose] noncomputable def normalGram (P : ClassicNLP n m) (w : KKTVec n m) :
    Matrix (Fin n ⊕ Fin m ⊕ Fin n) (Fin n ⊕ Fin m ⊕ Fin n) ℝ :=
  (P.kktJacobian w)ᵀ * P.kktJacobian w

/-- Definitional unfolding of `ClassicNLP.normalGram`. -/
theorem normalGram_def (P : ClassicNLP n m) (w : KKTVec n m) :
    P.normalGram w = (P.kktJacobian w)ᵀ * P.kktJacobian w := rfl

/-- The normal-equation Gram matrix `P.normalGram w` is symmetric. -/
theorem normalGram_isSymm (P : ClassicNLP n m) (w : KKTVec n m) :
    (P.normalGram w).IsSymm := by
  rw [P.normalGram_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The normal-equation Gram matrix `P.normalGram w` is positive semidefinite. -/
theorem normalGram_posSemidef (P : ClassicNLP n m) (w : KKTVec n m) :
    (P.normalGram w).PosSemidef := by
  simpa only [normalGram_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (P.kktJacobian w)

/-- When `P.kktJacobian w` is invertible (`IsUnit`), `P.normalGram w` is positive definite. -/
theorem normalGram_posDef_of_isUnit (P : ClassicNLP n m) {w : KKTVec n m}
    (hJ : IsUnit (P.kktJacobian w)) :
    (P.normalGram w).PosDef := by
  have hJ_inj : Function.Injective (P.kktJacobian w).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr hJ
  simpa only [normalGram_def, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
    Matrix.PosDef.one.conjTranspose_mul_mul_same (B := P.kktJacobian w) hJ_inj

/-- Condition number squaring of the normal equations:
`κ(Jᵀ J) = κ(J)^2`. -/
theorem l2CondNumber_normalGram (P : ClassicNLP n m) (w : KKTVec n m) :
    (P.normalGram w).l2CondNumber = (P.kktJacobian w).l2CondNumber ^ 2 := by
  rw [P.normalGram_def, Matrix.l2CondNumber_transpose_mul_self]

/-- Every symmetric Ruiz iterate `(P.normalGram w).symmRuizSeq r` is symmetric. -/
theorem isSymm_symmRuizSeq_normalGram (P : ClassicNLP n m) (w : KKTVec n m) (r : ℕ) :
    ((P.normalGram w).symmRuizSeq r).IsSymm :=
  Matrix.isSymm_symmRuizSeq (P.normalGram_isSymm w) r

/-- Every symmetric Ruiz iterate `(P.normalGram w).symmRuizSeq r` preserves positive
definiteness whenever `IsUnit (P.kktJacobian w)`. -/
theorem posDef_symmRuizSeq_normalGram (P : ClassicNLP n m) {w : KKTVec n m}
    (hJ : IsUnit (P.kktJacobian w)) (r : ℕ) :
    ((P.normalGram w).symmRuizSeq r).PosDef :=
  Matrix.posDef_symmRuizSeq (P.normalGram_posDef_of_isUnit hJ) r

/-- Every symmetric Ruiz iterate `(P.normalGram w).symmRuizSeq r` preserves invertibility whenever
`IsUnit (P.kktJacobian w)`. -/
theorem isUnit_symmRuizSeq_normalGram (P : ClassicNLP n m) {w : KKTVec n m}
    (hJ : IsUnit (P.kktJacobian w)) (r : ℕ) :
    IsUnit ((P.normalGram w).symmRuizSeq r) :=
  Matrix.isUnit_symmRuizSeq (P.normalGram_posDef_of_isUnit hJ).isUnit r

/-- Exact equivalence between the `r`-step symmetric-Ruiz-preconditioned normal equations and
least-squares solutions to the Newton system. -/
theorem symmRuizSeq_normalGram_mulVec_eq_iff (P : ClassicNLP n m) (σ : ℝ) (w : KKTVec n m)
    (r : ℕ) (u : Fin n ⊕ Fin m ⊕ Fin n → ℝ) :
    (P.normalGram w).symmRuizSeq r *ᵥ u =
        Matrix.diagonal ((P.normalGram w).symmRuizDiag r) *ᵥ
          ((P.kktJacobian w)ᵀ *ᵥ (-(P.perturbedResidual σ w)).ofLp) ↔
      Matrix.IsLeastSquaresSol (P.kktJacobian w) (-(P.perturbedResidual σ w))
        (WithLp.toLp 2 (Matrix.diagonal ((P.normalGram w).symmRuizDiag r) *ᵥ u)) := by
  rw [Matrix.symmRuizSeq_mulVec_eq_iff, P.isLeastSquaresSol_newton_iff_normal_eq,
    ← normalGram_def]
  constructor
  · intro h
    apply WithLp.ofLp_injective 2
    simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp] using h
  · intro h
    simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp] using congr_arg WithLp.ofLp h

/-- Exact equivalence between `P.IsExactNewtonStep` (in scaled coordinates `D_r u`) and the
`r`-step symmetric-Ruiz-preconditioned normal equations when `IsUnit (P.kktJacobian w)`. -/
theorem isExactNewtonStep_iff_symmRuizSeq_normalGram_mulVec (P : ClassicNLP n m) (σ : ℝ)
    {w : KKTVec n m} (hJ : IsUnit (P.kktJacobian w)) (r : ℕ)
    (u : Fin n ⊕ Fin m ⊕ Fin n → ℝ) :
    P.IsExactNewtonStep σ w
        (WithLp.toLp 2 (Matrix.diagonal ((P.normalGram w).symmRuizDiag r) *ᵥ u)) ↔
      (P.normalGram w).symmRuizSeq r *ᵥ u =
        Matrix.diagonal ((P.normalGram w).symmRuizDiag r) *ᵥ
          ((P.kktJacobian w)ᵀ *ᵥ (-(P.perturbedResidual σ w)).ofLp) :=
  (P.isExactNewtonStep_iff_isLeastSquaresSol_of_isUnit σ hJ _).trans
    (P.symmRuizSeq_normalGram_mulVec_eq_iff σ w r u).symm

/-- Van der Sluis diagonal conditioning bound comparing diagonal equilibration of `P.normalGram w`
against any `r`-step symmetric Ruiz iterate `(P.normalGram w).symmRuizSeq r`. -/
theorem l2CondNumber_diagEquilibrate_normalGram_le_symmRuizSeq (P : ClassicNLP n m)
    {w : KKTVec n m} (hJ : IsUnit (P.kktJacobian w)) (r : ℕ) :
    (P.normalGram w).diagEquilibrate.l2CondNumber ≤
      ((2 * n + m : ℕ) : ℝ) * ((P.normalGram w).symmRuizSeq r).l2CondNumber := by
  have hA : (P.normalGram w).PosDef := P.normalGram_posDef_of_isUnit hJ
  have hcard : (Fintype.card (Fin n ⊕ Fin m ⊕ Fin n) : ℝ) = ((2 * n + m : ℕ) : ℝ) := by
    simp [Fintype.card_sum]; ring
  have hle := hA.l2CondNumber_diagEquilibrate_le
    ((P.normalGram w).symmRuizDiag r) ((P.normalGram w).symmRuizDiag_ne_zero r)
  rwa [← Matrix.symmRuizSeq_eq_diagonal_mul (P.normalGram w) r, hcard] at hle

/-- Van der Sluis diagonal conditioning bound comparing diagonal equilibration of `P.normalGram w`
against `κ(J)^2`: `κ((Jᵀ J).diagEquilibrate) ≤ (2 * n + m) * κ(J)^2`. -/
theorem l2CondNumber_diagEquilibrate_normalGram_le_sq (P : ClassicNLP n m)
    {w : KKTVec n m} (hJ : IsUnit (P.kktJacobian w)) :
    (P.normalGram w).diagEquilibrate.l2CondNumber ≤
      ((2 * n + m : ℕ) : ℝ) * (P.kktJacobian w).l2CondNumber ^ 2 := by
  simpa only [Matrix.symmRuizSeq_zero, P.l2CondNumber_normalGram] using
    P.l2CondNumber_diagEquilibrate_normalGram_le_symmRuizSeq hJ 0

end ClassicNLP

end RuizPreconditioning

/-! ### 4. Two-Stage IPM-LSTM Framework -/

section TwoStageFramework

variable {n m hidDim : ℕ}

/-- Single Stage-1 IPM-LSTM iteration: approximates the perturbed Newton direction using `T`
cells of `net` and updates `w` via the `[0, 1]`-capped fraction-to-boundary rule with parameter
`τ`. -/
@[expose] noncomputable def stageOneStep (P : ClassicNLP n m) (net : CoordWiseLstmOptimizer hidDim)
    (T : ℕ) (σ τ : ℝ) (w : KKTVec n m) : KKTVec n m :=
  ClassicIPMFractionStep w (P.solveNewtonLS net T σ w) τ

/-- Definitional unfolding of `stageOneStep`. -/
theorem stageOneStep_def (P : ClassicNLP n m) (net : CoordWiseLstmOptimizer hidDim)
    (T : ℕ) (σ τ : ℝ) (w : KKTVec n m) :
    stageOneStep P net T σ τ w = ClassicIPMFractionStep w (P.solveNewtonLS net T σ w) τ := rfl

/-- For `0 ≤ τ < 1` and strictly positive `x, z`, both fraction-to-boundary step sizes used in
`stageOneStep` lie in `[0, τ] ⊆ [0, 1)`. -/
theorem stageOneStep_stepSize_bounds (P : ClassicNLP n m) (net : CoordWiseLstmOptimizer hidDim)
    (T : ℕ) (σ : ℝ) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) {w : KKTVec n m}
    (hx : ∀ i : Fin n, 0 < (primalPart w).ofLp i)
    (hz : ∀ i : Fin n, 0 < (boundDualPart w).ofLp i) :
    let y := P.solveNewtonLS net T σ w
    (0 ≤ τ * classicStepToBoundary (primalPart w) (primalPart y) ∧
      τ * classicStepToBoundary (primalPart w) (primalPart y) ≤ τ ∧
      τ * classicStepToBoundary (primalPart w) (primalPart y) < 1) ∧
    (0 ≤ τ * classicStepToBoundary (boundDualPart w) (boundDualPart y) ∧
      τ * classicStepToBoundary (boundDualPart w) (boundDualPart y) ≤ τ ∧
      τ * classicStepToBoundary (boundDualPart w) (boundDualPart y) < 1) :=
  classicIPMFractionStep_stepSize_bounds hτ0 hτ1 hx hz

/-- Multi-step Stage-1 IPM-LSTM trajectory performing `K` outer fraction-to-boundary iterations
starting from initial point `w₀`. -/
@[expose] noncomputable def stageOneRun (P : ClassicNLP n m) (net : CoordWiseLstmOptimizer hidDim)
    (T : ℕ) (σ τ : ℝ) (w₀ : KKTVec n m) : ℕ → KKTVec n m
  | 0 => w₀
  | k + 1 => stageOneStep P net T σ τ (stageOneRun P net T σ τ w₀ k)

/-- Step-zero unfolding of `stageOneRun`. -/
@[simp, grind =]
theorem stageOneRun_zero (P : ClassicNLP n m) (net : CoordWiseLstmOptimizer hidDim)
    (T : ℕ) (σ τ : ℝ) (w₀ : KKTVec n m) :
    stageOneRun P net T σ τ w₀ 0 = w₀ := rfl

/-- Successor recurrence of `stageOneRun`. -/
@[simp, grind =]
theorem stageOneRun_succ (P : ClassicNLP n m) (net : CoordWiseLstmOptimizer hidDim)
    (T : ℕ) (σ τ : ℝ) (w₀ : KKTVec n m) (k : ℕ) :
    stageOneRun P net T σ τ w₀ (k + 1) =
      stageOneStep P net T σ τ (stageOneRun P net T σ τ w₀ k) := rfl

/-- Additive composition law for `stageOneRun`. -/
theorem stageOneRun_add (P : ClassicNLP n m) (net : CoordWiseLstmOptimizer hidDim)
    (T : ℕ) (σ τ : ℝ) (w₀ : KKTVec n m) (k₁ k₂ : ℕ) :
    stageOneRun P net T σ τ w₀ (k₁ + k₂) =
      stageOneRun P net T σ τ (stageOneRun P net T σ τ w₀ k₁) k₂ := by
  induction k₂ with
  | zero => rfl
  | succ k₂ ih => rw [← Nat.add_assoc, stageOneRun_succ P net, stageOneRun_succ P net, ih]

/-- For every damping parameter `0 ≤ τ < 1` and strictly positive initial point (`0 < x₀, 0 < z₀`),
every Stage-1 iterate `stageOneRun P net T σ τ w₀ K` preserves strict positivity `0 < x_i` and
`0 < z_i` for all `K : ℕ`. -/
theorem stageOneRun_pos (P : ClassicNLP n m) (net : CoordWiseLstmOptimizer hidDim)
    (T : ℕ) (σ : ℝ) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) {w₀ : KKTVec n m}
    (hx₀ : ∀ i : Fin n, 0 < (primalPart w₀).ofLp i)
    (hz₀ : ∀ i : Fin n, 0 < (boundDualPart w₀).ofLp i) (K : ℕ) :
    (∀ i : Fin n, 0 < (primalPart (stageOneRun P net T σ τ w₀ K)).ofLp i) ∧
      (∀ i : Fin n, 0 < (boundDualPart (stageOneRun P net T σ τ w₀ K)).ofLp i) := by
  induction K with
  | zero => exact ⟨hx₀, hz₀⟩
  | succ k ih =>
    rw [stageOneRun_succ, stageOneStep_def]
    exact classicIPMFractionStep_pos hτ0 hτ1 ih.1 ih.2

/-- Valid Stage-2 warm-start positivity: warm-starting a `ClassicIPMFractionStep` with damping
`0 ≤ τ₂ < 1` along any Stage-2 direction `y₂` from the Stage-1 output
`stageOneRun P net T σ τ₁ w₀ K` yields a strictly positive primal-dual iterate
(`0 < x_i, 0 < z_i`). -/
theorem stageTwo_warmStart_pos (P : ClassicNLP n m) (net : CoordWiseLstmOptimizer hidDim)
    (T : ℕ) (σ : ℝ) {τ₁ τ₂ : ℝ} (hτ₁0 : 0 ≤ τ₁) (hτ₁1 : τ₁ < 1)
    (hτ₂0 : 0 ≤ τ₂) (hτ₂1 : τ₂ < 1) {w₀ : KKTVec n m}
    (hx₀ : ∀ i : Fin n, 0 < (primalPart w₀).ofLp i)
    (hz₀ : ∀ i : Fin n, 0 < (boundDualPart w₀).ofLp i) (K : ℕ) (y₂ : KKTVec n m) :
    let wK := stageOneRun P net T σ τ₁ w₀ K
    let wNext := ClassicIPMFractionStep wK y₂ τ₂
    (∀ i : Fin n, 0 < (primalPart wNext).ofLp i) ∧
      (∀ i : Fin n, 0 < (boundDualPart wNext).ofLp i) := by
  have hK := stageOneRun_pos P net T σ hτ₁0 hτ₁1 hx₀ hz₀ K
  exact classicIPMFractionStep_pos hτ₂0 hτ₂1 hK.1 hK.2

end TwoStageFramework

/-! ### 5. Steepest-Descent Conditioning Rate -/

section SteepestDescentRate

private lemma nonempty_kktIdx {n m : ℕ} (hnm : 0 < n ∨ 0 < m) :
    Nonempty (Fin n ⊕ Fin m ⊕ Fin n) := by
  rcases hnm with hn | hm
  · exact ⟨Sum.inl ⟨0, hn⟩⟩
  · exact ⟨Sum.inr (Sum.inl ⟨0, hm⟩)⟩

/-- On a nonempty primal-dual space (`0 < n ∨ 0 < m`) with invertible Jacobian `P.kktJacobian w`,
the condition number satisfies `1 ≤ (P.kktJacobian w).l2CondNumber`. -/
theorem one_le_l2CondNumber_kktJacobian {n m : ℕ} (hnm : 0 < n ∨ 0 < m)
    (P : ClassicNLP n m) {w : KKTVec n m} (hJ : IsUnit (P.kktJacobian w)) :
    1 ≤ (P.kktJacobian w).l2CondNumber := by
  have _ : Nonempty (Fin n ⊕ Fin m ⊕ Fin n) := nonempty_kktIdx hnm
  exact Matrix.one_le_l2CondNumber (A := P.kktJacobian w) hJ

/-- Strict contraction factor bounds `0 ≤ (1 - 2 / (κ(J)^2 + 1))^2 < 1` whenever `0 < n ∨ 0 < m`
and `IsUnit (P.kktJacobian w)`. -/
theorem classicNewton_steepestDescent_rate_lt_one {n m : ℕ} (hnm : 0 < n ∨ 0 < m)
    (P : ClassicNLP n m) {w : KKTVec n m} (hJ : IsUnit (P.kktJacobian w)) :
    0 ≤ (1 - 2 / ((P.kktJacobian w).l2CondNumber ^ 2 + 1)) ^ 2 ∧
      (1 - 2 / ((P.kktJacobian w).l2CondNumber ^ 2 + 1)) ^ 2 < 1 := by
  have h1 : 1 ≤ (P.kktJacobian w).l2CondNumber :=
    one_le_l2CondNumber_kktJacobian hnm P hJ
  have hsq : 0 < (P.kktJacobian w).l2CondNumber ^ 2 := by nlinarith
  exact ⟨sq_nonneg _, Optimization.kantorovich_rate_lt_one hsq⟩

/-- One-step steepest-descent conditioning rate for the Newton least-squares objective
`\phi(y) = \frac{1}{2} \| J(w) y + F_{\mu(\sigma, w)}(w) \|_2^2`:
`\phi(y_{\mathrm{next}}) - \phi(y_*) \le (1 - 2 / (\kappa(J)^2 + 1))^2 (\phi(y) - \phi(y_*))`. -/
theorem quadLeastSquaresObj_classicNewton_steepestDescent_le {n m : ℕ} (hnm : 0 < n ∨ 0 < m)
    (P : ClassicNLP n m) (σ : ℝ) {w : KKTVec n m} (hJ : IsUnit (P.kktJacobian w))
    (y : KKTVec n m) :
    let J := P.kktJacobian w
    let F := P.perturbedResidual σ w
    let g := phiGrad J F y
    let yNext := Optimization.steepestDescentStep y g
      (Optimization.quadExactStepsize (P.normalGram w) g)
    let yStar := -(Optimization.euclideanLin J⁻¹ F)
    Optimization.quadLeastSquaresObj J F yNext -
        Optimization.quadLeastSquaresObj J F yStar ≤
      (1 - 2 / (J.l2CondNumber ^ 2 + 1)) ^ 2 *
        (Optimization.quadLeastSquaresObj J F y - Optimization.quadLeastSquaresObj J F yStar) := by
  have _ : Nonempty (Fin n ⊕ Fin m ⊕ Fin n) := nonempty_kktIdx hnm
  dsimp only
  simpa only [phiGrad_def, ClassicNLP.normalGram_def] using
    Optimization.quadLeastSquaresObj_steepestDescentStep_le hJ (P.perturbedResidual σ w) y

/-- Multi-step (`t`-step) steepest-descent conditioning decay on the Newton least-squares
objective using `Optimization.cyclicSteepestDescent` with cycle length `1`:
`\phi(y_t) - \phi(y_*) \le ((1 - 2 / (\kappa(J)^2 + 1))^2)^t (\phi(y₀) - \phi(y_*))`. -/
theorem quadLeastSquaresObj_classicNewton_csd_le_pow {n m : ℕ} (hnm : 0 < n ∨ 0 < m)
    (P : ClassicNLP n m) (σ : ℝ) {w : KKTVec n m} (hJ : IsUnit (P.kktJacobian w))
    (y₀ : KKTVec n m) (t : ℕ) :
    let J := P.kktJacobian w
    let F := P.perturbedResidual σ w
    let c := -(Optimization.euclideanLin Jᵀ F)
    let yT := Optimization.cyclicSteepestDescent (P.normalGram w) c 1 y₀ t
    let yStar := -(Optimization.euclideanLin J⁻¹ F)
    Optimization.quadLeastSquaresObj J F yT - Optimization.quadLeastSquaresObj J F yStar ≤
      ((1 - 2 / (J.l2CondNumber ^ 2 + 1)) ^ 2) ^ t *
        (Optimization.quadLeastSquaresObj J F y₀ - Optimization.quadLeastSquaresObj J F yStar) := by
  have _ : Nonempty (Fin n ⊕ Fin m ⊕ Fin n) := nonempty_kktIdx hnm
  dsimp only
  let J := P.kktJacobian w
  let F := P.perturbedResidual σ w
  let c := -(Optimization.euclideanLin Jᵀ F)
  let yT := Optimization.cyclicSteepestDescent (P.normalGram w) c 1 y₀ t
  let yStar := -(Optimization.euclideanLin J⁻¹ F)
  have hcsd := Optimization.quadSteepestObj_csd_le_pow_l2CondNumber
    (P.normalGram_posDef_of_isUnit hJ) c y₀ t
  have hmin : Optimization.quadMinimizer (P.normalGram w) c = yStar := by
    rw [ClassicNLP.normalGram_def]
    exact Optimization.quadMinimizer_transpose_mul_self_of_isUnit hJ F
  have hdiff₁ : Optimization.quadLeastSquaresObj J F yT -
        Optimization.quadLeastSquaresObj J F yStar =
      Optimization.quadSteepestObj (P.normalGram w) c yT -
        Optimization.quadSteepestObj (P.normalGram w) c
          (Optimization.quadMinimizer (P.normalGram w) c) := by
    rw [hmin, Optimization.quadLeastSquaresObj_eq_quadSteepestObj,
      Optimization.quadLeastSquaresObj_eq_quadSteepestObj, ClassicNLP.normalGram_def]
    ring
  have hdiff₀ : Optimization.quadLeastSquaresObj J F y₀ -
        Optimization.quadLeastSquaresObj J F yStar =
      Optimization.quadSteepestObj (P.normalGram w) c y₀ -
        Optimization.quadSteepestObj (P.normalGram w) c
          (Optimization.quadMinimizer (P.normalGram w) c) := by
    rw [hmin, Optimization.quadLeastSquaresObj_eq_quadSteepestObj,
      Optimization.quadLeastSquaresObj_eq_quadSteepestObj, ClassicNLP.normalGram_def]
    ring
  rw [hdiff₁, hdiff₀]
  simpa only [P.l2CondNumber_normalGram] using hcsd

end SteepestDescentRate

/-! ### 6. Concrete Non-Degenerate Witness -/

section ConcreteWitness

/-- Non-trivial `hidDim = 2` coordinate-wise LSTM optimizer for the `Fin 2` witness. -/
noncomputable def fin2WitnessLstm : CoordWiseLstmOptimizer 2 where
  cell :=
    { inputGate :=
        { inWeight := Matrix.of ![![1, 0], ![0, 1]]
          recWeight := Matrix.of ![![1 / 2, 0], ![0, 1 / 2]]
          bias := ![0, 0] }
      forgetGate :=
        { inWeight := Matrix.of ![![0, 1], ![1, 0]]
          recWeight := Matrix.of ![![1 / 4, 0], ![0, 1 / 4]]
          bias := ![1, 1] }
      cellGate :=
        { inWeight := Matrix.of ![![1, -1], ![1, 1]]
          recWeight := Matrix.of ![![0, 1 / 2], ![-1 / 2, 0]]
          bias := ![0, 0] }
      outputGate :=
        { inWeight := Matrix.of ![![1, 1], ![0, 1]]
          recWeight := Matrix.of ![![1 / 2, 0], ![0, 1 / 2]]
          bias := ![0, 0] } }
  readout :=
    { weight := Matrix.of ![![1, -1 / 2]]
      bias := ![1 / 4] }

/-- Concrete non-degenerate `n = 2, m = 1, hidDim = 2` IPM-LSTM witness on `fin2ClassicNLP` at
`w₀ = packKKT (1/2, 1/2) 0 (1, 1)`, verifying `paramCount = 43`, normal-Gram positive definiteness
and squared condition number, Van der Sluis diagonal conditioning bounds, strict steepest-descent
contraction `< 1`, two-step Stage-1 positivity, valid strictly positive Stage-2 warm-starts, and
nonnegative finite self-supervised training loss. -/
theorem fin2_ipmLstm_witness :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let lam₀ : EuclideanSpace ℝ (Fin 1) := 0
    let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let w₀ : KKTVec 2 1 := packKKT x₀ lam₀ z₀
    let w₂ : KKTVec 2 1 := stageOneRun fin2ClassicNLP fin2WitnessLstm 3 (1 / 2) (9 / 10) w₀ 2
    fin2WitnessLstm.paramCount = 43 ∧
      fin2WitnessLstm.readout.weight ≠ 0 ∧
      (fin2ClassicNLP.normalGram w₀).PosDef ∧
      (fin2ClassicNLP.normalGram w₀).l2CondNumber =
        (fin2ClassicNLP.kktJacobian w₀).l2CondNumber ^ 2 ∧
      (∀ r : ℕ, (fin2ClassicNLP.normalGram w₀).diagEquilibrate.l2CondNumber ≤
        ((2 * 2 + 1 : ℕ) : ℝ) * ((fin2ClassicNLP.normalGram w₀).symmRuizSeq r).l2CondNumber) ∧
      (fin2ClassicNLP.normalGram w₀).diagEquilibrate.l2CondNumber ≤
        ((2 * 2 + 1 : ℕ) : ℝ) * (fin2ClassicNLP.kktJacobian w₀).l2CondNumber ^ 2 ∧
      0 ≤ (1 - 2 / ((fin2ClassicNLP.kktJacobian w₀).l2CondNumber ^ 2 + 1)) ^ 2 ∧
      (1 - 2 / ((fin2ClassicNLP.kktJacobian w₀).l2CondNumber ^ 2 + 1)) ^ 2 < 1 ∧
      ‖fin2ClassicNLP.solveNewtonLS fin2WitnessLstm 3 (1 / 2) w₀‖ ≤ Real.sqrt 5 * (7 / 4) ∧
      (∀ i : Fin 2, 0 < (primalPart w₂).ofLp i) ∧
      (∀ i : Fin 2, 0 < (boundDualPart w₂).ofLp i) ∧
      (∀ y₂ : KKTVec 2 1,
        (∀ i : Fin 2,
          0 < (primalPart (ClassicIPMFractionStep w₂ y₂ (9 / 10))).ofLp i) ∧
        (∀ i : Fin 2,
          0 < (boundDualPart (ClassicIPMFractionStep w₂ y₂ (9 / 10))).ofLp i)) ∧
      0 ≤ trainingLoss (fun _ : Fin 1 ↦ fin2ClassicNLP) (1 / 2)
        (fun (_ : Fin 1) (k : Fin 2) ↦
          stageOneRun fin2ClassicNLP fin2WitnessLstm 3 (1 / 2) (9 / 10) w₀ k)
        fin2WitnessLstm 3 := by
  intro x₀ lam₀ z₀ w₀ w₂
  have hparam : fin2WitnessLstm.paramCount = 43 := by
    rw [CoordWiseLstmOptimizer.paramCount_eq]
  have hread_ne : fin2WitnessLstm.readout.weight ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [fin2WitnessLstm] at h00
  have hJ : IsUnit (fin2ClassicNLP.kktJacobian w₀) :=
    fin2_classicNLP_newton_leastSquares_witness.2.2.1
  have hnm : (0 : ℕ) < 2 ∨ (0 : ℕ) < 1 := Or.inl (by norm_num)
  have hrate := classicNewton_steepestDescent_rate_lt_one hnm fin2ClassicNLP hJ
  have hnorm_bound :
      ‖fin2ClassicNLP.solveNewtonLS fin2WitnessLstm 3 (1 / 2) w₀‖ ≤ Real.sqrt 5 * (7 / 4) := by
    have hb := fin2ClassicNLP.norm_solveNewtonLS_le fin2WitnessLstm 3 (1 / 2) w₀
    have hsum : (∑ j : Fin 2, |fin2WitnessLstm.readout.weight 0 j|) +
        |fin2WitnessLstm.readout.bias 0| = 7 / 4 := by
      simp [fin2WitnessLstm, Fin.sum_univ_two]
      norm_num
    have hcard : ((2 * 2 + 1 : ℕ) : ℝ) = 5 := by norm_num
    rw [hsum, hcard] at hb
    exact hb
  have hx₀ : ∀ i : Fin 2, 0 < (primalPart w₀).ofLp i := fun i ↦ by
    rw [primalPart_packKKT]
    fin_cases i <;> norm_num [x₀]
  have hz₀ : ∀ i : Fin 2, 0 < (boundDualPart w₀).ofLp i := fun i ↦ by
    rw [boundDualPart_packKKT]
    fin_cases i <;> norm_num [z₀]
  have hw2_pos := stageOneRun_pos fin2ClassicNLP fin2WitnessLstm 3 (1 / 2)
    (τ := 9 / 10) (by norm_num) (by norm_num) hx₀ hz₀ 2
  refine ⟨hparam, hread_ne, fin2ClassicNLP.normalGram_posDef_of_isUnit hJ,
    fin2ClassicNLP.l2CondNumber_normalGram w₀,
    fun r ↦ fin2ClassicNLP.l2CondNumber_diagEquilibrate_normalGram_le_symmRuizSeq hJ r,
    fin2ClassicNLP.l2CondNumber_diagEquilibrate_normalGram_le_sq hJ,
    hrate.1, hrate.2, hnorm_bound, hw2_pos.1, hw2_pos.2, fun y₂ ↦ ?_,
    trainingLoss_nonneg (fun _ : Fin 1 ↦ fin2ClassicNLP) (1 / 2)
      (fun (_ : Fin 1) (k : Fin 2) ↦
        stageOneRun fin2ClassicNLP fin2WitnessLstm 3 (1 / 2) (9 / 10) w₀ k)
      fin2WitnessLstm 3⟩
  exact stageTwo_warmStart_pos fin2ClassicNLP fin2WitnessLstm 3 (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx₀ hz₀ 2 y₂

end ConcreteWitness

end Papers.arxiv_2410_15731
