module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianluca Audone, Francesco Della Santa,
   Emma Perracchione, Sandra Pieraccini, "A Recipe for Learning Variably Scaled Kernels via
   Discontinuous Neural Networks", arXiv:2407.10651v3, https://arxiv.org/abs/2407.10651v3, DOI:
   https://doi.org/10.1016/j.cam.2025.116653. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10651.LagrangeErrorBounds
public import Papers.arxiv_2407_10651.TrainingAndKernels

/-!
# End-to-End $\delta$NN-VSK Recipe, VSK-$f$ Error Propagation, and Unit-Square Benchmarks

This module synthesizes the end-to-end Variably Scaled Kernel (VSK) approximation schemes and
their benchmark instantiations on $[0, 1]^2 \subset \mathbb{R}^2$ from Flowchart 1, Subsection 3.2
(Remark 3.2), Subsection 3.3, and Section 4.1 (Table 1) of G. Audone, F. Della Santa,
E. Perracchione, and S. Pieraccini, *A Recipe for Learning Variably Scaled Kernels via
Discontinuous Neural Networks* (`arXiv:2407.10651v3`):

1. **End-to-End $\delta$NN-VSK Recipe (`VariablyScaledKernel`)**:
   the post-training $\delta$NN-VSK interpolant `deltaNNVskInterpolant` built from a learned
   scaling parameter $\theta^{\mathrm{fin}}$ and the exact linear-system coefficient solve
   $\boldsymbol{c} = \mathsf{K}_{\bar{f}_{\theta^{\mathrm{fin}}}}^{-1}\boldsymbol{f}$, its
   instantiation `appendixADeltaNNVskInterpolant` for the Appendix A residual $\delta$NN
   architecture (`DiscontinuousNeuralNetwork.AppendixADeltaNet`), Flowchart 1 augmented-graph and
   discrete-grid evaluation identities, exact nodal interpolation, zero training loss and global
   optimality over $\Theta \times \mathbb{R}^n$, pointwise Lebesgue-function and uniform
   Lebesgue-constant error bounds, and induced discrete `gridMAE` / `gridMSE` bounds across any
   evaluation grid $\Xi : \mathrm{Fin}\,N \to \Omega$.
2. **VSK-$f$ Method and Approximation Error Propagation (`VariablyScaledKernel`)**:
   the VSK-$f$ interpolant `vskFInterpolant` using a pre-trained target approximant
   $\bar{f}_{\mathrm{approx}} : \Omega \to \mathbb{R}$ directly as scaling function, uniform nodal
   residual control $\|\boldsymbol{f} - \bar{\boldsymbol{f}}_{\mathrm{approx}}\|_\infty \le \delta$
   from $|f(x_i) - \bar{f}_{\mathrm{approx}}(x_i)| \le \delta$ (`norm_nodalDiff_le_of_forall_le`),
   propagated pointwise Lebesgue-function and radial Lebesgue-constant bounds, native-space
   VSK-$f$ error and Wendland power-function bounds on the canonical Kolmogorov native space, and
   induced discrete `gridMAE` propagation bounds.
3. **Planar Unit-Square $[0, 1]^2$ Benchmark Instantiations (`VariablyScaledKernel`)**:
   an explicit 3-node planar configuration `benchmarkNodes3` with injectivity
   `benchmarkNodes3_injective`, a concrete zero-jump $C^1$ network `smoothAppendixANet` with
   closed-form evaluation `smoothAppendixANet_evalScalar_of_nonneg` on $x_0 \ge 0$, unit-norm
   non-vanishing of canonical native-space kernel sections `norm_kerFun_vskKolmogorovSpace_eq_one`,
   the smooth Gaussian ($\varepsilon = 6 / 5 = 1.2$, Table 1 row 2) joint verification for $f_1$
   (`gaussian_unitSquare_f1_joint_verification`), and the discontinuous Matérn-$C^2$
   ($\varepsilon = 3 / 25 = 0.12$, Table 1 rows 5 and 8) joint verification for $f_2, f_3$ paired
   with `DiscontinuousNeuralNetwork.stepAppendixANet` and an explicit nonzero native-space witness
   (`maternC2_unitSquare_discontinuous_joint_verification`).

## Main declarations

* `VariablyScaledKernel.deltaNNVskInterpolant`,
  `VariablyScaledKernel.deltaNNVskInterpolant_def`,
  `VariablyScaledKernel.deltaNNVskInterpolant_apply`,
  `VariablyScaledKernel.deltaNNVskInterpolant_eq_paramApprox_coeffs`,
  `VariablyScaledKernel.deltaNNVskInterpolant_grid_eq`,
  `VariablyScaledKernel.deltaNNVskInterpolant_apply_node`,
  `VariablyScaledKernel.deltaNNVskInterpolant_trainingLoss_eq_zero`,
  `VariablyScaledKernel.deltaNNVskInterpolant_isMinOn_trainingLoss`,
  `VariablyScaledKernel.deltaNNVskInterpolant_isMinOn_trainingLoss_iff`,
  `VariablyScaledKernel.abs_sub_deltaNNVskInterpolant_le`,
  `VariablyScaledKernel.abs_sub_deltaNNVskInterpolant_le_lebesgueConstant_radial`,
  `VariablyScaledKernel.gridMAE_deltaNNVskInterpolant_le`,
  `VariablyScaledKernel.gridMAE_deltaNNVskInterpolant_le_lebesgueConstant_radial`,
  `VariablyScaledKernel.gridMSE_deltaNNVskInterpolant_le`,
  `VariablyScaledKernel.gridMSE_deltaNNVskInterpolant_le_lebesgueConstant_radial`,
  `VariablyScaledKernel.appendixADeltaNNVskInterpolant`,
  `VariablyScaledKernel.appendixADeltaNNVskInterpolant_def`,
  `VariablyScaledKernel.appendixADeltaNNVskInterpolant_apply`,
  `VariablyScaledKernel.appendixADeltaNNVskInterpolant_ofParams_eq`,
  `VariablyScaledKernel.appendixADeltaNNVskInterpolant_apply_node`,
  `VariablyScaledKernel.continuous_appendixADeltaNNVskInterpolant_of_zero_jumps`.
* `VariablyScaledKernel.vskFInterpolant`, `VariablyScaledKernel.vskFInterpolant_def`,
  `VariablyScaledKernel.vskFInterpolant_apply`, `VariablyScaledKernel.vskFInterpolant_apply_node`,
  `VariablyScaledKernel.norm_nodalDiff_le_of_forall_le`,
  `VariablyScaledKernel.abs_sub_vskScalarInterpolant_vskF_le`,
  `VariablyScaledKernel.abs_sub_vskScalarInterpolant_vskF_le_lebesgueConstant_radial`,
  `VariablyScaledKernel.abs_sub_vskScalarInterpolant_vskF_native_and_powerFunction`,
  `VariablyScaledKernel.abs_sub_vskScalarInterpolant_vskF_le_native_sqrt`,
  `VariablyScaledKernel.gridMAE_vskScalarInterpolant_vskF_le`,
  `VariablyScaledKernel.gridMAE_vskScalarInterpolant_vskF_le_lebesgueConstant_radial`.
* `VariablyScaledKernel.benchmarkNodes3`, `VariablyScaledKernel.benchmarkNodes3_def`,
  `VariablyScaledKernel.benchmarkNodes3_apply`, `VariablyScaledKernel.benchmarkNodes3_injective`,
  `VariablyScaledKernel.smoothAppendixANet`, `VariablyScaledKernel.smoothAppendixANet_def`,
  `VariablyScaledKernel.smoothAppendixANet_stage₁_jump`,
  `VariablyScaledKernel.smoothAppendixANet_stage₂_jump`,
  `VariablyScaledKernel.smoothAppendixANet_stage₃_jump`,
  `VariablyScaledKernel.smoothAppendixANet_hasZeroJumps`,
  `VariablyScaledKernel.smoothAppendixANet_evalScalar_of_nonneg`,
  `VariablyScaledKernel.contDiff_one_smoothAppendixANet`,
  `VariablyScaledKernel.continuous_smoothAppendixANet`,
  `VariablyScaledKernel.norm_kerFun_vskKolmogorovSpace_eq_one`,
  `VariablyScaledKernel.gaussian_unitSquare_f1_joint_verification`,
  `VariablyScaledKernel.maternC2_unitSquare_discontinuous_joint_verification`.

## Source correspondence

Corresponds to `arXiv:2407.10651v3` (declarations live in
`Papers.arxiv_2407_10651.VariablyScaledKernel`):
- Flowchart 1 and Section 3.2 (Remark 3.2):
  `deltaNNVskInterpolant`, `appendixADeltaNNVskInterpolant`, `deltaNNVskInterpolant_grid_eq`,
  `deltaNNVskInterpolant_apply_node`, `deltaNNVskInterpolant_trainingLoss_eq_zero`,
  `deltaNNVskInterpolant_isMinOn_trainingLoss`, `deltaNNVskInterpolant_isMinOn_trainingLoss_iff`,
  `abs_sub_deltaNNVskInterpolant_le`, `abs_sub_deltaNNVskInterpolant_le_lebesgueConstant_radial`,
  `gridMAE_deltaNNVskInterpolant_le`, `gridMSE_deltaNNVskInterpolant_le`.
- Section 3.3 (Remark 3.3):
  `vskFInterpolant`, `norm_nodalDiff_le_of_forall_le`,
  `abs_sub_vskScalarInterpolant_vskF_le`,
  `abs_sub_vskScalarInterpolant_vskF_le_lebesgueConstant_radial`,
  `abs_sub_vskScalarInterpolant_vskF_native_and_powerFunction`,
  `abs_sub_vskScalarInterpolant_vskF_le_native_sqrt`,
  `gridMAE_vskScalarInterpolant_vskF_le`,
  `gridMAE_vskScalarInterpolant_vskF_le_lebesgueConstant_radial`.
- Section 4.1 (Table 1):
  `benchmarkNodes3`, `benchmarkNodes3_injective`, `smoothAppendixANet`,
  `gaussian_unitSquare_f1_joint_verification`,
  `maternC2_unitSquare_discontinuous_joint_verification`.

## Formalization notes

See `README.md#formalization-notes` (and `LagrangeErrorBounds`) for the proof-step note on the
native-space interpolant norm identity in Corollary 3.1.
-/

@[expose] public section

open Matrix Set Function Filter
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2407_10651.VariablyScaledKernel

/-! ### 1. End-to-End $\delta$NN-VSK Recipe (Flowchart 1 and Remark 3.2) -/

section DeltaNNVskRecipe

variable {Θ : Type*} {d n N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- End-to-end $\delta$NN-VSK interpolant $P_f^{\bar{f}_{\theta^{\mathrm{fin}}}}$: given a trained
scaling parameter $\theta^{\mathrm{fin}} \in \Theta$ for a parametric scaling family
$\bar{f}_\theta : \Omega \to \mathbb{R}$, solves the linear collocation system
$\mathsf{K}_{\bar{f}_{\theta^{\mathrm{fin}}}} \boldsymbol{c} = \boldsymbol{f}$ and evaluates the
resulting scalar VSK interpolant on $\Omega$. -/
noncomputable def deltaNNVskInterpolant
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBarParam : Θ → Ω → ℝ) (θ_fin : Θ) (x : Fin n → Ω) (f : Ω → ℝ) (z : Ω) : ℝ :=
  vskScalarInterpolant κ (fun p ↦ fBarParam θ_fin p) x f z

/-- Definitional unfolding of `deltaNNVskInterpolant`. -/
theorem deltaNNVskInterpolant_def
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBarParam : Θ → Ω → ℝ) (θ_fin : Θ) (x : Fin n → Ω) (f : Ω → ℝ) :
    deltaNNVskInterpolant κ fBarParam θ_fin x f =
      vskScalarInterpolant κ (fun p ↦ fBarParam θ_fin p) x f := rfl

@[simp, grind =]
theorem deltaNNVskInterpolant_apply
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBarParam : Θ → Ω → ℝ) (θ_fin : Θ) (x : Fin n → Ω) (f : Ω → ℝ) (z : Ω) :
    deltaNNVskInterpolant κ fBarParam θ_fin x f z =
      vskScalarInterpolant κ (fun p ↦ fBarParam θ_fin p) x f z := rfl

/-- Post-training coefficient bridge: `deltaNNVskInterpolant` coincides with the parametric VSK
expansion `vskScalarParamApprox` evaluated at the exact linear-system coefficients
`vskScalarCoeffs κ (fBarParam θ_fin) x f`. -/
theorem deltaNNVskInterpolant_eq_paramApprox_coeffs
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBarParam : Θ → Ω → ℝ) (θ_fin : Θ) (x : Fin n → Ω) (f : Ω → ℝ) :
    deltaNNVskInterpolant κ fBarParam θ_fin x f =
      vskScalarParamApprox κ (fBarParam θ_fin) x
        (vskScalarCoeffs κ (fBarParam θ_fin) x f) :=
  (vskScalarParamApprox_vskScalarCoeffs κ (fBarParam θ_fin) x f).symm

/-- Discrete grid evaluation identity: at any evaluation grid point $\Xi_k \in \Omega$,
`deltaNNVskInterpolant` equals both the standard kernel interpolant in $\mathbb{R}^{d+1}$ at the
augmented graph nodes $\tilde{x}_i = (x_i, \bar{f}_{\theta^{\mathrm{fin}}}(x_i))$ and the explicit
kernel expansion $\sum_{i=0}^{n-1} c_i \kappa(\tilde{\Xi}_k, \tilde{x}_i)$. -/
theorem deltaNNVskInterpolant_grid_eq
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBarParam : Θ → Ω → ℝ) (θ_fin : Θ) (x : Fin n → Ω) (Ξ : Fin N → Ω)
    (f : Ω → ℝ) (k : Fin N) :
    deltaNNVskInterpolant κ fBarParam θ_fin x f (Ξ k) =
      kernelInterpolant κ (vskScalarGraph (fBarParam θ_fin) ∘ x) (f ∘ augProj)
        (vskScalarGraph (fBarParam θ_fin) (Ξ k)) ∧
      deltaNNVskInterpolant κ fBarParam θ_fin x f (Ξ k) =
        ∑ i : Fin n, vskScalarCoeffs κ (fBarParam θ_fin) x f i *
          κ (vskScalarGraph (fBarParam θ_fin) (Ξ k))
            (vskScalarGraph (fBarParam θ_fin) (x i)) :=
  vskScalarInterpolant_grid_eq κ (fBarParam θ_fin) x Ξ f k

/-- Exact nodal interpolation $P_f^{\bar{f}_{\theta^{\mathrm{fin}}}}(x_i) = f(x_i)$ for
`deltaNNVskInterpolant`. -/
theorem deltaNNVskInterpolant_apply_node
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBarParam : Θ → Ω → ℝ) (θ_fin : Θ)
    {x : Fin n → Ω} (hx : Function.Injective x) (f : Ω → ℝ) (i : Fin n) :
    deltaNNVskInterpolant κ fBarParam θ_fin x f (x i) = f (x i) :=
  vskScalarInterpolant_apply_node hκ (fBarParam θ_fin) hx f i

/-- Zero-loss guarantee for the post-training coefficient update: pairing any scaling parameter
$\theta^{\mathrm{fin}}$ with the exact linear-system coefficient vector
$\boldsymbol{c} = \mathsf{K}_{\bar{f}_{\theta^{\mathrm{fin}}}}^{-1}\boldsymbol{f}$ achieves zero
$\delta$NN-VSK training loss. -/
theorem deltaNNVskInterpolant_trainingLoss_eq_zero
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBarParam : Θ → Ω → ℝ) (θ_fin : Θ)
    {x : Fin n → Ω} (hx : Function.Injective x) (f : Ω → ℝ) :
    vskScalarTrainingLoss κ fBarParam id x f θ_fin
      (vskScalarCoeffs κ (fBarParam θ_fin) x f) = 0 :=
  (vskScalarPostTrainingUpdate_optimal hκ fBarParam hx f θ_fin).1

/-- Global optimality of the post-training coefficient update: $(\theta^{\mathrm{fin}},
\mathsf{K}_{\bar{f}_{\theta^{\mathrm{fin}}}}^{-1}\boldsymbol{f})$ is a global minimizer of
`vskScalarTrainingLoss` over $\Theta \times (\mathrm{Fin}\,n \to \mathbb{R})$. -/
theorem deltaNNVskInterpolant_isMinOn_trainingLoss
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBarParam : Θ → Ω → ℝ) (θ_fin : Θ)
    {x : Fin n → Ω} (hx : Function.Injective x) (f : Ω → ℝ) :
    IsMinOn (Function.uncurry (vskScalarTrainingLoss κ fBarParam id x f)) Set.univ
      (θ_fin, vskScalarCoeffs κ (fBarParam θ_fin) x f) :=
  (vskScalarPostTrainingUpdate_optimal hκ fBarParam hx f θ_fin).2.1

/-- For `0 < n`, a pair $(\theta^{\mathrm{fin}}, c)$ globally minimizes `vskScalarTrainingLoss` over
$\Theta \times (\mathrm{Fin}\,n \to \mathbb{R})$ if and only if $c$ equals the exact collocation
coefficient vector `vskScalarCoeffs κ (fBarParam θ_fin) x f`. -/
theorem deltaNNVskInterpolant_isMinOn_trainingLoss_iff (hn : 0 < n)
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBarParam : Θ → Ω → ℝ)
    {x : Fin n → Ω} (hx : Function.Injective x) (f : Ω → ℝ)
    (θ_fin : Θ) (c : Fin n → ℝ) :
    IsMinOn (Function.uncurry (vskScalarTrainingLoss κ fBarParam id x f)) Set.univ (θ_fin, c) ↔
      c = vskScalarCoeffs κ (fBarParam θ_fin) x f :=
  isMinOn_vskScalarTrainingLoss_univ_iff_coeffs hn hκ fBarParam Function.surjective_id hx f θ_fin c

/-- Pointwise Lagrange error bound for `deltaNNVskInterpolant`:
$$|f(z) - P_f^{\bar{f}_{\theta^{\mathrm{fin}}}}(z)| \le
|f(z) - P_{\bar{f}_{\theta^{\mathrm{fin}}}}^{\bar{f}_{\theta^{\mathrm{fin}}}}(z)| +
\|\boldsymbol{f} - \bar{\boldsymbol{f}}_{\theta^{\mathrm{fin}}}\|_\infty\,
\lambda_{\bar{f}_{\theta^{\mathrm{fin}}}}(z).$$ -/
theorem abs_sub_deltaNNVskInterpolant_le
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBarParam : Θ → Ω → ℝ) (θ_fin : Θ)
    {x : Fin n → Ω} (hx : Function.Injective x) (f : Ω → ℝ) (z : Ω) :
    |f z - deltaNNVskInterpolant κ fBarParam θ_fin x f z| ≤
      |f z - vskScalarInterpolant κ (fBarParam θ_fin) x (fBarParam θ_fin) z| +
        ‖WithLp.toLp ⊤ (fun i : Fin n ↦ f (x i) - fBarParam θ_fin (x i))‖ *
          vskScalarLebesgueFun κ (fBarParam θ_fin) x z :=
  abs_sub_vskScalarInterpolant_le hκ (fBarParam θ_fin) hx f z

/-- Uniform Lebesgue-constant error bound for `deltaNNVskInterpolant` with any strictly
positive-definite radial kernel
$\kappa = \mathrm{radialKernelOn}\;(\Omega \times \mathbb{R})\;\phi\;\varepsilon$. -/
theorem abs_sub_deltaNNVskInterpolant_le_lebesgueConstant_radial {ϕ : ℝ → ℝ} {ε : ℝ}
    (hκ : Matrix.IsStrictlyPosDef (radialKernelOn (augDomain (m := 1) Ω Set.univ) ϕ ε))
    (fBarParam : Θ → Ω → ℝ) (θ_fin : Θ) {x : Fin n → Ω} (hx : Function.Injective x)
    (f : Ω → ℝ) (z : Ω) :
    |f z -
        deltaNNVskInterpolant (radialKernelOn (augDomain (m := 1) Ω Set.univ) ϕ ε)
          fBarParam θ_fin x f z| ≤
      |f z -
          vskScalarInterpolant (radialKernelOn (augDomain (m := 1) Ω Set.univ) ϕ ε)
            (fBarParam θ_fin) x (fBarParam θ_fin) z| +
        ‖WithLp.toLp ⊤ (fun i : Fin n ↦ f (x i) - fBarParam θ_fin (x i))‖ *
          vskScalarLebesgueConstant (radialKernelOn (augDomain (m := 1) Ω Set.univ) ϕ ε)
            (fBarParam θ_fin) x :=
  abs_sub_vskScalarInterpolant_le_lebesgueConstant_radial hκ (fBarParam θ_fin) hx f z

private lemma gridMAE_le_of_pointwise_add {X : Type*} (Ξ : Fin N → X) (f P Q B : X → ℝ)
    (h : ∀ k : Fin N, |f (Ξ k) - P (Ξ k)| ≤ |f (Ξ k) - Q (Ξ k)| + B (Ξ k)) :
    gridMAE Ξ f P ≤ gridMAE Ξ f Q + (1 / (N : ℝ)) * ∑ k : Fin N, B (Ξ k) := by
  rw [gridMAE_def, gridMAE_def, ← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ h k) (by positivity)

private lemma gridMSE_le_of_pointwise_add {X : Type*} (Ξ : Fin N → X) (f P Q B : X → ℝ)
    (h : ∀ k : Fin N, |f (Ξ k) - P (Ξ k)| ≤ |f (Ξ k) - Q (Ξ k)| + B (Ξ k)) :
    gridMSE Ξ f P ≤
      2 * gridMSE Ξ f Q + 2 * ((1 / (N : ℝ)) * ∑ k : Fin N, B (Ξ k) ^ 2) := by
  have hsq : ∀ k : Fin N,
      (f (Ξ k) - P (Ξ k)) ^ 2 ≤ 2 * (f (Ξ k) - Q (Ξ k)) ^ 2 + 2 * B (Ξ k) ^ 2 := fun k ↦ by
    have hk := h k
    have habs : |f (Ξ k) - P (Ξ k)| ^ 2 ≤ (|f (Ξ k) - Q (Ξ k)| + B (Ξ k)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hk 2
    rw [sq_abs] at habs
    have htwo : (|f (Ξ k) - Q (Ξ k)| + B (Ξ k)) ^ 2 ≤
        2 * |f (Ξ k) - Q (Ξ k)| ^ 2 + 2 * B (Ξ k) ^ 2 := by
      nlinarith [sq_nonneg (|f (Ξ k) - Q (Ξ k)| - B (Ξ k))]
    rw [sq_abs] at htwo
    exact habs.trans htwo
  calc
    gridMSE Ξ f P
      ≤ (1 / (N : ℝ)) * ∑ k : Fin N, (2 * (f (Ξ k) - Q (Ξ k)) ^ 2 + 2 * B (Ξ k) ^ 2) := by
        rw [gridMSE_def]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hsq k) (by positivity)
    _ = 2 * gridMSE Ξ f Q + 2 * ((1 / (N : ℝ)) * ∑ k : Fin N, B (Ξ k) ^ 2) := by
        rw [gridMSE_def, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring

private lemma mean_const_le_of_nonneg (c : ℝ) (hc : 0 ≤ c) :
    (1 / (N : ℝ)) * ∑ _k : Fin N, c ≤ c := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using hc
  · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_ne]
    exact le_rfl

/-- Induced discrete `gridMAE` bound for `deltaNNVskInterpolant` across any evaluation grid
$\Xi : \mathrm{Fin}\,N \to \Omega$. -/
theorem gridMAE_deltaNNVskInterpolant_le
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBarParam : Θ → Ω → ℝ) (θ_fin : Θ)
    {x : Fin n → Ω} (hx : Function.Injective x) (Ξ : Fin N → Ω) (f : Ω → ℝ) :
    gridMAE Ξ f (deltaNNVskInterpolant κ fBarParam θ_fin x f) ≤
      gridMAE Ξ f (vskScalarInterpolant κ (fBarParam θ_fin) x (fBarParam θ_fin)) +
        ‖WithLp.toLp ⊤ (fun i : Fin n ↦ f (x i) - fBarParam θ_fin (x i))‖ *
          ((1 / (N : ℝ)) *
            ∑ k : Fin N, vskScalarLebesgueFun κ (fBarParam θ_fin) x (Ξ k)) := by
  have hmae := gridMAE_le_of_pointwise_add Ξ f
    (deltaNNVskInterpolant κ fBarParam θ_fin x f)
    (vskScalarInterpolant κ (fBarParam θ_fin) x (fBarParam θ_fin))
    (fun z ↦ ‖WithLp.toLp ⊤ (fun i : Fin n ↦ f (x i) - fBarParam θ_fin (x i))‖ *
      vskScalarLebesgueFun κ (fBarParam θ_fin) x z)
    (fun k ↦ abs_sub_deltaNNVskInterpolant_le hκ fBarParam θ_fin hx f (Ξ k))
  rwa [← Finset.mul_sum, ← mul_assoc,
    mul_comm (1 / (N : ℝ)), mul_assoc] at hmae

/-- Induced uniform Lebesgue-constant `gridMAE` bound for `deltaNNVskInterpolant` with a strictly
positive-definite radial kernel. -/
theorem gridMAE_deltaNNVskInterpolant_le_lebesgueConstant_radial {ϕ : ℝ → ℝ} {ε : ℝ}
    (hκ : Matrix.IsStrictlyPosDef (radialKernelOn (augDomain (m := 1) Ω Set.univ) ϕ ε))
    (fBarParam : Θ → Ω → ℝ) (θ_fin : Θ) {x : Fin n → Ω} (hx : Function.Injective x)
    (Ξ : Fin N → Ω) (f : Ω → ℝ) :
    let κ := radialKernelOn (augDomain (m := 1) Ω Set.univ) ϕ ε
    gridMAE Ξ f (deltaNNVskInterpolant κ fBarParam θ_fin x f) ≤
      gridMAE Ξ f (vskScalarInterpolant κ (fBarParam θ_fin) x (fBarParam θ_fin)) +
        ‖WithLp.toLp ⊤ (fun i : Fin n ↦ f (x i) - fBarParam θ_fin (x i))‖ *
          vskScalarLebesgueConstant κ (fBarParam θ_fin) x := by
  intro κ
  let C := ‖WithLp.toLp ⊤ (fun i : Fin n ↦ f (x i) - fBarParam θ_fin (x i))‖ *
    vskScalarLebesgueConstant κ (fBarParam θ_fin) x
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg _)
    (vskScalarLebesgueConstant_nonneg κ (fBarParam θ_fin) x)
  have hmae := gridMAE_le_of_pointwise_add Ξ f
    (deltaNNVskInterpolant κ fBarParam θ_fin x f)
    (vskScalarInterpolant κ (fBarParam θ_fin) x (fBarParam θ_fin))
    (fun _ ↦ C)
    (fun k ↦ abs_sub_deltaNNVskInterpolant_le_lebesgueConstant_radial
      hκ fBarParam θ_fin hx f (Ξ k))
  exact hmae.trans (add_le_add_right (mean_const_le_of_nonneg C hC) _)

/-- Induced discrete `gridMSE` bound for `deltaNNVskInterpolant` across any evaluation grid
$\Xi : \mathrm{Fin}\,N \to \Omega$:
$$\mathrm{MSE}(P_f^{\bar{f}_{\theta^{\mathrm{fin}}}}) \le
2\,\mathrm{MSE}(P_{\bar{f}_{\theta^{\mathrm{fin}}}}^{\bar{f}_{\theta^{\mathrm{fin}}}}) +
2\,\|\boldsymbol{f} - \bar{\boldsymbol{f}}_{\theta^{\mathrm{fin}}}\|_\infty^2
\left(\frac{1}{N} \sum_{k=0}^{N-1} \lambda_{\bar{f}_{\theta^{\mathrm{fin}}}}(\Xi_k)^2\right).$$ -/
theorem gridMSE_deltaNNVskInterpolant_le
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBarParam : Θ → Ω → ℝ) (θ_fin : Θ)
    {x : Fin n → Ω} (hx : Function.Injective x) (Ξ : Fin N → Ω) (f : Ω → ℝ) :
    gridMSE Ξ f (deltaNNVskInterpolant κ fBarParam θ_fin x f) ≤
      2 * gridMSE Ξ f (vskScalarInterpolant κ (fBarParam θ_fin) x (fBarParam θ_fin)) +
        2 * ‖WithLp.toLp ⊤ (fun i : Fin n ↦ f (x i) - fBarParam θ_fin (x i))‖ ^ 2 *
          ((1 / (N : ℝ)) *
            ∑ k : Fin N, vskScalarLebesgueFun κ (fBarParam θ_fin) x (Ξ k) ^ 2) := by
  have hmse := gridMSE_le_of_pointwise_add Ξ f
    (deltaNNVskInterpolant κ fBarParam θ_fin x f)
    (vskScalarInterpolant κ (fBarParam θ_fin) x (fBarParam θ_fin))
    (fun z ↦ ‖WithLp.toLp ⊤ (fun i : Fin n ↦ f (x i) - fBarParam θ_fin (x i))‖ *
      vskScalarLebesgueFun κ (fBarParam θ_fin) x z)
    (fun k ↦ abs_sub_deltaNNVskInterpolant_le hκ fBarParam θ_fin hx f (Ξ k))
  refine hmse.trans_eq ?_
  simp_rw [mul_pow, ← Finset.mul_sum]
  ring

/-- Induced uniform Lebesgue-constant `gridMSE` bound for `deltaNNVskInterpolant` with a strictly
positive-definite radial kernel. -/
theorem gridMSE_deltaNNVskInterpolant_le_lebesgueConstant_radial {ϕ : ℝ → ℝ} {ε : ℝ}
    (hκ : Matrix.IsStrictlyPosDef (radialKernelOn (augDomain (m := 1) Ω Set.univ) ϕ ε))
    (fBarParam : Θ → Ω → ℝ) (θ_fin : Θ) {x : Fin n → Ω} (hx : Function.Injective x)
    (Ξ : Fin N → Ω) (f : Ω → ℝ) :
    let κ := radialKernelOn (augDomain (m := 1) Ω Set.univ) ϕ ε
    gridMSE Ξ f (deltaNNVskInterpolant κ fBarParam θ_fin x f) ≤
      2 * gridMSE Ξ f (vskScalarInterpolant κ (fBarParam θ_fin) x (fBarParam θ_fin)) +
        2 * ‖WithLp.toLp ⊤ (fun i : Fin n ↦ f (x i) - fBarParam θ_fin (x i))‖ ^ 2 *
          vskScalarLebesgueConstant κ (fBarParam θ_fin) x ^ 2 := by
  intro κ
  let C := ‖WithLp.toLp ⊤ (fun i : Fin n ↦ f (x i) - fBarParam θ_fin (x i))‖ *
    vskScalarLebesgueConstant κ (fBarParam θ_fin) x
  have hmse := gridMSE_le_of_pointwise_add Ξ f
    (deltaNNVskInterpolant κ fBarParam θ_fin x f)
    (vskScalarInterpolant κ (fBarParam θ_fin) x (fBarParam θ_fin))
    (fun _ ↦ C)
    (fun k ↦ abs_sub_deltaNNVskInterpolant_le_lebesgueConstant_radial
      hκ fBarParam θ_fin hx f (Ξ k))
  have hmean : (1 / (N : ℝ)) * ∑ _k : Fin N, C ^ 2 ≤ C ^ 2 :=
    mean_const_le_of_nonneg (C ^ 2) (sq_nonneg C)
  have hstep : 2 * ((1 / (N : ℝ)) * ∑ _k : Fin N, C ^ 2) ≤ 2 * C ^ 2 :=
    mul_le_mul_of_nonneg_left hmean zero_le_two
  refine (hmse.trans (add_le_add_right hstep _)).trans_eq ?_
  dsimp only [C]
  ring

end DeltaNNVskRecipe

section AppendixARecipe

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- Planar ($d = 2$) $\delta$NN-VSK interpolant specialized to a concrete residual $\delta$NN
`net : DiscontinuousNeuralNetwork.AppendixADeltaNet`, restricting `net.evalScalar` to
$\Omega \subseteq \mathbb{R}^2$ as the VSK scaling function. -/
noncomputable def appendixADeltaNNVskInterpolant
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (net : DiscontinuousNeuralNetwork.AppendixADeltaNet)
    (x : Fin n → Ω) (f : Ω → ℝ) (z : Ω) : ℝ :=
  vskScalarInterpolant κ (fun p : Ω ↦ net.evalScalar p.1) x f z

/-- Definitional unfolding of `appendixADeltaNNVskInterpolant`. -/
theorem appendixADeltaNNVskInterpolant_def
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (net : DiscontinuousNeuralNetwork.AppendixADeltaNet) (x : Fin n → Ω) (f : Ω → ℝ) :
    appendixADeltaNNVskInterpolant κ net x f =
      vskScalarInterpolant κ (fun p : Ω ↦ net.evalScalar p.1) x f := rfl

@[simp, grind =]
theorem appendixADeltaNNVskInterpolant_apply
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (net : DiscontinuousNeuralNetwork.AppendixADeltaNet)
    (x : Fin n → Ω) (f : Ω → ℝ) (z : Ω) :
    appendixADeltaNNVskInterpolant κ net x f z =
      vskScalarInterpolant κ (fun p : Ω ↦ net.evalScalar p.1) x f z := rfl

/-- Exact bridge between `appendixADeltaNNVskInterpolant` on `ResidualDeltaNet.ofParams θ_fin` and
`deltaNNVskInterpolant` parameterized by `DiscontinuousNeuralNetwork.appendixAScalingParam`. -/
theorem appendixADeltaNNVskInterpolant_ofParams_eq
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (θ_fin : Fin (DiscontinuousNeuralNetwork.ResidualDeltaNet.paramDim 2 128 16 1) → ℝ)
    (x : Fin n → Ω) (f : Ω → ℝ) :
    appendixADeltaNNVskInterpolant κ (DiscontinuousNeuralNetwork.ResidualDeltaNet.ofParams θ_fin)
      x f =
    deltaNNVskInterpolant κ
      (fun θ (p : Ω) ↦ DiscontinuousNeuralNetwork.appendixAScalingParam θ p.1) θ_fin x f := rfl

/-- Exact nodal interpolation for `appendixADeltaNNVskInterpolant`. -/
theorem appendixADeltaNNVskInterpolant_apply_node
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (net : DiscontinuousNeuralNetwork.AppendixADeltaNet)
    {x : Fin n → Ω} (hx : Function.Injective x) (f : Ω → ℝ) (i : Fin n) :
    appendixADeltaNNVskInterpolant κ net x f (x i) = f (x i) :=
  vskScalarInterpolant_apply_node hκ (fun p : Ω ↦ net.evalScalar p.1) hx f i

/-- Whenever `net : DiscontinuousNeuralNetwork.AppendixADeltaNet` has zero jumps in all three
discontinuous stages and $\kappa$ is jointly continuous, `appendixADeltaNNVskInterpolant κ net x f`
is continuous on $\Omega$. -/
theorem continuous_appendixADeltaNNVskInterpolant_of_zero_jumps
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (hκ : Continuous (Function.uncurry κ)) (net : DiscontinuousNeuralNetwork.AppendixADeltaNet)
    (hjump : net.HasZeroJumps) (x : Fin n → Ω) (f : Ω → ℝ) :
    Continuous (appendixADeltaNNVskInterpolant κ net x f) := by
  rw [appendixADeltaNNVskInterpolant_def]
  have hfBar : Continuous (fun p : Ω ↦ net.evalScalar p.1) :=
    (DiscontinuousNeuralNetwork.ResidualDeltaNet.continuous_evalScalar_of_hasZeroJumps hjump).comp
      continuous_subtype_val
  exact continuous_vskScalarInterpolant hκ hfBar x f

end AppendixARecipe

/-! ### 2. VSK-$f$ Method and Approximation Error Propagation (Subsection 3.3) -/

section VskFMethod

variable {d n N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- The VSK-$f$ interpolant: computes the scalar VSK interpolant of $f$ using a pre-trained target
approximant $\bar{f}_{\mathrm{approx}} : \Omega \to \mathbb{R}$ directly as the VSK scaling
function. -/
noncomputable def vskFInterpolant
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBarApprox : Ω → ℝ) (x : Fin n → Ω) (f : Ω → ℝ) (z : Ω) : ℝ :=
  vskScalarInterpolant κ fBarApprox x f z

/-- Definitional unfolding of `vskFInterpolant`. -/
theorem vskFInterpolant_def
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBarApprox : Ω → ℝ) (x : Fin n → Ω) (f : Ω → ℝ) :
    vskFInterpolant κ fBarApprox x f = vskScalarInterpolant κ fBarApprox x f := rfl

@[simp, grind =]
theorem vskFInterpolant_apply
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBarApprox : Ω → ℝ) (x : Fin n → Ω) (f : Ω → ℝ) (z : Ω) :
    vskFInterpolant κ fBarApprox x f z = vskScalarInterpolant κ fBarApprox x f z := rfl

/-- Exact nodal interpolation for `vskFInterpolant`. -/
theorem vskFInterpolant_apply_node
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBarApprox : Ω → ℝ)
    {x : Fin n → Ω} (hx : Function.Injective x) (f : Ω → ℝ) (i : Fin n) :
    vskFInterpolant κ fBarApprox x f (x i) = f (x i) :=
  vskScalarInterpolant_apply_node hκ fBarApprox hx f i

/-- Nodal $\ell^\infty$ error bound for a target approximant $\bar{f}_{\mathrm{approx}}$: if
$|f(x_i) - \bar{f}_{\mathrm{approx}}(x_i)| \le \delta$ for all $i \in \mathrm{Fin}\,n$ with
$0 \le \delta$, then $\|\boldsymbol{f} - \bar{\boldsymbol{f}}_{\mathrm{approx}}\|_\infty \le
\delta$ (for both $n = 0$ and $0 < n$). -/
theorem norm_nodalDiff_le_of_forall_le {X : Type*} (x : Fin n → X) (f fBarApprox : X → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (happrox : ∀ i : Fin n, |f (x i) - fBarApprox (x i)| ≤ δ) :
    ‖WithLp.toLp ⊤ (fun i : Fin n ↦ f (x i) - fBarApprox (x i))‖ ≤ δ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [Subsingleton.elim (WithLp.toLp ⊤ (fun i : Fin 0 ↦ f (x i) - fBarApprox (x i))) 0]
      using hδ
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [PiLp.norm_eq_ciSup]
    exact ciSup_le fun i ↦ by simpa [Real.norm_eq_abs] using happrox i

/-- **Pointwise VSK-$f$ error propagation bound**: if $\bar{f}_{\mathrm{approx}}$ approximates $f$
within $\delta \ge 0$ at all interpolation nodes $x_i$, then
$$|f(z) - P_f^{\bar{f}_{\mathrm{approx}}}(z)| \le
|f(z) - P_{\bar{f}_{\mathrm{approx}}}^{\bar{f}_{\mathrm{approx}}}(z)| +
\delta\,\lambda_{\bar{f}_{\mathrm{approx}}}(z).$$ -/
theorem abs_sub_vskScalarInterpolant_vskF_le
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBarApprox : Ω → ℝ)
    {x : Fin n → Ω} (hx : Function.Injective x) (f : Ω → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (happrox : ∀ i : Fin n, |f (x i) - fBarApprox (x i)| ≤ δ) (z : Ω) :
    |f z - vskScalarInterpolant κ fBarApprox x f z| ≤
      |f z - vskScalarInterpolant κ fBarApprox x fBarApprox z| +
        δ * vskScalarLebesgueFun κ fBarApprox x z := by
  have hnodal := norm_nodalDiff_le_of_forall_le x f fBarApprox hδ happrox
  exact (abs_sub_vskScalarInterpolant_le hκ fBarApprox hx f z).trans
    (add_le_add_right
      (mul_le_mul_of_nonneg_right hnodal (vskScalarLebesgueFun_nonneg κ fBarApprox x z)) _)

/-- **Uniform Lebesgue-constant VSK-$f$ error propagation bound** for any strictly
positive-definite radial kernel $\kappa = \mathrm{radialKernelOn}\;(\Omega \times \mathbb{R})\;
\phi\;\varepsilon$. -/
theorem abs_sub_vskScalarInterpolant_vskF_le_lebesgueConstant_radial {ϕ : ℝ → ℝ} {ε : ℝ}
    (hκ : Matrix.IsStrictlyPosDef (radialKernelOn (augDomain (m := 1) Ω Set.univ) ϕ ε))
    (fBarApprox : Ω → ℝ) {x : Fin n → Ω} (hx : Function.Injective x) (f : Ω → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (happrox : ∀ i : Fin n, |f (x i) - fBarApprox (x i)| ≤ δ) (z : Ω) :
    |f z -
        vskScalarInterpolant (radialKernelOn (augDomain (m := 1) Ω Set.univ) ϕ ε)
          fBarApprox x f z| ≤
      |f z -
          vskScalarInterpolant (radialKernelOn (augDomain (m := 1) Ω Set.univ) ϕ ε)
            fBarApprox x fBarApprox z| +
        δ * vskScalarLebesgueConstant (radialKernelOn (augDomain (m := 1) Ω Set.univ) ϕ ε)
          fBarApprox x := by
  let κ := radialKernelOn (augDomain (m := 1) Ω Set.univ) ϕ ε
  have hnodal := norm_nodalDiff_le_of_forall_le x f fBarApprox hδ happrox
  exact (abs_sub_vskScalarInterpolant_le_lebesgueConstant_radial hκ fBarApprox hx f z).trans
    (add_le_add_right
      (mul_le_mul_of_nonneg_right hnodal (vskScalarLebesgueConstant_nonneg κ fBarApprox x)) _)

/-- **Native-space VSK-$f$ error and power-function bounds**: for any $f$ in the canonical VSK
native space `(vskScalarKernel_isStrictlyPosDef hκ fBarApprox).posSemidef.KolmogorovSpace`
satisfying $|f(x_i) - \bar{f}_{\mathrm{approx}}(x_i)| \le \delta$ ($\delta \ge 0$) at all nodes,
both the native-space quadratic-form Lebesgue bound (with
$\delta\,\lambda_{\bar{f}_{\mathrm{approx}}}(z)$) and Wendland's power-function bound hold
simultaneously. -/
theorem abs_sub_vskScalarInterpolant_vskF_native_and_powerFunction
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBarApprox : Ω → ℝ)
    {x : Fin n → Ω} (hx : Function.Injective x)
    (f : (vskScalarKernel_isStrictlyPosDef hκ fBarApprox).posSemidef.KolmogorovSpace)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (happrox :
      let : RKHS ℝ (vskScalarKernel_isStrictlyPosDef hκ fBarApprox).posSemidef.KolmogorovSpace
        Ω ℝ := (vskScalarKernel_isStrictlyPosDef hκ fBarApprox).posSemidef.rkhs
      ∀ i : Fin n, |f (x i) - fBarApprox (x i)| ≤ δ)
    (z : Ω) :
    let H := (vskScalarKernel_isStrictlyPosDef hκ fBarApprox).posSemidef.KolmogorovSpace
    let : RKHS ℝ H Ω ℝ := (vskScalarKernel_isStrictlyPosDef hκ fBarApprox).posSemidef.rkhs
    |f z - vskScalarInterpolant κ fBarApprox x f z| ≤
        (‖f‖ +
          (fun i ↦ fBarApprox (x i)) ⬝ᵥ
            ((vskScalarCollocMatrix κ fBarApprox x)⁻¹ *ᵥ (fun i ↦ fBarApprox (x i)))) *
          ‖RKHS.kerFun H z 1‖ +
        δ * vskScalarLebesgueFun κ fBarApprox x z ∧
      |f z - vskScalarInterpolant κ fBarApprox x f z| ≤
        RKHS.powerFunction H x z * ‖f‖ := by
  let H := (vskScalarKernel_isStrictlyPosDef hκ fBarApprox).posSemidef.KolmogorovSpace
  let : RKHS ℝ H Ω ℝ := (vskScalarKernel_isStrictlyPosDef hκ fBarApprox).posSemidef.rkhs
  have hnodal : ‖WithLp.toLp ⊤ (fun i : Fin n ↦ f (x i) - fBarApprox (x i))‖ ≤ δ :=
    norm_nodalDiff_le_of_forall_le x (fun p ↦ f p) fBarApprox hδ happrox
  refine ⟨?_, ?_⟩
  · exact (abs_sub_vskScalarInterpolant_le_native hκ fBarApprox hx f z).trans
      (add_le_add_right
        (mul_le_mul_of_nonneg_right hnodal (vskScalarLebesgueFun_nonneg κ fBarApprox x z)) _)
  · exact abs_sub_vskScalarInterpolant_le_powerFunction_mul_norm hκ fBarApprox
      (vskScalarKernel_isStrictlyPosDef hκ fBarApprox).posSemidef.rkhs_kernel_one hx f z

/-- **Repaired square-root native-space VSK-$f$ error bound**: combines
`abs_sub_vskScalarInterpolant_le_native_sqrt` with uniform nodal approximation error $\delta \ge 0$
on the canonical VSK native space. -/
theorem abs_sub_vskScalarInterpolant_vskF_le_native_sqrt
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBarApprox : Ω → ℝ)
    {x : Fin n → Ω} (hx : Function.Injective x)
    (f : (vskScalarKernel_isStrictlyPosDef hκ fBarApprox).posSemidef.KolmogorovSpace)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (happrox :
      let : RKHS ℝ (vskScalarKernel_isStrictlyPosDef hκ fBarApprox).posSemidef.KolmogorovSpace
        Ω ℝ := (vskScalarKernel_isStrictlyPosDef hκ fBarApprox).posSemidef.rkhs
      ∀ i : Fin n, |f (x i) - fBarApprox (x i)| ≤ δ)
    (z : Ω) :
    let H := (vskScalarKernel_isStrictlyPosDef hκ fBarApprox).posSemidef.KolmogorovSpace
    let : RKHS ℝ H Ω ℝ := (vskScalarKernel_isStrictlyPosDef hκ fBarApprox).posSemidef.rkhs
    |f z - vskScalarInterpolant κ fBarApprox x f z| ≤
      (‖f‖ +
        √((fun i ↦ fBarApprox (x i)) ⬝ᵥ
          ((vskScalarCollocMatrix κ fBarApprox x)⁻¹ *ᵥ (fun i ↦ fBarApprox (x i))))) *
        ‖RKHS.kerFun H z 1‖ +
      δ * vskScalarLebesgueFun κ fBarApprox x z := by
  let H := (vskScalarKernel_isStrictlyPosDef hκ fBarApprox).posSemidef.KolmogorovSpace
  let : RKHS ℝ H Ω ℝ := (vskScalarKernel_isStrictlyPosDef hκ fBarApprox).posSemidef.rkhs
  have hnodal : ‖WithLp.toLp ⊤ (fun i : Fin n ↦ f (x i) - fBarApprox (x i))‖ ≤ δ :=
    norm_nodalDiff_le_of_forall_le x (fun p ↦ f p) fBarApprox hδ happrox
  have hsqrt := abs_sub_vskScalarInterpolant_le_native_sqrt hκ fBarApprox
    (vskScalarKernel_isStrictlyPosDef hκ fBarApprox).posSemidef.rkhs_kernel_one hx f z
  exact hsqrt.trans
    (add_le_add_right
      (mul_le_mul_of_nonneg_right hnodal (vskScalarLebesgueFun_nonneg κ fBarApprox x z)) _)

/-- **Discrete `gridMAE` VSK-$f$ error propagation bound** across any evaluation grid
$\Xi : \mathrm{Fin}\,N \to \Omega$. -/
theorem gridMAE_vskScalarInterpolant_vskF_le
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBarApprox : Ω → ℝ)
    {x : Fin n → Ω} (hx : Function.Injective x) (Ξ : Fin N → Ω) (f : Ω → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (happrox : ∀ i : Fin n, |f (x i) - fBarApprox (x i)| ≤ δ) :
    gridMAE Ξ f (vskScalarInterpolant κ fBarApprox x f) ≤
      gridMAE Ξ f (vskScalarInterpolant κ fBarApprox x fBarApprox) +
        δ * ((1 / (N : ℝ)) * ∑ k : Fin N, vskScalarLebesgueFun κ fBarApprox x (Ξ k)) := by
  have hmae := gridMAE_le_of_pointwise_add Ξ f
    (vskScalarInterpolant κ fBarApprox x f)
    (vskScalarInterpolant κ fBarApprox x fBarApprox)
    (fun z ↦ δ * vskScalarLebesgueFun κ fBarApprox x z)
    (fun k ↦ abs_sub_vskScalarInterpolant_vskF_le hκ fBarApprox hx f hδ happrox (Ξ k))
  rwa [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (N : ℝ)), mul_assoc] at hmae

/-- **Uniform Lebesgue-constant `gridMAE` VSK-$f$ bound** for a strictly positive-definite radial
kernel on $\Omega \times \mathbb{R}$. -/
theorem gridMAE_vskScalarInterpolant_vskF_le_lebesgueConstant_radial {ϕ : ℝ → ℝ} {ε : ℝ}
    (hκ : Matrix.IsStrictlyPosDef (radialKernelOn (augDomain (m := 1) Ω Set.univ) ϕ ε))
    (fBarApprox : Ω → ℝ) {x : Fin n → Ω} (hx : Function.Injective x)
    (Ξ : Fin N → Ω) (f : Ω → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (happrox : ∀ i : Fin n, |f (x i) - fBarApprox (x i)| ≤ δ) :
    let κ := radialKernelOn (augDomain (m := 1) Ω Set.univ) ϕ ε
    gridMAE Ξ f (vskScalarInterpolant κ fBarApprox x f) ≤
      gridMAE Ξ f (vskScalarInterpolant κ fBarApprox x fBarApprox) +
        δ * vskScalarLebesgueConstant κ fBarApprox x := by
  intro κ
  let C := δ * vskScalarLebesgueConstant κ fBarApprox x
  have hC : 0 ≤ C := mul_nonneg hδ (vskScalarLebesgueConstant_nonneg κ fBarApprox x)
  have hmae := gridMAE_le_of_pointwise_add Ξ f
    (vskScalarInterpolant κ fBarApprox x f)
    (vskScalarInterpolant κ fBarApprox x fBarApprox)
    (fun _ ↦ C)
    (fun k ↦ abs_sub_vskScalarInterpolant_vskF_le_lebesgueConstant_radial
      hκ fBarApprox hx f hδ happrox (Ξ k))
  exact hmae.trans (add_le_add_right (mean_const_le_of_nonneg C hC) _)

end VskFMethod

end Papers.arxiv_2407_10651.VariablyScaledKernel

end

public section

open Matrix Set Function Filter
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2407_10651.VariablyScaledKernel

/-! ### 3. Benchmark Configurations and Joint Verifications on $[0, 1]^2$ (Section 4.1, Table 1) -/

section UnitSquareBenchmarks

/-- Explicit 3-node benchmark configuration $((0, 0), (1, 0), (0, 1))$ in the planar unit square
$[0, 1]^2 \subset \mathbb{R}^2$. -/
noncomputable def benchmarkNodes3 : Fin 3 → unitSquare2D :=
  ![⟨WithLp.toLp 2 ![0, 0],
      mem_unitSquare2D_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩,
    ⟨WithLp.toLp 2 ![1, 0],
      mem_unitSquare2D_iff.mpr ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩⟩,
    ⟨WithLp.toLp 2 ![0, 1],
      mem_unitSquare2D_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩⟩]

/-- Definitional unfolding of `benchmarkNodes3`. -/
theorem benchmarkNodes3_def :
    benchmarkNodes3 =
      ![⟨WithLp.toLp 2 ![0, 0],
          mem_unitSquare2D_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩,
        ⟨WithLp.toLp 2 ![1, 0],
          mem_unitSquare2D_iff.mpr ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩⟩,
        ⟨WithLp.toLp 2 ![0, 1],
          mem_unitSquare2D_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩⟩] := by
  rfl

@[simp, grind =]
theorem benchmarkNodes3_apply (i : Fin 3) :
    (benchmarkNodes3 i : EuclideanSpace ℝ (Fin 2)) =
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]] i := by
  fin_cases i <;> rfl

/-- The three benchmark nodes $((0, 0), (1, 0), (0, 1))$ in `unitSquare2D` are pairwise distinct. -/
theorem benchmarkNodes3_injective : Function.Injective benchmarkNodes3 := by
  intro i j hij
  have hval : (benchmarkNodes3 i : EuclideanSpace ℝ (Fin 2)) = benchmarkNodes3 j :=
    congrArg Subtype.val hij
  fin_cases i <;> fin_cases j <;> first | rfl | (
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hval
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hval
    simp at h0 h1)

private def smoothCoordZeroVec (n : ℕ) (val : ℝ) : Fin n → ℝ :=
  fun j ↦ if j.1 = 0 then val else 0

@[simp]
private lemma smoothCoordZeroVec_zero {n : ℕ} [NeZero n] (val : ℝ) :
    smoothCoordZeroVec n val 0 = val := by
  simp [smoothCoordZeroVec]

private def smoothCoordZeroMat (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 1 else 0

private lemma transpose_smoothCoordZeroMat_mulVec {m n : ℕ} [NeZero m] (u : Fin m → ℝ) :
    (smoothCoordZeroMat m n)ᵀ *ᵥ u = smoothCoordZeroVec n (u 0) := by
  ext j
  change (∑ i : Fin m, (if i.1 = 0 ∧ j.1 = 0 then (1 : ℝ) else 0) * u i) =
    if j.1 = 0 then u 0 else 0
  rw [Finset.sum_eq_single (0 : Fin m)]
  · by_cases hj : j.1 = 0 <;> simp [hj]
  · intro i _ hi
    have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [hi0]
  · intro h0; exact absurd (Finset.mem_univ (0 : Fin m)) h0

private def smoothPassFC (m n : ℕ) : DiscontinuousNeuralNetwork.FCLayer m n :=
  ⟨smoothCoordZeroMat m n, 0⟩

private lemma eval_smoothPassFC {m n : ℕ} [NeZero m] {σ : ℝ → ℝ} (hσ0 : σ 0 = 0) (u : Fin m → ℝ) :
    (smoothPassFC m n).eval σ u = smoothCoordZeroVec n (σ (u 0)) := by
  ext j
  rw [DiscontinuousNeuralNetwork.FCLayer.eval_def, DiscontinuousNeuralNetwork.fcLayer_apply,
    smoothPassFC, add_zero, transpose_smoothCoordZeroMat_mulVec]
  by_cases hj : j.1 = 0 <;> simp [smoothCoordZeroVec, hj, hσ0]

private def smoothPassRes (w : ℕ) : DiscontinuousNeuralNetwork.ResidualBlock w :=
  ⟨⟨0, 0⟩, smoothPassFC w w⟩

private lemma eval_smoothPassRes {w : ℕ} [NeZero w] (u : Fin w → ℝ) :
    (smoothPassRes w).eval DiscontinuousNeuralNetwork.elu u =
      smoothCoordZeroVec w (DiscontinuousNeuralNetwork.elu (u 0)) := by
  ext j
  rw [DiscontinuousNeuralNetwork.ResidualBlock.eval_def, NeuralNetwork.multidimAct_apply,
    Pi.add_apply, DiscontinuousNeuralNetwork.fcLayer_apply,
    DiscontinuousNeuralNetwork.fcLayer_apply, smoothPassRes]
  have h1 : ((0 : Matrix (Fin w) (Fin w) ℝ)ᵀ *ᵥ u + 0) j = 0 := by simp
  have h2 : ((smoothPassFC w w).weightᵀ *ᵥ u + (smoothPassFC w w).bias) j =
      smoothCoordZeroVec w (u 0) j := by
    rw [smoothPassFC, add_zero, transpose_smoothCoordZeroMat_mulVec]
  rw [h1, DiscontinuousNeuralNetwork.elu_zero, zero_add, id_eq, h2]
  by_cases hj : j.1 = 0 <;> simp [smoothCoordZeroVec, hj]

private def smoothPassStage (inW w dW : ℕ) :
    DiscontinuousNeuralNetwork.DeltaBlockStage inW w dW :=
  ⟨smoothPassFC inW w, smoothPassRes w, ⟨smoothCoordZeroMat w dW, 0, 0⟩⟩

private lemma eval_smoothPassStage {inW w dW : ℕ} [NeZero inW] [NeZero w] (u : Fin inW → ℝ) :
    (smoothPassStage inW w dW).eval DiscontinuousNeuralNetwork.elu u =
      smoothCoordZeroVec dW
        (DiscontinuousNeuralNetwork.elu
          (DiscontinuousNeuralNetwork.elu (DiscontinuousNeuralNetwork.elu (u 0)))) := by
  rw [DiscontinuousNeuralNetwork.DeltaBlockStage.eval_def, smoothPassStage,
    eval_smoothPassFC DiscontinuousNeuralNetwork.elu_zero, eval_smoothPassRes]
  ext j
  rw [DiscontinuousNeuralNetwork.DiscontinuousLayer.eval_def,
    DiscontinuousNeuralNetwork.deltaLayer_apply]
  simp only [smoothCoordZeroVec_zero, add_zero, Pi.zero_apply, zero_mul,
    transpose_smoothCoordZeroMat_mulVec]
  by_cases hj : j.1 = 0 <;> simp [smoothCoordZeroVec, hj]

/-- Concrete zero-jump `AppendixADeltaNet` propagating coordinate `0` smoothly across hidden width
`128` and discontinuous-stage width `16` with `jump = 0` in all three discontinuous stages. -/
noncomputable def smoothAppendixANet : DiscontinuousNeuralNetwork.AppendixADeltaNet :=
  ⟨smoothPassFC 2 128, smoothPassFC 128 128, smoothPassRes 128,
    smoothPassStage 128 128 16, smoothPassStage 16 128 16, smoothPassStage 16 128 16,
    smoothPassFC 16 128, smoothPassFC 128 1⟩

/-- Definitional unfolding of `smoothAppendixANet`. -/
theorem smoothAppendixANet_def :
    smoothAppendixANet =
      let mat (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
        Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 1 else 0
      let fc (m n : ℕ) : DiscontinuousNeuralNetwork.FCLayer m n := ⟨mat m n, 0⟩
      let res (w : ℕ) : DiscontinuousNeuralNetwork.ResidualBlock w := ⟨⟨0, 0⟩, fc w w⟩
      let stg (inW w dW : ℕ) : DiscontinuousNeuralNetwork.DeltaBlockStage inW w dW :=
        ⟨fc inW w, res w, ⟨mat w dW, 0, 0⟩⟩
      ⟨fc 2 128, fc 128 128, res 128, stg 128 128 16, stg 16 128 16, stg 16 128 16,
        fc 16 128, fc 128 1⟩ := by
  rfl

@[simp, grind =]
theorem smoothAppendixANet_stage₁_jump : smoothAppendixANet.stage₁.disc.jump = 0 := by rfl

@[simp, grind =]
theorem smoothAppendixANet_stage₂_jump : smoothAppendixANet.stage₂.disc.jump = 0 := by rfl

@[simp, grind =]
theorem smoothAppendixANet_stage₃_jump : smoothAppendixANet.stage₃.disc.jump = 0 := by rfl

/-- All three discontinuous stages of `smoothAppendixANet` have zero jump vectors. -/
theorem smoothAppendixANet_hasZeroJumps : smoothAppendixANet.HasZeroJumps :=
  ⟨smoothAppendixANet_stage₁_jump, smoothAppendixANet_stage₂_jump, smoothAppendixANet_stage₃_jump⟩

/-- Closed-form evaluation of `smoothAppendixANet.evalScalar` on the half-plane `0 ≤ x 0`: all
`elu` activations act as the identity on `x 0 ≥ 0` and all jump vectors vanish, yielding `x 0`. -/
theorem smoothAppendixANet_evalScalar_of_nonneg {x : EuclideanSpace ℝ (Fin 2)} (hx : 0 ≤ x 0) :
    smoothAppendixANet.evalScalar x = x 0 := by
  rw [DiscontinuousNeuralNetwork.ResidualDeltaNet.evalScalar_def,
    DiscontinuousNeuralNetwork.ResidualDeltaNet.evalCoord_def, smoothAppendixANet]
  have hx' : 0 ≤ x.ofLp 0 := hx
  rw [eval_smoothPassFC DiscontinuousNeuralNetwork.elu_zero,
    eval_smoothPassFC DiscontinuousNeuralNetwork.elu_zero,
    eval_smoothPassRes, eval_smoothPassStage, eval_smoothPassStage, eval_smoothPassStage,
    eval_smoothPassFC DiscontinuousNeuralNetwork.elu_zero, eval_smoothPassFC rfl]
  simp [DiscontinuousNeuralNetwork.elu_of_nonneg hx']

/-- Global $C^1$ smoothness of `smoothAppendixANet.evalScalar` on $\mathbb{R}^2$. -/
theorem contDiff_one_smoothAppendixANet :
    ContDiff ℝ 1 smoothAppendixANet.evalScalar :=
  DiscontinuousNeuralNetwork.contDiff_one_evalScalar_appendixA_of_zero_jumps
    smoothAppendixANet smoothAppendixANet_stage₁_jump smoothAppendixANet_stage₂_jump
    smoothAppendixANet_stage₃_jump

/-- Global continuity of `smoothAppendixANet.evalScalar` on $\mathbb{R}^2$. -/
theorem continuous_smoothAppendixANet :
    Continuous smoothAppendixANet.evalScalar :=
  contDiff_one_smoothAppendixANet.continuous

/-- For any strictly positive-definite radial kernel on $\Omega \times \mathbb{R}$ with unit origin
value $\phi(0) = 1$, every reproducing kernel section `RKHS.kerFun _ w 1` in the canonical VSK
native space has norm $1$ and is therefore nonzero. -/
theorem norm_kerFun_vskKolmogorovSpace_eq_one {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ϕ : ℝ → ℝ} {ε : ℝ} (hϕ0 : ϕ 0 = 1)
    (hκ : Matrix.IsStrictlyPosDef (radialKernelOn (augDomain (m := 1) Ω Set.univ) ϕ ε))
    (fBar : Ω → ℝ) (w : Ω) :
    let H := (vskScalarKernel_isStrictlyPosDef hκ fBar).posSemidef.KolmogorovSpace
    let : RKHS ℝ H Ω ℝ := (vskScalarKernel_isStrictlyPosDef hκ fBar).posSemidef.rkhs
    ‖RKHS.kerFun H w 1‖ = 1 ∧ RKHS.kerFun H w 1 ≠ 0 := by
  let H := (vskScalarKernel_isStrictlyPosDef hκ fBar).posSemidef.KolmogorovSpace
  let : RKHS ℝ H Ω ℝ := (vskScalarKernel_isStrictlyPosDef hκ fBar).posSemidef.rkhs
  have hsq : ‖RKHS.kerFun H w 1‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, RKHS.kerFun_inner, RKHS.kerFun_apply,
      (vskScalarKernel_isStrictlyPosDef hκ fBar).posSemidef.rkhs_kernel_one]
    simpa using hϕ0
  have hnorm : ‖RKHS.kerFun H w 1‖ = 1 := by
    nlinarith [norm_nonneg (RKHS.kerFun H w 1)]
  refine ⟨hnorm, fun h0 ↦ ?_⟩
  rw [h0, norm_zero] at hnorm
  norm_num at hnorm

/-- **Smooth Benchmark $f_1$ with Gaussian VSK ($\varepsilon = 6 / 5 = 1.2$) and Smooth Zero-Jump
Residual $\delta$NN (`smoothAppendixANet`)**: on $[0, 1]^2 \subset \mathbb{R}^2$, pairing
`κ_gauss := radialKernelOn (augDomain unitSquare2D Set.univ) gaussianRbfProfile (6 / 5)`, the $C^1$
zero-jump scaling network `smoothAppendixANet`, `benchmarkNodes3`, and
`f₁ := fun p ↦ syntheticTestF1 p.1` simultaneously satisfies:
1. strict positive definiteness of `κ_gauss`,
2. positive definiteness of the VSK collocation matrix and $1 \le \Lambda_{\bar{f}}$,
3. continuity of the VSK interpolant on `unitSquare2D` (alongside $C^1$ smoothness of the $\delta$NN
   scaling function and $C^\infty$ smoothness of `syntheticTestF1`),
4. exact nodal interpolation at all $i \in \mathrm{Fin}\,3$ and zero `vskScalarTrainingLoss`,
5. the pointwise Lebesgue-function error bound and the uniform Lebesgue-constant bound at all
   $z \in [0, 1]^2$, and
6. the native-space Lebesgue error bound (`abs_sub_vskScalarInterpolant_le_native`) and Wendland's
   power-function bound for every element $g$ of the canonical VSK native space (witnessed
   non-vacuously by the unit-norm nonzero section `RKHS.kerFun _ (benchmarkNodes3 0) 1`). -/
theorem gaussian_unitSquare_f1_joint_verification :
    let κ_gauss := radialKernelOn (augDomain (m := 1) unitSquare2D Set.univ)
      gaussianRbfProfile (6 / 5)
    let fBar : unitSquare2D → ℝ := fun p ↦ smoothAppendixANet.evalScalar p.1
    let f₁ : unitSquare2D → ℝ := fun p ↦ syntheticTestF1 p.1
    ∃ hκ_gauss : Matrix.IsStrictlyPosDef κ_gauss,
      (vskScalarCollocMatrix κ_gauss fBar benchmarkNodes3).PosDef ∧
      1 ≤ vskScalarLebesgueConstant κ_gauss fBar benchmarkNodes3 ∧
      ContDiff ℝ 1 smoothAppendixANet.evalScalar ∧
      Continuous (vskScalarInterpolant κ_gauss fBar benchmarkNodes3 f₁) ∧
      (∀ i : Fin 3, vskScalarInterpolant κ_gauss fBar benchmarkNodes3 f₁ (benchmarkNodes3 i) =
        f₁ (benchmarkNodes3 i)) ∧
      vskScalarTrainingLoss κ_gauss
        (fun (net : DiscontinuousNeuralNetwork.AppendixADeltaNet) (p : unitSquare2D) ↦
          net.evalScalar p.1)
        id benchmarkNodes3 f₁ smoothAppendixANet
        (vskScalarCoeffs κ_gauss fBar benchmarkNodes3 f₁) = 0 ∧
      (∀ z : unitSquare2D,
        |f₁ z - vskScalarInterpolant κ_gauss fBar benchmarkNodes3 f₁ z| ≤
          |f₁ z - vskScalarInterpolant κ_gauss fBar benchmarkNodes3 fBar z| +
            ‖WithLp.toLp ⊤ (fun i : Fin 3 ↦ f₁ (benchmarkNodes3 i) - fBar (benchmarkNodes3 i))‖ *
              vskScalarLebesgueFun κ_gauss fBar benchmarkNodes3 z ∧
        |f₁ z - vskScalarInterpolant κ_gauss fBar benchmarkNodes3 f₁ z| ≤
          |f₁ z - vskScalarInterpolant κ_gauss fBar benchmarkNodes3 fBar z| +
            ‖WithLp.toLp ⊤ (fun i : Fin 3 ↦ f₁ (benchmarkNodes3 i) - fBar (benchmarkNodes3 i))‖ *
              vskScalarLebesgueConstant κ_gauss fBar benchmarkNodes3) ∧
      let H := (vskScalarKernel_isStrictlyPosDef hκ_gauss fBar).posSemidef.KolmogorovSpace
      let : RKHS ℝ H unitSquare2D ℝ :=
        (vskScalarKernel_isStrictlyPosDef hκ_gauss fBar).posSemidef.rkhs
      RKHS.kerFun H (benchmarkNodes3 0) 1 ≠ 0 ∧
      ∀ (g : H) (z : unitSquare2D),
        |g z - vskScalarInterpolant κ_gauss fBar benchmarkNodes3 g z| ≤
          (‖g‖ +
            (fun i ↦ fBar (benchmarkNodes3 i)) ⬝ᵥ
              ((vskScalarCollocMatrix κ_gauss fBar benchmarkNodes3)⁻¹ *ᵥ
                (fun i ↦ fBar (benchmarkNodes3 i)))) *
            ‖RKHS.kerFun H z 1‖ +
          ‖WithLp.toLp ⊤ (fun i : Fin 3 ↦ g (benchmarkNodes3 i) - fBar (benchmarkNodes3 i))‖ *
            vskScalarLebesgueFun κ_gauss fBar benchmarkNodes3 z ∧
        |g z - vskScalarInterpolant κ_gauss fBar benchmarkNodes3 g z| ≤
          RKHS.powerFunction H benchmarkNodes3 z * ‖g‖ := by
  intro κ_gauss fBar f₁
  have hκ_gauss : Matrix.IsStrictlyPosDef κ_gauss :=
    isStrictlyPosDef_radialKernelOn_gaussianRbfProfile_augDomain unitSquare2D Set.univ (by norm_num)
  refine ⟨hκ_gauss, ?_, ?_, contDiff_one_smoothAppendixANet, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact vskScalarCollocMatrix_posDef hκ_gauss fBar benchmarkNodes3_injective
  · exact one_le_vskScalarLebesgueConstant_radial hκ_gauss fBar (by decide)
      benchmarkNodes3_injective
  · exact continuous_vskScalarInterpolant
      (continuous_radialKernelOn _ continuous_gaussianRbfProfile (6 / 5))
      (continuous_smoothAppendixANet.comp continuous_subtype_val) benchmarkNodes3 f₁
  · exact fun i ↦ vskScalarInterpolant_apply_node hκ_gauss fBar benchmarkNodes3_injective f₁ i
  · exact (vskScalarPostTrainingUpdate_optimal hκ_gauss
      (fun (net : DiscontinuousNeuralNetwork.AppendixADeltaNet) (p : unitSquare2D) ↦
        net.evalScalar p.1)
      benchmarkNodes3_injective f₁ smoothAppendixANet).1
  · exact fun z ↦
      ⟨abs_sub_vskScalarInterpolant_le hκ_gauss fBar benchmarkNodes3_injective f₁ z,
       abs_sub_vskScalarInterpolant_le_lebesgueConstant_radial hκ_gauss fBar
         benchmarkNodes3_injective f₁ z⟩
  · exact (norm_kerFun_vskKolmogorovSpace_eq_one (by simp) hκ_gauss fBar (benchmarkNodes3 0)).2
  · let H := (vskScalarKernel_isStrictlyPosDef hκ_gauss fBar).posSemidef.KolmogorovSpace
    let : RKHS ℝ H unitSquare2D ℝ :=
      (vskScalarKernel_isStrictlyPosDef hκ_gauss fBar).posSemidef.rkhs
    intro g z
    exact ⟨abs_sub_vskScalarInterpolant_le_native hκ_gauss fBar benchmarkNodes3_injective g z,
      abs_sub_vskScalarInterpolant_le_powerFunction_mul_norm hκ_gauss fBar
        (vskScalarKernel_isStrictlyPosDef hκ_gauss fBar).posSemidef.rkhs_kernel_one
        benchmarkNodes3_injective g z⟩

/-- **Discontinuous Benchmarks $f_2, f_3$ with Matérn-$C^2$ VSK ($\varepsilon = 3 / 25 = 0.12$) and
Discontinuous Residual $\delta$NN (`stepAppendixANet`)**: on $[0, 1]^2 \subset \mathbb{R}^2$,
pairing `κ_mat := radialKernelOn (augDomain unitSquare2D Set.univ) maternC2RbfProfile (3 / 25)`, the
discontinuous scaling network `DiscontinuousNeuralNetwork.stepAppendixANet`, `benchmarkNodes3`,
`f₂ := fun p ↦ syntheticTestF2 p.1`, and `f₃ := fun p ↦ syntheticTestF3 p.1` simultaneously
establishes:
1. strict positive definiteness of `κ_mat`,
2. genuine discontinuity on `unitSquare2D` of `stepAppendixANet.evalScalar`, `syntheticTestF2`, and
   `syntheticTestF3`,
3. positive definiteness of `(vskScalarCollocMatrix κ_mat fBar_disc benchmarkNodes3)` and
   $1 \le \Lambda_{\bar{f}_{\mathrm{disc}}}$ despite the discontinuities of `fBar_disc`, `f₂`, `f₃`,
4. exact nodal interpolation at all $i \in \mathrm{Fin}\,3$, zero `vskScalarTrainingLoss`, the
   pointwise Lebesgue-function error bound, and the uniform Lebesgue-constant bound at all
   $z \in [0, 1]^2$ for both $f_2$ and $f_3$, and
5. explicit construction of a unit-norm nonzero inhabitant
   `g₀ := RKHS.kerFun _ (benchmarkNodes3 0) 1 ≠ 0` in the canonical discontinuous VSK native space
   satisfying the native-space Lebesgue error bound and Wendland's power-function bound at every
   $z \in [0, 1]^2$. -/
theorem maternC2_unitSquare_discontinuous_joint_verification :
    let κ_mat := radialKernelOn (augDomain (m := 1) unitSquare2D Set.univ)
      maternC2RbfProfile (3 / 25)
    let fBar_disc : unitSquare2D → ℝ :=
      fun p ↦ DiscontinuousNeuralNetwork.stepAppendixANet.evalScalar p.1
    let f₂ : unitSquare2D → ℝ := fun p ↦ syntheticTestF2 p.1
    let f₃ : unitSquare2D → ℝ := fun p ↦ syntheticTestF3 p.1
    ∃ hκ_mat : Matrix.IsStrictlyPosDef κ_mat,
      ¬ ContinuousOn DiscontinuousNeuralNetwork.stepAppendixANet.evalScalar unitSquare2D ∧
      ¬ ContinuousOn syntheticTestF2 unitSquare2D ∧
      ¬ ContinuousOn syntheticTestF3 unitSquare2D ∧
      (vskScalarCollocMatrix κ_mat fBar_disc benchmarkNodes3).PosDef ∧
      1 ≤ vskScalarLebesgueConstant κ_mat fBar_disc benchmarkNodes3 ∧
      ((∀ i : Fin 3, vskScalarInterpolant κ_mat fBar_disc benchmarkNodes3 f₂ (benchmarkNodes3 i) =
          f₂ (benchmarkNodes3 i)) ∧
        vskScalarTrainingLoss κ_mat
          (fun (net : DiscontinuousNeuralNetwork.AppendixADeltaNet) (p : unitSquare2D) ↦
            net.evalScalar p.1)
          id benchmarkNodes3 f₂ DiscontinuousNeuralNetwork.stepAppendixANet
          (vskScalarCoeffs κ_mat fBar_disc benchmarkNodes3 f₂) = 0 ∧
        ∀ z : unitSquare2D,
          |f₂ z - vskScalarInterpolant κ_mat fBar_disc benchmarkNodes3 f₂ z| ≤
            |f₂ z - vskScalarInterpolant κ_mat fBar_disc benchmarkNodes3 fBar_disc z| +
              ‖WithLp.toLp ⊤
                (fun i : Fin 3 ↦ f₂ (benchmarkNodes3 i) - fBar_disc (benchmarkNodes3 i))‖ *
                vskScalarLebesgueFun κ_mat fBar_disc benchmarkNodes3 z ∧
          |f₂ z - vskScalarInterpolant κ_mat fBar_disc benchmarkNodes3 f₂ z| ≤
            |f₂ z - vskScalarInterpolant κ_mat fBar_disc benchmarkNodes3 fBar_disc z| +
              ‖WithLp.toLp ⊤
                (fun i : Fin 3 ↦ f₂ (benchmarkNodes3 i) - fBar_disc (benchmarkNodes3 i))‖ *
                vskScalarLebesgueConstant κ_mat fBar_disc benchmarkNodes3) ∧
      ((∀ i : Fin 3, vskScalarInterpolant κ_mat fBar_disc benchmarkNodes3 f₃ (benchmarkNodes3 i) =
          f₃ (benchmarkNodes3 i)) ∧
        vskScalarTrainingLoss κ_mat
          (fun (net : DiscontinuousNeuralNetwork.AppendixADeltaNet) (p : unitSquare2D) ↦
            net.evalScalar p.1)
          id benchmarkNodes3 f₃ DiscontinuousNeuralNetwork.stepAppendixANet
          (vskScalarCoeffs κ_mat fBar_disc benchmarkNodes3 f₃) = 0 ∧
        ∀ z : unitSquare2D,
          |f₃ z - vskScalarInterpolant κ_mat fBar_disc benchmarkNodes3 f₃ z| ≤
            |f₃ z - vskScalarInterpolant κ_mat fBar_disc benchmarkNodes3 fBar_disc z| +
              ‖WithLp.toLp ⊤
                (fun i : Fin 3 ↦ f₃ (benchmarkNodes3 i) - fBar_disc (benchmarkNodes3 i))‖ *
                vskScalarLebesgueFun κ_mat fBar_disc benchmarkNodes3 z ∧
          |f₃ z - vskScalarInterpolant κ_mat fBar_disc benchmarkNodes3 f₃ z| ≤
            |f₃ z - vskScalarInterpolant κ_mat fBar_disc benchmarkNodes3 fBar_disc z| +
              ‖WithLp.toLp ⊤
                (fun i : Fin 3 ↦ f₃ (benchmarkNodes3 i) - fBar_disc (benchmarkNodes3 i))‖ *
                vskScalarLebesgueConstant κ_mat fBar_disc benchmarkNodes3) ∧
      let H := (vskScalarKernel_isStrictlyPosDef hκ_mat fBar_disc).posSemidef.KolmogorovSpace
      let : RKHS ℝ H unitSquare2D ℝ :=
        (vskScalarKernel_isStrictlyPosDef hκ_mat fBar_disc).posSemidef.rkhs
      let g₀ : H := RKHS.kerFun H (benchmarkNodes3 0) 1
      g₀ ≠ 0 ∧ ‖g₀‖ = 1 ∧
      ∀ z : unitSquare2D,
        |g₀ z - vskScalarInterpolant κ_mat fBar_disc benchmarkNodes3 g₀ z| ≤
          (‖g₀‖ +
            (fun i ↦ fBar_disc (benchmarkNodes3 i)) ⬝ᵥ
              ((vskScalarCollocMatrix κ_mat fBar_disc benchmarkNodes3)⁻¹ *ᵥ
                (fun i ↦ fBar_disc (benchmarkNodes3 i)))) *
            ‖RKHS.kerFun H z 1‖ +
          ‖WithLp.toLp ⊤
            (fun i : Fin 3 ↦ g₀ (benchmarkNodes3 i) - fBar_disc (benchmarkNodes3 i))‖ *
            vskScalarLebesgueFun κ_mat fBar_disc benchmarkNodes3 z ∧
        |g₀ z - vskScalarInterpolant κ_mat fBar_disc benchmarkNodes3 g₀ z| ≤
          RKHS.powerFunction H benchmarkNodes3 z * ‖g₀‖ := by
  intro κ_mat fBar_disc f₂ f₃
  have hκ_mat : Matrix.IsStrictlyPosDef κ_mat :=
    isStrictlyPosDef_radialKernelOn_maternC2RbfProfile_augDomain unitSquare2D Set.univ (by norm_num)
  have hdisc_net : ¬ ContinuousOn DiscontinuousNeuralNetwork.stepAppendixANet.evalScalar
      unitSquare2D := by
    rw [unitSquare2D_def]
    exact DiscontinuousNeuralNetwork.not_continuousOn_stepAppendixANet_unitSquare
  let H := (vskScalarKernel_isStrictlyPosDef hκ_mat fBar_disc).posSemidef.KolmogorovSpace
  let : RKHS ℝ H unitSquare2D ℝ :=
    (vskScalarKernel_isStrictlyPosDef hκ_mat fBar_disc).posSemidef.rkhs
  have hg₀ := norm_kerFun_vskKolmogorovSpace_eq_one (by simp) hκ_mat fBar_disc (benchmarkNodes3 0)
  refine ⟨hκ_mat, hdisc_net, not_continuousOn_syntheticTestF2_unitSquare,
    not_continuousOn_syntheticTestF3_unitSquare,
    vskScalarCollocMatrix_posDef hκ_mat fBar_disc benchmarkNodes3_injective,
    one_le_vskScalarLebesgueConstant_radial hκ_mat fBar_disc (by decide) benchmarkNodes3_injective,
    ⟨fun i ↦ vskScalarInterpolant_apply_node hκ_mat fBar_disc benchmarkNodes3_injective f₂ i,
     (vskScalarPostTrainingUpdate_optimal hκ_mat
       (fun (net : DiscontinuousNeuralNetwork.AppendixADeltaNet) (p : unitSquare2D) ↦
         net.evalScalar p.1)
       benchmarkNodes3_injective f₂ DiscontinuousNeuralNetwork.stepAppendixANet).1,
     fun z ↦
       ⟨abs_sub_vskScalarInterpolant_le hκ_mat fBar_disc benchmarkNodes3_injective f₂ z,
        abs_sub_vskScalarInterpolant_le_lebesgueConstant_radial hκ_mat fBar_disc
          benchmarkNodes3_injective f₂ z⟩⟩,
    ⟨fun i ↦ vskScalarInterpolant_apply_node hκ_mat fBar_disc benchmarkNodes3_injective f₃ i,
     (vskScalarPostTrainingUpdate_optimal hκ_mat
       (fun (net : DiscontinuousNeuralNetwork.AppendixADeltaNet) (p : unitSquare2D) ↦
         net.evalScalar p.1)
       benchmarkNodes3_injective f₃ DiscontinuousNeuralNetwork.stepAppendixANet).1,
     fun z ↦
       ⟨abs_sub_vskScalarInterpolant_le hκ_mat fBar_disc benchmarkNodes3_injective f₃ z,
        abs_sub_vskScalarInterpolant_le_lebesgueConstant_radial hκ_mat fBar_disc
          benchmarkNodes3_injective f₃ z⟩⟩,
    hg₀.2, hg₀.1, fun z ↦
      ⟨abs_sub_vskScalarInterpolant_le_native hκ_mat fBar_disc benchmarkNodes3_injective _ z,
       abs_sub_vskScalarInterpolant_le_powerFunction_mul_norm hκ_mat fBar_disc
         (vskScalarKernel_isStrictlyPosDef hκ_mat fBar_disc).posSemidef.rkhs_kernel_one
         benchmarkNodes3_injective _ z⟩⟩

end UnitSquareBenchmarks

end Papers.arxiv_2407_10651.VariablyScaledKernel

end
