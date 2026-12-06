module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Wu, Zhiyong Chen, Meixia Tao, Yaping
   Sun, Xiaodong Xu, Wenjun Zhang, Ping Zhang, "MambaJSCC: Adaptive Deep Joint Source-Channel
   Coding with Generalized State Space Model", arXiv:2409.16592 (v1),
   https://arxiv.org/abs/2409.16592v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Optimization.Control.Controllability.ContinuousGramian
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Inhomogeneous

/-!
# Continuous-Time and Discrete-Time State Space Models

This module formalizes the continuous-time linear time-invariant (LTI) state-space ODE and the
discrete-time linear time-varying state-space model (SSM) from Wu et al., *MambaJSCC: Adaptive
Deep Joint Source-Channel Coding with Generalized State Space Model* (`arXiv:2409.16592v1`), in
standard Lean axioms:

1. **Continuous-time LTI state-space system**: coefficient bundle `LtiSsmCoeffs`, variation-of-
   constants state trajectory `ltiStateSolution`, zero-input output `ltiOutputZeroInput`,
   zero-state output `ltiOutputZeroState`, full output `ltiOutputSolution`, uniqueness on compact
   intervals (`ltiState_eq_variationOfConstants`, `ltiOutput_eq_zeroInput_add_zeroState`), and
   global differentiability and uniqueness for continuous inputs (`ltiStateSolution_hasDerivAt`,
   `ltiStateSolution_existsUnique`).
2. **Discrete-time time-varying SSM over `[CommRing R]`**: coefficient bundle
   `DiscreteSsmCoeffs`, recurrent state trajectory `ssmState`, SSM sequence operator `ssmOp` and
   its zero-state linear map `ssmZeroStateLin`, matrix transformation predicate `IsMatrixTransform`,
   cumulative transition matrix product `ssmForwardProd` / `ssmTransitionProd` with composition
   and invertibility laws, and the lower-triangular kernel matrix `ssmMatrix`.
3. **Closed-form and matrix-transformation theorems**: expansion of the hidden state in terms of
   transition products (`ssmState_eq_transitionProd_add_sum`), affine decomposition into zero-state
   matrix product plus initial-state response (`ssmOp_eq_ssmMatrix_mulVec_add_init`), zero-initial-
   state matrix transformation identity (`ssmOp_zero_eq_ssmMatrix_mulVec`,
   `isMatrixTransform_ssmMatrix`), and joint linearity (`ssmState_add`, `ssmOp_add`, `ssmOp_smul`).
4. **Non-vacuity witnesses**: explicit damped `LtiSsmCoeffs 2` and non-diagonal time-varying
   `DiscreteSsmCoeffs ℝ 3 2` witnesses verifying nonvanishing states, outputs, and kernel entries.

## Main declarations

- `Papers.arxiv_2409_16592.LtiSsmCoeffs`, `Papers.arxiv_2409_16592.ltiStateSolution`,
  `Papers.arxiv_2409_16592.ltiOutputZeroInput`,
  `Papers.arxiv_2409_16592.ltiOutputZeroState`,
  `Papers.arxiv_2409_16592.ltiOutputSolution`,
  `Papers.arxiv_2409_16592.ltiState_eq_variationOfConstants`,
  `Papers.arxiv_2409_16592.ltiOutput_eq_zeroInput_add_zeroState`,
  `Papers.arxiv_2409_16592.ltiStateSolution_hasDerivAt`,
  `Papers.arxiv_2409_16592.ltiStateSolution_existsUnique`.
- `Papers.arxiv_2409_16592.DiscreteSsmCoeffs`, `Papers.arxiv_2409_16592.ssmState`,
  `Papers.arxiv_2409_16592.ssmOp`, `Papers.arxiv_2409_16592.ssmZeroStateLin`,
  `Papers.arxiv_2409_16592.IsMatrixTransform`, `Papers.arxiv_2409_16592.ssmForwardProd`,
  `Papers.arxiv_2409_16592.ssmTransitionProd`, `Papers.arxiv_2409_16592.ssmMatrix`,
  `Papers.arxiv_2409_16592.ssmState_eq_transitionProd_add_sum`,
  `Papers.arxiv_2409_16592.ssmOp_eq_ssmMatrix_mulVec_add_init`,
  `Papers.arxiv_2409_16592.ssmOp_zero_eq_ssmMatrix_mulVec`,
  `Papers.arxiv_2409_16592.isMatrixTransform_ssmMatrix`.

## Source correspondence

From `MambaJSCC-v7.tex` (`arXiv:2409.16592v1`):
- Section II.A: `LtiSsmCoeffs`, `ltiStateSolution`, `ltiOutputSolution`,
  `ltiState_eq_variationOfConstants`, `ltiStateSolution_hasDerivAt`.
- Section II.A: `DiscreteSsmCoeffs`, `ssmState`, `ssmOp`.
- Section III.A (Definition 1, Definition 2): `ssmOp`,
  `ssmZeroStateLin`, `IsMatrixTransform`, `ssmForwardProd`, `ssmTransitionProd`, `ssmMatrix`,
  `ssmMatrix_eq_zero_of_lt`, `ssmOp_zero_eq_ssmMatrix_mulVec`, `isMatrixTransform_ssmMatrix`.
- Section III.B (initial-state expansion and continuous-time solution formulas):
  `ltiOutputZeroInput`, `ltiOutputZeroState`, `ltiOutput_eq_zeroInput_add_zeroState`,
  `ssmState_eq_transitionProd_add_sum`, `ssmOp_eq_ssmMatrix_mulVec_add_init`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2409_16592

public section

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

/-! ### Continuous-time LTI state-space ODE -/

section ContinuousLTI

/-- Coefficients of a continuous-time $N$-state LTI state-space model with state matrix
$\tilde{\mathbf{A}} \in \mathbb{R}^{N \times N}$, input vector
$\tilde{\mathbf{B}} \in \mathbb{R}^N$, and output vector
$\tilde{\mathbf{C}} \in \mathbb{R}^N$. -/
@[ext]
structure LtiSsmCoeffs (N : ℕ) where
  /-- State matrix $\tilde{\mathbf{A}} \in \mathbb{R}^{N \times N}$. -/
  A : Matrix (Fin N) (Fin N) ℝ
  /-- Input vector $\tilde{\mathbf{B}} \in \mathbb{R}^N$. -/
  B : Fin N → ℝ
  /-- Output vector $\tilde{\mathbf{C}} \in \mathbb{R}^N$. -/
  C : Fin N → ℝ

/-- Variation-of-constants state trajectory for a continuous-time LTI system starting from
$\mathbf{h}(t_0) = \mathbf{h}_0$ under scalar input $x$:
$\mathbf{h}(t) = e^{(t - t_0)\tilde{\mathbf{A}}} \mathbf{h}_0 +
\int_{t_0}^t e^{(t - \tau)\tilde{\mathbf{A}}} (x(\tau) \tilde{\mathbf{B}})\,d\tau$. -/
noncomputable def ltiStateSolution {N : ℕ} (P : LtiSsmCoeffs N) (x : ℝ → ℝ) (t₀ : ℝ)
    (h₀ : Fin N → ℝ) (t : ℝ) : Fin N → ℝ :=
  Matrix.linearVariationOfConstants P.A (fun τ ↦ x τ • P.B) t₀ h₀ t

/-- Zero-input output response of a continuous-time LTI system:
$\tilde{\mathbf{C}} \cdot (e^{(t - t_0)\tilde{\mathbf{A}}} \mathbf{h}_0)$. -/
noncomputable def ltiOutputZeroInput {N : ℕ} (P : LtiSsmCoeffs N) (t₀ : ℝ) (h₀ : Fin N → ℝ)
    (t : ℝ) : ℝ :=
  P.C ⬝ᵥ (NormedSpace.exp ((t - t₀) • P.A) *ᵥ h₀)

/-- Zero-state output response of a continuous-time LTI system:
$\int_{t_0}^t \tilde{\mathbf{C}} \cdot (e^{(t - \tau)\tilde{\mathbf{A}}}
(x(\tau) \tilde{\mathbf{B}}))\,d\tau$. -/
noncomputable def ltiOutputZeroState {N : ℕ} (P : LtiSsmCoeffs N) (x : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  ∫ τ in t₀..t, P.C ⬝ᵥ (NormedSpace.exp ((t - τ) • P.A) *ᵥ (x τ • P.B))

/-- Output trajectory $y(t) = \tilde{\mathbf{C}} \cdot \mathbf{h}(t)$ associated with
`ltiStateSolution`. -/
noncomputable def ltiOutputSolution {N : ℕ} (P : LtiSsmCoeffs N) (x : ℝ → ℝ) (t₀ : ℝ)
    (h₀ : Fin N → ℝ) (t : ℝ) : ℝ :=
  P.C ⬝ᵥ ltiStateSolution P x t₀ h₀ t

/-- Integral representation of `ltiStateSolution`. -/
theorem ltiStateSolution_def {N : ℕ} (P : LtiSsmCoeffs N) (x : ℝ → ℝ) (t₀ : ℝ) (h₀ : Fin N → ℝ)
    (t : ℝ) :
    ltiStateSolution P x t₀ h₀ t =
      NormedSpace.exp ((t - t₀) • P.A) *ᵥ h₀ +
        ∫ τ in t₀..t, NormedSpace.exp ((t - τ) • P.A) *ᵥ (x τ • P.B) :=
  Matrix.linearVariationOfConstants_def P.A (fun τ ↦ x τ • P.B) t₀ h₀ t

/-- At the initial time $t = t_0$, `ltiStateSolution` returns $\mathbf{h}_0$. -/
@[simp, grind =]
lemma ltiStateSolution_self {N : ℕ} (P : LtiSsmCoeffs N) (x : ℝ → ℝ) (t₀ : ℝ)
    (h₀ : Fin N → ℝ) :
    ltiStateSolution P x t₀ h₀ t₀ = h₀ :=
  Matrix.linearVariationOfConstants_self P.A (fun τ ↦ x τ • P.B) t₀ h₀

/-- With identically zero input $x = 0$, `ltiStateSolution` reduces to the homogeneous matrix
exponential flow $e^{(t - t_0)\tilde{\mathbf{A}}} \mathbf{h}_0$. -/
@[simp, grind =]
lemma ltiStateSolution_zero_forcing {N : ℕ} (P : LtiSsmCoeffs N) (t₀ : ℝ) (h₀ : Fin N → ℝ)
    (t : ℝ) :
    ltiStateSolution P 0 t₀ h₀ t = NormedSpace.exp ((t - t₀) • P.A) *ᵥ h₀ := by
  have hz : (fun τ : ℝ ↦ (0 : ℝ → ℝ) τ • P.B) = 0 := by
    ext τ i
    simp
  rw [ltiStateSolution, hz, Matrix.linearVariationOfConstants_zero_forcing]

/-- With zero initial state $\mathbf{h}_0 = 0$, `ltiStateSolution` reduces to the forced
variation-of-constants integral. -/
@[simp, grind =]
lemma ltiStateSolution_zero_init {N : ℕ} (P : LtiSsmCoeffs N) (x : ℝ → ℝ) (t₀ t : ℝ) :
    ltiStateSolution P x t₀ 0 t =
      ∫ τ in t₀..t, NormedSpace.exp ((t - τ) • P.A) *ᵥ (x τ • P.B) := by
  simp [ltiStateSolution_def P]

/-- Defining formula for `ltiOutputZeroInput`. -/
theorem ltiOutputZeroInput_def {N : ℕ} (P : LtiSsmCoeffs N) (t₀ : ℝ) (h₀ : Fin N → ℝ)
    (t : ℝ) :
    ltiOutputZeroInput P t₀ h₀ t = P.C ⬝ᵥ (NormedSpace.exp ((t - t₀) • P.A) *ᵥ h₀) := by rfl

/-- At the initial time $t = t_0$, `ltiOutputZeroInput` equals $\tilde{\mathbf{C}} \cdot
\mathbf{h}_0$. -/
@[simp, grind =]
lemma ltiOutputZeroInput_self {N : ℕ} (P : LtiSsmCoeffs N) (t₀ : ℝ) (h₀ : Fin N → ℝ) :
    ltiOutputZeroInput P t₀ h₀ t₀ = P.C ⬝ᵥ h₀ := by
  rw [ltiOutputZeroInput_def P]; simp

/-- With zero initial state $\mathbf{h}_0 = 0$, `ltiOutputZeroInput` vanishes identically. -/
@[simp, grind =]
lemma ltiOutputZeroInput_zero {N : ℕ} (P : LtiSsmCoeffs N) (t₀ t : ℝ) :
    ltiOutputZeroInput P t₀ 0 t = 0 := by
  rw [ltiOutputZeroInput_def P]; simp

/-- Defining integral formula for `ltiOutputZeroState`. -/
theorem ltiOutputZeroState_def {N : ℕ} (P : LtiSsmCoeffs N) (x : ℝ → ℝ) (t₀ t : ℝ) :
    ltiOutputZeroState P x t₀ t =
      ∫ τ in t₀..t, P.C ⬝ᵥ (NormedSpace.exp ((t - τ) • P.A) *ᵥ (x τ • P.B)) := by rfl

/-- At the initial time $t = t_0$, `ltiOutputZeroState` vanishes. -/
@[simp, grind =]
lemma ltiOutputZeroState_self {N : ℕ} (P : LtiSsmCoeffs N) (x : ℝ → ℝ) (t₀ : ℝ) :
    ltiOutputZeroState P x t₀ t₀ = 0 := by
  rw [ltiOutputZeroState_def P]; simp

/-- With identically zero input $x = 0$, `ltiOutputZeroState` vanishes identically. -/
@[simp, grind =]
lemma ltiOutputZeroState_zero {N : ℕ} (P : LtiSsmCoeffs N) (t₀ t : ℝ) :
    ltiOutputZeroState P 0 t₀ t = 0 := by
  rw [ltiOutputZeroState_def P]; simp

/-- Defining output projection formula for `ltiOutputSolution`. -/
theorem ltiOutputSolution_def {N : ℕ} (P : LtiSsmCoeffs N) (x : ℝ → ℝ) (t₀ : ℝ)
    (h₀ : Fin N → ℝ) (t : ℝ) :
    ltiOutputSolution P x t₀ h₀ t = P.C ⬝ᵥ ltiStateSolution P x t₀ h₀ t := by rfl

/-- At the initial time $t = t_0$, `ltiOutputSolution` equals $\tilde{\mathbf{C}} \cdot
\mathbf{h}_0$. -/
@[simp, grind =]
lemma ltiOutputSolution_self {N : ℕ} (P : LtiSsmCoeffs N) (x : ℝ → ℝ) (t₀ : ℝ)
    (h₀ : Fin N → ℝ) :
    ltiOutputSolution P x t₀ h₀ t₀ = P.C ⬝ᵥ h₀ := by
  rw [ltiOutputSolution_def P, ltiStateSolution_self P]

/-- Under zero input $x = 0$, `ltiOutputSolution` reduces to `ltiOutputZeroInput`. -/
@[simp, grind =]
lemma ltiOutputSolution_zero_forcing {N : ℕ} (P : LtiSsmCoeffs N) (t₀ : ℝ) (h₀ : Fin N → ℝ)
    (t : ℝ) :
    ltiOutputSolution P 0 t₀ h₀ t = ltiOutputZeroInput P t₀ h₀ t := by
  rw [ltiOutputSolution_def P, ltiOutputZeroInput_def P, ltiStateSolution_zero_forcing P]

/-- Under zero initial state and zero input, `ltiOutputSolution` vanishes identically. -/
theorem ltiOutputSolution_zero_init_zero_forcing {N : ℕ} (P : LtiSsmCoeffs N) (t₀ t : ℝ) :
    ltiOutputSolution P 0 t₀ 0 t = 0 := by
  rw [ltiOutputSolution_def P, ltiStateSolution_zero_forcing P]; simp

private lemma exp_smul_add_mul {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (s t : ℝ) :
    NormedSpace.exp ((s + t) • A) = NormedSpace.exp (s • A) * NormedSpace.exp (t • A) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute (s • A) (t • A) (((Commute.refl A).smul_left s).smul_right t)

private lemma exp_smul_sub_mul {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (s t : ℝ) :
    NormedSpace.exp ((s - t) • A) = NormedSpace.exp (s • A) * NormedSpace.exp ((-t) • A) := by
  rw [sub_eq_add_neg, exp_smul_add_mul]

private lemma continuous_exp_smul {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • A) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const A t).continuousAt

private lemma intervalIntegrable_smul_const {N : ℕ} (v : Fin N → ℝ) {x : ℝ → ℝ} {a b : ℝ}
    (hx : IntervalIntegrable x volume a b) :
    IntervalIntegrable (fun τ ↦ x τ • v) volume a b := by
  let L : ℝ →L[ℝ] (Fin N → ℝ) :=
    (LinearMap.toSpanSingleton ℝ (Fin N → ℝ) v).toContinuousLinearMap
  exact ⟨L.integrable_comp hx.1, L.integrable_comp hx.2⟩

private lemma intervalIntegrable_exp_sub_mulVec_smul {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (B : Fin N → ℝ) {x : ℝ → ℝ} {a b t : ℝ} (hx : IntervalIntegrable x volume a b) :
    IntervalIntegrable (fun τ ↦ NormedSpace.exp ((t - τ) • A) *ᵥ (x τ • B)) volume a b := by
  have heq : (fun τ ↦ NormedSpace.exp ((t - τ) • A) *ᵥ (x τ • B)) =
      ∑ i : Fin N, fun τ ↦ (NormedSpace.exp ((t - τ) • A) *ᵥ B) i • Pi.single i (x τ) := by
    ext τ i
    simp [Matrix.mulVec_smul, Pi.single_apply, mul_comm]
  rw [heq]
  refine IntervalIntegrable.sum Finset.univ fun i _ ↦ ?_
  have hcont : ContinuousOn (fun τ ↦ (NormedSpace.exp ((t - τ) • A) *ᵥ B) i) (Set.uIcc a b) := by
    refine Continuous.continuousOn ?_
    have hM : Continuous fun τ : ℝ ↦ NormedSpace.exp ((t - τ) • A) :=
      (continuous_exp_smul A).comp (continuous_const.sub continuous_id)
    have hvec : Continuous fun τ : ℝ ↦ NormedSpace.exp ((t - τ) • A) *ᵥ B := by
      refine continuous_pi fun k ↦ ?_
      change Continuous fun τ : ℝ ↦ ∑ j : Fin N, NormedSpace.exp ((t - τ) • A) k j * B j
      fun_prop
    exact (continuous_apply i).comp hvec
  let L : ℝ →L[ℝ] (Fin N → ℝ) :=
    (LinearMap.single ℝ (fun _ : Fin N ↦ ℝ) i).toContinuousLinearMap
  have hsingle : IntervalIntegrable (fun τ ↦ Pi.single (M := fun _ : Fin N ↦ ℝ) i (x τ))
      volume a b :=
    ⟨L.integrable_comp hx.1, L.integrable_comp hx.2⟩
  exact hsingle.continuousOn_smul hcont

private noncomputable def dotProductCLM {N : ℕ} (c : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] ℝ :=
  ({ toFun := fun v ↦ c ⬝ᵥ v
     map_add' := fun u v ↦ dotProduct_add c u v
     map_smul' := fun r v ↦ by simp [dotProduct_smul] } :
    (Fin N → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap

private noncomputable def mulVecOperatorCLM (N : ℕ) :
    Matrix (Fin N) (Fin N) ℝ →L[ℝ] ((Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) :=
  ({ toFun := fun M ↦ M.mulVecLin.toContinuousLinearMap
     map_add' := fun M₁ M₂ ↦ by ext v i; simp
     map_smul' := fun c M ↦ by ext v i; simp } :
    Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] ((Fin N → ℝ) →L[ℝ] (Fin N → ℝ))).toContinuousLinearMap

/-- Under interval integrability of the scalar input $x$ on $t_0..t$, `ltiOutputSolution` splits
into the sum of `ltiOutputZeroInput` and `ltiOutputZeroState`. -/
theorem ltiOutputSolution_eq_zeroInput_add_zeroState {N : ℕ} (P : LtiSsmCoeffs N) {x : ℝ → ℝ}
    {t₀ t : ℝ} (h₀ : Fin N → ℝ) (hx : IntervalIntegrable x volume t₀ t) :
    ltiOutputSolution P x t₀ h₀ t =
      ltiOutputZeroInput P t₀ h₀ t + ltiOutputZeroState P x t₀ t := by
  have hint : IntervalIntegrable
      (fun τ ↦ NormedSpace.exp ((t - τ) • P.A) *ᵥ (x τ • P.B)) volume t₀ t :=
    intervalIntegrable_exp_sub_mulVec_smul P.A P.B hx
  have hcomm := (dotProductCLM P.C).intervalIntegral_comp_comm hint
  change P.C ⬝ᵥ ltiStateSolution P x t₀ h₀ t = _
  rw [ltiStateSolution_def, dotProduct_add]
  congr 1
  simpa [dotProductCLM, ltiOutputZeroState] using hcomm.symm

/-- With zero initial state $\mathbf{h}_0 = 0$ and interval-integrable input $x$ on $t_0..t$,
`ltiOutputSolution` equals `ltiOutputZeroState`. -/
theorem ltiOutputSolution_zero_init {N : ℕ} (P : LtiSsmCoeffs N) {x : ℝ → ℝ} {t₀ t : ℝ}
    (hx : IntervalIntegrable x volume t₀ t) :
    ltiOutputSolution P x t₀ 0 t = ltiOutputZeroState P x t₀ t := by
  rw [ltiOutputSolution_eq_zeroInput_add_zeroState P 0 hx, ltiOutputZeroInput_zero, zero_add]

/-- Uniqueness and variation-of-constants formula for the continuous-time LTI state-space ODE:
if $t_0 \le t_1$, $\mathbf{h}$ is continuous on $[t_0, t_1]$, $x$ is interval integrable on
$t_0..t_1$, and $\mathbf{h}'(t) = \tilde{\mathbf{A}}\mathbf{h}(t) + \tilde{\mathbf{B}} x(t)$
on $(t_0, t_1)$, then $\mathbf{h}(t)$ equals `ltiStateSolution P x t₀ (h t₀) t` on
$[t_0, t_1]$. -/
theorem ltiState_eq_variationOfConstants {N : ℕ} (P : LtiSsmCoeffs N) {x : ℝ → ℝ}
    {h : ℝ → Fin N → ℝ} {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁) (hh : ContinuousOn h (Set.Icc t₀ t₁))
    (hx : IntervalIntegrable x volume t₀ t₁)
    (hderiv : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt h (P.A *ᵥ h t + x t • P.B) t) :
    ∀ t ∈ Set.Icc t₀ t₁, h t = ltiStateSolution P x t₀ (h t₀) t :=
  Matrix.eq_linearVariationOfConstants_of_hasDerivAt ht₀₁ hh
    (intervalIntegrable_smul_const P.B hx) hderiv

/-- Output decomposition into zero-input and zero-state responses for solutions of the
continuous-time LTI state-space ODE on $[t_0, t_1]$. -/
theorem ltiOutput_eq_zeroInput_add_zeroState {N : ℕ} (P : LtiSsmCoeffs N) {x : ℝ → ℝ}
    {h : ℝ → Fin N → ℝ} {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁) (hh : ContinuousOn h (Set.Icc t₀ t₁))
    (hx : IntervalIntegrable x volume t₀ t₁)
    (hderiv : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt h (P.A *ᵥ h t + x t • P.B) t) :
    ∀ t ∈ Set.Icc t₀ t₁,
      P.C ⬝ᵥ h t = ltiOutputZeroInput P t₀ (h t₀) t + ltiOutputZeroState P x t₀ t := by
  intro t ht
  have hxt : IntervalIntegrable x volume t₀ t :=
    hx.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rwa [Set.uIcc_of_le ht₀₁]))
  rw [ltiState_eq_variationOfConstants P ht₀₁ hh hx hderiv t ht]
  exact ltiOutputSolution_eq_zeroInput_add_zeroState P (h t₀) hxt

private lemma ltiStateSolution_eq_exp_mulVec_add_integral {N : ℕ} (P : LtiSsmCoeffs N)
    {x : ℝ → ℝ} (hx : Continuous x) (t₀ : ℝ) (h₀ : Fin N → ℝ) (t : ℝ) :
    ltiStateSolution P x t₀ h₀ t =
      NormedSpace.exp (t • P.A) *ᵥ
        (NormedSpace.exp ((-t₀) • P.A) *ᵥ h₀ +
          ∫ τ in t₀..t, NormedSpace.exp ((-τ) • P.A) *ᵥ (x τ • P.B)) := by
  have hneg : Continuous fun τ : ℝ ↦ NormedSpace.exp ((-τ) • P.A) :=
    (continuous_exp_smul P.A).comp continuous_neg
  have hg : IntervalIntegrable (fun τ ↦ NormedSpace.exp ((-τ) • P.A) *ᵥ (x τ • P.B))
      volume t₀ t := by
    have heq : (fun τ ↦ NormedSpace.exp ((-τ) • P.A) *ᵥ (x τ • P.B)) =
        fun τ ↦ x τ • (NormedSpace.exp ((-τ) • P.A) *ᵥ P.B) := by
      ext τ i
      simp [Matrix.mulVec_smul]
    rw [heq]
    refine Continuous.intervalIntegrable ?_ t₀ t
    refine hx.smul (continuous_pi fun i ↦ ?_)
    change Continuous fun τ : ℝ ↦ ∑ j : Fin N, NormedSpace.exp ((-τ) • P.A) i j * P.B j
    fun_prop
  have hcomm :
      (∫ τ in t₀..t, NormedSpace.exp (t • P.A) *ᵥ (NormedSpace.exp ((-τ) • P.A) *ᵥ (x τ • P.B))) =
        NormedSpace.exp (t • P.A) *ᵥ
          ∫ τ in t₀..t, NormedSpace.exp ((-τ) • P.A) *ᵥ (x τ • P.B) :=
    (NormedSpace.exp (t • P.A)).mulVecLin.toContinuousLinearMap.intervalIntegral_comp_comm hg
  rw [ltiStateSolution_def, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← exp_smul_sub_mul, ← hcomm]
  congr 1
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [Matrix.mulVec_mulVec, exp_smul_sub_mul]

/-- Global differentiability of `ltiStateSolution` for continuous scalar inputs $x$: for all
$t \in \mathbb{R}$, its derivative is $\tilde{\mathbf{A}}\mathbf{h}(t) +
\tilde{\mathbf{B}} x(t)$. -/
theorem ltiStateSolution_hasDerivAt {N : ℕ} (P : LtiSsmCoeffs N) {x : ℝ → ℝ} (hx : Continuous x)
    (t₀ : ℝ) (h₀ : Fin N → ℝ) (t : ℝ) :
    HasDerivAt (ltiStateSolution P x t₀ h₀)
      (P.A *ᵥ ltiStateSolution P x t₀ h₀ t + x t • P.B) t := by
  let g : ℝ → Fin N → ℝ := fun τ ↦ NormedSpace.exp ((-τ) • P.A) *ᵥ (x τ • P.B)
  have hg_cont : Continuous g := by
    have hneg : Continuous fun τ : ℝ ↦ NormedSpace.exp ((-τ) • P.A) :=
      (continuous_exp_smul P.A).comp continuous_neg
    have heq : g = fun τ ↦ x τ • (NormedSpace.exp ((-τ) • P.A) *ᵥ P.B) := by
      ext τ i
      simp [g, Matrix.mulVec_smul]
    rw [heq]
    refine hx.smul (continuous_pi fun i ↦ ?_)
    change Continuous fun τ : ℝ ↦ ∑ j : Fin N, NormedSpace.exp ((-τ) • P.A) i j * P.B j
    fun_prop
  let G : ℝ → Fin N → ℝ := fun s ↦ NormedSpace.exp ((-t₀) • P.A) *ᵥ h₀ + ∫ τ in t₀..s, g τ
  have hG : HasDerivAt G (g t) t := by
    have hi := intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable t₀ t)
      hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
    exact hi.const_add (NormedSpace.exp ((-t₀) • P.A) *ᵥ h₀)
  have hM : HasDerivAt (fun s : ℝ ↦ mulVecOperatorCLM N (NormedSpace.exp (s • P.A)))
      (mulVecOperatorCLM N (P.A * NormedSpace.exp (t • P.A))) t :=
    (mulVecOperatorCLM N).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' P.A t)
  have hprod : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • P.A) *ᵥ G s)
      ((P.A * NormedSpace.exp (t • P.A)) *ᵥ G t + NormedSpace.exp (t • P.A) *ᵥ g t) t := by
    simpa [mulVecOperatorCLM] using hM.clm_apply hG
  have hfun : ltiStateSolution P x t₀ h₀ = fun s : ℝ ↦ NormedSpace.exp (s • P.A) *ᵥ G s := by
    ext s i
    exact congrFun (ltiStateSolution_eq_exp_mulVec_add_integral P hx t₀ h₀ s) i
  rw [hfun]
  refine hprod.congr_deriv ?_
  have hinv : NormedSpace.exp (t • P.A) * NormedSpace.exp ((-t) • P.A) = 1 := by
    rw [← exp_smul_add_mul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  have hg_eq : NormedSpace.exp (t • P.A) *ᵥ g t = x t • P.B := by
    simp only [g, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  dsimp only
  rw [hg_eq, Matrix.mulVec_mulVec]

/-- Global existence and uniqueness for the continuous-time LTI state-space ODE with continuous
input $x$. -/
theorem ltiStateSolution_existsUnique {N : ℕ} (P : LtiSsmCoeffs N) {x : ℝ → ℝ}
    (hx : Continuous x) (t₀ : ℝ) (h₀ : Fin N → ℝ) :
    ∃! h : ℝ → Fin N → ℝ,
      h t₀ = h₀ ∧ ∀ t, HasDerivAt h (P.A *ᵥ h t + x t • P.B) t := by
  obtain ⟨u, -, hu_uniq⟩ := ContinuousLinearMap.existsUnique_hasDerivAt_add
    P.A.mulVecLin.toContinuousLinearMap (hx.smul continuous_const) h₀ t₀
  refine ⟨ltiStateSolution P x t₀ h₀,
    ⟨ltiStateSolution_self P x t₀ h₀, ltiStateSolution_hasDerivAt P hx t₀ h₀⟩, ?_⟩
  intro h hh
  have h1 := hu_uniq h ⟨hh.1, fun t ↦ by simpa using hh.2 t⟩
  have h2 := hu_uniq (ltiStateSolution P x t₀ h₀)
    ⟨ltiStateSolution_self P x t₀ h₀, fun t ↦ by
      simpa using ltiStateSolution_hasDerivAt P hx t₀ h₀ t⟩
  exact h1.trans h2.symm

end ContinuousLTI

/-! ### Discrete time-varying state-space model -/

section DiscreteSSM

variable {R : Type*} [CommRing R]

/-- Coefficients of a $T$-step discrete-time time-varying $N$-state SSM over a commutative ring
$R$, indexing the step-$t$ ($1$-indexed $t+1$) parameters $(\mathbf{A}_{t+1}, \mathbf{B}_{t+1},
\mathbf{C}_{t+1})$ by `t : Fin T`. -/
@[ext]
structure DiscreteSsmCoeffs (R : Type*) (T N : ℕ) where
  /-- Per-step state matrices $\mathbf{A}_1, \dots, \mathbf{A}_T \in R^{N \times N}$. -/
  A : Fin T → Matrix (Fin N) (Fin N) R
  /-- Per-step input vectors $\mathbf{B}_1, \dots, \mathbf{B}_T \in R^N$. -/
  B : Fin T → Fin N → R
  /-- Per-step output vectors $\mathbf{C}_1, \dots, \mathbf{C}_T \in R^N$. -/
  C : Fin T → Fin N → R

/-- Recurrent hidden-state trajectory of a discrete-time time-varying SSM starting at
$\mathbf{h}_0$ and updating via $\mathbf{h}_{t+1} = \mathbf{A}_{t+1} \mathbf{h}_t +
x_{t+1} \mathbf{B}_{t+1}$. -/
def ssmState {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (h₀ : Fin N → R) (x : Fin T → R) :
    Fin (T + 1) → (Fin N → R) :=
  Fin.induction h₀ (fun t prev ↦ P.A t *ᵥ prev + x t • P.B t)

/-- Defining recursion characterization of `ssmState`. -/
theorem ssmState_def {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (h₀ : Fin N → R) (x : Fin T → R) :
    ssmState P h₀ x = Fin.induction h₀ (fun t prev ↦ P.A t *ᵥ prev + x t • P.B t) := by rfl

/-- At step $0$, `ssmState` equals the initial hidden state $\mathbf{h}_0$. -/
@[simp, grind =]
lemma ssmState_zero {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (h₀ : Fin N → R) (x : Fin T → R) :
    ssmState P h₀ x 0 = h₀ :=
  Fin.induction_zero (motive := fun _ ↦ Fin N → R) h₀
    (fun t prev ↦ P.A t *ᵥ prev + x t • P.B t)

/-- One-step state recurrence for `ssmState`:
$\mathbf{h}_{t+1} = \mathbf{A}_{t+1} \mathbf{h}_t + x_{t+1} \mathbf{B}_{t+1}$. -/
@[simp, grind =]
lemma ssmState_succ {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (h₀ : Fin N → R) (x : Fin T → R)
    (t : Fin T) :
    ssmState P h₀ x t.succ = P.A t *ᵥ ssmState P h₀ x t.castSucc + x t • P.B t :=
  Fin.induction_succ (motive := fun _ ↦ Fin N → R) h₀
    (fun s prev ↦ P.A s *ᵥ prev + x s • P.B s) t

/-- The discrete-time SSM sequence operator mapping an input sequence $x \in R^T$ (with initial
state $\mathbf{h}_0 \in R^N$) to $y_t = \mathbf{C}_{t+1} \cdot \mathbf{h}_{t+1}$. -/
def ssmOp {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (h₀ : Fin N → R) (x : Fin T → R) :
    Fin T → R :=
  fun t ↦ P.C t ⬝ᵥ ssmState P h₀ x t.succ

/-- Defining expression for `ssmOp`. -/
theorem ssmOp_def {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (h₀ : Fin N → R) (x : Fin T → R) :
    ssmOp P h₀ x = fun t ↦ P.C t ⬝ᵥ ssmState P h₀ x t.succ := by rfl

/-- Pointwise evaluation of `ssmOp` at time index `t : Fin T`. -/
@[simp, grind =]
lemma ssmOp_apply {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (h₀ : Fin N → R) (x : Fin T → R)
    (t : Fin T) :
    ssmOp P h₀ x t = P.C t ⬝ᵥ ssmState P h₀ x t.succ := by rfl

/-- Joint additivity of `ssmState` in the initial state and input sequence. -/
theorem ssmState_add {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (h₀ h₁ : Fin N → R)
    (x y : Fin T → R) :
    ssmState P (h₀ + h₁) (x + y) = ssmState P h₀ x + ssmState P h₁ y := by
  funext k
  induction k using Fin.induction with
  | zero =>
    simp only [Pi.add_apply]
    rw [ssmState_zero P, ssmState_zero P, ssmState_zero P]
  | succ t ih =>
    simp only [Pi.add_apply, ssmState_succ, ih, Matrix.mulVec_add, add_smul]
    abel

/-- Joint scalar homogeneity of `ssmState` in the initial state and input sequence. -/
theorem ssmState_smul {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (c : R) (h₀ : Fin N → R)
    (x : Fin T → R) :
    ssmState P (c • h₀) (c • x) = c • ssmState P h₀ x := by
  funext k
  induction k using Fin.induction with
  | zero =>
    simp only [Pi.smul_apply]
    rw [ssmState_zero P, ssmState_zero P]
  | succ t ih =>
    simp only [Pi.smul_apply, ssmState_succ, ih, Matrix.mulVec_smul, smul_add, smul_eq_mul,
      smul_smul]

/-- Joint additivity of `ssmOp` in the initial state and input sequence. -/
theorem ssmOp_add {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (h₀ h₁ : Fin N → R)
    (x y : Fin T → R) :
    ssmOp P (h₀ + h₁) (x + y) = ssmOp P h₀ x + ssmOp P h₁ y := by
  ext t
  simp only [ssmOp_apply P, Pi.add_apply, ssmState_add P, dotProduct_add]

/-- Joint scalar homogeneity of `ssmOp` in the initial state and input sequence. -/
theorem ssmOp_smul {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (c : R) (h₀ : Fin N → R)
    (x : Fin T → R) :
    ssmOp P (c • h₀) (c • x) = c • ssmOp P h₀ x := by
  ext t
  simp only [ssmOp_apply P, Pi.smul_apply, ssmState_smul P, dotProduct_smul]

/-- Zero-initial-state SSM sequence operator bundled as an $R$-linear map. -/
def ssmZeroStateLin {T N : ℕ} (P : DiscreteSsmCoeffs R T N) :
    (Fin T → R) →ₗ[R] (Fin T → R) where
  toFun := ssmOp P 0
  map_add' x y := by simpa using ssmOp_add P 0 0 x y
  map_smul' c x := by simpa using ssmOp_smul P c 0 x

/-- Underlying function characterization of `ssmZeroStateLin`. -/
theorem ssmZeroStateLin_def {T N : ℕ} (P : DiscreteSsmCoeffs R T N) :
    (ssmZeroStateLin P : (Fin T → R) → (Fin T → R)) = ssmOp P 0 := by rfl

/-- Pointwise evaluation of `ssmZeroStateLin`. -/
@[simp, grind =]
lemma ssmZeroStateLin_apply {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (x : Fin T → R) :
    ssmZeroStateLin P x = ssmOp P 0 x := by rfl

/-- Matrix-transformation predicate for a sequence map $f : R^T \to R^T$: $f$ is represented by
matrix multiplication $\mathbf{x} \mapsto M \mathbf{x}$. -/
@[expose] def IsMatrixTransform {T : ℕ} (M : Matrix (Fin T) (Fin T) R)
    (f : (Fin T → R) → (Fin T → R)) : Prop :=
  ∀ x, f x = M *ᵥ x

/-- Defining characterization of `IsMatrixTransform`. -/
theorem isMatrixTransform_def {T : ℕ} (M : Matrix (Fin T) (Fin T) R)
    (f : (Fin T → R) → (Fin T → R)) :
    IsMatrixTransform M f = ∀ x, f x = M *ᵥ x := by rfl

/-- Equivalence characterization of `IsMatrixTransform`. -/
@[simp]
lemma isMatrixTransform_iff {T : ℕ} (M : Matrix (Fin T) (Fin T) R)
    (f : (Fin T → R) → (Fin T → R)) :
    IsMatrixTransform M f ↔ ∀ x, f x = M *ᵥ x := Iff.rfl

/-- Forward cumulative matrix product over `d` steps starting at $0$-based index `j`, multiplying
on the left by $\mathbf{A}_{j+d+1}$ (totalized to $1$ if $j + d \ge T$). -/
@[expose] def ssmForwardProd {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (j : ℕ) :
    ℕ → Matrix (Fin N) (Fin N) R
  | 0 => 1
  | d + 1 => (if h : j + d < T then P.A ⟨j + d, h⟩ else 1) * ssmForwardProd P j d

/-- Zero-step `ssmForwardProd` is the identity matrix. -/
@[simp, grind =]
lemma ssmForwardProd_zero {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (j : ℕ) :
    ssmForwardProd P j 0 = 1 := rfl

/-- One-step recursion for `ssmForwardProd`. -/
@[simp, grind =]
lemma ssmForwardProd_succ {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (j d : ℕ) :
    ssmForwardProd P j (d + 1) =
      (if h : j + d < T then P.A ⟨j + d, h⟩ else 1) * ssmForwardProd P j d := rfl

private lemma ssmForwardProd_add {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (j d₁ d₂ : ℕ) :
    ssmForwardProd P j (d₁ + d₂) =
      ssmForwardProd P (j + d₁) d₂ * ssmForwardProd P j d₁ := by
  induction d₂ with
  | zero => simp
  | succ d₂ ih =>
    rw [← Nat.add_assoc, ssmForwardProd_succ, ssmForwardProd_succ, ih, Nat.add_assoc,
      Matrix.mul_assoc]

/-- Transition matrix product $\mathbf{A}^\times_{i:j}$: $0$ when $i < j$, $I$ when $i = j$, and
$\mathbf{A}_i \mathbf{A}_{i-1} \cdots \mathbf{A}_{j+1}$ when $j < i$. -/
def ssmTransitionProd {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (i j : ℕ) :
    Matrix (Fin N) (Fin N) R :=
  if j ≤ i then ssmForwardProd P j (i - j) else 0

/-- Defining piecewise formula for `ssmTransitionProd`. -/
theorem ssmTransitionProd_def {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (i j : ℕ) :
    ssmTransitionProd P i j = if j ≤ i then ssmForwardProd P j (i - j) else 0 := by rfl

/-- When $i < j$, `ssmTransitionProd P i j` vanishes. -/
@[simp, grind =]
lemma ssmTransitionProd_lt {T N : ℕ} (P : DiscreteSsmCoeffs R T N) {i j : ℕ} (hij : i < j) :
    ssmTransitionProd P i j = 0 := by
  rw [ssmTransitionProd_def P]; simp [Nat.not_le_of_lt hij]

/-- On the diagonal $i = j$, `ssmTransitionProd P i i` is the identity matrix. -/
@[simp, grind =]
lemma ssmTransitionProd_self {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (i : ℕ) :
    ssmTransitionProd P i i = 1 := by
  rw [ssmTransitionProd_def P]; simp

/-- Left-step recurrence for `ssmTransitionProd`: for $j \le i < T$,
$\mathbf{A}^\times_{(i+1):j} = \mathbf{A}_{i+1} \mathbf{A}^\times_{i:j}$. -/
theorem ssmTransitionProd_succ_left {T N : ℕ} (P : DiscreteSsmCoeffs R T N) {i j : ℕ}
    (hji : j ≤ i) (hiT : i < T) :
    ssmTransitionProd P (i + 1) j = P.A ⟨i, hiT⟩ * ssmTransitionProd P i j := by
  have hle : j ≤ i + 1 := Nat.le_succ_of_le hji
  have hsub : i + 1 - j = (i - j) + 1 := Nat.sub_add_comm hji
  have hadd : j + (i - j) = i := Nat.add_sub_of_le hji
  simp only [ssmTransitionProd, hle, hji, ↓reduceIte, hsub, ssmForwardProd_succ P]
  congr 1
  simp only [hadd, hiT, ↓reduceDIte]

/-- Composition law for `ssmTransitionProd`: for $k \le j \le i$,
$\mathbf{A}^\times_{i:j} \mathbf{A}^\times_{j:k} = \mathbf{A}^\times_{i:k}$. -/
theorem ssmTransitionProd_mul {T N : ℕ} (P : DiscreteSsmCoeffs R T N) {i j k : ℕ}
    (hkj : k ≤ j) (hji : j ≤ i) :
    ssmTransitionProd P i j * ssmTransitionProd P j k = ssmTransitionProd P i k := by
  have hki : k ≤ i := hkj.trans hji
  have hsub : i - k = (j - k) + (i - j) := by omega
  have hadd : k + (j - k) = j := Nat.add_sub_of_le hkj
  simp only [ssmTransitionProd, hji, hkj, hki, ↓reduceIte, hsub, ssmForwardProd_add P, hadd]

/-- Right-step recurrence for `ssmTransitionProd`: for $j < i \le T$,
$\mathbf{A}^\times_{i:j} = \mathbf{A}^\times_{i:(j+1)} \mathbf{A}_{j+1}$. -/
theorem ssmTransitionProd_succ_right {T N : ℕ} (P : DiscreteSsmCoeffs R T N) {i j : ℕ}
    (hji : j < i) (hiT : i ≤ T) :
    ssmTransitionProd P i j = ssmTransitionProd P i (j + 1) * P.A ⟨j, lt_of_lt_of_le hji hiT⟩ := by
  have hjT : j < T := lt_of_lt_of_le hji hiT
  have hstep : ssmTransitionProd P (j + 1) j = P.A ⟨j, hjT⟩ := by
    simpa using ssmTransitionProd_succ_left P (le_refl j) hjT
  rw [← hstep, ssmTransitionProd_mul P (Nat.le_succ j) hji]

/-- If every step matrix $\mathbf{A}_k$ is invertible (`IsUnit`), then every transition product
`ssmTransitionProd P i j` with $j \le i$ is invertible. -/
theorem isUnit_ssmTransitionProd {T N : ℕ} (P : DiscreteSsmCoeffs R T N)
    (hA : ∀ k, IsUnit (P.A k)) {i j : ℕ} (hji : j ≤ i) :
    IsUnit (ssmTransitionProd P i j) := by
  simp only [ssmTransitionProd, hji, ↓reduceIte]
  induction (i - j) with
  | zero => simp [isUnit_one]
  | succ d ih =>
    rw [ssmForwardProd_succ]
    refine IsUnit.mul ?_ ih
    split_ifs with h
    · exact hA ⟨j + d, h⟩
    · exact isUnit_one

/-- Lower-triangular kernel matrix $\mathbf{M}$ of the zero-state discrete SSM operator, with
entries $M_{i,j} = \mathbf{C}_{i+1} \cdot (\mathbf{A}^\times_{(i+1):(j+1)} \mathbf{B}_{j+1})$. -/
def ssmMatrix {T N : ℕ} (P : DiscreteSsmCoeffs R T N) : Matrix (Fin T) (Fin T) R :=
  Matrix.of fun i j ↦ P.C i ⬝ᵥ (ssmTransitionProd P (i.1 + 1) (j.1 + 1) *ᵥ P.B j)

/-- Entrywise formula for `ssmMatrix`. -/
@[simp, grind =]
lemma ssmMatrix_apply {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (i j : Fin T) :
    ssmMatrix P i j = P.C i ⬝ᵥ (ssmTransitionProd P (i.1 + 1) (j.1 + 1) *ᵥ P.B j) := by rfl

/-- `ssmMatrix P` is lower triangular: strictly upper entries $i < j$ vanish. -/
theorem ssmMatrix_eq_zero_of_lt {T N : ℕ} (P : DiscreteSsmCoeffs R T N) {i j : Fin T}
    (hij : i < j) :
    ssmMatrix P i j = 0 := by
  have hlt : i.1 + 1 < j.1 + 1 := Nat.succ_lt_succ hij
  simp [ssmTransitionProd_lt P hlt]

/-- Diagonal entries of `ssmMatrix P` equal $\mathbf{C}_{i+1} \cdot \mathbf{B}_{i+1}$. -/
theorem ssmMatrix_diag {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (i : Fin T) :
    ssmMatrix P i i = P.C i ⬝ᵥ P.B i := by
  rw [ssmMatrix_apply P]; simp

/-- Closed-form transition-product expansion of the discrete SSM hidden state $\mathbf{h}_k$:
$\mathbf{h}_k = \mathbf{A}^\times_{k:0}\mathbf{h}_0 +
\sum_{s < k} \mathbf{A}^\times_{k:(s+1)} (x_{s+1} \mathbf{B}_{s+1})$. -/
theorem ssmState_eq_transitionProd_add_sum {T N : ℕ} (P : DiscreteSsmCoeffs R T N)
    (h₀ : Fin N → R) (x : Fin T → R) (k : Fin (T + 1)) :
    ssmState P h₀ x k =
      ssmTransitionProd P k.1 0 *ᵥ h₀ +
        ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 < k.1),
          ssmTransitionProd P k.1 (s.1 + 1) *ᵥ (x s • P.B s) := by
  induction k using Fin.induction with
  | zero => simp
  | succ t ih =>
    have hsplit : Finset.univ.filter (fun s : Fin T ↦ s.1 < t.succ.1) =
        insert t (Finset.univ.filter (fun s : Fin T ↦ s.1 < t.castSucc.1)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff, le_iff_lt_or_eq]
      constructor
      · intro h
        rcases h with hlt | heq
        · exact Or.inr hlt
        · exact Or.inl (Fin.ext heq)
      · intro h
        rcases h with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl hlt
    have ht_not_mem : t ∉ Finset.univ.filter (fun s : Fin T ↦ s.1 < t.castSucc.1) := by
      simp
    have hinit : P.A t *ᵥ (ssmTransitionProd P t.castSucc.1 0 *ᵥ h₀) =
        ssmTransitionProd P t.succ.1 0 *ᵥ h₀ := by
      rw [Matrix.mulVec_mulVec, Fin.val_succ, Fin.val_castSucc,
        ssmTransitionProd_succ_left P (Nat.zero_le t.1) t.2]
    have hsum :
        P.A t *ᵥ (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 < t.castSucc.1),
            ssmTransitionProd P t.castSucc.1 (s.1 + 1) *ᵥ (x s • P.B s)) =
          ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 < t.castSucc.1),
            ssmTransitionProd P t.succ.1 (s.1 + 1) *ᵥ (x s • P.B s) := by
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hslt : s.1 < t.1 := by simpa using (Finset.mem_filter.mp hs).2
      rw [Matrix.mulVec_mulVec, Fin.val_succ, Fin.val_castSucc,
        ssmTransitionProd_succ_left P hslt t.2]
    rw [ssmState_succ, ih, Matrix.mulVec_add, hinit, hsum, hsplit,
      Finset.sum_insert ht_not_mem, Fin.val_succ, ssmTransitionProd_self, Matrix.one_mulVec]
    abel

/-- Affine matrix-transformation decomposition of the discrete SSM operator with general initial
state $\mathbf{h}_0$:
$(\mathrm{SSM}(\mathbf{A}, \mathbf{B}, \mathbf{C})(\mathbf{x}))_t =
(\mathbf{M} \mathbf{x})_t + \mathbf{C}_{t+1} \cdot (\mathbf{A}^\times_{(t+1):0}
\mathbf{h}_0)$. -/
theorem ssmOp_eq_ssmMatrix_mulVec_add_init {T N : ℕ} (P : DiscreteSsmCoeffs R T N)
    (h₀ : Fin N → R) (x : Fin T → R) (t : Fin T) :
    ssmOp P h₀ x t =
      (ssmMatrix P *ᵥ x) t + P.C t ⬝ᵥ (ssmTransitionProd P (t.1 + 1) 0 *ᵥ h₀) := by
  rw [ssmOp_apply, ssmState_eq_transitionProd_add_sum, dotProduct_add, Fin.val_succ, add_comm]
  congr 1
  rw [dotProduct_sum]
  have hfilter :
      ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 < t.1 + 1),
          P.C t ⬝ᵥ (ssmTransitionProd P (t.1 + 1) (s.1 + 1) *ᵥ (x s • P.B s)) =
        ∑ s : Fin T, ssmMatrix P t s * x s := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin T ↦ s.1 < t.1 + 1)]
    have hzero :
        ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ ¬ s.1 < t.1 + 1),
            ssmMatrix P t s * x s = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hgt : t < s := Nat.lt_of_succ_le (not_lt.mp (Finset.mem_filter.mp hs).2)
      rw [ssmMatrix_eq_zero_of_lt P hgt, zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm, ssmMatrix_apply]
  simpa [Matrix.mulVec, dotProduct] using hfilter

/-- Under zero initial state $\mathbf{h}_0 = 0$, the discrete SSM operator equals multiplication by
the lower-triangular matrix `ssmMatrix P`. -/
theorem ssmOp_zero_eq_ssmMatrix_mulVec {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (x : Fin T → R) :
    ssmOp P 0 x = ssmMatrix P *ᵥ x := by
  ext t
  rw [ssmOp_eq_ssmMatrix_mulVec_add_init P]
  simp

/-- The zero-initial-state discrete SSM operator is a matrix transformation represented by
`ssmMatrix P`. -/
theorem isMatrixTransform_ssmMatrix {T N : ℕ} (P : DiscreteSsmCoeffs R T N) :
    IsMatrixTransform (ssmMatrix P) (ssmOp P 0) :=
  ssmOp_zero_eq_ssmMatrix_mulVec P

end DiscreteSSM

/-! ### Non-vacuity witnesses -/

section NonVacuity

private noncomputable def dampedLtiWitness : LtiSsmCoeffs 2 where
  A := Matrix.diagonal ![-1, -2]
  B := ![1, 1]
  C := ![1, 2]

private lemma ltiOutputZeroInput_dampedLtiWitness_pos :
    0 < ltiOutputZeroInput dampedLtiWitness 0 ![1, 1] 1 := by
  rw [ltiOutputZeroInput_def, sub_zero, one_smul]
  have hsmul : dampedLtiWitness.A = Matrix.diagonal ![-1, -2] := rfl
  rw [hsmul, Matrix.exp_diagonal]
  have hval : dampedLtiWitness.C ⬝ᵥ
      (Matrix.diagonal (NormedSpace.exp ![-1, -2]) *ᵥ ![1, 1]) =
      Real.exp (-1) + 2 * Real.exp (-2) := by
    simp [dampedLtiWitness, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two,
      ← Real.exp_eq_exp_ℝ]
  rw [hval]
  positivity

private lemma ltiOutputZeroState_dampedLtiWitness_pos :
    0 < ltiOutputZeroState dampedLtiWitness (fun _ ↦ 1) 0 1 := by
  rw [ltiOutputZeroState_def]
  have heq : (fun τ : ℝ ↦ dampedLtiWitness.C ⬝ᵥ
        (NormedSpace.exp ((1 - τ) • dampedLtiWitness.A) *ᵥ ((1 : ℝ) • dampedLtiWitness.B))) =
      fun τ : ℝ ↦ Real.exp (-(1 - τ)) + 2 * Real.exp (-2 * (1 - τ)) := by
    ext τ
    have hsmul : (1 - τ) • dampedLtiWitness.A = Matrix.diagonal ![-(1 - τ), -2 * (1 - τ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [dampedLtiWitness]; ring
    rw [hsmul, Matrix.exp_diagonal]
    simp [dampedLtiWitness, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two,
      ← Real.exp_eq_exp_ℝ]
  rw [heq]
  refine intervalIntegral.integral_pos zero_lt_one ?_ ?_ ⟨0, ⟨le_rfl, zero_le_one⟩, by positivity⟩
  · exact Continuous.continuousOn (by fun_prop)
  · intro τ _
    positivity

/-- Non-vacuity witness for the continuous-time LTI state-space model: an exponentially damped
two-state system with nonzero forcing and initial state has strictly nonvanishing state,
zero-input output, zero-state output, and total output at $t = 1$. -/
theorem exists_nontrivial_ltiSsm_witness :
    ∃ (P : LtiSsmCoeffs 2) (h₀ : Fin 2 → ℝ) (x : ℝ → ℝ),
      P.A ≠ 0 ∧ P.B ≠ 0 ∧ P.C ≠ 0 ∧ h₀ ≠ 0 ∧ x ≠ 0 ∧
        (∀ t, HasDerivAt (ltiStateSolution P x 0 h₀)
          (P.A *ᵥ ltiStateSolution P x 0 h₀ t + x t • P.B) t) ∧
        ltiStateSolution P x 0 h₀ 1 0 ≠ 0 ∧
        ltiOutputZeroInput P 0 h₀ 1 ≠ 0 ∧
        ltiOutputZeroState P x 0 1 ≠ 0 ∧
        ltiOutputSolution P x 0 h₀ 1 ≠ 0 := by
  refine ⟨dampedLtiWitness, ![1, 1], fun _ ↦ 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [dampedLtiWitness] at h00
  · intro h
    have h0 := congrFun h 0
    simp [dampedLtiWitness] at h0
  · intro h
    have h0 := congrFun h 0
    simp [dampedLtiWitness] at h0
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · exact ltiStateSolution_hasDerivAt dampedLtiWitness continuous_const 0 ![1, 1]
  · have hexp_eval : ∀ s : ℝ, NormedSpace.exp (s • dampedLtiWitness.A) =
        Matrix.diagonal ![Real.exp (-s), Real.exp (-2 * s)] := by
      intro s
      have hsmul : s • dampedLtiWitness.A = Matrix.diagonal ![-s, -2 * s] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [dampedLtiWitness]; ring
      rw [hsmul, Matrix.exp_diagonal]
      congr 1
      ext i
      fin_cases i <;> simp [← Real.exp_eq_exp_ℝ]
    have hst : ltiStateSolution dampedLtiWitness (fun _ ↦ 1) 0 ![1, 1] 1 0 = 1 := by
      have hstate_int : IntervalIntegrable
          (fun τ : ℝ ↦ NormedSpace.exp ((1 - τ) • dampedLtiWitness.A) *ᵥ
            ((1 : ℝ) • dampedLtiWitness.B)) volume 0 1 := by
        refine intervalIntegrable_exp_sub_mulVec_smul dampedLtiWitness.A dampedLtiWitness.B ?_
        exact continuous_const.intervalIntegrable 0 1
      have hproj : (∫ τ in (0 : ℝ)..1, NormedSpace.exp ((1 - τ) • dampedLtiWitness.A) *ᵥ
          ((1 : ℝ) • dampedLtiWitness.B)) 0 =
          ∫ τ in (0 : ℝ)..1, (NormedSpace.exp ((1 - τ) • dampedLtiWitness.A) *ᵥ
            ((1 : ℝ) • dampedLtiWitness.B)) 0 := by
        let e0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 0
        exact (e0.intervalIntegral_comp_comm hstate_int).symm
      have h0 : NormedSpace.exp ((1 - (0 : ℝ)) • dampedLtiWitness.A) =
          Matrix.diagonal ![Real.exp (-1), Real.exp (-2 * 1)] := by
        simpa using hexp_eval 1
      rw [ltiStateSolution_def, h0, Pi.add_apply, hproj]
      have hfun : (fun τ : ℝ ↦ (NormedSpace.exp ((1 - τ) • dampedLtiWitness.A) *ᵥ
            ((1 : ℝ) • dampedLtiWitness.B)) 0) = fun τ : ℝ ↦ Real.exp (-(1 - τ)) := by
        ext τ
        rw [hexp_eval]
        simp [dampedLtiWitness, Matrix.mulVec_diagonal]
      have hftc : ∫ τ in (0 : ℝ)..1, Real.exp (-(1 - τ)) = 1 - Real.exp (-1) := by
        have hd : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun r : ℝ ↦ Real.exp (r - 1)) (Real.exp (-(1 - τ))) τ := by
          intro τ _
          have h := (Real.hasDerivAt_exp (τ - 1)).comp τ ((hasDerivAt_id τ).sub_const 1)
          simpa [Function.comp_def, neg_sub] using h
        have hcint : IntervalIntegrable (fun τ : ℝ ↦ Real.exp (-(1 - τ))) volume 0 1 := by
          refine Continuous.intervalIntegrable ?_ 0 1
          exact Real.continuous_exp.comp (continuous_neg.comp (continuous_const.sub continuous_id))
        simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcint
      rw [hfun, hftc]
      simp [Matrix.mulVec_diagonal]
    rw [hst]
    norm_num
  · exact ltiOutputZeroInput_dampedLtiWitness_pos.ne'
  · exact ltiOutputZeroState_dampedLtiWitness_pos.ne'
  · have hxint : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    rw [ltiOutputSolution_eq_zeroInput_add_zeroState dampedLtiWitness ![1, 1] hxint]
    linarith [ltiOutputZeroInput_dampedLtiWitness_pos, ltiOutputZeroState_dampedLtiWitness_pos]

private def discreteSsmWitness : DiscreteSsmCoeffs ℝ 3 2 where
  A := ![!![1, 1; 0, 1], !![2, 0; 1, 1], !![1, 2; 1, 3]]
  B := ![![1, 0], ![0, 1], ![1, 1]]
  C := ![![1, 1], ![1, 2], ![2, 1]]

/-- Non-vacuity witness for the discrete-time time-varying SSM over $\mathbb{R}$ ($T = 3$,
$N = 2$): exhibits non-diagonal time-varying coefficients, nonzero initial state and input,
nonvanishing states, nonvanishing lower-triangular entries of `ssmMatrix`, and exact agreement with
the closed-form affine decomposition. -/
theorem exists_nontrivial_discreteSsm_witness :
    ∃ (P : DiscreteSsmCoeffs ℝ 3 2) (h₀ : Fin 2 → ℝ) (x : Fin 3 → ℝ),
      P.A 0 ≠ P.A 1 ∧ P.B ≠ 0 ∧ P.C ≠ 0 ∧ h₀ ≠ 0 ∧ x ≠ 0 ∧
        ssmState P h₀ x 3 = ![21, 27] ∧
        ssmMatrix P 2 0 = 13 ∧
        ssmMatrix P 0 2 = 0 ∧
        ssmOp P h₀ x = ![4, 18, 69] ∧
        ssmOp P 0 x = ![1, 8, 36] := by
  have hs1 : ssmState discreteSsmWitness ![1, 1] ![1, 2, 3] (0 : Fin 3).succ = ![3, 1] := by
    rw [ssmState_succ, show (0 : Fin 3).castSucc = 0 from rfl, ssmState_zero]
    ext i
    fin_cases i <;>
      norm_num [discreteSsmWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hs2 : ssmState discreteSsmWitness ![1, 1] ![1, 2, 3] (1 : Fin 3).succ = ![6, 6] := by
    rw [ssmState_succ, show (1 : Fin 3).castSucc = (0 : Fin 3).succ from rfl, hs1]
    ext i
    fin_cases i <;>
      norm_num [discreteSsmWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hs3 : ssmState discreteSsmWitness ![1, 1] ![1, 2, 3] (2 : Fin 3).succ = ![21, 27] := by
    rw [ssmState_succ, show (2 : Fin 3).castSucc = (1 : Fin 3).succ from rfl, hs2]
    ext i
    fin_cases i <;>
      norm_num [discreteSsmWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hz1 : ssmState discreteSsmWitness 0 ![1, 2, 3] (0 : Fin 3).succ = ![1, 0] := by
    rw [ssmState_succ, show (0 : Fin 3).castSucc = 0 from rfl, ssmState_zero]
    ext i
    fin_cases i <;>
      norm_num [discreteSsmWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hz2 : ssmState discreteSsmWitness 0 ![1, 2, 3] (1 : Fin 3).succ = ![2, 3] := by
    rw [ssmState_succ, show (1 : Fin 3).castSucc = (0 : Fin 3).succ from rfl, hz1]
    ext i
    fin_cases i <;>
      norm_num [discreteSsmWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hz3 : ssmState discreteSsmWitness 0 ![1, 2, 3] (2 : Fin 3).succ = ![11, 14] := by
    rw [ssmState_succ, show (2 : Fin 3).castSucc = (1 : Fin 3).succ from rfl, hz2]
    ext i
    fin_cases i <;>
      norm_num [discreteSsmWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨discreteSsmWitness, ![1, 1], ![1, 2, 3], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    norm_num [discreteSsmWitness] at h00
  · intro h
    have h0 := congrFun (congrFun h 0) 0
    norm_num [discreteSsmWitness] at h0
  · intro h
    have h0 := congrFun (congrFun h 0) 0
    norm_num [discreteSsmWitness] at h0
  · intro h
    have h0 := congrFun h 0
    norm_num at h0
  · intro h
    have h0 := congrFun h 0
    norm_num at h0
  · exact hs3
  · rw [ssmMatrix_apply, ssmTransitionProd_def]
    simp only [Fin.val_two, Fin.val_zero, Nat.reduceAdd, Nat.reduceLeDiff, ↓reduceIte,
      Nat.reduceSub, ssmForwardProd_succ, ssmForwardProd_zero, Nat.add_zero, Nat.lt_add_one,
      ↓reduceDIte, Nat.reduceLT]
    norm_num [discreteSsmWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
  · exact ssmMatrix_eq_zero_of_lt discreteSsmWitness (by decide)
  · ext t
    fin_cases t
    · rw [ssmOp_apply, show (Fin.mk 0 (by decide) : Fin 3).succ = (0 : Fin 3).succ from rfl, hs1]
      norm_num [discreteSsmWitness, dotProduct, Fin.sum_univ_two]
    · rw [ssmOp_apply, show (Fin.mk 1 (by decide) : Fin 3).succ = (1 : Fin 3).succ from rfl, hs2]
      norm_num [discreteSsmWitness, dotProduct, Fin.sum_univ_two]
    · rw [ssmOp_apply, show (Fin.mk 2 (by decide) : Fin 3).succ = (2 : Fin 3).succ from rfl, hs3]
      norm_num [discreteSsmWitness, dotProduct, Fin.sum_univ_two]
  · ext t
    fin_cases t
    · rw [ssmOp_apply, show (Fin.mk 0 (by decide) : Fin 3).succ = (0 : Fin 3).succ from rfl, hz1]
      norm_num [discreteSsmWitness, dotProduct, Fin.sum_univ_two]
    · rw [ssmOp_apply, show (Fin.mk 1 (by decide) : Fin 3).succ = (1 : Fin 3).succ from rfl, hz2]
      norm_num [discreteSsmWitness, dotProduct, Fin.sum_univ_two]
    · rw [ssmOp_apply, show (Fin.mk 2 (by decide) : Fin 3).succ = (2 : Fin 3).succ from rfl, hz3]
      norm_num [discreteSsmWitness, dotProduct, Fin.sum_univ_two]

end NonVacuity

end

end Papers.arxiv_2409_16592
