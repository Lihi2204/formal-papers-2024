module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Dong, Xin Mao, Can Chen,
   "Controllability and Observability of Temporal Hypergraphs", arXiv:2408.12085 (v1),
   https://arxiv.org/abs/2408.12085. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12085.Preliminaries
public import PaperLib.Optimization.FeedbackLinearization.NormalForm
public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Observability of Temporal Hypergraphs: Lie Derivatives, Rank Criteria & Sensor Nodes

This module formalizes Section IV of *Controllability and Observability of Temporal Hypergraphs*
by Anqi Dong, Xin Mao, and Can Chen (`arXiv:2408.12085v1`) in Lean with standard axioms.

It develops scalar and covector Lie derivatives along vector fields on $\mathbb{R}^n$, proves the
differential commutation identity $\mathcal{L}_{\mathbf{f}} Dh = D\mathcal{L}_{\mathbf{f}} h$ for
$C^2$ scalar fields, introduces the extended time-varying Lie derivative
$\tilde{\mathcal{L}}_{\mathbf{f}}$ and its trajectory chain rule, and formalizes both the paper's
literal displayed observability recurrence and the repaired covector Lie-derivative observability
matrix $\mathbf{O}(\mathbf{x}, t)$, together with the homogeneous ($k$-uniform) and linear ($k = 2$)
specializations, trajectory jet differentiability and local/global weak observability criteria, a
2-node 2-uniform graph counterexample to the literal recurrence, and the minimum number of sensor
nodes (MNSN).

## Main declarations

- **Section IV — Lie derivatives and differential commutation**:
  `scalarLieDeriv`, `scalarLieDeriv_eq_fderiv`, `scalarLieDeriv_eq_dotProduct`,
  `scalarLieDeriv_add_field`, `scalarLieDeriv_smul_field`, `scalarLieDeriv_add`,
  `scalarLieDeriv_smul`, `scalarLieDeriv_mul`, `covectorLieDeriv`,
  `covectorLieDeriv_fderiv_eq_fderiv_scalarLieDeriv`, `extScalarLieDeriv`, `extVecLieDeriv`,
  `extVecLieDeriv_eq_deriv_add_fderiv`, `hasDerivAt_comp_extScalarLieDeriv`,
  `hasDerivAt_comp_extVecLieDeriv`.
- **Section IV — Nonlinear, homogeneous, and linear observability matrices**:
  `stateJacobianMatrix`, `stateJacobianMatrix_mulVec_apply`, `stateJacobianMatrix_mulVec`,
  `stateJacobianMatrix_mulVec_map`, `stateJacobianMatrix_temporalOutput`,
  `paperObsStep`, `paperObsBlock`, `paperObservabilityMatrix`, `paperObsBlock_zero`,
  `paperObsBlock_one`, `paperObsBlock_const_succ`,
  `obsOutputLieDeriv`, `lieObsBlock`, `lieObservabilityMatrix`, `covectorObsStep`,
  `lieObsBlock_zero`, `obsOutputLieDeriv_one`, `IsSymmetricTemporalFamily.lieObsBlock_one`,
  `IsSymmetricTemporalFamily.lieObsBlock_one_eq_covectorObsStep`,
  `homoObsOutputLieDeriv`, `homoLieObsBlock`, `homoLieObservabilityMatrix`,
  `lieObservabilityMatrix_eq_homoLieObservabilityMatrix`,
  `linearObsBlock`, `linearObservabilityMatrix`, `obsOutputLieDeriv_two_eq_linearObsBlock_mulVec`,
  `lieObsBlock_two_eq_linearObsBlock`, `lieObservabilityMatrix_two_eq_linearObservabilityMatrix`,
  `linearObsBlock_const`, `linearObservabilityMatrix_const_eq_observabilityMatrix`,
  `linearObservabilityMatrix_const_rank_eq_iff_isObservable`.
- **Section IV — Output jet map, weak observability criteria, and counterexample**:
  `obsOutputJet`, `fderiv_obsOutputJet_apply`, `IsOutputTrajectoryOn.hasDerivAt_temporalOutput`,
  `AreOutputsIndistinguishableOn.obsOutputLieDeriv_zero_eq`,
  `AreOutputsIndistinguishableOn.obsOutputLieDeriv_one_eq`,
  `isLocallyWeaklyObservableAt_of_injOn_obsOutputLieDeriv_zero_one`,
  `isWeaklyObservable_of_injective_obsOutputLieDeriv_zero_one`,
  `isWeaklyObservable_of_lieObservabilityMatrix_rank_eq_two`,
  `errataObsMat`, `errataObsA₂`, `errataObsA`, `errataObsL₀`, `errataObsL`,
  `errataObsA₂_eq_edgeWeightedTensor`, `isSymmetricTemporalFamily_errataObsA`,
  `isWeaklyObservable_errataObs`, `lieObservabilityMatrix_errataObs_rank`,
  `paperObservabilityMatrix_errataObs_rank`.
- **Section IV — Sensor nodes and minimum number of sensor nodes (MNSN)**:
  `sensorFullMatrix`, `sensorObservabilityRank`, `sensorDeltaRank`, `IsFullRankSensorSet`,
  `minSensorNodeCount`, `sensorObservabilityRank_le_n`, `sensorObservabilityRank_univ`,
  `isFullRankSensorSet_univ`, `minSensorNodeCount_le_n`.

## Source correspondence

- **Section IV (Lie Derivatives)**:
  - Definition 6 (`manuscript.tex`, lines 356–366, eq. (9)): `scalarLieDeriv`,
    `scalarLieDeriv_eq_fderiv`, `scalarLieDeriv_eq_dotProduct`, `covectorLieDeriv`,
    `covectorLieDeriv_fderiv_eq_fderiv_scalarLieDeriv`.
  - Extended time-varying Lie derivative $\tilde{\mathcal{L}}_{\mathbf{f}}$ (`manuscript.tex`,
    lines 388–392): `extScalarLieDeriv`, `extVecLieDeriv`, `extVecLieDeriv_eq_deriv_add_fderiv`,
    `hasDerivAt_comp_extScalarLieDeriv`, `hasDerivAt_comp_extVecLieDeriv`.
- **Section IV (Observability Rank Condition, Homogeneous & Linear Cases)**:
  - Proposition 4 (`manuscript.tex`, lines 371–406, eq. (10) `\label{eq:otrb}`):
    `stateJacobianMatrix`, `paperObsStep`, `paperObsBlock`, `paperObservabilityMatrix`,
    `obsOutputLieDeriv`, `lieObsBlock`, `lieObservabilityMatrix`, `covectorObsStep`,
    `obsOutputLieDeriv_one`, `IsSymmetricTemporalFamily.lieObsBlock_one`,
    `IsSymmetricTemporalFamily.lieObsBlock_one_eq_covectorObsStep`, `obsOutputJet`,
    `fderiv_obsOutputJet_apply`, `isLocallyWeaklyObservableAt_of_injOn_obsOutputLieDeriv_zero_one`,
    `isWeaklyObservable_of_lieObservabilityMatrix_rank_eq_two`.
  - Corollary 5 (`manuscript.tex`, lines 411–418):
    `homoObsOutputLieDeriv`, `homoLieObsBlock`, `homoLieObservabilityMatrix`,
    `lieObservabilityMatrix_eq_homoLieObservabilityMatrix`.
  - Corollary 6 (`manuscript.tex`, lines 423–429): `linearObsBlock`, `linearObservabilityMatrix`,
    `obsOutputLieDeriv_two_eq_linearObsBlock_mulVec`, `lieObsBlock_two_eq_linearObsBlock`,
    `lieObservabilityMatrix_two_eq_linearObservabilityMatrix`, `linearObsBlock_const`,
    `linearObservabilityMatrix_const_eq_observabilityMatrix`,
    `linearObservabilityMatrix_const_rank_eq_iff_isObservable`.
- **Section IV (Minimum Number of Sensor Nodes)**:
  - Sensor node selection and MNSN (`manuscript.tex`, lines 432–434): `sensorFullMatrix`,
    `sensorObservabilityRank`, `sensorDeltaRank`, `IsFullRankSensorSet`, `minSensorNodeCount`,
    `sensorObservabilityRank_univ`, `minSensorNodeCount_le_n`.

## Formalization notes

- **Proposition 4 (`manuscript.tex`, line 378) and Corollary 5
  (`\label{coro:obshomo}`, line 415)**:
  In Proposition 4, the proof (lines 384–397) correctly defines $\mathbf{N}_i(\mathbf{x}, t) =
  D_{\mathbf{x}} \tilde{\mathcal{L}}_{\mathbf{f}}^i (\mathbf{L}(t)\mathbf{x})$ and computes on
  line 395:
  $$\mathbf{N}_1(\mathbf{x}, t) = D\left(\sum_{j=2}^k \mathbf{L}(t)\mathscr{A}_j(t)\mathbf{x}^{j-1}
  + \frac{\partial(\mathbf{L}(t)\mathbf{x})}{\partial t}\right)
  = \sum_{j=2}^k (j - 1)\mathbf{L}(t)\mathscr{A}_j(t)\mathbf{x}^{j-2} + \frac{d\mathbf{L}(t)}{dt}.$$
  However, the displayed recurrence on line 378 (and line 415 of Corollary 5),
  $$\mathbf{N}_i(\mathbf{x}, t) = \sum_{j=2}^k \frac{\partial \mathbf{N}_{i-1}(\mathbf{x}, t)}
  {\partial \mathbf{x}}\mathscr{A}_j(t)\mathbf{x}^{j-1}
  + \frac{\partial \mathbf{N}_{i-1}(\mathbf{x}, t)}{\partial t},$$
  applies the scalar Lie derivative entrywise to $\mathbf{N}_{i-1}$ and omits the covector Jacobian
  product-rule term $\sum_{j=2}^k (j - 1)\mathbf{N}_{i-1}(\mathbf{x}, t)\mathscr{A}_j(t)
  \mathbf{x}^{j-2}$ (which is restored in Corollary 6 on line 426 for $k = 2$). Because
  $\mathbf{N}_0(\mathbf{x}, t) = \mathbf{L}(t)$ is independent of $\mathbf{x}$, the literal
  recurrence on line 378 yields $\partial \mathbf{N}_0 / \partial \mathbf{x} = \mathbf{0}$, so
  $\mathbf{N}_1 = d\mathbf{L}/dt$ (`paperObsBlock_one`) and $\mathbf{N}_i = \mathbf{0}$ for all
  $i \ge 1$ whenever $\mathbf{L}$ is time-independent (`paperObsBlock_const_succ`). On the 2-node,
  1-edge 2-uniform graph $e = \{0, 1\}$ with constant single-node sensor $\mathbf{L} = [1, 0]$
  (`errataObsA`, `errataObsL`), the system is globally weakly observable
  (`isWeaklyObservable_errataObs`) and the repaired Lie-derivative observability matrix has full
  rank $2$ (`lieObservabilityMatrix_errataObs_rank`), whereas the literal matrix from line 378 has
  rank $1 < 2$ (`paperObservabilityMatrix_errataObs_rank`).
-/

@[expose] public section

open scoped ContDiff Finset Matrix Topology

namespace Papers.arxiv_2408_12085

/-! ### Private calculus and linear-algebra helpers -/

private lemma clm_apply_eq_dotProduct {n : ℕ} (Λ : (Fin n → ℝ) →L[ℝ] ℝ) (v : Fin n → ℝ) :
    Λ v = (fun j ↦ Λ (Pi.single j 1)) ⬝ᵥ v := by
  have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul, dotProduct, mul_comm]

private def rowMulVecCLM {n q : ℕ} (M : Matrix (Fin q) (Fin n) ℝ) (r : Fin q) :
    (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ c : Fin n, M r c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) c

private lemma rowMulVecCLM_apply {n q : ℕ} (M : Matrix (Fin q) (Fin n) ℝ) (r : Fin q)
    (y : Fin n → ℝ) : rowMulVecCLM M r y = (M *ᵥ y) r := by
  simp [rowMulVecCLM, Matrix.mulVec, dotProduct]

private lemma hasFDerivAt_mulVec_row {n q : ℕ} (M : Matrix (Fin q) (Fin n) ℝ) (r : Fin q)
    (x : Fin n → ℝ) : HasFDerivAt (fun y : Fin n → ℝ ↦ (M *ᵥ y) r) (rowMulVecCLM M r) x := by
  have h := (rowMulVecCLM M r).hasFDerivAt (x := x)
  rwa [funext (rowMulVecCLM_apply M r)] at h

private lemma fderiv_mulVec_row_apply {n q : ℕ} (M : Matrix (Fin q) (Fin n) ℝ) (r : Fin q)
    (x v : Fin n → ℝ) : fderiv ℝ (fun y : Fin n → ℝ ↦ (M *ᵥ y) r) x v = (M *ᵥ v) r := by
  rw [(hasFDerivAt_mulVec_row M r x).fderiv, rowMulVecCLM_apply]

/-! ### Section 1: Lie Derivatives and Differential Commutation -/

/-- Lie derivative $\mathcal{L}_{\mathbf{f}} h(\mathbf{x}) = (\partial h / \partial \mathbf{x})
\mathbf{f}(\mathbf{x})$ of a scalar field `h` along a vector field `f` at `x`. -/
noncomputable def scalarLieDeriv {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ := Dynamics.lieDeriv f h x
lemma scalarLieDeriv_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : scalarLieDeriv f h x = Dynamics.lieDeriv f h x := rfl
@[simp, grind =] theorem scalarLieDeriv_eq_fderiv {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : scalarLieDeriv f h x = fderiv ℝ h x (f x) := rfl

/-- Coordinate dot-product formula $\mathcal{L}_{\mathbf{f}} h(\mathbf{x}) =
\nabla h(\mathbf{x}) \cdot \mathbf{f}(\mathbf{x})$. -/
theorem scalarLieDeriv_eq_dotProduct {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    scalarLieDeriv f h x = (fun j ↦ fderiv ℝ h x (Pi.single j 1)) ⬝ᵥ f x :=
  clm_apply_eq_dotProduct (fderiv ℝ h x) (f x)

theorem scalarLieDeriv_const {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (c : ℝ) (x : Fin n → ℝ) : scalarLieDeriv f (fun _ ↦ c) x = 0 :=
  Dynamics.lieDeriv_fun_const f c x
theorem scalarLieDeriv_zero_field {n : ℕ} (h : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    scalarLieDeriv (0 : (Fin n → ℝ) → (Fin n → ℝ)) h x = 0 :=
  Dynamics.lieDeriv_zero_field h x

/-- Additivity of `scalarLieDeriv` in the vector field `f`. -/
theorem scalarLieDeriv_add_field {n : ℕ} (f₁ f₂ : (Fin n → ℝ) → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    scalarLieDeriv (f₁ + f₂) h x = scalarLieDeriv f₁ h x + scalarLieDeriv f₂ h x := by
  simp only [scalarLieDeriv_eq_fderiv, Pi.add_apply, map_add]

/-- Homogeneity of `scalarLieDeriv` in the vector field `f`. -/
theorem scalarLieDeriv_smul_field {n : ℕ} (c : ℝ) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    scalarLieDeriv (c • f) h x = c * scalarLieDeriv f h x := by
  simp only [scalarLieDeriv_eq_fderiv, Pi.smul_apply, map_smul, smul_eq_mul]

/-- Additivity of `scalarLieDeriv` in differentiable scalar fields `h₁, h₂`. -/
theorem scalarLieDeriv_add {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    {h₁ h₂ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hh₁ : DifferentiableAt ℝ h₁ x) (hh₂ : DifferentiableAt ℝ h₂ x) :
    scalarLieDeriv f (h₁ + h₂) x = scalarLieDeriv f h₁ x + scalarLieDeriv f h₂ x :=
  Dynamics.lieDeriv_add hh₁ hh₂

/-- Real scalar equivariance of `scalarLieDeriv` in the scalar field `h`. -/
theorem scalarLieDeriv_smul {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (c : ℝ) (h : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    scalarLieDeriv f (c • h) x = c * scalarLieDeriv f h x :=
  Dynamics.lieDeriv_const_smul f c h x

/-- Leibniz product rule for `scalarLieDeriv` on differentiable scalar fields `h₁, h₂`. -/
theorem scalarLieDeriv_mul {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    {h₁ h₂ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hh₁ : DifferentiableAt ℝ h₁ x) (hh₂ : DifferentiableAt ℝ h₂ x) :
    scalarLieDeriv f (h₁ * h₂) x =
      scalarLieDeriv f h₁ x * h₂ x + h₁ x * scalarLieDeriv f h₂ x :=
  Dynamics.lieDeriv_mul hh₁ hh₂

/-- Lie derivative $\mathcal{L}_{\mathbf{f}} \alpha(\mathbf{x}) = D\alpha(\mathbf{x})[\mathbf{f}
(\mathbf{x})] + \alpha(\mathbf{x}) \circ D\mathbf{f}(\mathbf{x})$ of a covector field (1-form)
`α : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ℝ)` along a vector field `f : (Fin n → ℝ) → (Fin n → ℝ)`. -/
noncomputable def covectorLieDeriv {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (α : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ℝ)) (x : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  fderiv ℝ α x (f x) + (α x).comp (fderiv ℝ f x)
lemma covectorLieDeriv_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (α : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ℝ)) (x : Fin n → ℝ) :
    covectorLieDeriv f α x = fderiv ℝ α x (f x) + (α x).comp (fderiv ℝ f x) := rfl
@[simp, grind =] theorem covectorLieDeriv_apply {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (α : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ℝ)) (x v : Fin n → ℝ) :
    covectorLieDeriv f α x v = fderiv ℝ α x (f x) v + α x (fderiv ℝ f x v) := rfl

/-- **Differential commutation identity ($\mathcal{L}_{\mathbf{f}} Dh = D\mathcal{L}_{\mathbf{f}}
h$)**: for any $C^2$ scalar field `h` at `x` and differentiable vector field `f` at `x`, the
covector Lie derivative of `fderiv ℝ h` equals `fderiv ℝ (scalarLieDeriv f h) x`. -/
theorem covectorLieDeriv_fderiv_eq_fderiv_scalarLieDeriv {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hh : ContDiffAt ℝ 2 h x) :
    covectorLieDeriv f (fderiv ℝ h) x = fderiv ℝ (scalarLieDeriv f h) x := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ h) x :=
    (hh.fderiv_right (by decide)).differentiableAt one_ne_zero
  have hsymm : IsSymmSndFDerivAt ℝ h x := hh.isSymmSndFDerivAt (by simp)
  change covectorLieDeriv f (fderiv ℝ h) x = fderiv ℝ (fun y ↦ fderiv ℝ h y (f y)) x
  rw [fderiv_clm_apply hdf hf]; ext v
  simp only [covectorLieDeriv_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  rw [hsymm (f x) v, add_comm]

/-- Extended time-varying scalar Lie derivative
$\tilde{\mathcal{L}}_{\mathbf{f}} h(\mathbf{x}, t) = \frac{\partial h}{\partial t}(\mathbf{x}, t) +
\frac{\partial h}{\partial \mathbf{x}}(\mathbf{x}, t) \mathbf{f}(\mathbf{x}, t)$. -/
noncomputable def extScalarLieDeriv {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ → ℝ) (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  deriv (fun s ↦ h x s) t + fderiv ℝ (fun y ↦ h y t) x (f x t)
lemma extScalarLieDeriv_def {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ → ℝ) (x : Fin n → ℝ) (t : ℝ) :
    extScalarLieDeriv f h x t = deriv (fun s ↦ h x s) t + fderiv ℝ (fun y ↦ h y t) x (f x t) :=
  rfl
@[simp, grind =] theorem extScalarLieDeriv_apply {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ → ℝ) (x : Fin n → ℝ) (t : ℝ) :
    extScalarLieDeriv f h x t =
      deriv (fun s ↦ h x s) t + scalarLieDeriv (fun y ↦ f y t) (fun y ↦ h y t) x := rfl

/-- Extended time-varying vector Lie derivative applying `extScalarLieDeriv` componentwise to a
time-varying output map `H : (Fin n → ℝ) → ℝ → (Fin q → ℝ)`. -/
noncomputable def extVecLieDeriv {n q : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (H : (Fin n → ℝ) → ℝ → (Fin q → ℝ)) (x : Fin n → ℝ) (t : ℝ) : Fin q → ℝ :=
  fun r ↦ extScalarLieDeriv f (fun y s ↦ H y s r) x t
lemma extVecLieDeriv_def {n q : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (H : (Fin n → ℝ) → ℝ → (Fin q → ℝ)) (x : Fin n → ℝ) (t : ℝ) :
    extVecLieDeriv f H x t = fun r ↦ extScalarLieDeriv f (fun y s ↦ H y s r) x t := rfl
@[simp, grind =] theorem extVecLieDeriv_apply {n q : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (H : (Fin n → ℝ) → ℝ → (Fin q → ℝ)) (x : Fin n → ℝ) (t : ℝ) (r : Fin q) :
    extVecLieDeriv f H x t r =
      deriv (fun s ↦ H x s r) t + fderiv ℝ (fun y ↦ H y t r) x (f x t) := rfl

/-- Vector-level decomposition of `extVecLieDeriv` into time derivative plus spatial Fréchet
derivative along `f x t` when `H` is differentiable in `t` and `x`. -/
theorem extVecLieDeriv_eq_deriv_add_fderiv {n q : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    {H : (Fin n → ℝ) → ℝ → (Fin q → ℝ)} {x : Fin n → ℝ} {t : ℝ}
    (ht : ∀ r, DifferentiableAt ℝ (fun s ↦ H x s r) t)
    (hx : ∀ r, DifferentiableAt ℝ (fun y ↦ H y t r) x) :
    extVecLieDeriv f H x t = deriv (fun s ↦ H x s) t + fderiv ℝ (fun y ↦ H y t) x (f x t) := by
  funext r
  rw [Pi.add_apply, extVecLieDeriv_apply, deriv_pi ht, fderiv_pi hx, ContinuousLinearMap.pi_apply]

/-- Trajectory chain rule for `extScalarLieDeriv` along a solution curve `x : ℝ → (Fin n → ℝ)`
satisfying `HasDerivAt x (f (x t) t) t`. -/
theorem hasDerivAt_comp_extScalarLieDeriv {n : ℕ} {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {h : (Fin n → ℝ) → ℝ → ℝ} {x : ℝ → (Fin n → ℝ)} {t : ℝ}
    (hx : HasDerivAt x (f (x t) t) t)
    (hh : DifferentiableAt ℝ (Function.uncurry h) (x t, t)) :
    HasDerivAt (fun s ↦ h (x s) s) (extScalarLieDeriv f h (x t) t) t := by
  let L := fderiv ℝ (Function.uncurry h) (x t, t)
  have hL : HasFDerivAt (Function.uncurry h) L (x t, t) := hh.hasFDerivAt
  have ht : HasDerivAt (fun s ↦ h (x t) s) (L (0, 1)) t :=
    hL.comp_hasDerivAt (f := fun s : ℝ ↦ (x t, s)) t
      ((hasDerivAt_const t (x t)).prodMk (hasDerivAt_id t))
  have hinl : HasFDerivAt (fun y : Fin n → ℝ ↦ (y, t))
      ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod 0) (x t) :=
    (hasFDerivAt_id (x t)).prodMk (hasFDerivAt_const t (x t))
  have hL' : HasFDerivAt (Function.uncurry h) L ((fun y : Fin n → ℝ ↦ (y, t)) (x t)) := hL
  have hy : HasFDerivAt (Function.uncurry h ∘ fun y : Fin n → ℝ ↦ (y, t))
      (L.comp ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod 0)) (x t) :=
    HasFDerivAt.comp (x t) hL' hinl
  have hy' : fderiv ℝ (fun y ↦ h y t) (x t) =
      L.comp ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod 0) := hy.fderiv
  have hcomp : HasDerivAt (fun s ↦ h (x s) s) (L (f (x t) t, 1)) t :=
    hL.comp_hasDerivAt (f := fun s : ℝ ↦ (x s, s)) t (hx.prodMk (hasDerivAt_id t))
  have heq : extScalarLieDeriv f h (x t) t = L (f (x t) t, 1) := by
    rw [extScalarLieDeriv_def, ht.deriv, hy', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply, ← L.map_add]
    congr 1; ext i <;> simp
  rwa [heq]

/-- Trajectory chain rule for `extVecLieDeriv` along a solution curve `x : ℝ → (Fin n → ℝ)`
satisfying `HasDerivAt x (f (x t) t) t`. -/
theorem hasDerivAt_comp_extVecLieDeriv {n q : ℕ} {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {H : (Fin n → ℝ) → ℝ → (Fin q → ℝ)} {x : ℝ → (Fin n → ℝ)} {t : ℝ}
    (hx : HasDerivAt x (f (x t) t) t)
    (hH : ∀ r, DifferentiableAt ℝ (fun p : (Fin n → ℝ) × ℝ ↦ H p.1 p.2 r) (x t, t)) :
    HasDerivAt (fun s ↦ H (x s) s) (extVecLieDeriv f H (x t) t) t :=
  hasDerivAt_pi.mpr fun r ↦
    hasDerivAt_comp_extScalarLieDeriv (h := fun y s ↦ H y s r) hx (hH r)

/-! ### Section 2: Nonlinear, Homogeneous, and Linear Observability Matrices -/

/-- State-space Jacobian matrix $D_{\mathbf{x}} \mathbf{H}(\mathbf{x}, t) \in \mathbb{R}^{q \times
n}$ of a time-varying output map `H : (Fin n → ℝ) → ℝ → (Fin q → ℝ)`. -/
noncomputable def stateJacobianMatrix {n q : ℕ} (H : (Fin n → ℝ) → ℝ → (Fin q → ℝ))
    (x : Fin n → ℝ) (t : ℝ) : Matrix (Fin q) (Fin n) ℝ :=
  Matrix.of fun r c ↦ fderiv ℝ (fun y ↦ H y t r) x (Pi.single c 1)
lemma stateJacobianMatrix_def {n q : ℕ} (H : (Fin n → ℝ) → ℝ → (Fin q → ℝ))
    (x : Fin n → ℝ) (t : ℝ) :
    stateJacobianMatrix H x t =
      Matrix.of fun r c ↦ fderiv ℝ (fun y ↦ H y t r) x (Pi.single c 1) := rfl
@[simp, grind =] theorem stateJacobianMatrix_apply {n q : ℕ} (H : (Fin n → ℝ) → ℝ → (Fin q → ℝ))
    (x : Fin n → ℝ) (t : ℝ) (r : Fin q) (c : Fin n) :
    stateJacobianMatrix H x t r c = fderiv ℝ (fun y ↦ H y t r) x (Pi.single c 1) := rfl

/-- Componentwise action of `stateJacobianMatrix H x t` on a vector `v : Fin n → ℝ`. -/
@[simp] theorem stateJacobianMatrix_mulVec_apply {n q : ℕ} (H : (Fin n → ℝ) → ℝ → (Fin q → ℝ))
    (x v : Fin n → ℝ) (t : ℝ) (r : Fin q) :
    ((stateJacobianMatrix H x t) *ᵥ v) r = fderiv ℝ (fun y ↦ H y t r) x v :=
  (clm_apply_eq_dotProduct (fderiv ℝ (fun y ↦ H y t r) x) v).symm

/-- Matrix-vector multiplication by `stateJacobianMatrix H x t` recovers `fderiv ℝ (H · t) x v`. -/
theorem stateJacobianMatrix_mulVec {n q : ℕ} {H : (Fin n → ℝ) → ℝ → (Fin q → ℝ)}
    {x : Fin n → ℝ} {t : ℝ} (hH : DifferentiableAt ℝ (fun y ↦ H y t) x) (v : Fin n → ℝ) :
    (stateJacobianMatrix H x t) *ᵥ v = fderiv ℝ (fun y ↦ H y t) x v := by
  funext r
  rw [stateJacobianMatrix_mulVec_apply, fderiv_pi (fun i ↦ differentiableAt_pi.mp hH i),
    ContinuousLinearMap.pi_apply]

/-- The state Jacobian of a linear time-varying map `(y, s) ↦ M(s) y` is `M(t)`. -/
@[simp] theorem stateJacobianMatrix_mulVec_map {n q : ℕ} (M : ℝ → Matrix (Fin q) (Fin n) ℝ)
    (x : Fin n → ℝ) (t : ℝ) : stateJacobianMatrix (fun y s ↦ M s *ᵥ y) x t = M t := by
  ext r c; rw [stateJacobianMatrix_apply, fderiv_mulVec_row_apply]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The state Jacobian of `temporalOutput L` ($\mathbf{y} = \mathbf{L}(t)\mathbf{x}$) is
$\mathbf{N}_0(\mathbf{x}, t) = D(\mathbf{L}(t)\mathbf{x}) = \mathbf{L}(t)$. -/
@[simp, grind =] theorem stateJacobianMatrix_temporalOutput {n q : ℕ}
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (x : Fin n → ℝ) (t : ℝ) :
    stateJacobianMatrix (temporalOutput L) x t = L t := stateJacobianMatrix_mulVec_map L x t

/-- Single recursion step of the paper's literal displayed matrix recurrence:
$\sum_{j=2}^k \frac{\partial \mathbf{N}}{\partial \mathbf{x}}\mathscr{A}_j(t)\mathbf{x}^{j-1} +
\frac{\partial \mathbf{N}}{\partial t}$. -/
noncomputable def paperObsStep {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ)
    (N : (Fin n → ℝ) → ℝ → Matrix (Fin q) (Fin n) ℝ) (x : Fin n → ℝ) (t : ℝ) :
    Matrix (Fin q) (Fin n) ℝ :=
  Matrix.of fun r c ↦
    fderiv ℝ (fun y ↦ N y t r c) x (temporalHypergraphDrift A k x t) + deriv (fun s ↦ N x s r c) t
lemma paperObsStep_def {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ)
    (N : (Fin n → ℝ) → ℝ → Matrix (Fin q) (Fin n) ℝ) (x : Fin n → ℝ) (t : ℝ) :
    paperObsStep A k N x t = Matrix.of fun r c ↦
      fderiv ℝ (fun y ↦ N y t r c) x (temporalHypergraphDrift A k x t) +
        deriv (fun s ↦ N x s r c) t := rfl
@[simp, grind =] theorem paperObsStep_apply {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (k : ℕ) (N : (Fin n → ℝ) → ℝ → Matrix (Fin q) (Fin n) ℝ) (x : Fin n → ℝ) (t : ℝ)
    (r : Fin q) (c : Fin n) :
    paperObsStep A k N x t r c =
      fderiv ℝ (fun y ↦ N y t r c) x (temporalHypergraphDrift A k x t) +
        deriv (fun s ↦ N x s r c) t := rfl

/-- On any state-independent matrix family `(x, t) ↦ M(t)`, `paperObsStep` reduces to `dM/dt`. -/
@[simp] theorem paperObsStep_stateIndep {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ)
    (M : ℝ → Matrix (Fin q) (Fin n) ℝ) (x : Fin n → ℝ) (t : ℝ) :
    paperObsStep A k (fun _ s ↦ M s) x t = Matrix.of fun r c ↦ deriv (fun s ↦ M s r c) t := by
  ext r c; simp [paperObsStep_apply]

/-- Iterated blocks $\mathbf{N}_i^{\mathrm{lit}}(\mathbf{x}, t)$ generated by the literal displayed
recurrence in the paper. -/
noncomputable def paperObsBlock {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ) : ℕ → (Fin n → ℝ) → ℝ → Matrix (Fin q) (Fin n) ℝ
  | 0, x, t => stateJacobianMatrix (temporalOutput L) x t
  | i + 1, x, t => paperObsStep A k (paperObsBlock A L k i) x t
@[simp, grind =] theorem paperObsBlock_zero {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    paperObsBlock A L k 0 x t = L t := stateJacobianMatrix_temporalOutput L x t
@[simp, grind =] theorem paperObsBlock_succ {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ) (i : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    paperObsBlock A L k (i + 1) x t = paperObsStep A k (paperObsBlock A L k i) x t := rfl

/-- Stacked $nq \times n$ observability matrix built from `paperObsBlock`. -/
noncomputable def paperObservabilityMatrix {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    Matrix (Fin n × Fin q) (Fin n) ℝ :=
  Matrix.of fun p c ↦ paperObsBlock A L k p.1.val x t p.2 c
lemma paperObservabilityMatrix_def {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    paperObservabilityMatrix A L k x t =
      Matrix.of fun p c ↦ paperObsBlock A L k p.1.val x t p.2 c := rfl
@[simp, grind =] theorem paperObservabilityMatrix_apply {n q : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ)
    (x : Fin n → ℝ) (t : ℝ) (p : Fin n × Fin q) (c : Fin n) :
    paperObservabilityMatrix A L k x t p c = paperObsBlock A L k p.1.val x t p.2 c := rfl

/-- Because $\mathbf{N}_0(\mathbf{x}, t) = \mathbf{L}(t)$ is independent of $\mathbf{x}$, the first
block of the literal recurrence collapses to $d\mathbf{L}(t)/dt$, independent of $\mathscr{A}_j$. -/
theorem paperObsBlock_one {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    paperObsBlock A L k 1 x t = Matrix.of fun r c ↦ deriv (fun s ↦ L s r c) t := by
  have h0 : paperObsBlock A L k 0 = fun _ s ↦ L s :=
    funext fun y ↦ funext fun s ↦ paperObsBlock_zero A L k y s
  rw [paperObsBlock_succ, h0, paperObsStep_stateIndep]

/-- For any time-independent output matrix `L = fun _ ↦ L₀`, every higher block `i + 1` of the
literal recurrence `paperObsBlock` vanishes identically. -/
theorem paperObsBlock_const_succ {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (L₀ : Matrix (Fin q) (Fin n) ℝ) (k : ℕ) (i : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    paperObsBlock A (fun _ ↦ L₀) k (i + 1) x t = 0 := by
  induction i generalizing x t with
  | zero => rw [paperObsBlock_one]; ext r c; simp
  | succ i ih =>
    have hzero : paperObsBlock A (fun _ ↦ L₀) k (i + 1) = fun _ _ ↦ 0 :=
      funext fun y ↦ funext fun s ↦ ih y s
    rw [paperObsBlock_succ, hzero, paperObsStep_stateIndep]; ext r c; simp

/-- Iterated extended Lie derivatives $\mathbf{h}_i(\mathbf{x}, t) =
\tilde{\mathcal{L}}_{\mathbf{f}}^i (\mathbf{L}(t)\mathbf{x})$ of the linear output along the
temporal hypergraph drift $\mathbf{f}(\mathbf{x}, t) = \sum_{j=2}^k \mathscr{A}_j(t)
\mathbf{x}^{j-1}$. -/
noncomputable def obsOutputLieDeriv {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ) : ℕ → (Fin n → ℝ) → ℝ → (Fin q → ℝ)
  | 0, x, t => temporalOutput L x t
  | i + 1, x, t => extVecLieDeriv (temporalHypergraphDrift A k) (obsOutputLieDeriv A L k i) x t
@[simp, grind =] theorem obsOutputLieDeriv_zero {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    obsOutputLieDeriv A L k 0 x t = L t *ᵥ x := rfl
@[simp, grind =] theorem obsOutputLieDeriv_succ {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ) (i : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    obsOutputLieDeriv A L k (i + 1) x t =
      extVecLieDeriv (temporalHypergraphDrift A k) (obsOutputLieDeriv A L k i) x t := rfl

/-- Repaired observability block $\mathbf{N}_i(\mathbf{x}, t) = D_{\mathbf{x}}
\tilde{\mathcal{L}}_{\mathbf{f}}^i(\mathbf{L}(t)\mathbf{x}) \in \mathbb{R}^{q \times n}$, obtained
as the state Jacobian of the $i$-th extended output Lie derivative. -/
noncomputable def lieObsBlock {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ) (i : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    Matrix (Fin q) (Fin n) ℝ := stateJacobianMatrix (obsOutputLieDeriv A L k i) x t
lemma lieObsBlock_def {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ) (i : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    lieObsBlock A L k i x t = stateJacobianMatrix (obsOutputLieDeriv A L k i) x t := rfl
@[simp, grind =] theorem lieObsBlock_apply {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ) (i : ℕ) (x : Fin n → ℝ) (t : ℝ)
    (r : Fin q) (c : Fin n) :
    lieObsBlock A L k i x t r c =
      fderiv ℝ (fun y ↦ obsOutputLieDeriv A L k i y t r) x (Pi.single c 1) := rfl

/-- Zeroth Lie-derivative observability block: $\mathbf{N}_0(\mathbf{x}, t) = \mathbf{L}(t)$. -/
@[simp] theorem lieObsBlock_zero {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    lieObsBlock A L k 0 x t = L t := stateJacobianMatrix_temporalOutput L x t

/-- Stacked $nq \times n$ Lie-derivative observability matrix
$\mathbf{O}(\mathbf{x}, t) = [\mathbf{N}_0(\mathbf{x}, t); \dots; \mathbf{N}_{n-1}(\mathbf{x}, t)]$
of the temporal hypergraph output system. -/
noncomputable def lieObservabilityMatrix {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    Matrix (Fin n × Fin q) (Fin n) ℝ :=
  Matrix.of fun p c ↦ lieObsBlock A L k p.1.val x t p.2 c
lemma lieObservabilityMatrix_def {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    lieObservabilityMatrix A L k x t =
      Matrix.of fun p c ↦ lieObsBlock A L k p.1.val x t p.2 c := rfl
@[simp, grind =] theorem lieObservabilityMatrix_apply {n q : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ)
    (x : Fin n → ℝ) (t : ℝ) (p : Fin n × Fin q) (c : Fin n) :
    lieObservabilityMatrix A L k x t p c = lieObsBlock A L k p.1.val x t p.2 c := rfl

/-- Repaired covector Lie-derivative recursion step adding the drift-Jacobian product-rule term
$\mathbf{N}(\mathbf{x}, t) D_{\mathbf{x}}\mathbf{f}(\mathbf{x}, t) =
\sum_{j=2}^k (j - 1)\mathbf{N}(\mathbf{x}, t)\mathscr{A}_j(t)\mathbf{x}^{j-2}$ to `paperObsStep`. -/
noncomputable def covectorObsStep {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ)
    (N : (Fin n → ℝ) → ℝ → Matrix (Fin q) (Fin n) ℝ) (x : Fin n → ℝ) (t : ℝ) :
    Matrix (Fin q) (Fin n) ℝ :=
  paperObsStep A k N x t + N x t * temporalDriftJacobian A k x t
lemma covectorObsStep_def {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ)
    (N : (Fin n → ℝ) → ℝ → Matrix (Fin q) (Fin n) ℝ) (x : Fin n → ℝ) (t : ℝ) :
    covectorObsStep A k N x t =
      paperObsStep A k N x t + N x t * temporalDriftJacobian A k x t := rfl
@[simp, grind =] theorem covectorObsStep_apply {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (k : ℕ) (N : (Fin n → ℝ) → ℝ → Matrix (Fin q) (Fin n) ℝ) (x : Fin n → ℝ) (t : ℝ)
    (r : Fin q) (c : Fin n) :
    covectorObsStep A k N x t r c =
      paperObsStep A k N x t r c + (N x t * temporalDriftJacobian A k x t) r c := rfl

/-- Extended vector Lie derivative of a linear state map `(y, s) ↦ M(s) y` along
`temporalHypergraphDrift A k`. -/
theorem extVecLieDeriv_mulVec_map {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (k : ℕ)
    {M : ℝ → Matrix (Fin q) (Fin n) ℝ} {t : ℝ}
    (hM : ∀ r c, DifferentiableAt ℝ (fun s ↦ M s r c) t) (x : Fin n → ℝ) :
    extVecLieDeriv (temporalHypergraphDrift A k) (fun y s ↦ M s *ᵥ y) x t =
      M t *ᵥ temporalHypergraphDrift A k x t +
        (Matrix.of fun r c ↦ deriv (fun s ↦ M s r c) t) *ᵥ x := by
  funext r
  rw [extVecLieDeriv_apply, Pi.add_apply, fderiv_mulVec_row_apply]
  have hderiv : HasDerivAt (fun s ↦ (M s *ᵥ x) r)
      (∑ c : Fin n, deriv (fun s ↦ M s r c) t * x c) t := by
    change HasDerivAt (fun s ↦ ∑ c : Fin n, M s r c * x c) _ t
    exact HasDerivAt.fun_sum fun c _ ↦ (hM r c).hasDerivAt.mul_const (x c)
  rw [hderiv.deriv, add_comm]; rfl

/-- Explicit formula for the first output Lie derivative:
$\mathbf{h}_1(\mathbf{x}, t) = \sum_{j=2}^k \mathbf{L}(t)\mathscr{A}_j(t)\mathbf{x}^{j-1} +
\frac{d\mathbf{L}(t)}{dt}\mathbf{x}$. -/
theorem obsOutputLieDeriv_one {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    {L : ℝ → Matrix (Fin q) (Fin n) ℝ} (k : ℕ) {t : ℝ}
    (hL : ∀ r c, DifferentiableAt ℝ (fun s ↦ L s r c) t) (x : Fin n → ℝ) :
    obsOutputLieDeriv A L k 1 x t =
      L t *ᵥ temporalHypergraphDrift A k x t +
        (Matrix.of fun r c ↦ deriv (fun s ↦ L s r c) t) *ᵥ x :=
  extVecLieDeriv_mulVec_map A k hL x

/-- State Jacobian of `extVecLieDeriv (temporalHypergraphDrift A k) (fun y s ↦ M s *ᵥ y)` for a
symmetric temporal tensor family `A` and differentiable matrix family `M` at `t`. -/
theorem IsSymmetricTemporalFamily.stateJacobianMatrix_extVecLieDeriv_mulVec {n q : ℕ}
    {A : (j : ℕ) → ℝ → CubicTensor j n ℝ} {k : ℕ} (hA : IsSymmetricTemporalFamily A k)
    {M : ℝ → Matrix (Fin q) (Fin n) ℝ} {t : ℝ}
    (hM : ∀ r c, DifferentiableAt ℝ (fun s ↦ M s r c) t) (x : Fin n → ℝ) :
    stateJacobianMatrix
        (extVecLieDeriv (temporalHypergraphDrift A k) (fun y s ↦ M s *ᵥ y)) x t =
      M t * temporalDriftJacobian A k x t +
        Matrix.of (fun r c ↦ deriv (fun s ↦ M s r c) t) := by
  let D : Matrix (Fin q) (Fin n) ℝ := Matrix.of fun r c ↦ deriv (fun s ↦ M s r c) t
  have hfun : (fun y ↦ extVecLieDeriv (temporalHypergraphDrift A k) (fun y s ↦ M s *ᵥ y) y t) =
      fun y ↦ M t *ᵥ temporalHypergraphDrift A k y t + D *ᵥ y :=
    funext fun y ↦ extVecLieDeriv_mulVec_map A k hM y
  ext r c; rw [stateJacobianMatrix_apply]
  have hrow : (fun y ↦ extVecLieDeriv (temporalHypergraphDrift A k) (fun y s ↦ M s *ᵥ y) y t r) =
      fun y ↦ (M t *ᵥ temporalHypergraphDrift A k y t) r + (D *ᵥ y) r :=
    funext fun y ↦ congrFun (congrFun hfun y) r
  rw [hrow]
  have h1 : HasFDerivAt (fun y ↦ (M t *ᵥ temporalHypergraphDrift A k y t) r)
      ((rowMulVecCLM (M t) r).comp
        (∑ j ∈ Finset.Icc 2 k, (A j t).vecContractFDeriv x)) x := by
    have hcomp := (rowMulVecCLM (M t) r).hasFDerivAt.comp x
      (hA.hasFDerivAt_temporalHypergraphDrift x t)
    have hfeq : (rowMulVecCLM (M t) r ∘ fun y ↦ temporalHypergraphDrift A k y t) =
        fun y ↦ (M t *ᵥ temporalHypergraphDrift A k y t) r :=
      funext fun y ↦ rowMulVecCLM_apply (M t) r _
    rwa [hfeq] at hcomp
  have h2 : HasFDerivAt (fun y ↦ (D *ᵥ y) r) (rowMulVecCLM D r) x :=
    hasFDerivAt_mulVec_row D r x
  rw [(h1.fun_add h2).fderiv, add_apply, ContinuousLinearMap.comp_apply,
    ← (hA.hasFDerivAt_temporalHypergraphDrift x t).fderiv,
    hA.fderiv_temporalHypergraphDrift_apply, rowMulVecCLM_apply, rowMulVecCLM_apply]
  simp [D, Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Explicit formula for the first repaired observability block $\mathbf{N}_1(\mathbf{x}, t)$:
$\mathbf{N}_1(\mathbf{x}, t) = \sum_{j=2}^k (j - 1)\mathbf{L}(t)\mathscr{A}_j(t)\mathbf{x}^{j-2}
+ \frac{d\mathbf{L}(t)}{dt}$. -/
theorem IsSymmetricTemporalFamily.lieObsBlock_one {n q : ℕ}
    {A : (j : ℕ) → ℝ → CubicTensor j n ℝ} {k : ℕ} (hA : IsSymmetricTemporalFamily A k)
    {L : ℝ → Matrix (Fin q) (Fin n) ℝ} {t : ℝ}
    (hL : ∀ r c, DifferentiableAt ℝ (fun s ↦ L s r c) t) (x : Fin n → ℝ) :
    lieObsBlock A L k 1 x t =
      L t * temporalDriftJacobian A k x t +
        Matrix.of (fun r c ↦ deriv (fun s ↦ L s r c) t) :=
  hA.stateJacobianMatrix_extVecLieDeriv_mulVec hL x

/-- The first repaired observability block `lieObsBlock A L k 1` agrees with `covectorObsStep`
applied to `lieObsBlock A L k 0`. -/
theorem IsSymmetricTemporalFamily.lieObsBlock_one_eq_covectorObsStep {n q : ℕ}
    {A : (j : ℕ) → ℝ → CubicTensor j n ℝ} {k : ℕ} (hA : IsSymmetricTemporalFamily A k)
    {L : ℝ → Matrix (Fin q) (Fin n) ℝ} {t : ℝ}
    (hL : ∀ r c, DifferentiableAt ℝ (fun s ↦ L s r c) t) (x : Fin n → ℝ) :
    lieObsBlock A L k 1 x t = covectorObsStep A k (lieObsBlock A L k 0) x t := by
  have h0 : lieObsBlock A L k 0 = fun _ s ↦ L s :=
    funext fun y ↦ funext fun s ↦ lieObsBlock_zero A L k y s
  rw [hA.lieObsBlock_one hL x, covectorObsStep_def, h0, paperObsStep_stateIndep, add_comm]

/-- Homogeneous ($k$-uniform) iterated output Lie derivatives along `(A_k t).vecContract x`. -/
noncomputable def homoObsOutputLieDeriv {n q k : ℕ} (A_k : ℝ → CubicTensor k n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) : ℕ → (Fin n → ℝ) → ℝ → (Fin q → ℝ)
  | 0, x, t => temporalOutput L x t
  | i + 1, x, t => extVecLieDeriv (fun y s ↦ (A_k s).vecContract y)
      (homoObsOutputLieDeriv A_k L i) x t

/-- Homogeneous ($k$-uniform) observability blocks $\mathbf{N}_i^{\mathrm{homo}}(\mathbf{x}, t)$. -/
noncomputable def homoLieObsBlock {n q k : ℕ} (A_k : ℝ → CubicTensor k n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (i : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    Matrix (Fin q) (Fin n) ℝ := stateJacobianMatrix (homoObsOutputLieDeriv A_k L i) x t

/-- Stacked $nq \times n$ observability matrix for a $k$-uniform temporal hypergraph system. -/
noncomputable def homoLieObservabilityMatrix {n q k : ℕ} (A_k : ℝ → CubicTensor k n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (x : Fin n → ℝ) (t : ℝ) :
    Matrix (Fin n × Fin q) (Fin n) ℝ :=
  Matrix.of fun p c ↦ homoLieObsBlock A_k L p.1.val x t p.2 c
@[simp, grind =] theorem homoLieObservabilityMatrix_apply {n q k : ℕ}
    (A_k : ℝ → CubicTensor k n ℝ) (L : ℝ → Matrix (Fin q) (Fin n) ℝ)
    (x : Fin n → ℝ) (t : ℝ) (p : Fin n × Fin q) (c : Fin n) :
    homoLieObservabilityMatrix A_k L x t p c = homoLieObsBlock A_k L p.1.val x t p.2 c := rfl

/-- When `A j = 0` for all `j ∈ [2, k]` with `j ≠ k` (`2 ≤ k`), the multi-order output Lie
derivatives `obsOutputLieDeriv A L k i` reduce to `homoObsOutputLieDeriv (A k) L i`. -/
theorem obsOutputLieDeriv_eq_homoObsOutputLieDeriv {n q : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (L : ℝ → Matrix (Fin q) (Fin n) ℝ)
    {k : ℕ} (hk : 2 ≤ k) (hA : ∀ j ∈ Finset.Icc 2 k, j ≠ k → ∀ t, A j t = 0) :
    obsOutputLieDeriv A L k = homoObsOutputLieDeriv (A k) L := by
  have hdrift : temporalHypergraphDrift A k = fun y s ↦ (A k s).vecContract y :=
    funext fun y ↦ funext fun s ↦
      temporalHypergraphDrift_eq_single_of_homogeneous A hk s (fun j hj hne ↦ hA j hj hne s) y
  funext i x t
  induction i generalizing x t with
  | zero => rfl
  | succ i ih =>
    have hprev : obsOutputLieDeriv A L k i = homoObsOutputLieDeriv (A k) L i :=
      funext fun y ↦ funext fun s ↦ ih y s
    simp only [obsOutputLieDeriv_succ, homoObsOutputLieDeriv, hdrift, hprev]

/-- **Homogeneous observability matrix reduction**: when `A j = 0` for all `j ∈ [2, k]` with
`j ≠ k` (`2 ≤ k`), `lieObservabilityMatrix A L k` reduces to
`homoLieObservabilityMatrix (A k) L`. -/
theorem lieObservabilityMatrix_eq_homoLieObservabilityMatrix {n q : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (L : ℝ → Matrix (Fin q) (Fin n) ℝ)
    {k : ℕ} (hk : 2 ≤ k) (hA : ∀ j ∈ Finset.Icc 2 k, j ≠ k → ∀ t, A j t = 0)
    (x : Fin n → ℝ) (t : ℝ) :
    lieObservabilityMatrix A L k x t = homoLieObservabilityMatrix (A k) L x t := by
  have h := obsOutputLieDeriv_eq_homoObsOutputLieDeriv A L hk hA
  ext p c; simp [lieObservabilityMatrix_apply, homoLieObservabilityMatrix_apply, homoLieObsBlock, h]

/-- State-independent linear time-varying observability blocks for $k = 2$:
$\mathbf{N}_0(t) = \mathbf{L}(t)$ and
$\mathbf{N}_{i+1}(t) = \mathbf{N}_i(t)\mathscr{A}_2(t) + \frac{d\mathbf{N}_i(t)}{dt}$. -/
noncomputable def linearObsBlock {n q : ℕ} (A₂ : ℝ → CubicTensor 2 n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) : ℕ → ℝ → Matrix (Fin q) (Fin n) ℝ
  | 0, t => L t
  | i + 1, t =>
    linearObsBlock A₂ L i t * (A₂ t).toMatrix +
      Matrix.of (fun r c ↦ deriv (fun s ↦ linearObsBlock A₂ L i s r c) t)
@[simp, grind =] theorem linearObsBlock_zero {n q : ℕ} (A₂ : ℝ → CubicTensor 2 n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (t : ℝ) : linearObsBlock A₂ L 0 t = L t := rfl
@[simp, grind =] theorem linearObsBlock_succ {n q : ℕ} (A₂ : ℝ → CubicTensor 2 n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (i : ℕ) (t : ℝ) :
    linearObsBlock A₂ L (i + 1) t =
      linearObsBlock A₂ L i t * (A₂ t).toMatrix +
        Matrix.of (fun r c ↦ deriv (fun s ↦ linearObsBlock A₂ L i s r c) t) := rfl

/-- Stacked $nq \times n$ Silverman linear time-varying observability matrix for $k = 2$. -/
noncomputable def linearObservabilityMatrix {n q : ℕ} (A₂ : ℝ → CubicTensor 2 n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (t : ℝ) : Matrix (Fin n × Fin q) (Fin n) ℝ :=
  Matrix.of fun p c ↦ linearObsBlock A₂ L p.1.val t p.2 c
lemma linearObservabilityMatrix_def {n q : ℕ} (A₂ : ℝ → CubicTensor 2 n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (t : ℝ) :
    linearObservabilityMatrix A₂ L t =
      Matrix.of fun p c ↦ linearObsBlock A₂ L p.1.val t p.2 c := rfl
@[simp, grind =] theorem linearObservabilityMatrix_apply {n q : ℕ} (A₂ : ℝ → CubicTensor 2 n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (t : ℝ) (p : Fin n × Fin q) (c : Fin n) :
    linearObservabilityMatrix A₂ L t p c = linearObsBlock A₂ L p.1.val t p.2 c := rfl

/-- Smoothness propagation for `linearObsBlock` when `A₂` and `L` have smooth ($C^\infty$) entries
in time. -/
theorem contDiff_linearObsBlock {n q : ℕ} {A₂ : ℝ → CubicTensor 2 n ℝ}
    {L : ℝ → Matrix (Fin q) (Fin n) ℝ}
    (hA₂ : ∀ idx, ContDiff ℝ ∞ (fun s ↦ A₂ s idx))
    (hL : ∀ r c, ContDiff ℝ ∞ (fun s ↦ L s r c)) (i : ℕ) (r : Fin q) (c : Fin n) :
    ContDiff ℝ ∞ (fun s ↦ linearObsBlock A₂ L i s r c) := by
  induction i generalizing r c with
  | zero => exact hL r c
  | succ i ih =>
    change ContDiff ℝ ∞ (fun s ↦
      (∑ l : Fin n, linearObsBlock A₂ L i s r l * A₂ s ![l, c]) +
        deriv (fun τ ↦ linearObsBlock A₂ L i τ r c) s)
    refine ContDiff.add (ContDiff.sum fun l _ ↦ (ih r l).mul (hA₂ ![l, c])) ?_
    exact (contDiff_infty_iff_deriv.mp (ih r c)).2

/-- For $k = 2$ with smooth time-varying coefficients `A 2` and `L`, the $i$-th output Lie
derivative is linear in the state: $\mathbf{h}_i(\mathbf{x}, t) = \mathbf{N}_i(t)\mathbf{x}$. -/
theorem obsOutputLieDeriv_two_eq_linearObsBlock_mulVec {n q : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (L : ℝ → Matrix (Fin q) (Fin n) ℝ)
    (hA₂ : ∀ idx, ContDiff ℝ ∞ (fun s ↦ A 2 s idx))
    (hL : ∀ r c, ContDiff ℝ ∞ (fun s ↦ L s r c))
    (i : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    obsOutputLieDeriv A L 2 i x t = (linearObsBlock (A 2) L i t) *ᵥ x := by
  induction i generalizing x t with
  | zero => rfl
  | succ i ih =>
    have hprev : obsOutputLieDeriv A L 2 i = fun y s ↦ (linearObsBlock (A 2) L i s) *ᵥ y :=
      funext fun y ↦ funext fun s ↦ ih y s
    have hdiff : ∀ r c, DifferentiableAt ℝ (fun s ↦ linearObsBlock (A 2) L i s r c) t :=
      fun r c ↦ (contDiff_infty_iff_deriv.mp (contDiff_linearObsBlock hA₂ hL i r c)).1 t
    rw [obsOutputLieDeriv_succ, hprev, extVecLieDeriv_mulVec_map A 2 hdiff x,
      temporalHypergraphDrift_two, Matrix.mulVec_mulVec, ← Matrix.add_mulVec,
      linearObsBlock_succ]

/-- **Linear observability block reduction ($k = 2$)**: when `A 2` and `L` are smooth in time, the
state Jacobian block `lieObsBlock A L 2 i x t` equals `linearObsBlock (A 2) L i t`. -/
theorem lieObsBlock_two_eq_linearObsBlock {n q : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (L : ℝ → Matrix (Fin q) (Fin n) ℝ)
    (hA₂ : ∀ idx, ContDiff ℝ ∞ (fun s ↦ A 2 s idx))
    (hL : ∀ r c, ContDiff ℝ ∞ (fun s ↦ L s r c))
    (i : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    lieObsBlock A L 2 i x t = linearObsBlock (A 2) L i t := by
  have h : obsOutputLieDeriv A L 2 i = fun y s ↦ (linearObsBlock (A 2) L i s) *ᵥ y :=
    funext fun y ↦ funext fun s ↦ obsOutputLieDeriv_two_eq_linearObsBlock_mulVec A L hA₂ hL i y s
  rw [lieObsBlock_def, h, stateJacobianMatrix_mulVec_map]

/-- **Linear observability matrix reduction ($k = 2$)**: when `A 2` and `L` are smooth in time,
`lieObservabilityMatrix A L 2 x t` coincides with `linearObservabilityMatrix (A 2) L t`. -/
theorem lieObservabilityMatrix_two_eq_linearObservabilityMatrix {n q : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (L : ℝ → Matrix (Fin q) (Fin n) ℝ)
    (hA₂ : ∀ idx, ContDiff ℝ ∞ (fun s ↦ A 2 s idx))
    (hL : ∀ r c, ContDiff ℝ ∞ (fun s ↦ L s r c))
    (x : Fin n → ℝ) (t : ℝ) :
    lieObservabilityMatrix A L 2 x t = linearObservabilityMatrix (A 2) L t := by
  ext p c
  rw [lieObservabilityMatrix_apply, linearObservabilityMatrix_apply,
    lieObsBlock_two_eq_linearObsBlock A L hA₂ hL]

/-- For time-independent `(A₂₀, L₀)`, the $i$-th linear observability block is the classical Kalman
block $\mathbf{L}_0 \mathscr{A}_2^i$. -/
@[simp] theorem linearObsBlock_const {n q : ℕ} (A₂₀ : CubicTensor 2 n ℝ)
    (L₀ : Matrix (Fin q) (Fin n) ℝ) (i : ℕ) (t : ℝ) :
    linearObsBlock (fun _ ↦ A₂₀) (fun _ ↦ L₀) i t = L₀ * A₂₀.toMatrix ^ i := by
  induction i generalizing t with
  | zero => simp
  | succ i ih =>
    rw [linearObsBlock_succ, ih t]
    have hzero :
        (Matrix.of fun r c ↦
          deriv (fun s : ℝ ↦ linearObsBlock (fun _ ↦ A₂₀) (fun _ ↦ L₀) i s r c) t) = 0 := by
      ext r c; simp_rw [ih]; simp
    rw [hzero, add_zero, Matrix.mul_assoc, ← pow_succ]

/-- For time-independent `(A₂₀, L₀)`, `linearObservabilityMatrix` coincides with the classical
Kalman observability matrix `Matrix.observabilityMatrix A₂₀.toMatrix L₀`. -/
theorem linearObservabilityMatrix_const_eq_observabilityMatrix {n q : ℕ} (A₂₀ : CubicTensor 2 n ℝ)
    (L₀ : Matrix (Fin q) (Fin n) ℝ) (t : ℝ) :
    linearObservabilityMatrix (fun _ ↦ A₂₀) (fun _ ↦ L₀) t =
      (Matrix.observabilityMatrix A₂₀.toMatrix L₀).submatrix
        (Prod.map (finCongr (Fintype.card_fin n).symm) id) id := by
  ext p c; simp [linearObservabilityMatrix_apply, Matrix.observabilityMatrix_apply]

/-- Full-rank Kalman bridge for time-independent linear systems ($k = 2$):
`linearObservabilityMatrix (fun _ ↦ A₂₀) (fun _ ↦ L₀) t` has full rank `n` if and only if the pair
`(A₂₀.toMatrix, L₀)` is Kalman observable (`Matrix.IsObservable A₂₀.toMatrix L₀`). -/
theorem linearObservabilityMatrix_const_rank_eq_iff_isObservable {n q : ℕ}
    (A₂₀ : CubicTensor 2 n ℝ) (L₀ : Matrix (Fin q) (Fin n) ℝ) (t : ℝ) :
    (linearObservabilityMatrix (fun _ ↦ A₂₀) (fun _ ↦ L₀) t).rank = n ↔
      Matrix.IsObservable A₂₀.toMatrix L₀ := by
  have h1 := Matrix.rank_eq_card_iff_mulVec_injective
    (linearObservabilityMatrix (fun _ ↦ A₂₀) (fun _ ↦ L₀) t)
  rw [Fintype.card_fin] at h1
  rw [h1, ← Matrix.observabilityRank_eq_card_iff_isObservable,
    Matrix.observabilityRank_eq_card_iff_mulVec_injective]
  let e : Fin n × Fin q ≃ Fin (Fintype.card (Fin n)) × Fin q :=
    Equiv.prodCongr (finCongr (Fintype.card_fin n).symm) (Equiv.refl (Fin q))
  refine ⟨fun hinj v w hvw ↦ hinj (funext fun p ↦ ?_),
    fun hinj v w hvw ↦ hinj (funext fun p ↦ ?_)⟩
  · simpa [e, linearObservabilityMatrix_const_eq_observabilityMatrix, Matrix.mulVec, dotProduct]
      using congrFun hvw (e p)
  · simpa [e, linearObservabilityMatrix_const_eq_observabilityMatrix, Matrix.mulVec, dotProduct]
      using congrFun hvw (e.symm p)

/-! ### Section 3: Output Jet Map, Weak Observability Criteria, and Counterexample -/

/-- Stacked output Lie-derivative jet map
$\Phi(\mathbf{x}, t) = (\mathbf{h}_0(\mathbf{x}, t), \dots, \mathbf{h}_{n-1}(\mathbf{x}, t)) \in
\mathbb{R}^{n \times q}$. -/
noncomputable def obsOutputJet {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ) (x : Fin n → ℝ) (t : ℝ) : Fin n × Fin q → ℝ :=
  fun p ↦ obsOutputLieDeriv A L k p.1.val x t p.2
lemma obsOutputJet_def {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    obsOutputJet A L k x t = fun p ↦ obsOutputLieDeriv A L k p.1.val x t p.2 := rfl
@[simp, grind =] theorem obsOutputJet_apply {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ) (x : Fin n → ℝ) (t : ℝ) (p : Fin n × Fin q) :
    obsOutputJet A L k x t p = obsOutputLieDeriv A L k p.1.val x t p.2 := rfl

/-- The Fréchet derivative of the output jet map `y ↦ obsOutputJet A L k y t` at `x` is given by
matrix-vector multiplication by `lieObservabilityMatrix A L k x t`. -/
theorem fderiv_obsOutputJet_apply {n q : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ) {x : Fin n → ℝ} {t : ℝ}
    (hdiff : ∀ (i : Fin n) (r : Fin q),
      DifferentiableAt ℝ (fun y ↦ obsOutputLieDeriv A L k i.val y t r) x)
    (v : Fin n → ℝ) :
    fderiv ℝ (fun y ↦ obsOutputJet A L k y t) x v =
      (lieObservabilityMatrix A L k x t) *ᵥ v := by
  have hpi : HasFDerivAt (fun y ↦ obsOutputJet A L k y t)
      (ContinuousLinearMap.pi fun p : Fin n × Fin q ↦
        fderiv ℝ (fun y ↦ obsOutputLieDeriv A L k p.1.val y t p.2) x) x :=
    hasFDerivAt_pi.mpr fun p ↦ (hdiff p.1 p.2).hasFDerivAt
  rw [hpi.fderiv]; funext p; rw [ContinuousLinearMap.pi_apply]
  exact clm_apply_eq_dotProduct (fderiv ℝ (fun y ↦ obsOutputLieDeriv A L k p.1.val y t p.2) x) v

/-- Along any output trajectory `x` on `[t₀, t₁]`, if `L` is differentiable at `t ∈ [t₀, t₁]`, the
output curve `s ↦ temporalOutput L (x s) s` has time derivative `obsOutputLieDeriv A L k 1 (x t) t`
at `t`. -/
theorem IsOutputTrajectoryOn.hasDerivAt_temporalOutput {n q : ℕ}
    {A : (j : ℕ) → ℝ → CubicTensor j n ℝ} {k : ℕ} {x : ℝ → (Fin n → ℝ)} {t₀ t₁ t : ℝ}
    (hx : IsOutputTrajectoryOn A k x t₀ t₁) (ht : t ∈ Set.Icc t₀ t₁)
    {L : ℝ → Matrix (Fin q) (Fin n) ℝ}
    (hL : ∀ r c, DifferentiableAt ℝ (fun s ↦ L s r c) t) :
    HasDerivAt (fun s ↦ temporalOutput L (x s) s) (obsOutputLieDeriv A L k 1 (x t) t) t := by
  rw [obsOutputLieDeriv_one A k hL (x t), hasDerivAt_pi]; intro r
  have hxt := hasDerivAt_pi.mp (hx.2 t ht)
  have hsum : HasDerivAt (fun s ↦ ∑ c : Fin n, L s r c * x s c)
      (∑ c : Fin n, (deriv (fun s ↦ L s r c) t * x t c +
        L t r c * temporalHypergraphDrift A k (x t) t c)) t :=
    HasDerivAt.fun_sum fun c _ ↦ ((hL r c).hasDerivAt).mul (hxt c)
  have heq : (∑ c : Fin n, (deriv (fun s ↦ L s r c) t * x t c +
        L t r c * temporalHypergraphDrift A k (x t) t c)) =
      (L t *ᵥ temporalHypergraphDrift A k (x t) t +
        (Matrix.of fun r c ↦ deriv (fun s ↦ L s r c) t) *ᵥ x t) r := by
    rw [Finset.sum_add_distrib, add_comm]; rfl
  simpa only [temporalOutput_apply, Matrix.mulVec, dotProduct, heq] using hsum

/-- Indistinguishable initial states `x₀, x₁` on `[t₀, t₁]` have identical zeroth output Lie
derivatives at `t₀`. -/
theorem AreOutputsIndistinguishableOn.obsOutputLieDeriv_zero_eq {n q : ℕ}
    {A : (j : ℕ) → ℝ → CubicTensor j n ℝ} {L : ℝ → Matrix (Fin q) (Fin n) ℝ} {k : ℕ}
    {x₀ x₁ : Fin n → ℝ} {t₀ t₁ : ℝ}
    (hind : AreOutputsIndistinguishableOn A L k x₀ x₁ t₀ t₁) :
    obsOutputLieDeriv A L k 0 x₀ t₀ = obsOutputLieDeriv A L k 0 x₁ t₀ :=
  hind.temporalOutput_eq_at_start

/-- Indistinguishable initial states `x₀, x₁` on `[t₀, t₁]` have identical first output Lie
derivatives at `t₀` whenever `L` is differentiable at `t₀`. -/
theorem AreOutputsIndistinguishableOn.obsOutputLieDeriv_one_eq {n q : ℕ}
    {A : (j : ℕ) → ℝ → CubicTensor j n ℝ} {L : ℝ → Matrix (Fin q) (Fin n) ℝ} {k : ℕ}
    {x₀ x₁ : Fin n → ℝ} {t₀ t₁ : ℝ}
    (hind : AreOutputsIndistinguishableOn A L k x₀ x₁ t₀ t₁)
    (hL : ∀ r c, DifferentiableAt ℝ (fun s ↦ L s r c) t₀) :
    obsOutputLieDeriv A L k 1 x₀ t₀ = obsOutputLieDeriv A L k 1 x₁ t₀ := by
  rcases hind with ⟨xa, xb, hxa, hxb, h0, h1, hout⟩
  have ht₀ : t₀ ∈ Set.Icc t₀ t₁ := ⟨le_rfl, hxa.1.le⟩
  have hda := (hxa.hasDerivAt_temporalOutput ht₀ hL).hasDerivWithinAt (s := Set.Icc t₀ t₁)
  have hdb := (hxb.hasDerivAt_temporalOutput ht₀ hL).hasDerivWithinAt (s := Set.Icc t₀ t₁)
  have hda' := hda.congr (fun s hs ↦ (hout s hs).symm) (hout t₀ ht₀).symm
  rw [← h0, ← h1]
  exact (uniqueDiffOn_Icc hxa.1 t₀ ht₀).eq_deriv _ hda' hdb

/-- If the first-order output Lie-derivative pair `y ↦ (h₀(y, t₀), h₁(y, t₀))` is injective on a
neighborhood `U ∈ nhds x₀` and `L` is differentiable at `t₀`, then the temporal hypergraph output
system is locally weakly observable at `(x₀, t₀)`. -/
theorem isLocallyWeaklyObservableAt_of_injOn_obsOutputLieDeriv_zero_one {n q : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ)
    (x₀ : Fin n → ℝ) (t₀ : ℝ) {U : Set (Fin n → ℝ)} (hU : U ∈ nhds x₀)
    (hx₀ : x₀ ∈ U) (hL : ∀ r c, DifferentiableAt ℝ (fun s ↦ L s r c) t₀)
    (hinj : Set.InjOn
      (fun y ↦ (obsOutputLieDeriv A L k 0 y t₀, obsOutputLieDeriv A L k 1 y t₀)) U) :
    IsLocallyWeaklyObservableAt A L k x₀ t₀ :=
  ⟨U, hU, fun _ hx₁ _ _ hind ↦
    hinj hx₀ hx₁ (Prod.ext hind.obsOutputLieDeriv_zero_eq (hind.obsOutputLieDeriv_one_eq hL))⟩

/-- If `y ↦ (h₀(y, t₀), h₁(y, t₀))` is globally injective and `L` is differentiable at every
`t₀ > 0`, then the temporal hypergraph output system is globally weakly observable. -/
theorem isWeaklyObservable_of_injective_obsOutputLieDeriv_zero_one {n q : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) (L : ℝ → Matrix (Fin q) (Fin n) ℝ) (k : ℕ)
    (hL : ∀ t₀ > 0, ∀ r c, DifferentiableAt ℝ (fun s ↦ L s r c) t₀)
    (hinj : ∀ t₀ > 0, Function.Injective
      (fun y ↦ (obsOutputLieDeriv A L k 0 y t₀, obsOutputLieDeriv A L k 1 y t₀))) :
    IsWeaklyObservable A L k :=
  fun x₀ t₀ ht₀ ↦ isLocallyWeaklyObservableAt_of_injOn_obsOutputLieDeriv_zero_one A L k x₀ t₀
    Filter.univ_mem trivial (hL t₀ ht₀) (hinj t₀ ht₀).injOn

private lemma isOutputTrajectoryOn_hasDerivAt_const_mulVec_two {n q : ℕ}
    {A : (j : ℕ) → ℝ → CubicTensor j n ℝ} {A₂₀ : CubicTensor 2 n ℝ}
    (hA₂ : ∀ t, A 2 t = A₂₀) {x : ℝ → (Fin n → ℝ)} {t₀ t₁ t : ℝ}
    (hx : IsOutputTrajectoryOn A 2 x t₀ t₁) (ht : t ∈ Set.Icc t₀ t₁)
    (M : Matrix (Fin q) (Fin n) ℝ) :
    HasDerivAt (fun s ↦ M *ᵥ x s) ((M * A₂₀.toMatrix) *ᵥ x t) t := by
  rw [hasDerivAt_pi]; intro r
  have hxt := hasDerivAt_pi.mp (hx.2 t ht)
  have hsum : HasDerivAt (fun s ↦ ∑ c : Fin n, M r c * x s c)
      (∑ c : Fin n, M r c * temporalHypergraphDrift A 2 (x t) t c) t :=
    HasDerivAt.fun_sum fun c _ ↦ (hxt c).const_mul (M r c)
  have heq : (∑ c : Fin n, M r c * temporalHypergraphDrift A 2 (x t) t c) =
      ((M * A₂₀.toMatrix) *ᵥ x t) r := by
    change (M *ᵥ temporalHypergraphDrift A 2 (x t) t) r = ((M * A₂₀.toMatrix) *ᵥ x t) r
    rw [temporalHypergraphDrift_two, hA₂ t, Matrix.mulVec_mulVec]
  simpa only [Matrix.mulVec, dotProduct, heq] using hsum

private lemma areOutputsIndistinguishableOn_pow_mulVec_eq_two {n q : ℕ}
    {A : (j : ℕ) → ℝ → CubicTensor j n ℝ} {A₂₀ : CubicTensor 2 n ℝ}
    (hA₂ : ∀ t, A 2 t = A₂₀) (L₀ : Matrix (Fin q) (Fin n) ℝ)
    {x₀ x₁ : Fin n → ℝ} {t₀ t₁ : ℝ}
    (hind : AreOutputsIndistinguishableOn A (fun _ ↦ L₀) 2 x₀ x₁ t₀ t₁) (i : ℕ) :
    (L₀ * A₂₀.toMatrix ^ i) *ᵥ x₀ = (L₀ * A₂₀.toMatrix ^ i) *ᵥ x₁ := by
  rcases hind with ⟨xa, xb, hxa, hxb, h0, h1, hout⟩
  have hall : ∀ m : ℕ, ∀ t ∈ Set.Icc t₀ t₁,
      (L₀ * A₂₀.toMatrix ^ m) *ᵥ xa t = (L₀ * A₂₀.toMatrix ^ m) *ᵥ xb t := by
    intro m
    induction m with
    | zero => intro t ht; simpa [temporalOutput_def] using hout t ht
    | succ m ih =>
      intro t ht
      let M := L₀ * A₂₀.toMatrix ^ m
      have hda :=
        (isOutputTrajectoryOn_hasDerivAt_const_mulVec_two hA₂ hxa ht M).hasDerivWithinAt
          (s := Set.Icc t₀ t₁)
      have hdb :=
        (isOutputTrajectoryOn_hasDerivAt_const_mulVec_two hA₂ hxb ht M).hasDerivWithinAt
          (s := Set.Icc t₀ t₁)
      have hda' := hda.congr (fun s hs ↦ (ih s hs).symm) (ih t ht).symm
      have heq := (uniqueDiffOn_Icc hxa.1 t ht).eq_deriv _ hda' hdb
      simpa only [M, Matrix.mul_assoc, ← pow_succ] using heq
  simpa [h0, h1] using hall i t₀ ⟨le_rfl, hxa.1.le⟩

/-- **Global weak observability of time-invariant linear systems ($k = 2$) from full observability
rank**: if `A 2 t = A₂₀` and `L t = L₀` are time-independent and `lieObservabilityMatrix` has rank
`n`, then the system is globally weakly observable. -/
theorem isWeaklyObservable_of_lieObservabilityMatrix_rank_eq_two {n q : ℕ}
    (A : (j : ℕ) → ℝ → CubicTensor j n ℝ) {A₂₀ : CubicTensor 2 n ℝ}
    (hA₂ : ∀ t, A 2 t = A₂₀) (L₀ : Matrix (Fin q) (Fin n) ℝ)
    (xref : Fin n → ℝ) (tref : ℝ)
    (hrank : (lieObservabilityMatrix A (fun _ ↦ L₀) 2 xref tref).rank = n) :
    IsWeaklyObservable A (fun _ ↦ L₀) 2 := by
  have hA₂_smooth : ∀ idx, ContDiff ℝ ∞ (fun s ↦ A 2 s idx) := by
    intro idx; simp_rw [hA₂]; exact contDiff_const
  have hL_smooth : ∀ r c, ContDiff ℝ ∞ (fun _ : ℝ ↦ L₀ r c) := fun _ _ ↦ contDiff_const
  rw [lieObservabilityMatrix_two_eq_linearObservabilityMatrix A (fun _ ↦ L₀)
    hA₂_smooth hL_smooth, show A 2 = fun _ ↦ A₂₀ from funext hA₂] at hrank
  have hinj : Function.Injective
      (linearObservabilityMatrix (fun _ ↦ A₂₀) (fun _ ↦ L₀) tref).mulVec := by
    have hiff := Matrix.rank_eq_card_iff_mulVec_injective
      (linearObservabilityMatrix (fun _ ↦ A₂₀) (fun _ ↦ L₀) tref)
    rw [Fintype.card_fin] at hiff
    exact hiff.mp hrank
  intro x₀ t₀ _
  refine ⟨Set.univ, Filter.univ_mem, fun x₁ _ t₁ _ hind ↦ hinj (funext fun p ↦ ?_)⟩
  change ((linearObsBlock (fun _ ↦ A₂₀) (fun _ ↦ L₀) p.1.val tref) *ᵥ x₀) p.2 =
    ((linearObsBlock (fun _ ↦ A₂₀) (fun _ ↦ L₀) p.1.val tref) *ᵥ x₁) p.2
  rw [linearObsBlock_const]
  exact congrFun (areOutputsIndistinguishableOn_pow_mulVec_eq_two hA₂ L₀ hind p.1.val) p.2

/-- Adjacency matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ of the 2-node, 1-edge 2-uniform
graph $e = \{0, 1\}$. -/
def errataObsMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]

/-- Order-2 symmetric adjacency tensor of the 2-node, 1-edge 2-uniform graph $e = \{0, 1\}$. -/
def errataObsA₂ : CubicTensor 2 2 ℝ := CubicTensor.ofMatrix errataObsMat

/-- Static-in-time multi-order tensor family for the 2-node, 1-edge 2-uniform graph ($k = 2$). -/
def errataObsA (j : ℕ) (_ : ℝ) : CubicTensor j 2 ℝ :=
  if h : j = 2 then h ▸ errataObsA₂ else 0

/-- Single-node sensor output matrix $\mathbf{L}_0 = \begin{pmatrix} 1 & 0 \end{pmatrix}$ observing
node $0$. -/
def errataObsL₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]

/-- Constant time-varying output matrix $\mathbf{L}(t) = \begin{pmatrix} 1 & 0 \end{pmatrix}$. -/
def errataObsL (_ : ℝ) : Matrix (Fin 1) (Fin 2) ℝ := errataObsL₀

/-- `errataObsA₂` coincides with the unit-weight 2-uniform hyperedge tensor
`edgeWeightedTensor {Finset.univ} 1` of the single edge $e = \{0, 1\}$. -/
theorem errataObsA₂_eq_edgeWeightedTensor :
    errataObsA₂ = edgeWeightedTensor ({Finset.univ} : Finset (Finset (Fin 2))) 1 := by
  funext idx
  generalize hi0 : idx 0 = i0; generalize hi1 : idx 1 = i1
  rw [show idx = ![i0, i1] from funext fun l ↦ by fin_cases l <;> assumption]
  fin_cases i0 <;> fin_cases i1
  · exact (ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by decide)).symm
  · exact (ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h).symm
  · exact (ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h).symm
  · exact (ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by decide)).symm

/-- The counterexample tensor family `errataObsA` is symmetric up to order $k = 2$. -/
theorem isSymmetricTemporalFamily_errataObsA : IsSymmetricTemporalFamily errataObsA 2 := by
  intro j hj t
  have hj2 : j = 2 := le_antisymm (Finset.mem_Icc.mp hj).2 (Finset.mem_Icc.mp hj).1
  subst hj2
  change errataObsA₂.IsSymmetric
  rw [errataObsA₂_eq_edgeWeightedTensor]
  exact isSymmetric_edgeWeightedTensor _ _

/-- The 2-node, 1-edge 2-uniform graph with sensor at node $0$ has full repaired Lie-derivative
observability rank $2$ at every state `x` and time `t`. -/
theorem lieObservabilityMatrix_errataObs_rank (x : Fin 2 → ℝ) (t : ℝ) :
    (lieObservabilityMatrix errataObsA errataObsL 2 x t).rank = 2 := by
  rw [lieObservabilityMatrix_two_eq_linearObservabilityMatrix errataObsA errataObsL
    (fun _ ↦ contDiff_const) (fun _ _ ↦ contDiff_const)]
  have hiff := Matrix.rank_eq_card_iff_mulVec_injective
    (linearObservabilityMatrix (errataObsA 2) errataObsL t)
  rw [Fintype.card_fin] at hiff
  rw [hiff]
  intro v w hvw
  have hA2 : errataObsA 2 = fun _ ↦ errataObsA₂ := rfl
  have hL : errataObsL = fun _ ↦ errataObsL₀ := rfl
  have h0 := congrFun hvw (0, 0)
  have h1 := congrFun hvw (1, 0)
  simp only [Matrix.mulVec, dotProduct, linearObservabilityMatrix_apply, hA2, hL,
    linearObsBlock_const, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    errataObsL₀, errataObsA₂, errataObsMat, CubicTensor.toMatrix_ofMatrix,
    Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_two] at h0 h1
  norm_num at h0 h1
  funext i; fin_cases i <;> assumption

/-- The 2-node, 1-edge 2-uniform graph with sensor at node $0$ is globally weakly observable. -/
theorem isWeaklyObservable_errataObs : IsWeaklyObservable errataObsA errataObsL 2 :=
  isWeaklyObservable_of_lieObservabilityMatrix_rank_eq_two errataObsA (fun _ ↦ rfl) errataObsL₀ 0 0
    (lieObservabilityMatrix_errataObs_rank 0 0)

/-- In contrast, the literal observability matrix `paperObservabilityMatrix` from line 378 of the
paper has rank $1 < 2$ at every state `x` and time `t` on `(errataObsA, errataObsL)`. -/
theorem paperObservabilityMatrix_errataObs_rank (x : Fin 2 → ℝ) (t : ℝ) :
    (paperObservabilityMatrix errataObsA errataObsL 2 x t).rank = 1 := by
  let M := paperObservabilityMatrix errataObsA errataObsL 2 x t
  have hle : M.rank ≤ 2 := by simpa using M.rank_le_card_width
  have hne2 : M.rank ≠ 2 := by
    have hiff := Matrix.rank_eq_card_iff_mulVec_injective M
    rw [Fintype.card_fin] at hiff
    rw [ne_eq, hiff]
    intro hinj
    have hker : M *ᵥ ![0, 1] = M *ᵥ 0 := by
      funext ⟨i, r⟩; fin_cases r; fin_cases i
      · simp [M, paperObservabilityMatrix_apply, paperObsBlock_zero, errataObsL, errataObsL₀,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp [M, paperObservabilityMatrix_apply, errataObsL, Matrix.mulVec, dotProduct]
    have hne : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
      have h1 : (![0, 1] : Fin 2 → ℝ) 1 = 0 := congrFun h 1
      norm_num at h1
    exact hne (hinj hker)
  have hne0 : M.rank ≠ 0 := by
    intro h0
    rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
    have hv : M.mulVecLin ![1, 0] = 0 := by rw [h0]; rfl
    have h00 : (M *ᵥ ![1, 0]) (0, 0) = 0 := congrFun hv (0, 0)
    have h00' : (M *ᵥ ![1, 0]) (0, 0) = 1 := by
      simp [M, paperObservabilityMatrix_apply, paperObsBlock_zero, errataObsL, errataObsL₀,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linarith
  generalize hr : M.rank = r at hle hne2 hne0
  omega

/-! ### Section 4: Sensor Nodes and Minimum Number of Sensor Nodes (MNSN) -/

/-- Time-independent diagonal sensor indicator matrix $\mathbf{L}_S \in \mathbb{R}^{n \times n}$ for
a candidate sensor node subset `S : Finset (Fin n)`, with $1$ on diagonal entries $i \in S$ and
$0$ otherwise. -/
def sensorFullMatrix {n : ℕ} (S : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ if i ∈ S then 1 else 0
lemma sensorFullMatrix_def {n : ℕ} (S : Finset (Fin n)) :
    sensorFullMatrix S = Matrix.diagonal fun i ↦ if i ∈ S then 1 else 0 := rfl
@[simp, grind =] theorem sensorFullMatrix_apply {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) :
    sensorFullMatrix S i j = if i = j then (if i ∈ S then 1 else 0) else 0 := by
  simp [sensorFullMatrix, Matrix.diagonal_apply]
@[simp] theorem sensorFullMatrix_empty {n : ℕ} :
    sensorFullMatrix (∅ : Finset (Fin n)) = 0 := by
  ext i j; simp [sensorFullMatrix_apply]
@[simp] theorem sensorFullMatrix_univ {n : ℕ} :
    sensorFullMatrix (Finset.univ : Finset (Fin n)) = 1 := by
  simp [sensorFullMatrix_def]

/-- Observability matrix rank $\mathrm{rank}(\mathbf{O}(\mathbf{x}, t, S))$ achieved by placing
sensors on the node subset `S : Finset (Fin n)` at state `x` and time `t`. -/
noncomputable def sensorObservabilityRank {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (k : ℕ) (S : Finset (Fin n)) (x : Fin n → ℝ) (t : ℝ) : ℕ :=
  (lieObservabilityMatrix A (fun _ ↦ sensorFullMatrix S) k x t).rank
lemma sensorObservabilityRank_def {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (k : ℕ) (S : Finset (Fin n)) (x : Fin n → ℝ) (t : ℝ) :
    sensorObservabilityRank A k S x t =
      (lieObservabilityMatrix A (fun _ ↦ sensorFullMatrix S) k x t).rank := rfl

/-- Greedy marginal rank gain
$\Delta(\mathbf{O}(\mathbf{x}, t, S), v) = \mathrm{rank}(\mathbf{O}(\mathbf{x}, t, S \cup \{v\})) -
\mathrm{rank}(\mathbf{O}(\mathbf{x}, t, S))$ of adding candidate sensor node `v` to `S`. -/
noncomputable def sensorDeltaRank {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (k : ℕ) (S : Finset (Fin n)) (v : Fin n) (x : Fin n → ℝ) (t : ℝ) : ℕ :=
  sensorObservabilityRank A k (insert v S) x t - sensorObservabilityRank A k S x t
lemma sensorDeltaRank_def {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (k : ℕ) (S : Finset (Fin n)) (v : Fin n) (x : Fin n → ℝ) (t : ℝ) :
    sensorDeltaRank A k S v x t =
      sensorObservabilityRank A k (insert v S) x t - sensorObservabilityRank A k S x t := rfl
@[simp] theorem sensorDeltaRank_of_mem {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (k : ℕ) {S : Finset (Fin n)} {v : Fin n} (hv : v ∈ S) (x : Fin n → ℝ) (t : ℝ) :
    sensorDeltaRank A k S v x t = 0 := by
  simp [sensorDeltaRank_def, Finset.insert_eq_of_mem hv]

/-- A sensor subset `S : Finset (Fin n)` achieves full observability rank at `(x, t)` if
`sensorObservabilityRank A k S x t = n`. -/
def IsFullRankSensorSet {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (k : ℕ) (S : Finset (Fin n)) (x : Fin n → ℝ) (t : ℝ) : Prop :=
  sensorObservabilityRank A k S x t = n
lemma isFullRankSensorSet_def {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (k : ℕ) (S : Finset (Fin n)) (x : Fin n → ℝ) (t : ℝ) :
    IsFullRankSensorSet A k S x t = (sensorObservabilityRank A k S x t = n) := rfl
@[simp, grind =] theorem isFullRankSensorSet_iff {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (k : ℕ) (S : Finset (Fin n)) (x : Fin n → ℝ) (t : ℝ) :
    IsFullRankSensorSet A k S x t ↔ sensorObservabilityRank A k S x t = n := Iff.rfl

/-- Minimum Number of Sensor Nodes (MNSN) at `(x, t)`: the minimum cardinality of a sensor subset
`S : Finset (Fin n)` achieving full observability rank `n`. -/
noncomputable def minSensorNodeCount {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (k : ℕ) (x : Fin n → ℝ) (t : ℝ) : ℕ :=
  sInf {c : ℕ | ∃ S : Finset (Fin n), S.card = c ∧ IsFullRankSensorSet A k S x t}
lemma minSensorNodeCount_def {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (k : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    minSensorNodeCount A k x t =
      sInf {c : ℕ | ∃ S : Finset (Fin n), S.card = c ∧ IsFullRankSensorSet A k S x t} := rfl

/-- The observability rank of any sensor subset `S` is at most the number of nodes `n`. -/
theorem sensorObservabilityRank_le_n {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (k : ℕ) (S : Finset (Fin n)) (x : Fin n → ℝ) (t : ℝ) :
    sensorObservabilityRank A k S x t ≤ n := by
  simpa [sensorObservabilityRank_def] using
    (lieObservabilityMatrix A (fun _ ↦ sensorFullMatrix S) k x t).rank_le_card_width

/-- Observing all `n` nodes (`S = Finset.univ`) always yields full observability rank `n`. -/
@[simp] theorem sensorObservabilityRank_univ {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (k : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    sensorObservabilityRank A k Finset.univ x t = n := by
  rw [sensorObservabilityRank_def]
  have hiff := Matrix.rank_eq_card_iff_mulVec_injective
    (lieObservabilityMatrix A (fun _ ↦ sensorFullMatrix Finset.univ) k x t)
  rw [Fintype.card_fin] at hiff
  rw [hiff]
  intro v w hvw; funext i
  let i₀ : Fin n := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  have hi := congrFun hvw (i₀, i)
  have hval : ∀ u : Fin n → ℝ,
      ((lieObservabilityMatrix A (fun _ ↦ sensorFullMatrix Finset.univ) k x t) *ᵥ u) (i₀, i) =
        u i := fun u ↦ by
    change ((lieObsBlock A (fun _ ↦ sensorFullMatrix Finset.univ) k 0 x t) *ᵥ u) i = u i
    rw [lieObsBlock_zero, sensorFullMatrix_univ, Matrix.one_mulVec]
  rwa [hval v, hval w] at hi

/-- The full vertex set `Finset.univ` is always a full-rank sensor set. -/
theorem isFullRankSensorSet_univ {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (k : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    IsFullRankSensorSet A k Finset.univ x t :=
  sensorObservabilityRank_univ A k x t

/-- The minimum number of sensor nodes (MNSN) is at most `n`. -/
theorem minSensorNodeCount_le_n {n : ℕ} (A : (j : ℕ) → ℝ → CubicTensor j n ℝ)
    (k : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    minSensorNodeCount A k x t ≤ n := by
  rw [minSensorNodeCount_def]
  exact Nat.sInf_le ⟨Finset.univ, by simp, isFullRankSensorSet_univ A k x t⟩

end Papers.arxiv_2408_12085
