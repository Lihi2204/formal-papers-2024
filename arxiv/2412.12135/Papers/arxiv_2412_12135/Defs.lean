module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleena Thomas, Abhijith Ajayakumar, Raju K.
   George, "Controllability of a Class of Nonlinear Networked Systems", arXiv:2412.12135v1 (2024),
   https://arxiv.org/abs/2412.12135v1 (published in Mathematics of Control, Signals, and Systems,
   2026, DOI: https://doi.org/10.1007/s00498-026-00463-x). Original e-print copyright (c) 2024
   Aleena Thomas, Abhijith Ajayakumar, Raju K. George, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import Mathlib.Data.Matrix.Block

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Heterogeneous Nonlinear Networked Control Systems and Solution Operator (`arXiv:2412.12135v1`)

Definitions and foundational equivalences for the nonlinearly perturbed heterogeneous networked
linear control system studied in Thomas--Ajayakumar--George (`arXiv:2412.12135v1`):

1. **Network aggregation (Section 1)**: aggregated state matrix
   $\mathcal{A} = \mathrm{blockdiag}\{A_i\} + (\beta_{ij} H_i C_j)_{i,j}$, aggregated input
   matrix $\mathcal{B} = \mathrm{blockdiag}\{\delta_i B_i\}$, and aggregated nonlinear perturbation
   $F(t, X)$.
2. **Node-wise and compact ODE dynamics (Eqs. (1) and (2))**: exact equivalence
   between the coupled node-wise differential/mild equations and the compact system
   $\dot{X} = \mathcal{A} X + \mathcal{B} U + F(t, X)$, together with complete state-to-state
   controllability on $[t_0, t_1]$.
3. **State transition, continuous-time Gramian, steering control, and solution map (Section 2,
   Eq. (3))**: $\Phi(t, \tau) = e^{(t - \tau)\mathcal{A}}$, the controllability Gramian
   $\mathbb{W}$ bridged to `Matrix.weightedControllabilityGramian`, feedback control $\tilde{u}$,
   solution operator $\mathcal{K}$, and both the paper contraction factor $M$ and the repaired
   factor $M_{\mathrm{rep}}$.

## Main declarations

* `aggregatedStateMatrix`, `aggregatedInputMatrix`, `aggregatedNonlinearity`, `nodeSlice`,
  `assembleNodes`: block-aggregated networked system operators and node projections.
* `IsNodewiseClassicalSolution`, `IsCompactClassicalSolution`, `IsCompactMildSolution`,
  `IsNodewiseMildSolution`, `IsCompactControllable`, `IsNodewiseControllable`: classical and mild
  solution predicates, exact node-wise/compact equivalences, and controllability definitions.
* `stateTransitionMatrix`, `continuousTimeGramian`, `steeringMultiplier`, `steeringControl`,
  `solutionMap`: variation-of-constants propagator, Gramian invertibility from
  `Matrix.IsControllable`, feedback steering law, and fixed-point operator $\mathcal{K}$.
* `paperContractionFactor`, `repairedContractionFactor`: contraction constants from Theorem 2.1
  and the corrected bound restoring the $(t_1 - t_0)$ horizon factor.

## Source correspondence

* `main.tex` (`arXiv:2412.12135v1`):
  - Section 1 (Eqs. (1) and (2)): `aggregatedStateMatrix`,
    `aggregatedInputMatrix`, `aggregatedNonlinearity`, `IsNodewiseClassicalSolution`,
    `IsCompactClassicalSolution`, `isNodewiseClassicalSolution_iff_isCompactClassicalSolution`,
    `IsNodewiseMildSolution`, `IsCompactMildSolution`,
    `isNodewiseMildSolution_iff_isCompactMildSolution`, `IsCompactControllable`,
    `IsNodewiseControllable`, `isNodewiseControllable_iff_isCompactControllable`.
  - Section 2 (Eq. (3), Theorem 2.1): `stateTransitionMatrix`,
    `continuousTimeGramian`, `posDef_continuousTimeGramian_of_isControllable`,
    `isUnit_continuousTimeGramian_of_isControllable`, `steeringMultiplier`, `steeringControl`,
    `solutionMap`, `paperContractionFactor`, `repairedContractionFactor`.
-/

public section

namespace Papers.arxiv_2412_12135

open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator

/-! ### 1. Node slices and continuous linear projections -/

section NodeSlices

variable {ι : Type*} {d : ι → Type*}

/-- Project a sigma-indexed vector `X : (Σ i, d i) → ℝ` onto node `i : ι`. -/
def nodeSlice (X : (Σ i, d i) → ℝ) (i : ι) : d i → ℝ :=
  fun a ↦ X ⟨i, a⟩

/-- Equational unfolding of `nodeSlice`. -/
lemma nodeSlice_def (X : (Σ i, d i) → ℝ) (i : ι) :
    nodeSlice X i = fun a ↦ X ⟨i, a⟩ := by
  rfl

/-- Pointwise evaluation of `nodeSlice`. -/
@[simp, grind =]
lemma nodeSlice_apply (X : (Σ i, d i) → ℝ) (i : ι) (a : d i) :
    nodeSlice X i a = X ⟨i, a⟩ := by
  rfl

/-- Additivity of `nodeSlice`. -/
@[simp]
lemma nodeSlice_add (X Y : (Σ i, d i) → ℝ) (i : ι) :
    nodeSlice (X + Y) i = nodeSlice X i + nodeSlice Y i := by
  rfl

/-- Scalar homogeneity of `nodeSlice`. -/
@[simp]
lemma nodeSlice_smul (c : ℝ) (X : (Σ i, d i) → ℝ) (i : ι) :
    nodeSlice (c • X) i = c • nodeSlice X i := by
  rfl

/-- Zero preservation of `nodeSlice`. -/
@[simp]
lemma nodeSlice_zero (i : ι) :
    nodeSlice (0 : (Σ j, d j) → ℝ) i = 0 := by
  rfl

/-- Assemble node-wise vectors `x : ∀ i, d i → ℝ` into a sigma-indexed vector. -/
def assembleNodes (x : ∀ i, d i → ℝ) : (Σ i, d i) → ℝ :=
  fun ⟨i, a⟩ ↦ x i a

/-- Equational unfolding of `assembleNodes`. -/
lemma assembleNodes_def (x : ∀ i, d i → ℝ) :
    assembleNodes x = fun ⟨i, a⟩ ↦ x i a := by
  rfl

/-- Pointwise evaluation of `assembleNodes`. -/
@[simp, grind =]
lemma assembleNodes_apply (x : ∀ i, d i → ℝ) (i : ι) (a : d i) :
    assembleNodes x ⟨i, a⟩ = x i a := by
  rfl

/-- Projecting an assembled node family recovers the `i`-th node vector. -/
@[simp]
lemma nodeSlice_assembleNodes (x : ∀ i, d i → ℝ) (i : ι) :
    nodeSlice (assembleNodes x) i = x i := by
  rfl

/-- Assembling all node slices recovers the original sigma-indexed vector. -/
@[simp]
lemma assembleNodes_nodeSlice (X : (Σ i, d i) → ℝ) :
    assembleNodes (nodeSlice X) = X := by
  ext ⟨i, a⟩
  rfl

private lemma continuousOn_iff_nodeSlice (X : ℝ → (Σ i, d i) → ℝ) (s : Set ℝ) :
    ContinuousOn X s ↔ ∀ i : ι, ContinuousOn (fun t ↦ nodeSlice (X t) i) s := by
  constructor
  · intro hX i
    rw [continuousOn_pi]
    intro a
    exact (continuous_apply ⟨i, a⟩).comp_continuousOn hX
  · intro hnode
    rw [continuousOn_pi]
    rintro ⟨i, a⟩
    exact (continuous_apply a).comp_continuousOn (hnode i)

private lemma hasDerivAt_iff_nodeSlice (X : ℝ → (Σ i, d i) → ℝ)
    (X' : (Σ i, d i) → ℝ) (t : ℝ) :
    HasDerivAt X X' t ↔ ∀ i : ι, HasDerivAt (fun s ↦ nodeSlice (X s) i) (nodeSlice X' i) t := by
  rw [hasDerivAt_pi]
  constructor
  · intro h i
    rw [hasDerivAt_pi]
    exact fun a ↦ h ⟨i, a⟩
  · intro h ⟨i, a⟩
    exact (hasDerivAt_pi.mp (h i)) a

end NodeSlices

section NodeSliceCLM

variable {ι : Type*} [Fintype ι] {d : ι → Type*} [∀ j, Fintype (d j)]

/-- Continuous linear map projecting `((Σ j, d j) → ℝ)` onto node `i`. -/
noncomputable def nodeSliceCLM (i : ι) : ((Σ j, d j) → ℝ) →L[ℝ] (d i → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ nodeSlice X i
      map_add' := fun _ _ ↦ by rfl
      map_smul' := fun _ _ ↦ by rfl }

/-- Evaluation of `nodeSliceCLM`. -/
@[simp]
lemma nodeSliceCLM_apply (i : ι) (X : (Σ j, d j) → ℝ) :
    nodeSliceCLM i X = nodeSlice X i := by
  rfl

end NodeSliceCLM

section NodeEmbedCLM

variable {ι : Type*} [DecidableEq ι] {d : ι → Type*}

/-- Continuous linear map embedding node `i` into `((Σ j, d j) → ℝ)` by zero-padding. -/
noncomputable def nodeEmbedCLM (i : ι) [Fintype (d i)] :
    (d i → ℝ) →L[ℝ] ((Σ j, d j) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ⟨j, a⟩ ↦ if h : j = i then v (h ▸ a) else 0
      map_add' := fun v w ↦ by
        ext ⟨j, a⟩
        by_cases h : j = i
        · subst h; simp
        · simp [h]
      map_smul' := fun c v ↦ by
        ext ⟨j, a⟩
        by_cases h : j = i
        · subst h; simp
        · simp [h] }

/-- Evaluation of `nodeEmbedCLM` at the `i`-th block. -/
@[simp]
lemma nodeEmbedCLM_apply_self (i : ι) [Fintype (d i)] (v : d i → ℝ) :
    nodeSlice (nodeEmbedCLM i v) i = v := by
  ext a
  simp [nodeEmbedCLM]

/-- Evaluation of `nodeEmbedCLM` on an arbitrary node coordinate. -/
@[simp]
lemma nodeEmbedCLM_apply (i j : ι) [Fintype (d i)] (v : d i → ℝ) (a : d j) :
    nodeEmbedCLM i v ⟨j, a⟩ = if h : j = i then v (h ▸ a) else 0 := by
  rfl

end NodeEmbedCLM

/-! ### 2. Networked system aggregation -/

section NetworkAggregation

variable {ι : Type*} {n : ι → Type*} {p : ι → Type*} {m : Type*}

/-- Aggregated state matrix $\mathcal{A} = \mathrm{blockdiag}\{A_i\} + (\beta_{ij} H_i C_j)$ of
the heterogeneous networked linear part. -/
def aggregatedStateMatrix [DecidableEq ι] [Fintype m]
    (A : ∀ i, Matrix (n i) (n i) ℝ) (C : ∀ i, Matrix m (n i) ℝ)
    (H : ∀ i, Matrix (n i) m ℝ) (β : ι → ι → ℝ) :
    Matrix (Σ i, n i) (Σ i, n i) ℝ :=
  Matrix.blockDiagonal' A +
    Matrix.of fun (ia jb : Σ i, n i) ↦ β ia.1 jb.1 * (H ia.1 * C jb.1) ia.2 jb.2

/-- Equational unfolding of `aggregatedStateMatrix`. -/
lemma aggregatedStateMatrix_def [DecidableEq ι] [Fintype m]
    (A : ∀ i, Matrix (n i) (n i) ℝ) (C : ∀ i, Matrix m (n i) ℝ)
    (H : ∀ i, Matrix (n i) m ℝ) (β : ι → ι → ℝ) :
    aggregatedStateMatrix A C H β =
      Matrix.blockDiagonal' A +
        Matrix.of fun (ia jb : Σ i, n i) ↦ β ia.1 jb.1 * (H ia.1 * C jb.1) ia.2 jb.2 := by
  rfl

/-- Entrywise evaluation of `aggregatedStateMatrix`. -/
@[simp, grind =]
lemma aggregatedStateMatrix_apply [DecidableEq ι] [Fintype m]
    (A : ∀ i, Matrix (n i) (n i) ℝ) (C : ∀ i, Matrix m (n i) ℝ)
    (H : ∀ i, Matrix (n i) m ℝ) (β : ι → ι → ℝ) (i j : ι) (a : n i) (b : n j) :
    aggregatedStateMatrix A C H β ⟨i, a⟩ ⟨j, b⟩ =
      (if h : i = j then A i a (h.symm ▸ b) else 0) + β i j * (H i * C j) a b := by
  by_cases h : i = j
  · subst h
    simp [aggregatedStateMatrix_def]
  · simp [aggregatedStateMatrix_def, Matrix.blockDiagonal'_apply_ne, h]

/-- Block-wise action of `aggregatedStateMatrix` on a sigma-indexed state vector. -/
theorem aggregatedStateMatrix_mulVec [Fintype ι] [DecidableEq ι] [∀ i, Fintype (n i)] [Fintype m]
    (A : ∀ i, Matrix (n i) (n i) ℝ) (C : ∀ i, Matrix m (n i) ℝ)
    (H : ∀ i, Matrix (n i) m ℝ) (β : ι → ι → ℝ) (X : (Σ i, n i) → ℝ) (i : ι) :
    nodeSlice (aggregatedStateMatrix A C H β *ᵥ X) i =
      A i *ᵥ nodeSlice X i + ∑ j : ι, β i j • ((H i * C j) *ᵥ nodeSlice X j) := by
  ext a
  rw [nodeSlice_apply, Pi.add_apply, Finset.sum_apply]
  simp only [Matrix.mulVec, dotProduct, aggregatedStateMatrix_apply, add_mul,
    Finset.sum_add_distrib, Fintype.sum_sigma, Pi.smul_apply, smul_eq_mul]
  congr 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [mul_assoc, nodeSlice_apply]

/-- Aggregated input matrix $\mathcal{B} = \mathrm{blockdiag}\{\delta_i B_i\}$ matching the
node-wise control terms $\delta_i B_i u_i$. -/
def aggregatedInputMatrix [DecidableEq ι] (B : ∀ i, Matrix (n i) (p i) ℝ) (δ : ι → ℝ) :
    Matrix (Σ i, n i) (Σ i, p i) ℝ :=
  Matrix.blockDiagonal' fun i ↦ δ i • B i

/-- Equational unfolding of `aggregatedInputMatrix`. -/
lemma aggregatedInputMatrix_def [DecidableEq ι] (B : ∀ i, Matrix (n i) (p i) ℝ) (δ : ι → ℝ) :
    aggregatedInputMatrix B δ = Matrix.blockDiagonal' fun i ↦ δ i • B i := by
  rfl

/-- Entrywise evaluation of `aggregatedInputMatrix`. -/
@[simp, grind =]
lemma aggregatedInputMatrix_apply [DecidableEq ι] (B : ∀ i, Matrix (n i) (p i) ℝ) (δ : ι → ℝ)
    (i j : ι) (a : n i) (b : p j) :
    aggregatedInputMatrix B δ ⟨i, a⟩ ⟨j, b⟩ =
      if h : i = j then δ i * B i a (h.symm ▸ b) else 0 := by
  by_cases h : i = j
  · subst h
    simp [aggregatedInputMatrix_def]
  · simp [aggregatedInputMatrix_def, Matrix.blockDiagonal'_apply_ne, h]

/-- When every node receives unit external control ($\delta_i = 1$), `aggregatedInputMatrix` reduces
to `Matrix.blockDiagonal' B`. -/
lemma aggregatedInputMatrix_ones [DecidableEq ι] (B : ∀ i, Matrix (n i) (p i) ℝ) :
    aggregatedInputMatrix B (fun _ ↦ 1) = Matrix.blockDiagonal' B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.blockDiagonal'_apply_ne, h]

/-- Block-wise action of `aggregatedInputMatrix` on a sigma-indexed control vector. -/
theorem aggregatedInputMatrix_mulVec [Fintype ι] [DecidableEq ι] [∀ i, Fintype (p i)]
    (B : ∀ i, Matrix (n i) (p i) ℝ) (δ : ι → ℝ) (U : (Σ i, p i) → ℝ) (i : ι) :
    nodeSlice (aggregatedInputMatrix B δ *ᵥ U) i = δ i • (B i *ᵥ nodeSlice U i) := by
  ext a
  rw [nodeSlice_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.mulVec, dotProduct, aggregatedInputMatrix_apply, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp [Finset.mul_sum, mul_assoc]
  · intro j _ hji
    simp [Ne.symm hji]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Aggregated nonlinear perturbation $F(t, X) = [f_1(t, x_1), \dots, f_N(t, x_N)]^\top$. -/
def aggregatedNonlinearity (f : ∀ i, ℝ → (n i → ℝ) → (n i → ℝ)) (t : ℝ)
    (X : (Σ i, n i) → ℝ) : (Σ i, n i) → ℝ :=
  fun ⟨i, a⟩ ↦ f i t (nodeSlice X i) a

/-- Equational unfolding of `aggregatedNonlinearity`. -/
lemma aggregatedNonlinearity_def (f : ∀ i, ℝ → (n i → ℝ) → (n i → ℝ)) (t : ℝ)
    (X : (Σ i, n i) → ℝ) :
    aggregatedNonlinearity f t X = fun ⟨i, a⟩ ↦ f i t (nodeSlice X i) a := by
  rfl

/-- Block-wise evaluation of `aggregatedNonlinearity`. -/
@[simp, grind =]
lemma aggregatedNonlinearity_apply (f : ∀ i, ℝ → (n i → ℝ) → (n i → ℝ)) (t : ℝ)
    (X : (Σ i, n i) → ℝ) (i : ι) :
    nodeSlice (aggregatedNonlinearity f t X) i = f i t (nodeSlice X i) := by
  rfl

end NetworkAggregation

/-! ### 3. Node-wise and compact ODE solutions and controllability -/

section CompactSolutions

/-- Classical solution of the compact nonlinear ODE $\dot{X} = \mathcal{A} X + \mathcal{B} U +
F(t, X)$ on $[t_0, t_1]$: $X$ and $U$ are continuous on $[t_0, t_1]$, and for every
$t \in (t_0, t_1)$, $\dot{X}(t) = \mathcal{A} X(t) + \mathcal{B} U(t) + F(t, X(t))$. -/
def IsCompactClassicalSolution {d q : Type*} [Fintype d] [Fintype q]
    (𝒜 : Matrix d d ℝ) (ℬ : Matrix d q ℝ) (F : ℝ → (d → ℝ) → (d → ℝ)) (t₀ t₁ : ℝ)
    (X : ℝ → d → ℝ) (U : ℝ → q → ℝ) : Prop :=
  t₀ ≤ t₁ ∧
    ContinuousOn X (Icc t₀ t₁) ∧
    ContinuousOn U (Icc t₀ t₁) ∧
    ∀ t ∈ Ioo t₀ t₁, HasDerivAt X (𝒜 *ᵥ X t + ℬ *ᵥ U t + F t (X t)) t

/-- Characterization expanding `IsCompactClassicalSolution`. -/
lemma isCompactClassicalSolution_iff {d q : Type*} [Fintype d] [Fintype q]
    (𝒜 : Matrix d d ℝ) (ℬ : Matrix d q ℝ) (F : ℝ → (d → ℝ) → (d → ℝ)) (t₀ t₁ : ℝ)
    (X : ℝ → d → ℝ) (U : ℝ → q → ℝ) :
    IsCompactClassicalSolution 𝒜 ℬ F t₀ t₁ X U ↔
      t₀ ≤ t₁ ∧ ContinuousOn X (Icc t₀ t₁) ∧ ContinuousOn U (Icc t₀ t₁) ∧
        ∀ t ∈ Ioo t₀ t₁, HasDerivAt X (𝒜 *ᵥ X t + ℬ *ᵥ U t + F t (X t)) t := by
  rfl

/-- Integral (mild) solution of the compact nonlinear ODE on $[t_0, t_1]$. -/
def IsCompactMildSolution {d q : Type*} [Fintype d] [Fintype q]
    (𝒜 : Matrix d d ℝ) (ℬ : Matrix d q ℝ) (F : ℝ → (d → ℝ) → (d → ℝ)) (t₀ t₁ : ℝ)
    (X : ℝ → d → ℝ) (U : ℝ → q → ℝ) : Prop :=
  t₀ ≤ t₁ ∧
    ContinuousOn X (Icc t₀ t₁) ∧
    IntervalIntegrable (fun s ↦ 𝒜 *ᵥ X s + ℬ *ᵥ U s + F s (X s)) volume t₀ t₁ ∧
    ∀ t ∈ Icc t₀ t₁, X t = X t₀ + ∫ s in t₀..t, (𝒜 *ᵥ X s + ℬ *ᵥ U s + F s (X s))

/-- Characterization expanding `IsCompactMildSolution`. -/
lemma isCompactMildSolution_iff {d q : Type*} [Fintype d] [Fintype q]
    (𝒜 : Matrix d d ℝ) (ℬ : Matrix d q ℝ) (F : ℝ → (d → ℝ) → (d → ℝ)) (t₀ t₁ : ℝ)
    (X : ℝ → d → ℝ) (U : ℝ → q → ℝ) :
    IsCompactMildSolution 𝒜 ℬ F t₀ t₁ X U ↔
      t₀ ≤ t₁ ∧ ContinuousOn X (Icc t₀ t₁) ∧
        IntervalIntegrable (fun s ↦ 𝒜 *ᵥ X s + ℬ *ᵥ U s + F s (X s)) volume t₀ t₁ ∧
        ∀ t ∈ Icc t₀ t₁, X t = X t₀ + ∫ s in t₀..t, (𝒜 *ᵥ X s + ℬ *ᵥ U s + F s (X s)) := by
  rfl

/-- Complete state-to-state controllability of the compact nonlinear system on $[t_0, t_1]$:
every pair of initial and terminal states $(x_0, x_1)$ is connected by a continuous control $U$
and classical trajectory $X$ satisfying the ODE on $(t_0, t_1)$ with $X(t_0) = x_0$ and
$X(t_1) = x_1$. -/
def IsCompactControllable {d q : Type*} [Fintype d] [Fintype q]
    (𝒜 : Matrix d d ℝ) (ℬ : Matrix d q ℝ) (F : ℝ → (d → ℝ) → (d → ℝ)) (t₀ t₁ : ℝ) : Prop :=
  ∀ x₀ x₁ : d → ℝ, ∃ (X : ℝ → d → ℝ) (U : ℝ → q → ℝ),
    IsCompactClassicalSolution 𝒜 ℬ F t₀ t₁ X U ∧ X t₀ = x₀ ∧ X t₁ = x₁

/-- Characterization expanding `IsCompactControllable`. -/
lemma isCompactControllable_iff {d q : Type*} [Fintype d] [Fintype q]
    (𝒜 : Matrix d d ℝ) (ℬ : Matrix d q ℝ) (F : ℝ → (d → ℝ) → (d → ℝ)) (t₀ t₁ : ℝ) :
    IsCompactControllable 𝒜 ℬ F t₀ t₁ ↔
      ∀ x₀ x₁ : d → ℝ, ∃ (X : ℝ → d → ℝ) (U : ℝ → q → ℝ),
        IsCompactClassicalSolution 𝒜 ℬ F t₀ t₁ X U ∧ X t₀ = x₀ ∧ X t₁ = x₁ := by
  rfl

end CompactSolutions

section NodewiseSolutions

variable {ι : Type*} [Fintype ι]
variable {n : ι → Type*} [∀ i, Fintype (n i)]
variable {p : ι → Type*} [∀ i, Fintype (p i)]
variable {m : Type*} [Fintype m]

/-- Classical solution of the coupled node-wise nonlinear system on $[t_0, t_1]$: each node
trajectory $x_i$ and control $u_i$ is continuous on $[t_0, t_1]$, and for every $t \in (t_0, t_1)$,
$\dot{x}_i(t) = A_i x_i(t) + \sum_j \beta_{ij} H_i C_j x_j(t) + \delta_i B_i u_i(t) +
f_i(t, x_i(t))$. -/
def IsNodewiseClassicalSolution (A : ∀ i, Matrix (n i) (n i) ℝ) (B : ∀ i, Matrix (n i) (p i) ℝ)
    (C : ∀ i, Matrix m (n i) ℝ) (H : ∀ i, Matrix (n i) m ℝ) (β : ι → ι → ℝ) (δ : ι → ℝ)
    (f : ∀ i, ℝ → (n i → ℝ) → (n i → ℝ)) (t₀ t₁ : ℝ)
    (x : ∀ i, ℝ → n i → ℝ) (u : ∀ i, ℝ → p i → ℝ) : Prop :=
  t₀ ≤ t₁ ∧
    (∀ i, ContinuousOn (x i) (Icc t₀ t₁)) ∧
    (∀ i, ContinuousOn (u i) (Icc t₀ t₁)) ∧
    ∀ i, ∀ t ∈ Ioo t₀ t₁,
      HasDerivAt (x i)
        (A i *ᵥ x i t + ∑ j : ι, β i j • ((H i * C j) *ᵥ x j t) + δ i • (B i *ᵥ u i t) +
          f i t (x i t)) t

/-- Characterization expanding `IsNodewiseClassicalSolution`. -/
lemma isNodewiseClassicalSolution_iff (A : ∀ i, Matrix (n i) (n i) ℝ)
    (B : ∀ i, Matrix (n i) (p i) ℝ) (C : ∀ i, Matrix m (n i) ℝ) (H : ∀ i, Matrix (n i) m ℝ)
    (β : ι → ι → ℝ) (δ : ι → ℝ) (f : ∀ i, ℝ → (n i → ℝ) → (n i → ℝ)) (t₀ t₁ : ℝ)
    (x : ∀ i, ℝ → n i → ℝ) (u : ∀ i, ℝ → p i → ℝ) :
    IsNodewiseClassicalSolution A B C H β δ f t₀ t₁ x u ↔
      t₀ ≤ t₁ ∧ (∀ i, ContinuousOn (x i) (Icc t₀ t₁)) ∧ (∀ i, ContinuousOn (u i) (Icc t₀ t₁)) ∧
        ∀ i, ∀ t ∈ Ioo t₀ t₁,
          HasDerivAt (x i)
            (A i *ᵥ x i t + ∑ j : ι, β i j • ((H i * C j) *ᵥ x j t) + δ i • (B i *ᵥ u i t) +
              f i t (x i t)) t := by
  rfl

/-- Integral (mild) solution of the coupled node-wise nonlinear system on $[t_0, t_1]$. -/
def IsNodewiseMildSolution (A : ∀ i, Matrix (n i) (n i) ℝ) (B : ∀ i, Matrix (n i) (p i) ℝ)
    (C : ∀ i, Matrix m (n i) ℝ) (H : ∀ i, Matrix (n i) m ℝ) (β : ι → ι → ℝ) (δ : ι → ℝ)
    (f : ∀ i, ℝ → (n i → ℝ) → (n i → ℝ)) (t₀ t₁ : ℝ)
    (x : ∀ i, ℝ → n i → ℝ) (u : ∀ i, ℝ → p i → ℝ) : Prop :=
  t₀ ≤ t₁ ∧
    (∀ i, ContinuousOn (x i) (Icc t₀ t₁)) ∧
    (∀ i, IntervalIntegrable
      (fun s ↦ A i *ᵥ x i s + ∑ j : ι, β i j • ((H i * C j) *ᵥ x j s) + δ i • (B i *ᵥ u i s) +
        f i s (x i s)) volume t₀ t₁) ∧
    ∀ i, ∀ t ∈ Icc t₀ t₁,
      x i t = x i t₀ + ∫ s in t₀..t,
        (A i *ᵥ x i s + ∑ j : ι, β i j • ((H i * C j) *ᵥ x j s) + δ i • (B i *ᵥ u i s) +
          f i s (x i s))

/-- Characterization expanding `IsNodewiseMildSolution`. -/
lemma isNodewiseMildSolution_iff (A : ∀ i, Matrix (n i) (n i) ℝ)
    (B : ∀ i, Matrix (n i) (p i) ℝ) (C : ∀ i, Matrix m (n i) ℝ) (H : ∀ i, Matrix (n i) m ℝ)
    (β : ι → ι → ℝ) (δ : ι → ℝ) (f : ∀ i, ℝ → (n i → ℝ) → (n i → ℝ)) (t₀ t₁ : ℝ)
    (x : ∀ i, ℝ → n i → ℝ) (u : ∀ i, ℝ → p i → ℝ) :
    IsNodewiseMildSolution A B C H β δ f t₀ t₁ x u ↔
      t₀ ≤ t₁ ∧ (∀ i, ContinuousOn (x i) (Icc t₀ t₁)) ∧
        (∀ i, IntervalIntegrable
          (fun s ↦ A i *ᵥ x i s + ∑ j : ι, β i j • ((H i * C j) *ᵥ x j s) +
            δ i • (B i *ᵥ u i s) + f i s (x i s)) volume t₀ t₁) ∧
        ∀ i, ∀ t ∈ Icc t₀ t₁,
          x i t = x i t₀ + ∫ s in t₀..t,
            (A i *ᵥ x i s + ∑ j : ι, β i j • ((H i * C j) *ᵥ x j s) + δ i • (B i *ᵥ u i s) +
              f i s (x i s)) := by
  rfl

/-- Complete state-to-state controllability of the node-wise heterogeneous nonlinear networked
system on $[t_0, t_1]$. -/
def IsNodewiseControllable (A : ∀ i, Matrix (n i) (n i) ℝ) (B : ∀ i, Matrix (n i) (p i) ℝ)
    (C : ∀ i, Matrix m (n i) ℝ) (H : ∀ i, Matrix (n i) m ℝ) (β : ι → ι → ℝ) (δ : ι → ℝ)
    (f : ∀ i, ℝ → (n i → ℝ) → (n i → ℝ)) (t₀ t₁ : ℝ) : Prop :=
  ∀ x₀ x₁ : ∀ i, n i → ℝ, ∃ (x : ∀ i, ℝ → n i → ℝ) (u : ∀ i, ℝ → p i → ℝ),
    IsNodewiseClassicalSolution A B C H β δ f t₀ t₁ x u ∧
      (∀ i, x i t₀ = x₀ i) ∧ (∀ i, x i t₁ = x₁ i)

/-- Characterization expanding `IsNodewiseControllable`. -/
lemma isNodewiseControllable_iff (A : ∀ i, Matrix (n i) (n i) ℝ)
    (B : ∀ i, Matrix (n i) (p i) ℝ) (C : ∀ i, Matrix m (n i) ℝ) (H : ∀ i, Matrix (n i) m ℝ)
    (β : ι → ι → ℝ) (δ : ι → ℝ) (f : ∀ i, ℝ → (n i → ℝ) → (n i → ℝ)) (t₀ t₁ : ℝ) :
    IsNodewiseControllable A B C H β δ f t₀ t₁ ↔
      ∀ x₀ x₁ : ∀ i, n i → ℝ, ∃ (x : ∀ i, ℝ → n i → ℝ) (u : ∀ i, ℝ → p i → ℝ),
        IsNodewiseClassicalSolution A B C H β δ f t₀ t₁ x u ∧
          (∀ i, x i t₀ = x₀ i) ∧ (∀ i, x i t₁ = x₁ i) := by
  rfl

/-- Exact equivalence between the node-wise classical ODE and the block-aggregated compact
classical ODE on $[t_0, t_1]$. -/
theorem isNodewiseClassicalSolution_iff_isCompactClassicalSolution [DecidableEq ι]
    (A : ∀ i, Matrix (n i) (n i) ℝ) (B : ∀ i, Matrix (n i) (p i) ℝ)
    (C : ∀ i, Matrix m (n i) ℝ) (H : ∀ i, Matrix (n i) m ℝ) (β : ι → ι → ℝ) (δ : ι → ℝ)
    (f : ∀ i, ℝ → (n i → ℝ) → (n i → ℝ)) (t₀ t₁ : ℝ)
    (X : ℝ → (Σ i, n i) → ℝ) (U : ℝ → (Σ i, p i) → ℝ) :
    IsNodewiseClassicalSolution A B C H β δ f t₀ t₁
        (fun i t ↦ nodeSlice (X t) i) (fun i t ↦ nodeSlice (U t) i) ↔
      IsCompactClassicalSolution (aggregatedStateMatrix A C H β)
        (aggregatedInputMatrix B δ) (aggregatedNonlinearity f) t₀ t₁ X U := by
  rw [isNodewiseClassicalSolution_iff, isCompactClassicalSolution_iff,
    continuousOn_iff_nodeSlice, continuousOn_iff_nodeSlice]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hrhs : ∀ (t : ℝ) (i : ι),
      nodeSlice (aggregatedStateMatrix A C H β *ᵥ X t + aggregatedInputMatrix B δ *ᵥ U t +
          aggregatedNonlinearity f t (X t)) i =
        A i *ᵥ nodeSlice (X t) i + ∑ j : ι, β i j • ((H i * C j) *ᵥ nodeSlice (X t) j) +
          δ i • (B i *ᵥ nodeSlice (U t) i) + f i t (nodeSlice (X t) i) := fun t i ↦ by
    simp only [nodeSlice_add, aggregatedStateMatrix_mulVec, aggregatedInputMatrix_mulVec,
      aggregatedNonlinearity_apply]
  constructor
  · intro h t ht
    rw [hasDerivAt_iff_nodeSlice]
    intro i
    rw [hrhs t i]
    exact h i t ht
  · intro h i t ht
    rw [← hrhs t i]
    exact (hasDerivAt_iff_nodeSlice X _ t).mp (h t ht) i

/-- Exact equivalence between the node-wise mild integral equation and the compact mild integral
equation on $[t_0, t_1]$. -/
theorem isNodewiseMildSolution_iff_isCompactMildSolution [DecidableEq ι]
    (A : ∀ i, Matrix (n i) (n i) ℝ) (B : ∀ i, Matrix (n i) (p i) ℝ)
    (C : ∀ i, Matrix m (n i) ℝ) (H : ∀ i, Matrix (n i) m ℝ) (β : ι → ι → ℝ) (δ : ι → ℝ)
    (f : ∀ i, ℝ → (n i → ℝ) → (n i → ℝ)) (t₀ t₁ : ℝ)
    (X : ℝ → (Σ i, n i) → ℝ) (U : ℝ → (Σ i, p i) → ℝ) :
    IsNodewiseMildSolution A B C H β δ f t₀ t₁
        (fun i t ↦ nodeSlice (X t) i) (fun i t ↦ nodeSlice (U t) i) ↔
      IsCompactMildSolution (aggregatedStateMatrix A C H β)
        (aggregatedInputMatrix B δ) (aggregatedNonlinearity f) t₀ t₁ X U := by
  let 𝒜 := aggregatedStateMatrix A C H β
  let ℬ := aggregatedInputMatrix B δ
  let F := aggregatedNonlinearity f
  let g : ℝ → (Σ i, n i) → ℝ := fun s ↦ 𝒜 *ᵥ X s + ℬ *ᵥ U s + F s (X s)
  have hg_slice : ∀ (i : ι) (s : ℝ), nodeSlice (g s) i =
      A i *ᵥ nodeSlice (X s) i + ∑ j : ι, β i j • ((H i * C j) *ᵥ nodeSlice (X s) j) +
        δ i • (B i *ᵥ nodeSlice (U s) i) + f i s (nodeSlice (X s) i) := fun i s ↦ by
    simp only [g, 𝒜, ℬ, F, nodeSlice_add, aggregatedStateMatrix_mulVec,
      aggregatedInputMatrix_mulVec, aggregatedNonlinearity_apply]
  have hint_iff :
      (∀ i : ι, IntervalIntegrable (fun s ↦ nodeSlice (g s) i) volume t₀ t₁) ↔
        IntervalIntegrable g volume t₀ t₁ := by
    constructor
    · intro h
      have heq : g = ∑ i : ι, fun s ↦ nodeEmbedCLM i (nodeSlice (g s) i) := by
        ext s ⟨j, a⟩
        simp only [Finset.sum_apply, nodeEmbedCLM_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          simp [hij.symm]
        · intro hj
          exact False.elim (hj (Finset.mem_univ j))
      rw [heq]
      refine IntervalIntegrable.sum Finset.univ fun i _ ↦ ?_
      refine ⟨?_, ?_⟩
      · rw [IntegrableOn]
        exact (nodeEmbedCLM i).integrable_comp (h i).1
      · rw [IntegrableOn]
        exact (nodeEmbedCLM i).integrable_comp (h i).2
    · intro hg i
      refine ⟨?_, ?_⟩
      · rw [IntegrableOn]
        simpa only [nodeSliceCLM_apply] using (nodeSliceCLM i).integrable_comp hg.1
      · rw [IntegrableOn]
        simpa only [nodeSliceCLM_apply] using (nodeSliceCLM i).integrable_comp hg.2
  rw [isNodewiseMildSolution_iff, isCompactMildSolution_iff]
  constructor
  · rintro ⟨ht₀₁, hXcont, hg_int_node, heq_node⟩
    have hg_int : IntervalIntegrable g volume t₀ t₁ := by
      rw [← hint_iff]
      intro i
      simpa only [hg_slice] using hg_int_node i
    refine ⟨ht₀₁, (continuousOn_iff_nodeSlice X (Icc t₀ t₁)).mpr hXcont, hg_int, fun t ht ↦ ?_⟩
    ext ⟨i, a⟩
    have hgt : IntervalIntegrable g volume t₀ t :=
      hg_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le ht₀₁]))
    have hcomm : nodeSlice (∫ s in t₀..t, g s) i = ∫ s in t₀..t, nodeSlice (g s) i := by
      simpa only [nodeSliceCLM_apply] using ((nodeSliceCLM i).intervalIntegral_comp_comm hgt).symm
    have hi := congrFun (heq_node i t ht) a
    simp only [← hg_slice] at hi
    rw [← hcomm, Pi.add_apply, nodeSlice_apply, nodeSlice_apply] at hi
    exact hi
  · rintro ⟨ht₀₁, hXcont, hg_int, heq⟩
    refine ⟨ht₀₁, (continuousOn_iff_nodeSlice X (Icc t₀ t₁)).mp hXcont, ?_, fun i t ht ↦ ?_⟩
    · intro i
      simpa only [hg_slice] using ((hint_iff.mpr hg_int) i)
    · have hgt : IntervalIntegrable g volume t₀ t :=
        hg_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le ht₀₁]))
      have hcomm : nodeSlice (∫ s in t₀..t, g s) i = ∫ s in t₀..t, nodeSlice (g s) i := by
        simpa only [nodeSliceCLM_apply] using ((nodeSliceCLM i).intervalIntegral_comp_comm hgt).symm
      have hi := congrArg (fun v ↦ nodeSlice v i) (heq t ht)
      dsimp only [g, 𝒜, ℬ, F] at hcomm hg_slice
      simpa only [nodeSlice_add, hcomm, hg_slice] using hi

/-- Node-wise controllability of the heterogeneous networked system is equivalent to compact
controllability of the aggregated system on $[t_0, t_1]$. -/
theorem isNodewiseControllable_iff_isCompactControllable [DecidableEq ι]
    (A : ∀ i, Matrix (n i) (n i) ℝ) (B : ∀ i, Matrix (n i) (p i) ℝ)
    (C : ∀ i, Matrix m (n i) ℝ) (H : ∀ i, Matrix (n i) m ℝ) (β : ι → ι → ℝ) (δ : ι → ℝ)
    (f : ∀ i, ℝ → (n i → ℝ) → (n i → ℝ)) (t₀ t₁ : ℝ) :
    IsNodewiseControllable A B C H β δ f t₀ t₁ ↔
      IsCompactControllable (aggregatedStateMatrix A C H β)
        (aggregatedInputMatrix B δ) (aggregatedNonlinearity f) t₀ t₁ := by
  rw [isNodewiseControllable_iff, isCompactControllable_iff]
  constructor
  · intro hnode x₀ x₁
    obtain ⟨x, u, hsol, hx₀, hx₁⟩ := hnode (nodeSlice x₀) (nodeSlice x₁)
    let X : ℝ → (Σ i, n i) → ℝ := fun t ↦ assembleNodes (fun i ↦ x i t)
    let U : ℝ → (Σ i, p i) → ℝ := fun t ↦ assembleNodes (fun i ↦ u i t)
    refine ⟨X, U, ?_, ?_, ?_⟩
    · exact (isNodewiseClassicalSolution_iff_isCompactClassicalSolution
        A B C H β δ f t₀ t₁ X U).mp hsol
    · ext ⟨i, a⟩; simp [X, hx₀ i]
    · ext ⟨i, a⟩; simp [X, hx₁ i]
  · intro hcomp x₀ x₁
    obtain ⟨X, U, hsol, hX₀, hX₁⟩ := hcomp (assembleNodes x₀) (assembleNodes x₁)
    refine ⟨fun i t ↦ nodeSlice (X t) i, fun i t ↦ nodeSlice (U t) i, ?_, ?_, ?_⟩
    · exact (isNodewiseClassicalSolution_iff_isCompactClassicalSolution
        A B C H β δ f t₀ t₁ X U).mpr hsol
    · intro i; ext a; simp [congrFun hX₀ ⟨i, a⟩]
    · intro i; ext a; simp [congrFun hX₁ ⟨i, a⟩]

end NodewiseSolutions

/-! ### 4. State transition matrix, Gramian, steering control, and solution map -/

section SolutionOperator

variable {d q : Type*} [Fintype d] [DecidableEq d] [Fintype q]

/-- State transition matrix $\Phi(t, \tau) = e^{(t - \tau) \mathcal{A}}$ for a constant square
matrix $\mathcal{A}$. -/
noncomputable def stateTransitionMatrix (𝒜 : Matrix d d ℝ) (t τ : ℝ) : Matrix d d ℝ :=
  NormedSpace.exp ((t - τ) • 𝒜)

/-- Equational unfolding of `stateTransitionMatrix`. -/
lemma stateTransitionMatrix_def (𝒜 : Matrix d d ℝ) (t τ : ℝ) :
    stateTransitionMatrix 𝒜 t τ = NormedSpace.exp ((t - τ) • 𝒜) := by
  rfl

/-- At equal times $t = \tau$, `stateTransitionMatrix` is the identity matrix. -/
@[simp, grind =]
lemma stateTransitionMatrix_self (𝒜 : Matrix d d ℝ) (t : ℝ) :
    stateTransitionMatrix 𝒜 t t = 1 := by
  simp [stateTransitionMatrix_def]

/-- Semigroup composition law $\Phi(t, s) \Phi(s, \tau) = \Phi(t, \tau)$. -/
lemma stateTransitionMatrix_mul (𝒜 : Matrix d d ℝ) (t s τ : ℝ) :
    stateTransitionMatrix 𝒜 t s * stateTransitionMatrix 𝒜 s τ =
      stateTransitionMatrix 𝒜 t τ := by
  simp only [stateTransitionMatrix_def]
  rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl 𝒜).smul_left (t - s)).smul_right (s - τ)),
    ← add_smul, show (t - s) + (s - τ) = t - τ by ring]

/-- Continuous-time controllability Gramian on $[t_0, t_1]$:
$\mathbb{W} = \int_{t_0}^{t_1} \Phi(t_1, \tau) \mathcal{B} \mathcal{B}^\top
\Phi^\top(t_1, \tau)\,d\tau$. -/
noncomputable def continuousTimeGramian (𝒜 : Matrix d d ℝ) (ℬ : Matrix d q ℝ) (t₀ t₁ : ℝ) :
    Matrix d d ℝ :=
  ∫ τ in t₀..t₁,
    stateTransitionMatrix 𝒜 t₁ τ * ℬ * ℬᵀ * (stateTransitionMatrix 𝒜 t₁ τ)ᵀ

/-- Equational unfolding of `continuousTimeGramian`. -/
lemma continuousTimeGramian_def (𝒜 : Matrix d d ℝ) (ℬ : Matrix d q ℝ) (t₀ t₁ : ℝ) :
    continuousTimeGramian 𝒜 ℬ t₀ t₁ =
      ∫ τ in t₀..t₁,
        stateTransitionMatrix 𝒜 t₁ τ * ℬ * ℬᵀ * (stateTransitionMatrix 𝒜 t₁ τ)ᵀ := by
  rfl

/-- Substitution $s = \tau - t_1$ identifies `continuousTimeGramian 𝒜 ℬ t₀ t₁` with
`Matrix.weightedControllabilityGramian 𝒜 ℬ (fun _ ↦ 1) (t₀ - t₁) 0`. -/
theorem continuousTimeGramian_eq_weightedControllabilityGramian (𝒜 : Matrix d d ℝ)
    (ℬ : Matrix d q ℝ) (t₀ t₁ : ℝ) :
    continuousTimeGramian 𝒜 ℬ t₀ t₁ =
      Matrix.weightedControllabilityGramian 𝒜 ℬ (fun _ ↦ 1) (t₀ - t₁) 0 := by
  rw [continuousTimeGramian_def, Matrix.weightedControllabilityGramian_def]
  have hcomp := intervalIntegral.integral_comp_sub_right
    (fun s : ℝ ↦ (1 : ℝ) •
      (NormedSpace.exp ((-s) • 𝒜) * ℬ * ℬᵀ * NormedSpace.exp ((-s) • 𝒜ᵀ))) t₁ (a := t₀) (b := t₁)
  simp only [sub_self, one_smul] at hcomp ⊢
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [stateTransitionMatrix_def, ← Matrix.exp_transpose, Matrix.transpose_smul, neg_sub]

/-- Under Kalman controllability `Matrix.IsControllable 𝒜 ℬ` and $t_0 < t_1$, the continuous-time
Gramian `continuousTimeGramian 𝒜 ℬ t₀ t₁` is positive definite. -/
theorem posDef_continuousTimeGramian_of_isControllable {𝒜 : Matrix d d ℝ} {ℬ : Matrix d q ℝ}
    (hctrl : Matrix.IsControllable 𝒜 ℬ) {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    (continuousTimeGramian 𝒜 ℬ t₀ t₁).PosDef := by
  rw [continuousTimeGramian_eq_weightedControllabilityGramian]
  have hlt : t₀ - t₁ < 0 := sub_neg.mpr ht
  exact Matrix.posDef_weightedControllabilityGramian_of_isControllable hctrl hlt
    continuousOn_const (fun _ _ ↦ zero_le_one)
    ⟨(t₀ - t₁) / 2, ⟨by linarith, by linarith⟩, zero_lt_one⟩

/-- Under Kalman controllability `Matrix.IsControllable 𝒜 ℬ` and $t_0 < t_1$, the continuous-time
Gramian `continuousTimeGramian 𝒜 ℬ t₀ t₁` is invertible (`IsUnit`). -/
theorem isUnit_continuousTimeGramian_of_isControllable {𝒜 : Matrix d d ℝ} {ℬ : Matrix d q ℝ}
    (hctrl : Matrix.IsControllable 𝒜 ℬ) {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    IsUnit (continuousTimeGramian 𝒜 ℬ t₀ t₁) :=
  (posDef_continuousTimeGramian_of_isControllable hctrl ht).isUnit

/-- Multiplier vector
$\eta(x) = \mathbb{W}^{-1}\bigl[x_1 - \Phi(t_1, t_0) x_0 - \int_{t_0}^{t_1}
\Phi(t_1, \tau) F(\tau, x(\tau))\,d\tau\bigr]$. -/
noncomputable def steeringMultiplier (𝒜 : Matrix d d ℝ) (ℬ : Matrix d q ℝ)
    (F : ℝ → (d → ℝ) → (d → ℝ)) (t₀ t₁ : ℝ) (x₀ x₁ : d → ℝ) (x : ℝ → d → ℝ) : d → ℝ :=
  (continuousTimeGramian 𝒜 ℬ t₀ t₁)⁻¹ *ᵥ
    (x₁ - stateTransitionMatrix 𝒜 t₁ t₀ *ᵥ x₀ -
      ∫ τ in t₀..t₁, stateTransitionMatrix 𝒜 t₁ τ *ᵥ F τ (x τ))

/-- Equational unfolding of `steeringMultiplier`. -/
lemma steeringMultiplier_def (𝒜 : Matrix d d ℝ) (ℬ : Matrix d q ℝ) (F : ℝ → (d → ℝ) → (d → ℝ))
    (t₀ t₁ : ℝ) (x₀ x₁ : d → ℝ) (x : ℝ → d → ℝ) :
    steeringMultiplier 𝒜 ℬ F t₀ t₁ x₀ x₁ x =
      (continuousTimeGramian 𝒜 ℬ t₀ t₁)⁻¹ *ᵥ
        (x₁ - stateTransitionMatrix 𝒜 t₁ t₀ *ᵥ x₀ -
          ∫ τ in t₀..t₁, stateTransitionMatrix 𝒜 t₁ τ *ᵥ F τ (x τ)) := by
  rfl

/-- Gramian steering feedback control:
$\tilde{u}(x, t) = \mathcal{B}^\top \Phi^\top(t_1, t) \eta(x)$. -/
noncomputable def steeringControl (𝒜 : Matrix d d ℝ) (ℬ : Matrix d q ℝ)
    (F : ℝ → (d → ℝ) → (d → ℝ)) (t₀ t₁ : ℝ) (x₀ x₁ : d → ℝ) (x : ℝ → d → ℝ) (t : ℝ) :
    q → ℝ :=
  ℬᵀ *ᵥ ((stateTransitionMatrix 𝒜 t₁ t)ᵀ *ᵥ steeringMultiplier 𝒜 ℬ F t₀ t₁ x₀ x₁ x)

/-- Equational unfolding of `steeringControl`. -/
lemma steeringControl_def (𝒜 : Matrix d d ℝ) (ℬ : Matrix d q ℝ) (F : ℝ → (d → ℝ) → (d → ℝ))
    (t₀ t₁ : ℝ) (x₀ x₁ : d → ℝ) (x : ℝ → d → ℝ) (t : ℝ) :
    steeringControl 𝒜 ℬ F t₀ t₁ x₀ x₁ x t =
      ℬᵀ *ᵥ ((stateTransitionMatrix 𝒜 t₁ t)ᵀ *ᵥ steeringMultiplier 𝒜 ℬ F t₀ t₁ x₀ x₁ x) := by
  rfl

/-- Nonlinear variation-of-constants steering operator:
$(\mathcal{K} x)(t) = \Phi(t, t_0) x_0 + \int_{t_0}^{t} \Phi(t, \tau)
[\mathcal{B} \tilde{u}(x, \tau) + F(\tau, x(\tau))]\,d\tau$. -/
noncomputable def solutionMap (𝒜 : Matrix d d ℝ) (ℬ : Matrix d q ℝ)
    (F : ℝ → (d → ℝ) → (d → ℝ)) (t₀ t₁ : ℝ) (x₀ x₁ : d → ℝ) (x : ℝ → d → ℝ) (t : ℝ) :
    d → ℝ :=
  stateTransitionMatrix 𝒜 t t₀ *ᵥ x₀ +
    ∫ τ in t₀..t,
      stateTransitionMatrix 𝒜 t τ *ᵥ
        (ℬ *ᵥ steeringControl 𝒜 ℬ F t₀ t₁ x₀ x₁ x τ + F τ (x τ))

/-- Equational unfolding of `solutionMap`. -/
lemma solutionMap_def (𝒜 : Matrix d d ℝ) (ℬ : Matrix d q ℝ) (F : ℝ → (d → ℝ) → (d → ℝ))
    (t₀ t₁ : ℝ) (x₀ x₁ : d → ℝ) (x : ℝ → d → ℝ) (t : ℝ) :
    solutionMap 𝒜 ℬ F t₀ t₁ x₀ x₁ x t =
      stateTransitionMatrix 𝒜 t t₀ *ᵥ x₀ +
        ∫ τ in t₀..t,
          stateTransitionMatrix 𝒜 t τ *ᵥ
            (ℬ *ᵥ steeringControl 𝒜 ℬ F t₀ t₁ x₀ x₁ x τ + F τ (x τ)) := by
  rfl

/-- Identification of `solutionMap` with `Matrix.linearVariationOfConstants`. -/
lemma solutionMap_eq_linearVariationOfConstants (𝒜 : Matrix d d ℝ) (ℬ : Matrix d q ℝ)
    (F : ℝ → (d → ℝ) → (d → ℝ)) (t₀ t₁ : ℝ) (x₀ x₁ : d → ℝ) (x : ℝ → d → ℝ) (t : ℝ) :
    solutionMap 𝒜 ℬ F t₀ t₁ x₀ x₁ x t =
      Matrix.linearVariationOfConstants 𝒜
        (fun τ ↦ ℬ *ᵥ steeringControl 𝒜 ℬ F t₀ t₁ x₀ x₁ x τ + F τ (x τ)) t₀ x₀ t := by
  rfl

end SolutionOperator

/-! ### 5. Contraction factors -/

section ContractionConstants

/-- Un-repaired contraction constant $M = \alpha \alpha_0^2 \beta \gamma \delta (t_1 - t_0) +
\alpha \alpha_0$. -/
def paperContractionFactor (α α₀ β γ δ t₀ t₁ : ℝ) : ℝ :=
  α * α₀ ^ 2 * β * γ * δ * (t₁ - t₀) + α * α₀

/-- Equational unfolding of `paperContractionFactor`. -/
lemma paperContractionFactor_def (α α₀ β γ δ t₀ t₁ : ℝ) :
    paperContractionFactor α α₀ β γ δ t₀ t₁ =
      α * α₀ ^ 2 * β * γ * δ * (t₁ - t₀) + α * α₀ := by
  rfl

/-- Repaired contraction constant restoring the $(t_1 - t_0)$ factor from the pointwise integral
bound: $M_{\mathrm{rep}} = \alpha \alpha_0^2 \beta \gamma \delta (t_1 - t_0)^2 +
\alpha \alpha_0 (t_1 - t_0)$. -/
def repairedContractionFactor (α α₀ β γ δ t₀ t₁ : ℝ) : ℝ :=
  α * α₀ ^ 2 * β * γ * δ * (t₁ - t₀) ^ 2 + α * α₀ * (t₁ - t₀)

/-- Equational unfolding of `repairedContractionFactor`. -/
lemma repairedContractionFactor_def (α α₀ β γ δ t₀ t₁ : ℝ) :
    repairedContractionFactor α α₀ β γ δ t₀ t₁ =
      α * α₀ ^ 2 * β * γ * δ * (t₁ - t₀) ^ 2 + α * α₀ * (t₁ - t₀) := by
  rfl

/-- Nonnegativity of `repairedContractionFactor` under nonnegative constants and $t_0 \le t_1$. -/
lemma repairedContractionFactor_nonneg {α α₀ β γ δ t₀ t₁ : ℝ}
    (hα : 0 ≤ α) (hα₀ : 0 ≤ α₀) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (ht : t₀ ≤ t₁) :
    0 ≤ repairedContractionFactor α α₀ β γ δ t₀ t₁ := by
  have hlen : 0 ≤ t₁ - t₀ := sub_nonneg.mpr ht
  rw [repairedContractionFactor_def]
  positivity

/-- When $0 \le t_1 - t_0 \le 1$, the repaired contraction constant is bounded above by the
paper's `paperContractionFactor`. -/
lemma repairedContractionFactor_le_paperContractionFactor {α α₀ β γ δ t₀ t₁ : ℝ}
    (hα : 0 ≤ α) (hα₀ : 0 ≤ α₀) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (ht0 : t₀ ≤ t₁) (ht1 : t₁ - t₀ ≤ 1) :
    repairedContractionFactor α α₀ β γ δ t₀ t₁ ≤ paperContractionFactor α α₀ β γ δ t₀ t₁ := by
  have hlen : 0 ≤ t₁ - t₀ := sub_nonneg.mpr ht0
  have hsq : (t₁ - t₀) ^ 2 ≤ t₁ - t₀ := by nlinarith
  have h1 : α * α₀ ^ 2 * β * γ * δ * (t₁ - t₀) ^ 2 ≤
      α * α₀ ^ 2 * β * γ * δ * (t₁ - t₀) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have h2 : α * α₀ * (t₁ - t₀) ≤ α * α₀ * 1 :=
    mul_le_mul_of_nonneg_left ht1 (by positivity)
  rw [repairedContractionFactor_def, paperContractionFactor_def]
  linarith

end ContractionConstants

end Papers.arxiv_2412_12135

end
