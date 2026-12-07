module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Abdalla, Shahar Mendelson,
   "Covariance estimation with direction dependence accuracy", arXiv:2402.08288,
   https://arxiv.org/abs/2402.08288, DOI: https://doi.org/10.1007/s00440-025-01376-7. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Core Definitions for Direction-Dependent Covariance Estimation

Foundational definitions, covariance classes, spectral quantities, and standing assumptions for the
formalization of Pedro Abdalla and Shahar Mendelson, *Covariance estimation with direction
dependence accuracy* (`arXiv:2402.08288`, *Probability Theory and Related Fields*, 2025).

## Main declarations

* `unitSphere`, `unitBall`, `subspaceUnitBall`, `subspaceUnitSphere`: Euclidean spheres and balls.
* `opNorm`, `quadForm`: `ℓ₂ → ℓ₂` operator norm `‖·‖_{2 → 2}` and quadratic form `u ↦ ⟪u, A u⟫`.
* `orderedEigenvalue`, `tailEigenSum`, `effectiveRank`: decreasing eigenvalues `λ_1 ≥ ... ≥ λ_d`,
  tail sums `∑_{i ≥ k} λ_i`, and effective rank `r(Σ)`.
* `marginalVar`, `marginalStd`, `l2UnitBall`, `l2UnitSphere`: directional variance `σ²(u)`,
  standard deviation `σ(u)`, and the `L₂(X)` unit ball `D` and sphere `∂D`.
* `IsCovEstimator`, `SatisfiesL4L2Equiv`, `SatisfiesBasicAssumption`: covariance estimation
  procedures, `L₄–L₂` norm equivalence, and standing assumptions on `X`.
* `one_le_of_satisfiesL4L2Equiv`: Remark showing `1 ≤ κ` whenever `X` is non-degenerate.
* `covClassEq`, `covClassLe`, `covClassSpec`, `covClassMixed`: distribution classes `𝒫_Σ`,
  `𝒫_{⪯ Σ}`, the spectral-orbit class, and `𝒫'_{Σ, u}`.
* `orthProjMatrix`, `gaussianMeanWidth`, `supportNorm`: orthogonal projection matrix, Gaussian mean
  width `ℓ*(T)`, and support functional `‖·‖_T`.

## Source correspondence

* `main.tex` (`arXiv:2402.08288`): Definition at L137–147
  (`IsCovEstimator`), Definition `def:L_4-L_2-assumption` at L151–157
  (`SatisfiesL4L2Equiv`), Remark at L159–161 (`one_le_of_satisfiesL4L2Equiv`),
  Assumption `basic_assumption` at L203–205 (`SatisfiesBasicAssumption`),
  and notation at L228–269, L283, and L488–491.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace

namespace Papers.arxiv_2402_08288

/-- The Euclidean unit sphere `S^{d-1}` in `ℝ^d`. -/
@[expose] noncomputable def unitSphere (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.sphere 0 1

/-- The closed Euclidean unit ball `B_2^d` in `ℝ^d`. -/
@[expose] noncomputable def unitBall (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall 0 1

/-- The closed Euclidean unit ball `B_E = B_2^d ∩ E` of a subspace `E ⊆ ℝ^d`. -/
@[expose] noncomputable def subspaceUnitBall {d : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  unitBall d ∩ (E : Set (EuclideanSpace ℝ (Fin d)))

/-- The Euclidean unit sphere `E ∩ S^{d-1}` of a subspace `E ⊆ ℝ^d`. -/
@[expose] noncomputable def subspaceUnitSphere {d : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  unitSphere d ∩ (E : Set (EuclideanSpace ℝ (Fin d)))

lemma unitSphere_def (d : ℕ) : unitSphere d = Metric.sphere 0 1 := rfl

lemma unitBall_def (d : ℕ) : unitBall d = Metric.closedBall 0 1 := rfl

lemma subspaceUnitBall_def {d : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    subspaceUnitBall E = unitBall d ∩ (E : Set (EuclideanSpace ℝ (Fin d))) := rfl

lemma subspaceUnitSphere_def {d : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    subspaceUnitSphere E = unitSphere d ∩ (E : Set (EuclideanSpace ℝ (Fin d))) := rfl

@[simp]
lemma mem_unitSphere_iff {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ unitSphere d ↔ ‖u‖ = 1 := by
  simp [unitSphere]

@[simp]
lemma mem_unitBall_iff {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ unitBall d ↔ ‖u‖ ≤ 1 := by
  simp [unitBall]

@[simp]
lemma mem_subspaceUnitBall_iff {d : ℕ} {E : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ subspaceUnitBall E ↔ ‖u‖ ≤ 1 ∧ u ∈ E := by
  simp [subspaceUnitBall]

@[simp]
lemma mem_subspaceUnitSphere_iff {d : ℕ} {E : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ subspaceUnitSphere E ↔ ‖u‖ = 1 ∧ u ∈ E := by
  simp [subspaceUnitSphere]

/-- The `ℓ₂ → ℓ₂` operator norm `‖A‖_{2 → 2}` of a `d × d` real matrix `A`. -/
@[expose] noncomputable def opNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖

lemma opNorm_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    opNorm A = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := rfl

@[simp]
lemma opNorm_zero (d : ℕ) : opNorm (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  simp [opNorm]

lemma opNorm_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ opNorm A :=
  norm_nonneg _

lemma opNorm_neg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : opNorm (-A) = opNorm A := by
  simp [opNorm]

lemma opNorm_add_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    opNorm (A + B) ≤ opNorm A + opNorm B := by
  simpa [opNorm] using norm_add_le (Matrix.toEuclideanCLM (𝕜 := ℝ) A)
    (Matrix.toEuclideanCLM (𝕜 := ℝ) B)

lemma opNorm_sub_comm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    opNorm (A - B) = opNorm (B - A) := by
  rw [← opNorm_neg, neg_sub]

lemma opNorm_mul_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    opNorm (A * B) ≤ opNorm A * opNorm B := by
  rw [opNorm, opNorm, opNorm, map_mul]
  exact ContinuousLinearMap.opNorm_comp_le
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A) (Matrix.toEuclideanCLM (𝕜 := ℝ) B)

lemma opNorm_smul {d : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    opNorm (c • A) = |c| * opNorm A := by
  simp [opNorm, norm_smul]

lemma norm_toEuclideanLin_le_opNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    ‖A.toEuclideanLin u‖ ≤ opNorm A * ‖u‖ := by
  simpa [opNorm, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm u

lemma abs_inner_toEuclideanLin_le_opNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    |⟪u, A.toEuclideanLin v⟫| ≤ opNorm A * ‖u‖ * ‖v‖ := by
  calc |⟪u, A.toEuclideanLin v⟫|
      ≤ ‖u‖ * ‖A.toEuclideanLin v‖ := abs_real_inner_le_norm u _
    _ ≤ ‖u‖ * (opNorm A * ‖v‖) := by
        gcongr
        exact norm_toEuclideanLin_le_opNorm A v
    _ = opNorm A * ‖u‖ * ‖v‖ := by ring

/-- Quadratic form associated with a real matrix `A`: `u ↦ ⟪u, A u⟫`. -/
@[expose] noncomputable def quadForm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪u, A.toEuclideanLin u⟫

lemma quadForm_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    quadForm A u = ⟪u, A.toEuclideanLin u⟫ := rfl

lemma quadForm_eq_dotProduct {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    quadForm A u = u.ofLp ⬝ᵥ A *ᵥ u.ofLp := by
  rw [quadForm, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  exact Matrix.inner_toEuclideanCLM A u u

lemma quadForm_nonneg_of_posSemidef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (u : EuclideanSpace ℝ (Fin d)) :
    0 ≤ quadForm A u := by
  rw [quadForm_eq_dotProduct]
  simpa using hA.re_dotProduct_nonneg u.ofLp

lemma quadForm_pos_of_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) :
    0 < quadForm A u := by
  rw [quadForm_eq_dotProduct]
  have hu' : u.ofLp ≠ 0 := by
    intro h
    apply hu
    exact (WithLp.ofLp_injective 2) h
  simpa using hA.re_dotProduct_pos hu'

lemma quadForm_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    quadForm A (c • u) = c ^ 2 * quadForm A u := by
  simp only [quadForm, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
  ring

lemma quadForm_add_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (u v : EuclideanSpace ℝ (Fin d)) :
    quadForm A (u + v) = quadForm A u + quadForm A v + 2 * ⟪u, A.toEuclideanLin v⟫ := by
  have hsym : ⟪v, A.toEuclideanLin u⟫ = ⟪u, A.toEuclideanLin v⟫ := by
    have h := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    rw [real_inner_comm, h u v]
  simp only [quadForm, map_add, inner_add_left, inner_add_right, hsym]
  ring

/-- The `k`-th largest (1-indexed) eigenvalue `λ_k` of a real symmetric matrix `S`,
totalized to `0` if `S` is not Hermitian or if `k = 0` or `k > d`. -/
@[expose] noncomputable def orderedEigenvalue {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) : ℝ :=
  if hS : S.IsHermitian then
    if hk : 1 ≤ k ∧ k ≤ d then
      hS.eigenvalues₀ ⟨k - 1, by simp [Fintype.card_fin]; omega⟩
    else 0
  else 0

lemma orderedEigenvalue_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    orderedEigenvalue S k =
      if hS : S.IsHermitian then
        if hk : 1 ≤ k ∧ k ≤ d then
          hS.eigenvalues₀ ⟨k - 1, by simp [Fintype.card_fin]; omega⟩
        else 0
      else 0 := rfl

lemma orderedEigenvalue_of_mem {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    orderedEigenvalue S k = hS.eigenvalues₀ ⟨k - 1, by simp [Fintype.card_fin]; omega⟩ := by
  rw [orderedEigenvalue_def, dite_eq_left_of_eq_true (eq_true hS),
    dite_eq_left_of_eq_true (eq_true ⟨hk1, hkd⟩)]

lemma orderedEigenvalue_zero {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    orderedEigenvalue S 0 = 0 := by
  simp [orderedEigenvalue]

lemma orderedEigenvalue_of_gt {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) {k : ℕ} (hk : d < k) :
    orderedEigenvalue S k = 0 := by
  have hnot : ¬ (1 ≤ k ∧ k ≤ d) := by omega
  simp [orderedEigenvalue, hnot]

/-- Tail sum of ordered eigenvalues `∑_{i ≥ k} λ_i` (1-indexed). -/
@[expose] noncomputable def tailEigenSum {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin d, if k ≤ i.1 + 1 then orderedEigenvalue S (i.1 + 1) else 0

lemma tailEigenSum_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    tailEigenSum S k = ∑ i : Fin d, if k ≤ i.1 + 1 then orderedEigenvalue S (i.1 + 1) else 0 :=
  rfl

/-- Effective rank `r(S) = Tr(S) / λ_1(S)` of a positive semi-definite matrix `S`. -/
@[expose] noncomputable def effectiveRank {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  S.trace / orderedEigenvalue S 1

lemma effectiveRank_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    effectiveRank S = S.trace / orderedEigenvalue S 1 := rfl

/-- Directional second moment `σ²(u) = E⟨X, u⟩²` of a probability measure `μ` on `ℝ^d`. -/
@[expose] noncomputable def marginalVar {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x, ⟪x, u⟫ ^ 2 ∂μ

/-- Directional `L₂` seminorm `σ(u) = (E⟨X, u⟩²)^{1/2}` of a probability measure `μ` on `ℝ^d`. -/
@[expose] noncomputable def marginalStd {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (marginalVar μ u)

lemma marginalVar_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) :
    marginalVar μ u = ∫ x, ⟪x, u⟫ ^ 2 ∂μ := rfl

lemma marginalStd_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) :
    marginalStd μ u = Real.sqrt (marginalVar μ u) := rfl

lemma marginalVar_nonneg {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) :
    0 ≤ marginalVar μ u :=
  integral_nonneg (fun _ ↦ sq_nonneg _)

lemma marginalStd_nonneg {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) :
    0 ≤ marginalStd μ u :=
  Real.sqrt_nonneg _

@[simp]
lemma marginalStd_sq {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) :
    marginalStd μ u ^ 2 = marginalVar μ u :=
  Real.sq_sqrt (marginalVar_nonneg μ u)

lemma marginalVar_eq_quadForm_covMatrix {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ) (hmean : ∫ x, x ∂μ = 0)
    (u : EuclideanSpace ℝ (Fin d)) :
    marginalVar μ u = quadForm (TauCeti.covMatrix μ) u := by
  have hmean' : μ[id] = 0 := hmean
  rw [quadForm, ← TauCeti.covarianceBilin_eq_covMatrix μ hμ2 u u,
    covarianceBilin_apply hμ2 u u, hmean']
  simp [marginalVar, real_inner_comm, sq]

/-- The `L₂(X)` unit ball `D = {u ∈ ℝ^d : σ²(u) ≤ 1}`. -/
@[expose] def l2UnitBall {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {u | marginalVar μ u ≤ 1}

/-- The `L₂(X)` unit sphere `∂D = {u ∈ ℝ^d : σ²(u) = 1}`. -/
@[expose] def l2UnitSphere {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {u | marginalVar μ u = 1}

lemma l2UnitBall_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    l2UnitBall μ = {u | marginalVar μ u ≤ 1} := rfl

lemma l2UnitSphere_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    l2UnitSphere μ = {u | marginalVar μ u = 1} := rfl

@[simp]
lemma mem_l2UnitBall_iff {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ l2UnitBall μ ↔ marginalVar μ u ≤ 1 := Iff.rfl

@[simp]
lemma mem_l2UnitSphere_iff {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ l2UnitSphere μ ↔ marginalVar μ u = 1 := Iff.rfl

/-- A covariance estimation procedure `φ : (ℝ^d)^N × ℝ → ℝ^{d × d}` returns a positive
semi-definite matrix for every sample and confidence parameter `δ ∈ (0, 1)` (`main.tex:137-147`). -/
@[expose] def IsCovEstimator {d N : ℕ}
    (φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ (x : Fin N → EuclideanSpace ℝ (Fin d)) (δ : ℝ),
    0 < δ → δ < 1 → (φ x δ).PosSemidef

lemma isCovEstimator_def {d N : ℕ}
    (φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ) :
    IsCovEstimator φ =
      ∀ (x : Fin N → EuclideanSpace ℝ (Fin d)) (δ : ℝ),
        0 < δ → δ < 1 → (φ x δ).PosSemidef := rfl

@[simp]
lemma isCovEstimator_iff {d N : ℕ}
    {φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ} :
    IsCovEstimator φ ↔
      ∀ (x : Fin N → EuclideanSpace ℝ (Fin d)) (δ : ℝ),
        0 < δ → δ < 1 → (φ x δ).PosSemidef := Iff.rfl

/-- Definition `def:L_4-L_2-assumption` (`main.tex:151-157`): a centred probability
measure `μ` on `ℝ^d` satisfies an `L₄–L₂` norm equivalence with constant `κ` if
`(E⟨X, u⟩⁴)^{1/4} ≤ κ (E⟨X, u⟩²)^{1/2}` for every `u ∈ S^{d-1}`. -/
@[expose] def SatisfiesL4L2Equiv {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (κ : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
  MemLp id 4 μ ∧
  ∫ x, x ∂μ = 0 ∧
  0 ≤ κ ∧
  ∀ u ∈ unitSphere d, (∫ x, ⟪x, u⟫ ^ 4 ∂μ) ^ (1 / 4 : ℝ) ≤ κ * marginalStd μ u

lemma satisfiesL4L2Equiv_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (κ : ℝ) :
    SatisfiesL4L2Equiv μ κ =
      (IsProbabilityMeasure μ ∧ MemLp id 4 μ ∧ ∫ x, x ∂μ = 0 ∧ 0 ≤ κ ∧
        ∀ u ∈ unitSphere d, (∫ x, ⟪x, u⟫ ^ 4 ∂μ) ^ (1 / 4 : ℝ) ≤ κ * marginalStd μ u) := rfl

lemma SatisfiesL4L2Equiv.memLp_two {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ}
    (h : SatisfiesL4L2Equiv μ κ) : MemLp id 2 μ := by
  have : IsProbabilityMeasure μ := h.1
  exact h.2.1.mono_exponent (by norm_num)

lemma SatisfiesL4L2Equiv.fourth_moment_le {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {κ : ℝ} (h : SatisfiesL4L2Equiv μ κ) (u : EuclideanSpace ℝ (Fin d)) :
    ∫ x, ⟪x, u⟫ ^ 4 ∂μ ≤ κ ^ 4 * (marginalVar μ u) ^ 2 := by
  by_cases hu : u = 0
  · simp [hu, marginalVar]
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set u' : EuclideanSpace ℝ (Fin d) := ‖u‖⁻¹ • u
  have hu' : u' ∈ unitSphere d := by
    rw [mem_unitSphere_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hun.ne']
  have h1 := h.2.2.2.2 u' hu'
  have hnn_int : 0 ≤ ∫ x, ⟪x, u'⟫ ^ 4 ∂μ := integral_nonneg (fun _ ↦ by positivity)
  have hpow : ((∫ x, ⟪x, u'⟫ ^ 4 ∂μ) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) ≤
      (κ * marginalStd μ u') ^ (4 : ℝ) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hnn_int _) h1 (by norm_num)
  rw [← Real.rpow_mul hnn_int, show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow,
    show marginalStd μ u' ^ 4 = (marginalStd μ u' ^ 2) ^ 2 by ring, marginalStd_sq] at hpow
  have hscale4 : ∫ x, ⟪x, u'⟫ ^ 4 ∂μ = ‖u‖⁻¹ ^ 4 * ∫ x, ⟪x, u⟫ ^ 4 ∂μ := by
    have : ∀ x : EuclideanSpace ℝ (Fin d), ⟪x, u'⟫ ^ 4 = ‖u‖⁻¹ ^ 4 * ⟪x, u⟫ ^ 4 := by
      intro x
      simp [u', inner_smul_right, mul_pow]
    simp_rw [this, integral_const_mul]
  have hscale2 : marginalVar μ u' = ‖u‖⁻¹ ^ 2 * marginalVar μ u := by
    rw [marginalVar]
    have : ∀ x : EuclideanSpace ℝ (Fin d), ⟪x, u'⟫ ^ 2 = ‖u‖⁻¹ ^ 2 * ⟪x, u⟫ ^ 2 := by
      intro x
      simp [u', inner_smul_right, mul_pow]
    simp_rw [this, integral_const_mul, marginalVar]
  rw [hscale4, hscale2] at hpow
  have hinv4 : ‖u‖ ^ 4 * ‖u‖⁻¹ ^ 4 = 1 := by field_simp [hun.ne']
  calc ∫ x, ⟪x, u⟫ ^ 4 ∂μ
      = ‖u‖ ^ 4 * (‖u‖⁻¹ ^ 4 * ∫ x, ⟪x, u⟫ ^ 4 ∂μ) := by
        rw [← mul_assoc, hinv4, one_mul]
    _ ≤ ‖u‖ ^ 4 * (κ ^ 4 * (‖u‖⁻¹ ^ 2 * marginalVar μ u) ^ 2) := by gcongr
    _ = κ ^ 4 * (marginalVar μ u) ^ 2 := by
        field_simp [hun.ne']

/-- Remark at `main.tex:159-161`: if a probability measure `μ` satisfies an `L₄–L₂` norm
equivalence with constant `κ` and has a direction with positive variance, then `1 ≤ κ`. -/
theorem one_le_of_satisfiesL4L2Equiv {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ}
    (h : SatisfiesL4L2Equiv μ κ) {u : EuclideanSpace ℝ (Fin d)} (hpos : 0 < marginalVar μ u) :
    1 ≤ κ := by
  have : IsProbabilityMeasure μ := h.1
  have h4 := h.fourth_moment_le u
  have hcs : (marginalVar μ u) ^ 2 ≤ ∫ x, ⟪x, u⟫ ^ 4 ∂μ := by
    have hlin : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, u⟫) 4 μ := by
      have := (innerSL ℝ u).comp_memLp' h.2.1
      simpa [real_inner_comm] using this
    have : ENNReal.HolderTriple 4 4 2 := ⟨by
      have h1 : ((4 : ENNReal)⁻¹ + (4 : ENNReal)⁻¹).toReal = ((2 : ENNReal)⁻¹).toReal := by
        rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_inv, ENNReal.toReal_inv]
        norm_num
      exact (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp h1⟩
    have hmem2 : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, u⟫ ^ 2) 2 μ := by
      simpa [sq] using hlin.fun_mul hlin
    have hsub : 0 ≤ ∫ x, (⟪x, u⟫ ^ 2 - marginalVar μ u) ^ 2 ∂μ :=
      integral_nonneg (fun _ ↦ sq_nonneg _)
    have hint4 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, u⟫ ^ 4) μ := by
      have := hmem2.integrable_sq
      refine this.congr ?_
      filter_upwards with x
      ring
    have hint2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, u⟫ ^ 2) μ :=
      hmem2.integrable (by norm_num)
    have hexp : ∫ x, (⟪x, u⟫ ^ 2 - marginalVar μ u) ^ 2 ∂μ =
        (∫ x, ⟪x, u⟫ ^ 4 ∂μ) - (marginalVar μ u) ^ 2 := by
      have h1 : (fun x : EuclideanSpace ℝ (Fin d) ↦ (⟪x, u⟫ ^ 2 - marginalVar μ u) ^ 2) =
          fun x ↦ (⟪x, u⟫ ^ 4 - 2 * marginalVar μ u * ⟪x, u⟫ ^ 2) + (marginalVar μ u) ^ 2 := by
        ext x; ring
      rw [h1]
      have hadd := integral_add (μ := μ)
        (f := fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, u⟫ ^ 4 - 2 * marginalVar μ u * ⟪x, u⟫ ^ 2)
        (g := fun _ ↦ (marginalVar μ u) ^ 2)
        (hint4.sub (hint2.const_mul _)) (integrable_const _)
      have hsub' := integral_sub (μ := μ)
        (f := fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, u⟫ ^ 4)
        (g := fun x : EuclideanSpace ℝ (Fin d) ↦ 2 * marginalVar μ u * ⟪x, u⟫ ^ 2)
        hint4 (hint2.const_mul _)
      rw [hadd, hsub', integral_const_mul, integral_const]
      simp [marginalVar]
      ring
    linarith
  have hsq_pos : 0 < (marginalVar μ u) ^ 2 := sq_pos_of_pos hpos
  have hk4 : 1 ≤ κ ^ 4 := by
    have : (1 : ℝ) * (marginalVar μ u) ^ 2 ≤ κ ^ 4 * (marginalVar μ u) ^ 2 := by
      simpa using le_trans hcs h4
    exact le_of_mul_le_mul_right this hsq_pos
  have hk0 : 0 ≤ κ := h.2.2.2.1
  by_contra hlt
  push Not at hlt
  have hsq : κ ^ 2 < 1 := by nlinarith
  have h4lt : κ ^ 4 < 1 := by
    calc κ ^ 4 = (κ ^ 2) * (κ ^ 2) := by ring
      _ < 1 * 1 := by nlinarith [sq_nonneg κ]
      _ = 1 := one_mul 1
  linarith

/-- Standing Assumption `basic_assumption` (`main.tex:203-205`): `X` has a symmetric,
absolutely continuous density with respect to Lebesgue measure, invertible (positive definite)
covariance matrix, and satisfies an `L₄–L₂` norm equivalence with constant `κ`. -/
@[expose] def SatisfiesBasicAssumption {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (κ : ℝ) : Prop :=
  SatisfiesL4L2Equiv μ κ ∧
  μ.map Neg.neg = μ ∧
  μ ≪ volume ∧
  (TauCeti.covMatrix μ).PosDef

lemma satisfiesBasicAssumption_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (κ : ℝ) :
    SatisfiesBasicAssumption μ κ =
      (SatisfiesL4L2Equiv μ κ ∧ μ.map Neg.neg = μ ∧ μ ≪ volume ∧
        (TauCeti.covMatrix μ).PosDef) := rfl

/-- The class `𝒫_S` of centred probability measures on `ℝ^d` with finite second moment whose
covariance matrix equals `S` (`main.tex:283`). -/
@[expose] def covClassEq {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    Set (Measure (EuclideanSpace ℝ (Fin d))) :=
  {μ | IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ ∫ x, x ∂μ = 0 ∧ TauCeti.covMatrix μ = S}

/-- The class `𝒫_{⪯ S}` of centred probability measures on `ℝ^d` with finite second moment whose
covariance matrix satisfies `uᵀ Σ_X u ≤ uᵀ S u` for all `u ∈ S^{d-1}` (`main.tex:228-231`). -/
@[expose] def covClassLe {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    Set (Measure (EuclideanSpace ℝ (Fin d))) :=
  {μ | IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ ∫ x, x ∂μ = 0 ∧
    (S - TauCeti.covMatrix μ).PosSemidef}

/-- The rotation-invariant spectral class `{μ : ‖Σ_μ‖_{2→2} ≤ λ_1(S), Tr(Σ_μ) ≤ Tr(S)}` of centred
probability measures on `ℝ^d` (the minimax class of Lounici 2014). -/
@[expose] def covClassSpec {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    Set (Measure (EuclideanSpace ℝ (Fin d))) :=
  {μ | IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ ∫ x, x ∂μ = 0 ∧
    opNorm (TauCeti.covMatrix μ) ≤ opNorm S ∧ (TauCeti.covMatrix μ).trace ≤ S.trace}

/-- Orthogonal projection matrix onto a subspace `E ⊆ ℝ^d` in the standard orthonormal basis. -/
@[expose] noncomputable def orthProjMatrix {d : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    Matrix (Fin d) (Fin d) ℝ :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm E.starProjection

lemma toEuclideanCLM_orthProjMatrix {d : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (orthProjMatrix E) = E.starProjection := by
  simp [orthProjMatrix]

lemma orthProjMatrix_toEuclideanLin {d : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) :
    (orthProjMatrix E).toEuclideanLin u = E.starProjection u := by
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, toEuclideanCLM_orthProjMatrix]
  rfl

lemma orthProjMatrix_isHermitian {d : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    (orthProjMatrix E).IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff]
  intro u v
  simp only [orthProjMatrix_toEuclideanLin]
  exact E.starProjection_isSymmetric u v

lemma orthProjMatrix_mul_self {d : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    orthProjMatrix E * orthProjMatrix E = orthProjMatrix E := by
  apply (Matrix.toEuclideanCLM (𝕜 := ℝ)).injective
  change Matrix.toEuclideanCLM (𝕜 := ℝ) (orthProjMatrix E * orthProjMatrix E) =
    Matrix.toEuclideanCLM (𝕜 := ℝ) (orthProjMatrix E)
  rw [map_mul, toEuclideanCLM_orthProjMatrix]
  apply ContinuousLinearMap.ext
  intro u
  exact Submodule.starProjection_mem_subspace_eq_self
    ⟨E.starProjection u, E.starProjection_apply_mem u⟩

/-- The class `𝒫'_{S, u}` of centred probability measures on `ℝ^d` with `uᵀ Σ_X u = uᵀ S u`
and `Tr(P_{E^⊥} Σ_X P_{E^⊥}ᵀ) ≤ Tr(P_{E^⊥} S P_{E^⊥}ᵀ)` (`main.tex:488-491`). -/
@[expose] def covClassMixed {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d)) :
    Set (Measure (EuclideanSpace ℝ (Fin d))) :=
  {μ | IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ ∫ x, x ∂μ = 0 ∧
    quadForm (TauCeti.covMatrix μ) u = quadForm S u ∧
    (orthProjMatrix Eᗮ * TauCeti.covMatrix μ * (orthProjMatrix Eᗮ)ᵀ).trace ≤
      (orthProjMatrix Eᗮ * S * (orthProjMatrix Eᗮ)ᵀ).trace}

/-- Support functional `‖x‖_T = sup_{t ∈ T} ⟨t, x⟩` (`main.tex:266-269`). -/
@[expose] noncomputable def supportNorm {d : ℕ} (T : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun t ↦ ⟪t, x⟫) '' T)

/-- Gaussian mean width `ℓ*(T) = E sup_{t ∈ T} ⟨g, t⟩` (`main.tex:262-265`). -/
@[expose] noncomputable def gaussianMeanWidth {d : ℕ} (T : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∫ g, sSup ((fun t ↦ ⟪g, t⟫) '' T) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

lemma supportNorm_def {d : ℕ} (T : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    supportNorm T x = sSup ((fun t ↦ ⟪t, x⟫) '' T) := rfl

lemma gaussianMeanWidth_def {d : ℕ} (T : Set (EuclideanSpace ℝ (Fin d))) :
    gaussianMeanWidth T =
      ∫ g, sSup ((fun t ↦ ⟪g, t⟫) '' T) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := rfl

end Papers.arxiv_2402_08288
