module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Hirsch, Federico Pichi, Jan S.
   Hesthaven, "Neural Empirical Interpolation Method for Nonlinear Model Reduction",
   arXiv:2406.03562, https://arxiv.org/abs/2406.03562, DOI: https://doi.org/10.1137/24m1681434.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ModelReduction.Deim
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Problem Setting, DEIM Bridge, and NEIM Expansion Operators

This module formalizes the reduced-order modeling (ROM) setup, Discrete Empirical Interpolation
Method (DEIM) hyper-reduction, and core expansion and error functionals of the Neural Empirical
Interpolation Method (NEIM) from Sections 2 and 3.1–3.2 of Hirsch, Pichi, and Hesthaven
(`arXiv:2406.03562`):

- Full-order discrete nonlinear systems and POD–Galerkin reduced-order systems, together with
  affine parameter-decomposition precomputation identities;
- DEIM hyper-reduction of the reduced nonlinear term on canonical `Matrix.deimProj` and
  `Matrix.deimIndices` operators;
- NEIM affine-neural expansions, pointwise Euclidean error, and quadrature-weighted squared error
  functionals.

## Main declarations

- `Papers.arxiv_2406_03562.matMulEuclid`, `podLift`, `podProj`, `projNonlin`: Euclidean matrix
  action, POD subspace lifting, POD projection, and projected nonlinearity.
- `Papers.arxiv_2406_03562.fomResidual`, `IsFOMSolution`, `romResidual`, `IsROMSolution`:
  full-order and POD–Galerkin reduced-order nonlinear equations, Galerkin residual compatibility,
  and affine decomposition precomputation theorems `reducedLinearOp_affine_decomp` and
  `reducedForcing_affine_decomp`.
- `Papers.arxiv_2406_03562.deimReducedNonlin`, `deimReducedNonlin_eq_compressed`,
  `deim_greedy_wellPosed`: DEIM approximation of the reduced nonlinearity, online evaluation via
  selected spatial rows, and greedy index non-singularity for linearly independent snapshots.
- `Papers.arxiv_2406_03562.neimApprox`, `neimPointwiseError`, `neimWeightedSqError`: NEIM
  expansion and error functionals.

## Source correspondence

From `NEIM.tex` (`arXiv:2406.03562`):

- `\label{eq:discrete_problem}` (`NEIM.tex:120-124`): `fomResidual`, `IsFOMSolution`.
- `\label{eq:reduced_order_problem}` (`NEIM.tex:126-140`): `podLift`, `podProj`, `projNonlin`,
  `romResidual`, `IsROMSolution`, `reducedLinearOp_affine_decomp`, `reducedForcing_affine_decomp`.
- `\label{alg:DEIM}` (`NEIM.tex:141-164`): `deimReducedNonlin`, `deimReducedNonlin_eq_compressed`,
  `deim_greedy_wellPosed`.
- `\label{eq:neim_approx}` (`NEIM.tex:170-177`): `neimApprox`.
- `\label{eq:error_expression}` (`NEIM.tex:182-186`, `229-234`): `neimPointwiseError`,
  `neimWeightedSqError`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_03562

open scoped InnerProductSpace
open Matrix

/-! ### Euclidean Matrix Action, POD Projection, and Full/Reduced-Order Equations -/

section ProblemSetting

/-- Action of a real `m × n` matrix on `EuclideanSpace ℝ (Fin n)` landing in
`EuclideanSpace ℝ (Fin m)`. -/
noncomputable def matMulEuclid {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (M *ᵥ v.ofLp)

lemma matMulEuclid_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    matMulEuclid M v = WithLp.toLp 2 (M *ᵥ v.ofLp) := by rfl

@[simp, grind =]
lemma ofLp_matMulEuclid {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (matMulEuclid M v).ofLp = M *ᵥ v.ofLp := by rfl

@[simp, grind =]
lemma matMulEuclid_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    matMulEuclid M v i = (M *ᵥ v.ofLp) i := by rfl

@[simp]
lemma matMulEuclid_zero_right {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    matMulEuclid M 0 = 0 := by
  ext i; simp

@[simp]
lemma matMulEuclid_zero_left {m n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    matMulEuclid (0 : Matrix (Fin m) (Fin n) ℝ) v = 0 := by
  ext i; simp

@[simp]
lemma matMulEuclid_add {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    matMulEuclid M (u + v) = matMulEuclid M u + matMulEuclid M v := by
  ext i; simp [Matrix.mulVec_add]

@[simp]
lemma matMulEuclid_sub {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    matMulEuclid M (u - v) = matMulEuclid M u - matMulEuclid M v := by
  ext i; simp [Matrix.mulVec_sub]

@[simp]
lemma matMulEuclid_smul {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (c : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    matMulEuclid M (c • v) = c • matMulEuclid M v := by
  ext i; simp [Matrix.mulVec_smul]

lemma matMulEuclid_add_left {m n : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    matMulEuclid (M₁ + M₂) v = matMulEuclid M₁ v + matMulEuclid M₂ v := by
  ext i; simp [Matrix.add_mulVec]

lemma matMulEuclid_smul_left {m n : ℕ} (c : ℝ) (M : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    matMulEuclid (c • M) v = c • matMulEuclid M v := by
  ext i; simp [Matrix.smul_mulVec]

lemma matMulEuclid_sum {ι : Type*} {m n : ℕ} (s : Finset ι)
    (M : Matrix (Fin m) (Fin n) ℝ) (v : ι → EuclideanSpace ℝ (Fin n)) :
    matMulEuclid M (∑ k ∈ s, v k) = ∑ k ∈ s, matMulEuclid M (v k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma matMulEuclid_sum_left {ι : Type*} {m n : ℕ} (s : Finset ι)
    (M : ι → Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    matMulEuclid (∑ k ∈ s, M k) v = ∑ k ∈ s, matMulEuclid (M k) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, matMulEuclid_add_left, ih]

lemma matMulEuclid_mul {l m n : ℕ} (M₁ : Matrix (Fin l) (Fin m) ℝ)
    (M₂ : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    matMulEuclid (M₁ * M₂) v = matMulEuclid M₁ (matMulEuclid M₂ v) := by
  ext i; simp [Matrix.mulVec_mulVec]

@[simp]
lemma matMulEuclid_one {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    matMulEuclid (1 : Matrix (Fin n) (Fin n) ℝ) v = v := by
  ext i; simp

/-- Adjointness of `matMulEuclid` with respect to the Euclidean inner product. -/
theorem inner_matMulEuclid_left {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin m)) :
    ⟪matMulEuclid M u, w⟫_ℝ = ⟪u, matMulEuclid Mᵀ w⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_matMulEuclid,
    Matrix.dotProduct_mulVec]
  congr 1
  ext j
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]

theorem inner_matMulEuclid_right {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin n)) :
    ⟪u, matMulEuclid M w⟫_ℝ = ⟪matMulEuclid Mᵀ u, w⟫_ℝ := by
  rw [real_inner_comm, inner_matMulEuclid_left, real_inner_comm]

/-- Continuity of the Euclidean matrix action `matMulEuclid M`. -/
theorem continuous_matMulEuclid {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (matMulEuclid M) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  dsimp only [Matrix.mulVec, dotProduct]
  fun_prop

/-- POD subspace lifting `ṽ ↦ U ṽ` mapping a reduced vector in `ℝ^r` into the high-fidelity space
`ℝ^n`. -/
noncomputable def podLift {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (vTilde : EuclideanSpace ℝ (Fin r)) : EuclideanSpace ℝ (Fin n) :=
  matMulEuclid U vTilde

lemma podLift_def {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (vTilde : EuclideanSpace ℝ (Fin r)) :
    podLift U vTilde = matMulEuclid U vTilde := by rfl

@[simp]
lemma podLift_zero {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) :
    podLift U 0 = 0 := matMulEuclid_zero_right U

@[simp]
lemma podLift_add {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (u v : EuclideanSpace ℝ (Fin r)) :
    podLift U (u + v) = podLift U u + podLift U v := matMulEuclid_add U u v

@[simp]
lemma podLift_sub {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (u v : EuclideanSpace ℝ (Fin r)) :
    podLift U (u - v) = podLift U u - podLift U v := matMulEuclid_sub U u v

@[simp]
lemma podLift_smul {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (c : ℝ) (v : EuclideanSpace ℝ (Fin r)) :
    podLift U (c • v) = c • podLift U v := matMulEuclid_smul U c v

/-- POD subspace projection `v ↦ Uᵀ v` mapping a high-fidelity vector in `ℝ^n` onto reduced
coordinates in `ℝ^r`. -/
noncomputable def podProj {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin r) :=
  matMulEuclid Uᵀ v

lemma podProj_def {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    podProj U v = matMulEuclid Uᵀ v := by rfl

@[simp]
lemma podProj_zero {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) :
    podProj U 0 = 0 := matMulEuclid_zero_right Uᵀ

@[simp]
lemma podProj_add {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    podProj U (u + v) = podProj U u + podProj U v := matMulEuclid_add Uᵀ u v

@[simp]
lemma podProj_sub {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    podProj U (u - v) = podProj U u - podProj U v := matMulEuclid_sub Uᵀ u v

@[simp]
lemma podProj_smul {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (c : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    podProj U (c • v) = c • podProj U v := matMulEuclid_smul Uᵀ c v

lemma podProj_sum {ι : Type*} {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (s : Finset ι) (v : ι → EuclideanSpace ℝ (Fin n)) :
    podProj U (∑ k ∈ s, v k) = ∑ k ∈ s, podProj U (v k) :=
  matMulEuclid_sum s Uᵀ v

/-- Continuity of the POD projection `podProj U`. -/
theorem continuous_podProj {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) :
    Continuous (podProj U) := by
  rw [funext (podProj_def U)]
  exact continuous_matMulEuclid Uᵀ

/-- When `U` has orthonormal columns (`Uᵀ * U = 1`), `podProj U` is a left inverse to
`podLift U`. -/
theorem podProj_podLift {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    (vTilde : EuclideanSpace ℝ (Fin r)) :
    podProj U (podLift U vTilde) = vTilde := by
  rw [podProj_def, podLift_def, ← matMulEuclid_mul, hU, matMulEuclid_one]

/-- When `U` has orthonormal columns (`Uᵀ * U = 1`), `podLift U` preserves Euclidean norms. -/
theorem norm_podLift {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    (vTilde : EuclideanSpace ℝ (Fin r)) :
    ‖podLift U vTilde‖ = ‖vTilde‖ := by
  have hsq : ‖podLift U vTilde‖ ^ 2 = ‖vTilde‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, podLift_def,
      inner_matMulEuclid_left, ← matMulEuclid_mul, hU, matMulEuclid_one]
  nlinarith [norm_nonneg (podLift U vTilde), norm_nonneg vTilde]

/-- When `U` has orthonormal columns (`Uᵀ * U = 1`), `podProj U` is norm-nonexpansive
(`‖Uᵀ v‖₂ ≤ ‖v‖₂`). -/
theorem norm_podProj_le {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖podProj U v‖ ≤ ‖v‖ := by
  have horth : ⟪v - podLift U (podProj U v), podLift U (podProj U v)⟫_ℝ = 0 := by
    rw [inner_sub_left, podLift_def, inner_matMulEuclid_right, ← podProj_def,
      inner_matMulEuclid_left, ← matMulEuclid_mul, hU, matMulEuclid_one, sub_self]
  have hpyth : ‖v‖ ^ 2 = ‖v - podLift U (podProj U v)‖ ^ 2 + ‖podProj U v‖ ^ 2 := by
    have hsplit : v = (v - podLift U (podProj U v)) + podLift U (podProj U v) := by abel
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real, horth, norm_podLift hU]
    ring
  have hnn : 0 ≤ ‖v - podLift U (podProj U v)‖ ^ 2 := sq_nonneg _
  nlinarith [norm_nonneg (podProj U v), norm_nonneg v]

/-- Residual `A(μ) v + N(v; μ) - f(μ)` of the discrete parameterized nonlinear problem. -/
noncomputable def fomResidual {n : ℕ} {P : Type*}
    (A : P → Matrix (Fin n) (Fin n) ℝ)
    (N : EuclideanSpace ℝ (Fin n) → P → EuclideanSpace ℝ (Fin n))
    (f : P → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (μ : P) : EuclideanSpace ℝ (Fin n) :=
  matMulEuclid (A μ) v + N v μ - f μ

lemma fomResidual_def {n : ℕ} {P : Type*}
    (A : P → Matrix (Fin n) (Fin n) ℝ)
    (N : EuclideanSpace ℝ (Fin n) → P → EuclideanSpace ℝ (Fin n))
    (f : P → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (μ : P) :
    fomResidual A N f v μ = matMulEuclid (A μ) v + N v μ - f μ := by rfl

/-- Predicate that `v ∈ ℝ^n` solves the discrete full-order equation `A(μ) v + N(v; μ) = f(μ)`. -/
def IsFOMSolution {n : ℕ} {P : Type*}
    (A : P → Matrix (Fin n) (Fin n) ℝ)
    (N : EuclideanSpace ℝ (Fin n) → P → EuclideanSpace ℝ (Fin n))
    (f : P → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (μ : P) : Prop :=
  matMulEuclid (A μ) v + N v μ = f μ

@[simp, grind =]
lemma isFOMSolution_iff {n : ℕ} {P : Type*}
    (A : P → Matrix (Fin n) (Fin n) ℝ)
    (N : EuclideanSpace ℝ (Fin n) → P → EuclideanSpace ℝ (Fin n))
    (f : P → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (μ : P) :
    IsFOMSolution A N f v μ ↔ matMulEuclid (A μ) v + N v μ = f μ := by rfl

lemma fomResidual_eq_zero_iff {n : ℕ} {P : Type*}
    (A : P → Matrix (Fin n) (Fin n) ℝ)
    (N : EuclideanSpace ℝ (Fin n) → P → EuclideanSpace ℝ (Fin n))
    (f : P → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (μ : P) :
    fomResidual A N f v μ = 0 ↔ IsFOMSolution A N f v μ := by
  rw [fomResidual_def, isFOMSolution_iff, sub_eq_zero]

/-- POD-projected nonlinearity `(v, μ) ↦ Uᵀ N(v; μ)` in `ℝ^r`. -/
noncomputable def projNonlin {n r : ℕ} {P : Type*}
    (U : Matrix (Fin n) (Fin r) ℝ)
    (N : EuclideanSpace ℝ (Fin n) → P → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (μ : P) : EuclideanSpace ℝ (Fin r) :=
  podProj U (N v μ)

lemma projNonlin_def {n r : ℕ} {P : Type*}
    (U : Matrix (Fin n) (Fin r) ℝ)
    (N : EuclideanSpace ℝ (Fin n) → P → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (μ : P) :
    projNonlin U N v μ = podProj U (N v μ) := by rfl

/-- Residual `(Uᵀ A(μ) U) ṽ + Uᵀ N(U ṽ; μ) - Uᵀ f(μ)` of the POD–Galerkin reduced-order
problem. -/
noncomputable def romResidual {n r : ℕ} {P : Type*}
    (U : Matrix (Fin n) (Fin r) ℝ)
    (A : P → Matrix (Fin n) (Fin n) ℝ)
    (N : EuclideanSpace ℝ (Fin n) → P → EuclideanSpace ℝ (Fin n))
    (f : P → EuclideanSpace ℝ (Fin n))
    (vTilde : EuclideanSpace ℝ (Fin r)) (μ : P) : EuclideanSpace ℝ (Fin r) :=
  matMulEuclid (Uᵀ * A μ * U) vTilde + projNonlin U N (podLift U vTilde) μ - podProj U (f μ)

lemma romResidual_def {n r : ℕ} {P : Type*}
    (U : Matrix (Fin n) (Fin r) ℝ)
    (A : P → Matrix (Fin n) (Fin n) ℝ)
    (N : EuclideanSpace ℝ (Fin n) → P → EuclideanSpace ℝ (Fin n))
    (f : P → EuclideanSpace ℝ (Fin n))
    (vTilde : EuclideanSpace ℝ (Fin r)) (μ : P) :
    romResidual U A N f vTilde μ =
      matMulEuclid (Uᵀ * A μ * U) vTilde + projNonlin U N (podLift U vTilde) μ -
        podProj U (f μ) := by rfl

/-- Predicate that `ṽ ∈ ℝ^r` solves the POD–Galerkin reduced-order problem
`(Uᵀ A(μ) U) ṽ + Uᵀ N(U ṽ; μ) = Uᵀ f(μ)`. -/
def IsROMSolution {n r : ℕ} {P : Type*}
    (U : Matrix (Fin n) (Fin r) ℝ)
    (A : P → Matrix (Fin n) (Fin n) ℝ)
    (N : EuclideanSpace ℝ (Fin n) → P → EuclideanSpace ℝ (Fin n))
    (f : P → EuclideanSpace ℝ (Fin n))
    (vTilde : EuclideanSpace ℝ (Fin r)) (μ : P) : Prop :=
  matMulEuclid (Uᵀ * A μ * U) vTilde + projNonlin U N (podLift U vTilde) μ = podProj U (f μ)

@[simp, grind =]
lemma isROMSolution_iff {n r : ℕ} {P : Type*}
    (U : Matrix (Fin n) (Fin r) ℝ)
    (A : P → Matrix (Fin n) (Fin n) ℝ)
    (N : EuclideanSpace ℝ (Fin n) → P → EuclideanSpace ℝ (Fin n))
    (f : P → EuclideanSpace ℝ (Fin n))
    (vTilde : EuclideanSpace ℝ (Fin r)) (μ : P) :
    IsROMSolution U A N f vTilde μ ↔
      matMulEuclid (Uᵀ * A μ * U) vTilde + projNonlin U N (podLift U vTilde) μ =
        podProj U (f μ) := by rfl

/-- Galerkin projection identity: the reduced-order residual equals the POD projection of the
full-order residual evaluated at the lifted state `U ṽ`. -/
theorem romResidual_eq_podProj_fomResidual {n r : ℕ} {P : Type*}
    (U : Matrix (Fin n) (Fin r) ℝ)
    (A : P → Matrix (Fin n) (Fin n) ℝ)
    (N : EuclideanSpace ℝ (Fin n) → P → EuclideanSpace ℝ (Fin n))
    (f : P → EuclideanSpace ℝ (Fin n))
    (vTilde : EuclideanSpace ℝ (Fin r)) (μ : P) :
    romResidual U A N f vTilde μ = podProj U (fomResidual A N f (podLift U vTilde) μ) := by
  rw [romResidual_def, fomResidual_def, podProj_sub, podProj_add, projNonlin_def]
  congr 2
  rw [podProj_def, podLift_def, ← matMulEuclid_mul, ← matMulEuclid_mul, Matrix.mul_assoc]

/-- Offline-online precomputation identity for an affinely parameterized linear operator
`A(μ) = ∑ i, θ_i^A(μ) A_i`: the reduced matrix `Uᵀ A(μ) U` decomposes into precomputed `r × r`
matrices `Uᵀ A_i U`. -/
theorem reducedLinearOp_affine_decomp {n r q₁ : ℕ} {P : Type*}
    (U : Matrix (Fin n) (Fin r) ℝ)
    (θA : Fin q₁ → P → ℝ) (A_modes : Fin q₁ → Matrix (Fin n) (Fin n) ℝ)
    {A : P → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ μ, A μ = ∑ i : Fin q₁, θA i μ • A_modes i) (μ : P) :
    Uᵀ * A μ * U = ∑ i : Fin q₁, θA i μ • (Uᵀ * A_modes i * U) := by
  rw [hA μ, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Offline-online precomputation identity for an affinely parameterized forcing term
`f(μ) = ∑ i, θ_i^f(μ) f_i`: the reduced forcing `Uᵀ f(μ)` decomposes into precomputed `r`-vectors
`Uᵀ f_i`. -/
theorem reducedForcing_affine_decomp {n r q₂ : ℕ} {P : Type*}
    (U : Matrix (Fin n) (Fin r) ℝ)
    (θf : Fin q₂ → P → ℝ) (f_modes : Fin q₂ → EuclideanSpace ℝ (Fin n))
    {f : P → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ μ, f μ = ∑ i : Fin q₂, θf i μ • f_modes i) (μ : P) :
    podProj U (f μ) = ∑ i : Fin q₂, θf i μ • podProj U (f_modes i) := by
  rw [hf μ, podProj_sum]
  refine Finset.sum_congr rfl fun i _ ↦ podProj_smul U (θf i μ) (f_modes i)

end ProblemSetting

/-! ### Discrete Empirical Interpolation Method (DEIM) Hyper-Reduction -/

section DEIM

/-- DEIM approximation `Uᵀ V_k (Pᵀ V_k)⁻¹ Pᵀ N(U ṽ; μ)` of the POD-projected nonlinearity in
`ℝ^r`, built on `Matrix.deimProj` and `Matrix.deimSelectionMatrix`. -/
noncomputable def deimReducedNonlin {n r k : ℕ} {P : Type*}
    (U : Matrix (Fin n) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin k) ℝ) (p : Fin k → Fin n)
    (N : EuclideanSpace ℝ (Fin n) → P → EuclideanSpace ℝ (Fin n))
    (vTilde : EuclideanSpace ℝ (Fin r)) (μ : P) : EuclideanSpace ℝ (Fin r) :=
  podProj U (matMulEuclid (Matrix.deimProj V (Matrix.deimSelectionMatrix p))
    (N (podLift U vTilde) μ))

lemma deimReducedNonlin_def {n r k : ℕ} {P : Type*}
    (U : Matrix (Fin n) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin k) ℝ) (p : Fin k → Fin n)
    (N : EuclideanSpace ℝ (Fin n) → P → EuclideanSpace ℝ (Fin n))
    (vTilde : EuclideanSpace ℝ (Fin r)) (μ : P) :
    deimReducedNonlin U V p N vTilde μ =
      podProj U (matMulEuclid (Matrix.deimProj V (Matrix.deimSelectionMatrix p))
        (N (podLift U vTilde) μ)) := by rfl

/-- Compressed online evaluation formula for DEIM: `deimReducedNonlin` depends on the high-fidelity
nonlinearity `N(U ṽ; μ)` solely through its `k` selected spatial entries `j ↦ N(U ṽ; μ)_{p_j}`,
multiplied by the precomputed `r × k` matrix `Uᵀ V_k (Pᵀ V_k)⁻¹`. -/
theorem deimReducedNonlin_eq_compressed {n r k : ℕ} {P : Type*}
    (U : Matrix (Fin n) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin k) ℝ) (p : Fin k → Fin n)
    (N : EuclideanSpace ℝ (Fin n) → P → EuclideanSpace ℝ (Fin n))
    (vTilde : EuclideanSpace ℝ (Fin r)) (μ : P) :
    deimReducedNonlin U V p N vTilde μ =
      matMulEuclid (Uᵀ * V * ((Matrix.deimSelectionMatrix p)ᵀ * V)⁻¹)
        (WithLp.toLp 2 fun j : Fin k ↦ N (podLift U vTilde) μ (p j)) := by
  rw [deimReducedNonlin_def, podProj_def, Matrix.deimProj_def, ← matMulEuclid_mul]
  have hassoc :
      Uᵀ * (V * ((Matrix.deimSelectionMatrix p)ᵀ * V)⁻¹ * (Matrix.deimSelectionMatrix p)ᵀ) =
        (Uᵀ * V * ((Matrix.deimSelectionMatrix p)ᵀ * V)⁻¹) * (Matrix.deimSelectionMatrix p)ᵀ := by
    simp [Matrix.mul_assoc]
  rw [hassoc, matMulEuclid_mul]
  congr 1
  ext j
  simp [Matrix.transpose_deimSelectionMatrix_mulVec]

/-- Well-posedness and exact subspace reproduction of the greedy DEIM procedure: for any nonlinear
snapshot matrix `S_N` with linearly independent columns in `ℝ^n` (`[NeZero n]`), the greedy DEIM
index map `p = Matrix.deimIndices S_N` is injective, `Pᵀ S_N` is invertible, and
`deimReducedNonlin` reproduces `Uᵀ w` identically on every `w` in the column span of `S_N`. -/
theorem deim_greedy_wellPosed {n r ν : ℕ} [NeZero n]
    (U : Matrix (Fin n) (Fin r) ℝ) {S_N : Matrix (Fin n) (Fin ν) ℝ}
    (hSN : LinearIndependent ℝ S_N.col) :
    let p := Matrix.deimIndices S_N
    let P := Matrix.deimSelectionMatrix p
    Function.Injective p ∧ IsUnit (Pᵀ * S_N) ∧
      ∀ c : Fin ν → ℝ,
        podProj U (matMulEuclid (Matrix.deimProj S_N P) (WithLp.toLp 2 (S_N *ᵥ c))) =
          podProj U (WithLp.toLp 2 (S_N *ᵥ c)) := by
  dsimp only
  have hinj : Function.Injective (Matrix.deimIndices S_N) :=
    Matrix.deimIndices_injective hSN
  have hunit : IsUnit ((Matrix.deimSelectionMatrix (Matrix.deimIndices S_N))ᵀ * S_N) :=
    Matrix.isUnit_transpose_deimSelectionMatrix_mul_of_linearIndependent hSN
  refine ⟨hinj, hunit, fun c ↦ ?_⟩
  congr 1
  ext i
  simpa using congr_fun (Matrix.deimProj_mulVec_of_mem_range hunit c) i

end DEIM

/-! ### NEIM Expansion, Pointwise Error, and Weighted Quadrature Squared Error -/

section NEIMExpansion

/-- NEIM `k`-mode expansion `N̂(ṽ; μ) = ∑ ℓ : Fin k, θ_ℓ(μ) M_ℓ(ṽ)` in `ℝ^r`. -/
noncomputable def neimApprox {k r : ℕ} {P : Type*}
    (θ : P → Fin k → ℝ)
    (M : Fin k → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (vTilde : EuclideanSpace ℝ (Fin r)) (μ : P) : EuclideanSpace ℝ (Fin r) :=
  ∑ ℓ : Fin k, θ μ ℓ • M ℓ vTilde

lemma neimApprox_def {k r : ℕ} {P : Type*}
    (θ : P → Fin k → ℝ)
    (M : Fin k → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (vTilde : EuclideanSpace ℝ (Fin r)) (μ : P) :
    neimApprox θ M vTilde μ = ∑ ℓ : Fin k, θ μ ℓ • M ℓ vTilde := by rfl

@[simp, grind =]
lemma neimApprox_apply {k r : ℕ} {P : Type*}
    (θ : P → Fin k → ℝ)
    (M : Fin k → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (vTilde : EuclideanSpace ℝ (Fin r)) (μ : P) (i : Fin r) :
    neimApprox θ M vTilde μ i = ∑ ℓ : Fin k, θ μ ℓ * M ℓ vTilde i := by
  simp [neimApprox]

/-- Zero-mode initialization `N̂^{(0)}(ṽ; μ) = 0`. -/
@[simp]
lemma neimApprox_zero {r : ℕ} {P : Type*}
    (θ : P → Fin 0 → ℝ)
    (M : Fin 0 → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (vTilde : EuclideanSpace ℝ (Fin r)) (μ : P) :
    neimApprox θ M vTilde μ = 0 := by
  simp [neimApprox]

/-- First-step expansion `N̂^{(1)}(ṽ; μ) = θ₁(μ) M₁(ṽ)`. -/
lemma neimApprox_one {r : ℕ} {P : Type*}
    (θ : P → Fin 1 → ℝ)
    (M : Fin 1 → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (vTilde : EuclideanSpace ℝ (Fin r)) (μ : P) :
    neimApprox θ M vTilde μ = θ μ 0 • M 0 vTilde := by
  simp [neimApprox]

/-- Recursive decomposition of a `(j + 1)`-mode NEIM expansion into its leading `j` modes plus the
`(j + 1)`-th mode. -/
lemma neimApprox_succ {j r : ℕ} {P : Type*}
    (θ : P → Fin (j + 1) → ℝ)
    (M : Fin (j + 1) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (vTilde : EuclideanSpace ℝ (Fin r)) (μ : P) :
    neimApprox θ M vTilde μ =
      neimApprox (fun μ' ℓ ↦ θ μ' ℓ.castSucc) (fun ℓ ↦ M ℓ.castSucc) vTilde μ +
        θ μ (Fin.last j) • M (Fin.last j) vTilde := by
  simp [neimApprox, Fin.sum_univ_castSucc]

/-- Pointwise Euclidean approximation error `ℰ(v; μ) = ‖Uᵀ N(v; μ) - N̂(Uᵀ v; μ)‖₂` of a reduced
nonlinearity approximation `approx`. -/
noncomputable def neimPointwiseError {n r : ℕ} {P : Type*}
    (U : Matrix (Fin n) (Fin r) ℝ)
    (N : EuclideanSpace ℝ (Fin n) → P → EuclideanSpace ℝ (Fin n))
    (approx : EuclideanSpace ℝ (Fin r) → P → EuclideanSpace ℝ (Fin r))
    (v : EuclideanSpace ℝ (Fin n)) (μ : P) : ℝ :=
  ‖projNonlin U N v μ - approx (podProj U v) μ‖

lemma neimPointwiseError_def {n r : ℕ} {P : Type*}
    (U : Matrix (Fin n) (Fin r) ℝ)
    (N : EuclideanSpace ℝ (Fin n) → P → EuclideanSpace ℝ (Fin n))
    (approx : EuclideanSpace ℝ (Fin r) → P → EuclideanSpace ℝ (Fin r))
    (v : EuclideanSpace ℝ (Fin n)) (μ : P) :
    neimPointwiseError U N approx v μ = ‖projNonlin U N v μ - approx (podProj U v) μ‖ := by rfl

lemma neimPointwiseError_nonneg {n r : ℕ} {P : Type*}
    (U : Matrix (Fin n) (Fin r) ℝ)
    (N : EuclideanSpace ℝ (Fin n) → P → EuclideanSpace ℝ (Fin n))
    (approx : EuclideanSpace ℝ (Fin r) → P → EuclideanSpace ℝ (Fin r))
    (v : EuclideanSpace ℝ (Fin n)) (μ : P) :
    0 ≤ neimPointwiseError U N approx v μ :=
  norm_nonneg _

@[simp]
lemma neimPointwiseError_zero_approx {n r : ℕ} {P : Type*}
    (U : Matrix (Fin n) (Fin r) ℝ)
    (N : EuclideanSpace ℝ (Fin n) → P → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (μ : P) :
    neimPointwiseError U N (fun _ _ ↦ 0) v μ = ‖projNonlin U N v μ‖ := by
  simp [neimPointwiseError]

/-- Quadrature-weighted squared error `∑ i : Fin m, w_e(μ_i; μ) ℰ(v_i; μ)²` across the training
snapshots `(μ_i, v_i)`. -/
noncomputable def neimWeightedSqError {n r m : ℕ} {P : Type*}
    (U : Matrix (Fin n) (Fin r) ℝ)
    (N : EuclideanSpace ℝ (Fin n) → P → EuclideanSpace ℝ (Fin n))
    (w_e : P → P → ℝ) (μs : Fin m → P) (vs : Fin m → EuclideanSpace ℝ (Fin n))
    (approx : EuclideanSpace ℝ (Fin r) → P → EuclideanSpace ℝ (Fin r))
    (μ : P) : ℝ :=
  ∑ i : Fin m, w_e (μs i) μ * (neimPointwiseError U N approx (vs i) μ) ^ 2

lemma neimWeightedSqError_def {n r m : ℕ} {P : Type*}
    (U : Matrix (Fin n) (Fin r) ℝ)
    (N : EuclideanSpace ℝ (Fin n) → P → EuclideanSpace ℝ (Fin n))
    (w_e : P → P → ℝ) (μs : Fin m → P) (vs : Fin m → EuclideanSpace ℝ (Fin n))
    (approx : EuclideanSpace ℝ (Fin r) → P → EuclideanSpace ℝ (Fin r))
    (μ : P) :
    neimWeightedSqError U N w_e μs vs approx μ =
      ∑ i : Fin m, w_e (μs i) μ * (neimPointwiseError U N approx (vs i) μ) ^ 2 := by rfl

lemma neimWeightedSqError_nonneg {n r m : ℕ} {P : Type*}
    (U : Matrix (Fin n) (Fin r) ℝ)
    (N : EuclideanSpace ℝ (Fin n) → P → EuclideanSpace ℝ (Fin n))
    {w_e : P → P → ℝ} {μs : Fin m → P} (vs : Fin m → EuclideanSpace ℝ (Fin n))
    (approx : EuclideanSpace ℝ (Fin r) → P → EuclideanSpace ℝ (Fin r))
    {μ : P} (hw : ∀ i : Fin m, 0 ≤ w_e (μs i) μ) :
    0 ≤ neimWeightedSqError U N w_e μs vs approx μ :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)

end NEIMExpansion

end Papers.arxiv_2406_03562
