module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haishan Ye, Dachao Lin, Xiangyu Chang,
   Zhihua Zhang, "Anderson Acceleration Without Restart: A Novel Method with $n$-Step Super
   Quadratic Convergence Rate", arXiv:2403.16734v1, https://arxiv.org/abs/2403.16734.
   Copyright (c) 2024 Haishan Ye, Dachao Lin, Xiangyu Chang, Zhihua Zhang, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Definitions for Adjusted Anderson Acceleration Without Restart (`arXiv:2403.16734v1`)

Core norms, convergence definitions, smoothness and nondegeneracy assumptions, Broyden and
Type-I Anderson acceleration (`AA-I`) updates, and the greedy and random Adjusted Anderson
Acceleration (`AAA`) updates and trajectories from Ye, Lin, Chang, and Zhang
(`arXiv:2403.16734v1`).

## Main declarations

* `Papers.«arxiv-2403.16734».opNorm`, `Papers.«arxiv-2403.16734».frobeniusNorm`,
  `Papers.«arxiv-2403.16734».psdEigenvalue`: spectral (`ℓ²`) operator norm, Frobenius norm,
  and decreasing eigenvalues of positive semidefinite real matrices.
* `Papers.«arxiv-2403.16734».IsNStepSuperQuadratic`: `n`-step super quadratic convergence rate
  (`\label{def:qq}`).
* `Papers.«arxiv-2403.16734».HasDifferentiableJacobian`,
  `Papers.«arxiv-2403.16734».HasJacobianLipschitzAt`,
  `Papers.«arxiv-2403.16734».IsNondegenerateRoot`: Fréchet differentiability, Jacobian Lipschitz
  continuity at `x*` (`\label{ass:lisp}`), and nondegeneracy (`\label{ass:optimal}`).
* `Papers.«arxiv-2403.16734».broydenUpdate`, `Papers.«arxiv-2403.16734».aaiMatrixUpdate`,
  `Papers.«arxiv-2403.16734».AAIState`: Broyden's update (`\label{eq:broyden}`) and quasi-Newton
  `AA-I` updates (`\label{eq:x_up}`--`\label{eq:an_up}`).
* `Papers.«arxiv-2403.16734».aaaUpdate`, `Papers.«arxiv-2403.16734».sr1Update`,
  `Papers.«arxiv-2403.16734».greedyDirection`, `Papers.«arxiv-2403.16734».aaaInvUpdate`:
  Adjusted Anderson Acceleration (`\label{eq:aaa_up}`), `SR1` (`\label{eq:sr1}`), greedy
  coordinate selection (`\label{eq:greedy}`), and Sherman--Morrison inverse update.
* `Papers.«arxiv-2403.16734».greedyAAAStep`, `Papers.«arxiv-2403.16734».greedyAAAIter`,
  `Papers.«arxiv-2403.16734».randomAAAStep`, `Papers.«arxiv-2403.16734».randomAAAIter`,
  `Papers.«arxiv-2403.16734».gaussSeqMeasure`: greedy and random `AAA` trajectories
  (`\label{algo:aaa-greedy-random}`).

## Source correspondence

* `main.tex`:
  * `\label{eq:prob}`: nonlinear equation `F x = 0` on `EuclideanSpace ℝ (Fin n)`.
  * `\label{def:qq}`: `IsNStepSuperQuadratic`.
  * `\label{ass:lisp}`: `HasJacobianLipschitzAt`.
  * `\label{ass:optimal}`: `IsNondegenerateRoot`.
  * `\label{eq:broyden}`: `broydenUpdate`.
  * `\label{eq:x_up}`--`\label{eq:an_up}`: `aaiMatrixUpdate`, `AAIState`.
  * `\label{eq:aaa_up}`, `\label{eq:sr1}`, `\label{eq:greedy}`: `aaaUpdate`, `sr1Update`,
    `greedyDirection`.
  * `\label{algo:aaa-greedy-random}`: `greedyAAAStep`, `greedyAAAIter`, `randomAAAStep`,
    `randomAAAIter`, `gaussSeqMeasure`.
  * `\label{eq:rho}`: `greedyRateFactor`, `randomRateFactor`.

## Formalization notes

None in definitions; see `README.md#formalization-notes` for theorem-level notes.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_16734

/-! ### 1. Matrix norms and eigenvalues -/

section MatrixNorms

variable {n : ℕ}

/-- Spectral (`ℓ²`-induced) operator norm `‖A‖₂ = sup_{‖u‖₂ = 1} ‖A u‖₂` on `n × n` real
matrices. -/
def opNorm (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := by
  open scoped Matrix.Norms.L2Operator in
  exact ‖A‖

/-- Unfolding lemma for `opNorm` in terms of `Matrix.toEuclideanCLM`. -/
theorem opNorm_def (A : Matrix (Fin n) (Fin n) ℝ) :
    opNorm A = ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A‖ := by
  open scoped Matrix.Norms.L2Operator in
  unfold opNorm
  exact (Matrix.l2_opNorm_toEuclideanCLM A).symm

/-- `opNorm` is nonnegative. -/
theorem opNorm_nonneg (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ opNorm A := by
  rw [opNorm_def]; exact norm_nonneg _

/-- `opNorm` of the zero matrix is `0`. -/
@[simp] theorem opNorm_zero : opNorm (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  rw [opNorm_def]; simp

/-- `opNorm` is invariant under negation. -/
@[simp] theorem opNorm_neg (A : Matrix (Fin n) (Fin n) ℝ) : opNorm (-A) = opNorm A := by
  rw [opNorm_def, opNorm_def]; simp

/-- Symmetry of `opNorm (A - B)`. -/
theorem opNorm_sub_comm (A B : Matrix (Fin n) (Fin n) ℝ) : opNorm (A - B) = opNorm (B - A) := by
  rw [← opNorm_neg, neg_sub]

/-- Triangle inequality for `opNorm`. -/
theorem opNorm_add_le (A B : Matrix (Fin n) (Fin n) ℝ) : opNorm (A + B) ≤ opNorm A + opNorm B := by
  open scoped Matrix.Norms.L2Operator in
  unfold opNorm
  exact norm_add_le A B

/-- Absolute homogeneity of `opNorm`. -/
theorem opNorm_smul (r : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : opNorm (r • A) = |r| * opNorm A := by
  open scoped Matrix.Norms.L2Operator in
  unfold opNorm
  simpa [Real.norm_eq_abs] using norm_smul r A

/-- Submultiplicativity of `opNorm`. -/
theorem opNorm_mul_le (A B : Matrix (Fin n) (Fin n) ℝ) : opNorm (A * B) ≤ opNorm A * opNorm B := by
  open scoped Matrix.Norms.L2Operator in
  unfold opNorm
  exact norm_mul_le A B

/-- Action bound `‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤ opNorm A * ‖v‖`. -/
theorem opNorm_mulVec_le (A : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤ opNorm A * ‖v‖ := by
  open scoped Matrix.Norms.L2Operator in
  unfold opNorm
  exact A.l2_opNorm_mulVec v

/-- `opNorm 1 ≤ 1` for all `n`. -/
theorem opNorm_one_le : opNorm (1 : Matrix (Fin n) (Fin n) ℝ) ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  unfold opNorm
  exact Matrix.l2_opNorm_one_le (n := Fin n) (𝕜 := ℝ)

/-- `opNorm` is preserved under transpose. -/
@[simp] theorem opNorm_transpose (A : Matrix (Fin n) (Fin n) ℝ) : opNorm Aᵀ = opNorm A := by
  open scoped Matrix.Norms.L2Operator in
  unfold opNorm
  simpa using Matrix.l2_opNorm_conjTranspose A

/-- Frobenius norm `‖A‖_F = (∑_{i,j} A_{i,j}²)^{1/2}` on `n × n` real matrices. -/
def frobeniusNorm (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := by
  open scoped Matrix.Norms.Frobenius in
  exact ‖A‖

/-- Unfolding lemma for `frobeniusNorm`. -/
theorem frobeniusNorm_def (A : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNorm A = Real.sqrt (∑ i, ∑ j, A i j ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  unfold frobeniusNorm
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp

/-- `frobeniusNorm` is nonnegative. -/
theorem frobeniusNorm_nonneg (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frobeniusNorm A := by
  rw [frobeniusNorm_def]; exact Real.sqrt_nonneg _

/-- Squared Frobenius norm equals the sum of squared entries. -/
theorem frobeniusNorm_sq (A : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNorm A ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [frobeniusNorm_def]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Squared Frobenius norm equals `(Aᵀ * A).trace`. -/
theorem frobeniusNorm_sq_eq_trace_transpose_mul (A : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNorm A ^ 2 = (Aᵀ * A).trace := by
  open scoped Matrix.Norms.Frobenius in
  have h1 : inner ℝ A A = frobeniusNorm A ^ 2 := by
    rw [real_inner_self_eq_norm_sq]; rfl
  have h2 : inner ℝ A A = (Aᵀ * A).trace := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul A A
  linarith

/-- Squared Frobenius norm equals the sum of squared Euclidean norms of columns. -/
theorem frobeniusNorm_sq_eq_sum_col_sq (A : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNorm A ^ 2 = ∑ j : Fin n, ‖WithLp.toLp 2 (A *ᵥ Pi.single j 1)‖ ^ 2 := by
  rw [frobeniusNorm_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.mulVec_single, Real.norm_eq_abs, sq_abs]

/-- `frobeniusNorm` of the zero matrix is `0`. -/
@[simp] theorem frobeniusNorm_zero : frobeniusNorm (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  rw [frobeniusNorm_def]; simp

/-- `frobeniusNorm A = 0` iff `A = 0`. -/
@[simp] theorem frobeniusNorm_eq_zero_iff (A : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNorm A = 0 ↔ A = 0 := by
  open scoped Matrix.Norms.Frobenius in
  unfold frobeniusNorm
  exact norm_eq_zero

/-- `frobeniusNorm` is invariant under negation. -/
@[simp] theorem frobeniusNorm_neg (A : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNorm (-A) = frobeniusNorm A := by
  open scoped Matrix.Norms.Frobenius in
  unfold frobeniusNorm
  exact norm_neg A

/-- Symmetry of `frobeniusNorm (A - B)`. -/
theorem frobeniusNorm_sub_comm (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNorm (A - B) = frobeniusNorm (B - A) := by
  rw [← frobeniusNorm_neg, neg_sub]

/-- Triangle inequality for `frobeniusNorm`. -/
theorem frobeniusNorm_add_le (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNorm (A + B) ≤ frobeniusNorm A + frobeniusNorm B := by
  open scoped Matrix.Norms.Frobenius in
  unfold frobeniusNorm
  exact norm_add_le A B

/-- Absolute homogeneity of `frobeniusNorm`. -/
theorem frobeniusNorm_smul (r : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNorm (r • A) = |r| * frobeniusNorm A := by
  open scoped Matrix.Norms.Frobenius in
  unfold frobeniusNorm
  simpa [Real.norm_eq_abs] using norm_smul r A

/-- `frobeniusNorm` is invariant under transpose. -/
@[simp] theorem frobeniusNorm_transpose (A : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNorm Aᵀ = frobeniusNorm A := by
  open scoped Matrix.Norms.Frobenius in
  unfold frobeniusNorm
  exact Matrix.frobenius_norm_transpose A

/-- Spectral norm is bounded above by Frobenius norm: `‖A‖₂ ≤ ‖A‖_F`. -/
theorem opNorm_le_frobeniusNorm (A : Matrix (Fin n) (Fin n) ℝ) :
    opNorm A ≤ frobeniusNorm A := by
  have hfrob : frobeniusNorm A = Real.sqrt (Aᵀ * A).trace := by
    rw [← frobeniusNorm_sq_eq_trace_transpose_mul, Real.sqrt_sq (frobeniusNorm_nonneg A)]
  rw [opNorm_def, hfrob]
  open scoped Matrix.Norms.L2Operator in
  have heq : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A‖ = ‖A‖ :=
    Matrix.l2_opNorm_toEuclideanCLM A
  rw [heq]
  by_cases hn : Nonempty (Fin n)
  · have : Nonempty (Fin n) := hn
    have hpsd : (Aᵀ * A).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self A
    have hsq : ‖A‖ ^ 2 ≤ (Aᵀ * A).trace := by
      rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self,
        conjTranspose_eq_transpose_of_trivial, hpsd.l2_opNorm_eq_eigenvalues₀_zero,
        Matrix.IsHermitian.trace_eq_sum_eigenvalues hpsd.isHermitian]
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
      have h0 : hpsd.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
          hpsd.isHermitian.eigenvalues (e ⟨0, Fintype.card_pos⟩) := by
        simp [Matrix.IsHermitian.eigenvalues, e]
      rw [h0]
      exact Finset.single_le_sum (fun i _ ↦ hpsd.eigenvalues_nonneg i) (Finset.mem_univ _)
    exact Real.le_sqrt_of_sq_le hsq
  · have : IsEmpty (Fin n) := not_nonempty_iff.mp hn
    have hA0 : A = 0 := Subsingleton.elim A 0
    subst hA0; simp

/-- Submultiplicativity `‖A * B‖_F ≤ ‖A‖₂ * ‖B‖_F`. -/
theorem frobeniusNorm_mul_le_opNorm_mul (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNorm (A * B) ≤ opNorm A * frobeniusNorm B := by
  have hsq : frobeniusNorm (A * B) ^ 2 ≤ (opNorm A * frobeniusNorm B) ^ 2 := by
    rw [frobeniusNorm_sq_eq_sum_col_sq, mul_pow, frobeniusNorm_sq_eq_sum_col_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hcol : WithLp.toLp 2 ((A * B) *ᵥ Pi.single j 1) =
        WithLp.toLp 2 (A *ᵥ (WithLp.toLp 2 (B *ᵥ Pi.single j 1)).ofLp) := by
      ext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hcol]
    have hle := opNorm_mulVec_le A (WithLp.toLp 2 (B *ᵥ Pi.single j 1))
    have hnonneg1 : 0 ≤ ‖WithLp.toLp 2 (A *ᵥ (WithLp.toLp 2 (B *ᵥ Pi.single j 1)).ofLp)‖ :=
      norm_nonneg _
    have hnonneg2 : 0 ≤ opNorm A * ‖WithLp.toLp 2 (B *ᵥ Pi.single j 1)‖ :=
      mul_nonneg (opNorm_nonneg _) (norm_nonneg _)
    nlinarith
  have h1 := frobeniusNorm_nonneg (A * B)
  have h2 := mul_nonneg (opNorm_nonneg A) (frobeniusNorm_nonneg B)
  nlinarith

/-- Submultiplicativity `‖A * B‖_F ≤ ‖A‖_F * ‖B‖₂`. -/
theorem frobeniusNorm_mul_le_mul_opNorm (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNorm (A * B) ≤ frobeniusNorm A * opNorm B := by
  calc frobeniusNorm (A * B) = frobeniusNorm (A * B)ᵀ := (frobeniusNorm_transpose _).symm
    _ = frobeniusNorm (Bᵀ * Aᵀ) := by rw [Matrix.transpose_mul]
    _ ≤ opNorm Bᵀ * frobeniusNorm Aᵀ := frobeniusNorm_mul_le_opNorm_mul Bᵀ Aᵀ
    _ = frobeniusNorm A * opNorm B := by rw [opNorm_transpose, frobeniusNorm_transpose, mul_comm]

/-- For any vector `u`, the rank-one orthogonal projection `P_u = (u uᵀ) / (uᵀ u)` has
`opNorm P_u ≤ 1` and `opNorm (1 - P_u) ≤ 1`. -/
theorem opNorm_orthProj_rankOne_le (u : Fin n → ℝ) :
    let P : Matrix (Fin n) (Fin n) ℝ := ((u ⬝ᵥ u)⁻¹) • vecMulVec u u
    opNorm P ≤ 1 ∧ opNorm (1 - P) ≤ 1 := by
  intro P
  by_cases hu : u = 0
  · subst hu
    have hP0 : P = 0 := by simp [P]
    rw [hP0, sub_zero]
    exact ⟨by simp, opNorm_one_le⟩
  · have hdot_pos : 0 < u ⬝ᵥ u := by
      rw [dotProduct]
      refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (u i)) ?_
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
      exact ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    have hP_symm : Pᵀ = P := by
      simp [P, Matrix.transpose_smul, Matrix.transpose_vecMulVec]
    have hP_idem : P * P = P := by
      ext i j
      simp only [P, Matrix.smul_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      have hsum : (∑ k : Fin n, (u ⬝ᵥ u)⁻¹ * (u i * u k) * ((u ⬝ᵥ u)⁻¹ * (u k * u j))) =
          (u ⬝ᵥ u)⁻¹ * ((u ⬝ᵥ u)⁻¹ * ((u ⬝ᵥ u) * (u i * u j))) := by
        simp only [dotProduct, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum]
      field_simp [hdot_pos.ne']
    have hbound (Q : Matrix (Fin n) (Fin n) ℝ) (hQs : Qᵀ = Q) (hQi : Q * Q = Q) :
        opNorm Q ≤ 1 := by
      rw [opNorm_def, ContinuousLinearMap.opNorm_le_iff zero_le_one]
      intro v
      rw [one_mul]
      have hQv : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        have h1 : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q v‖ ^ 2 =
            inner ℝ (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q v)
              (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q v) := by
          rw [real_inner_self_eq_norm_sq]
        have h2 : inner ℝ (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q v)
              (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q v) =
            inner ℝ (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q v) v := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          change (Q *ᵥ v.ofLp) ⬝ᵥ (Q *ᵥ v.ofLp) = v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp)
          rw [dotProduct_mulVec, vecMul_mulVec, hQs, hQi, dotProduct_mulVec]
        have h3 : inner ℝ (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q v) v ≤
            ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q v‖ * ‖v‖ := real_inner_le_norm _ _
        nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q v), norm_nonneg v]
      have hn1 : 0 ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q v‖ := norm_nonneg _
      have hn2 : 0 ≤ ‖v‖ := norm_nonneg v
      nlinarith
    refine ⟨hbound P hP_symm hP_idem, hbound (1 - P) ?_ ?_⟩
    · simp [hP_symm]
    · simp [sub_mul, mul_sub, hP_idem]

/-- Characterization of `opNorm A ≤ c` for `0 ≤ c`. -/
theorem opNorm_le_iff {A : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hc : 0 ≤ c) :
    opNorm A ≤ c ↔ ∀ v : EuclideanSpace ℝ (Fin n),
      ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤ c * ‖v‖ := by
  rw [opNorm_def, ContinuousLinearMap.opNorm_le_iff hc]
  refine forall_congr' fun v ↦ ?_
  simp [Matrix.toLpLin_apply]

/-- Reverse triangle inequality for `opNorm`. -/
theorem opNorm_sub_le (A B : Matrix (Fin n) (Fin n) ℝ) :
    opNorm (A - B) ≤ opNorm A + opNorm B := by
  simpa [sub_eq_add_neg] using opNorm_add_le A (-B)

/-- Reverse triangle inequality for `frobeniusNorm`. -/
theorem frobeniusNorm_sub_le (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNorm (A - B) ≤ frobeniusNorm A + frobeniusNorm B := by
  simpa [sub_eq_add_neg] using frobeniusNorm_add_le A (-B)

/-- The `i`-th largest eigenvalue (`0`-indexed) of a positive semidefinite real `n × n` matrix. -/
def psdEigenvalue {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (i : Fin n) : ℝ :=
  hA.isHermitian.eigenvalues₀ (i.cast (Fintype.card_fin n).symm)

/-- Unfolding lemma for `psdEigenvalue`. -/
theorem psdEigenvalue_def {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (i : Fin n) :
    psdEigenvalue hA i = hA.isHermitian.eigenvalues₀ (i.cast (Fintype.card_fin n).symm) := by
  unfold psdEigenvalue; rfl

/-- Eigenvalues of a PSD matrix are nonnegative. -/
theorem psdEigenvalue_nonneg {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (i : Fin n) :
    0 ≤ psdEigenvalue hA i := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have h1 : psdEigenvalue hA i =
      hA.isHermitian.eigenvalues (e (i.cast (Fintype.card_fin n).symm)) := by
    simp [psdEigenvalue, Matrix.IsHermitian.eigenvalues, e]
  rw [h1]
  exact hA.eigenvalues_nonneg _

/-- Eigenvalues of a PSD matrix are ordered decreasingly (`i ≤ j → λ_j ≤ λ_i`). -/
theorem psdEigenvalue_antitone {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    Antitone (psdEigenvalue hA) := by
  intro i j hij
  unfold psdEigenvalue
  exact hA.isHermitian.eigenvalues₀_antitone hij

/-- Trace of a PSD matrix equals the sum of its eigenvalues. -/
theorem trace_eq_sum_psdEigenvalue {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    A.trace = ∑ i : Fin n, psdEigenvalue hA i := by
  rw [Matrix.IsHermitian.trace_eq_sum_eigenvalues hA.isHermitian]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  refine Fintype.sum_equiv (e.symm.trans (finCongr (Fintype.card_fin n))) _ _ fun i ↦ ?_
  simp [psdEigenvalue, Matrix.IsHermitian.eigenvalues, e]

end MatrixNorms

/-! ### 2. Convergence rate and problem assumptions -/

section Assumptions

variable {n : ℕ}

/-- **Definition (`\label{def:qq}`)**: A sequence `{x_k}` in `ℝ^n` converges to `x_∞` with an
`n`-step super quadratic convergence rate if `x_k → x_∞` and
`‖x_{k+n+1} - x_∞‖ / ‖x_k - x_∞‖² → 0` as `k → ∞`. -/
def IsNStepSuperQuadratic (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (xInf : EuclideanSpace ℝ (Fin n)) : Prop :=
  Tendsto x atTop (𝓝 xInf) ∧
    Tendsto (fun k ↦ ‖x (k + n + 1) - xInf‖ / ‖x k - xInf‖ ^ 2) atTop (𝓝 0)

/-- Unfolding lemma for `IsNStepSuperQuadratic`. -/
theorem isNStepSuperQuadratic_iff (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (xInf : EuclideanSpace ℝ (Fin n)) :
    IsNStepSuperQuadratic n x xInf ↔
      Tendsto x atTop (𝓝 xInf) ∧
        Tendsto (fun k ↦ ‖x (k + n + 1) - xInf‖ / ‖x k - xInf‖ ^ 2) atTop (𝓝 0) := by
  unfold IsNStepSuperQuadratic; rfl

/-- `J : ℝ^n → ℝ^{n×n}` is the Fréchet Jacobian of `F : ℝ^n → ℝ^n` everywhere on `ℝ^n`. -/
def HasDifferentiableJacobian (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x, HasFDerivAt F (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (J x)) x

/-- Unfolding lemma for `HasDifferentiableJacobian`. -/
theorem hasDifferentiableJacobian_iff (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) :
    HasDifferentiableJacobian F J ↔
      ∀ x, HasFDerivAt F (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (J x)) x := by
  unfold HasDifferentiableJacobian; rfl

/-- **Assumption (`\label{ass:lisp}`)**: The Jacobian `J(x)` is Lipschitz continuous relative
to `x*` with parameter `M ≥ 0` in Frobenius norm: `‖J(x) - J(x*)‖_F ≤ M ‖x - x*‖`. -/
def HasJacobianLipschitzAt (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ x, frobeniusNorm (J x - J xStar) ≤ M * ‖x - xStar‖

/-- Unfolding lemma for `HasJacobianLipschitzAt`. -/
theorem hasJacobianLipschitzAt_iff (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (M : ℝ) :
    HasJacobianLipschitzAt J xStar M ↔
      0 ≤ M ∧ ∀ x, frobeniusNorm (J x - J xStar) ≤ M * ‖x - xStar‖ := by
  unfold HasJacobianLipschitzAt; rfl

/-- **Assumption (`\label{ass:optimal}`)**: `x*` is a nondegenerate root of `F(x) = 0`, meaning
`F(x*) = 0` and `J(x*)` is nonsingular (`IsUnit (J xStar)`). -/
def IsNondegenerateRoot (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  F xStar = 0 ∧ IsUnit (J xStar)

/-- Unfolding lemma for `IsNondegenerateRoot`. -/
theorem isNondegenerateRoot_iff (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    IsNondegenerateRoot F J xStar ↔ F xStar = 0 ∧ IsUnit (J xStar) := by
  unfold IsNondegenerateRoot; rfl

end Assumptions

/-! ### 3. Broyden, AA-I, and Adjusted Anderson Acceleration (`AAA`) updates -/

section Updates

variable {n : ℕ}

/-- **Broyden's update (`\label{eq:broyden}`)**:
`Broyd(B, A, s) := B + ((A - B) s sᵀ) / (sᵀ s)`. -/
def broydenUpdate (B A : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  B + ((s.ofLp ⬝ᵥ s.ofLp)⁻¹) • ((A - B) * vecMulVec s.ofLp s.ofLp)

/-- Unfolding lemma for `broydenUpdate`. -/
theorem broydenUpdate_def (B A : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    broydenUpdate B A s = B + ((s.ofLp ⬝ᵥ s.ofLp)⁻¹) • ((A - B) * vecMulVec s.ofLp s.ofLp) := by
  unfold broydenUpdate; rfl

/-- Matrix update step of Type-I Anderson Acceleration (`AA-I`) (`\label{eq:an_up}`):
`B_{k+1} = B_k + ((J - B_k) s_k (P_k^⊥ s_k)ᵀ) / ((P_k^⊥ s_k)ᵀ s_k)`. -/
def aaiMatrixUpdate (B J PPerp : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  B + (((PPerp *ᵥ s.ofLp) ⬝ᵥ s.ofLp)⁻¹) • ((J - B) * vecMulVec s.ofLp (PPerp *ᵥ s.ofLp))

/-- Unfolding lemma for `aaiMatrixUpdate`. -/
theorem aaiMatrixUpdate_def (B J PPerp : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    aaiMatrixUpdate B J PPerp s =
      B + (((PPerp *ᵥ s.ofLp) ⬝ᵥ s.ofLp)⁻¹) • ((J - B) * vecMulVec s.ofLp (PPerp *ᵥ s.ofLp)) := by
  unfold aaiMatrixUpdate; rfl

/-- Trajectory of Type-I Anderson Acceleration (`AA-I`) in quasi-Newton form
(`\label{eq:x_up}`--`\label{eq:an_up}`) for a linear system `F(x) = J x - b` with orthogonal
complements `PPerp k` of `span {s_0, ..., s_{k-1}}`. -/
structure AAIState (n : ℕ) (J : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) where
  /-- Iterates `x_k`. -/
  x : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Approximate Jacobians `B_k`. -/
  B : ℕ → Matrix (Fin n) (Fin n) ℝ
  /-- Orthogonal projection `P_k` onto `span {s_0, ..., s_{k-1}}`. -/
  P : ℕ → Matrix (Fin n) (Fin n) ℝ
  /-- `P_k` is symmetric. -/
  P_symm : ∀ k, (P k).IsSymm
  /-- `P_k` is idempotent. -/
  P_idem : ∀ k, P k * P k = P k
  /-- Range of `P_k` equals `span {s_0, ..., s_{k-1}}`. -/
  P_range : ∀ k, LinearMap.range (P k).toEuclideanLin =
    Submodule.span ℝ (Set.range fun i : Fin k ↦ x (i.1 + 1) - x i.1)
  /-- Quasi-Newton step `x_{k+1} = x_k - B_k⁻¹ (J x_k - b)`. -/
  x_step : ∀ k, x (k + 1) =
    x k - WithLp.toLp 2 ((B k)⁻¹ *ᵥ (J *ᵥ (x k).ofLp - b.ofLp))
  /-- `AA-I` matrix update `B_{k+1} = aaiMatrixUpdate B_k J (1 - P_k) (x_{k+1} - x_k)`. -/
  B_step : ∀ k, B (k + 1) = aaiMatrixUpdate (B k) J (1 - P k) (x (k + 1) - x k)

/-- Step vector `s_k = x_{k+1} - x_k` of an `AA-I` trajectory. -/
def AAIState.step {J : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    (st : AAIState n J b) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  st.x (k + 1) - st.x k

/-- Unfolding lemma for `AAIState.step`. -/
theorem AAIState.step_def {J : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    (st : AAIState n J b) (k : ℕ) : st.step k = st.x (k + 1) - st.x k := by
  unfold AAIState.step; rfl

/-- **Adjusted Anderson Acceleration (`AAA`) matrix update (`\label{eq:aaa_up}`)**:
`AAA(B, J, s) = B + (((J - B) s sᵀ (J - B)ᵀ) / (sᵀ (J - B)ᵀ (J - B) s)) (J - B)` if
`(J - B) s ≠ 0`, and `B` otherwise. -/
def aaaUpdate (B J : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  if (J - B) *ᵥ s.ofLp ≠ 0 then
    B + (((s.ofLp ⬝ᵥ (((J - B)ᵀ * (J - B)) *ᵥ s.ofLp))⁻¹) •
      ((J - B) * vecMulVec s.ofLp s.ofLp * (J - B)ᵀ * (J - B)))
  else B

/-- Unfolding lemma for `aaaUpdate`. -/
theorem aaaUpdate_def (B J : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    aaaUpdate B J s =
      if (J - B) *ᵥ s.ofLp ≠ 0 then
        B + (((s.ofLp ⬝ᵥ (((J - B)ᵀ * (J - B)) *ᵥ s.ofLp))⁻¹) •
          ((J - B) * vecMulVec s.ofLp s.ofLp * (J - B)ᵀ * (J - B)))
      else B := by
  unfold aaaUpdate; rfl

/-- **`SR1` update (`\label{eq:sr1}`)**:
`SR1(G, H, u) = G - ((G - H) u uᵀ (G - H)) / (uᵀ (G - H) u)` if `(G - H) u ≠ 0`, else `G`. -/
def sr1Update (G H : Matrix (Fin n) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  if (G - H) *ᵥ u.ofLp ≠ 0 then
    G - (((u.ofLp ⬝ᵥ ((G - H) *ᵥ u.ofLp))⁻¹) •
      ((G - H) * vecMulVec u.ofLp u.ofLp * (G - H)))
  else G

/-- Unfolding lemma for `sr1Update`. -/
theorem sr1Update_def (G H : Matrix (Fin n) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    sr1Update G H u =
      if (G - H) *ᵥ u.ofLp ≠ 0 then
        G - (((u.ofLp ⬝ᵥ ((G - H) *ᵥ u.ofLp))⁻¹) •
          ((G - H) * vecMulVec u.ofLp u.ofLp * (G - H)))
      else G := by
  unfold sr1Update; rfl

/-- Standard coordinate basis vector `e_i` in `EuclideanSpace ℝ (Fin n)`. -/
def stdBasisVec (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Pi.single i 1)

/-- Unfolding lemma for `stdBasisVec`. -/
theorem stdBasisVec_def (i : Fin n) :
    stdBasisVec i = WithLp.toLp 2 (Pi.single i 1) := by
  unfold stdBasisVec; rfl

/-- Euclidean norm of `stdBasisVec i` is `1`. -/
@[simp] theorem norm_stdBasisVec (i : Fin n) : ‖stdBasisVec i‖ = 1 := by
  simp [stdBasisVec, PiLp.norm_single]

/-- **Greedy direction selection (`\label{eq:greedy}`)**: chooses a standard basis vector
`e_i ∈ {e_1, ..., e_n}` maximizing `‖(J - B) e_i‖`. -/
def greedyDirection [Nonempty (Fin n)] (B J : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  stdBasisVec (Classical.choose (Finset.exists_max_image Finset.univ
    (fun i : Fin n ↦ ‖WithLp.toLp 2 ((J - B) *ᵥ (stdBasisVec i).ofLp)‖) Finset.univ_nonempty))

/-- `greedyDirection B J` is one of the standard basis vectors `stdBasisVec i`. -/
theorem greedyDirection_mem_basis [Nonempty (Fin n)] (B J : Matrix (Fin n) (Fin n) ℝ) :
    ∃ i : Fin n, greedyDirection B J = stdBasisVec i :=
  ⟨_, rfl⟩

/-- Euclidean norm of `greedyDirection B J` is `1`. -/
@[simp] theorem norm_greedyDirection [Nonempty (Fin n)] (B J : Matrix (Fin n) (Fin n) ℝ) :
    ‖greedyDirection B J‖ = 1 := by
  obtain ⟨i, hi⟩ := greedyDirection_mem_basis B J
  rw [hi, norm_stdBasisVec]

/-- Maximality specification of `greedyDirection B J` (`\label{eq:greedy}`). -/
theorem norm_mulVec_le_greedyDirection [Nonempty (Fin n)] (B J : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) :
    ‖WithLp.toLp 2 ((J - B) *ᵥ (stdBasisVec i).ofLp)‖ ≤
      ‖WithLp.toLp 2 ((J - B) *ᵥ (greedyDirection B J).ofLp)‖ :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ
    (fun j : Fin n ↦ ‖WithLp.toLp 2 ((J - B) *ᵥ (stdBasisVec j).ofLp)‖)
    Finset.univ_nonempty)).2 i (Finset.mem_univ i)

/-- **Sherman--Morrison inverse update for `AAA`**:
`C_{k+1} = C_k + (C_k (R s) (sᵀ Rᵀ R C_k)) / (sᵀ Rᵀ R s + (sᵀ Rᵀ R C_k)(R s))`. -/
def aaaInvUpdate (C R : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  let u := R *ᵥ s.ofLp
  let v := (Rᵀ * R * C)ᵀ *ᵥ s.ofLp
  if R *ᵥ s.ofLp ≠ 0 then
    C + ((s.ofLp ⬝ᵥ ((Rᵀ * R) *ᵥ s.ofLp) + v ⬝ᵥ u)⁻¹) • (vecMulVec (C *ᵥ u) v)
  else C

/-- Unfolding lemma for `aaaInvUpdate`. -/
theorem aaaInvUpdate_def (C R : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    aaaInvUpdate C R s =
      let u := R *ᵥ s.ofLp
      let v := (Rᵀ * R * C)ᵀ *ᵥ s.ofLp
      if R *ᵥ s.ofLp ≠ 0 then
        C + ((s.ofLp ⬝ᵥ ((Rᵀ * R) *ᵥ s.ofLp) + v ⬝ᵥ u)⁻¹) • (vecMulVec (C *ᵥ u) v)
      else C := by
  unfold aaaInvUpdate; rfl

/-- Single step of the **Greedy `AAA` method** (`\label{algo:aaa-greedy-random}`, option 1). -/
def greedyAAAStep [Nonempty (Fin n)]
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (st : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ :=
  let xNext := st.1 - WithLp.toLp 2 (st.2⁻¹ *ᵥ (F st.1).ofLp)
  let s := greedyDirection st.2 (J st.1)
  (xNext, aaaUpdate st.2 (J st.1) s)

/-- Unfolding lemma for `greedyAAAStep`. -/
theorem greedyAAAStep_def [Nonempty (Fin n)]
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (st : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ) :
    greedyAAAStep F J st =
      (st.1 - WithLp.toLp 2 (st.2⁻¹ *ᵥ (F st.1).ofLp),
        aaaUpdate st.2 (J st.1) (greedyDirection st.2 (J st.1))) := by
  unfold greedyAAAStep; rfl

/-- Trajectory `(x_k, B_k)` of the **Greedy `AAA` method** (`\label{algo:aaa-greedy-random}`). -/
def greedyAAAIter [Nonempty (Fin n)]
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ
  | 0 => (x₀, B₀)
  | k + 1 => greedyAAAStep F J (greedyAAAIter F J x₀ B₀ k)

/-- Base step of `greedyAAAIter`. -/
@[simp] theorem greedyAAAIter_zero [Nonempty (Fin n)]
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) :
    greedyAAAIter F J x₀ B₀ 0 = (x₀, B₀) := by
  simp [greedyAAAIter]

/-- Recursive step of `greedyAAAIter`. -/
@[simp] theorem greedyAAAIter_succ [Nonempty (Fin n)]
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    greedyAAAIter F J x₀ B₀ (k + 1) = greedyAAAStep F J (greedyAAAIter F J x₀ B₀ k) := by
  simp [greedyAAAIter]

/-- Single step of the **Random `AAA` method** (`\label{algo:aaa-greedy-random}`, option 2)
given direction sample `s`. -/
def randomAAAStep
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (st : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ :=
  let xNext := st.1 - WithLp.toLp 2 (st.2⁻¹ *ᵥ (F st.1).ofLp)
  (xNext, aaaUpdate st.2 (J st.1) s)

/-- Unfolding lemma for `randomAAAStep`. -/
theorem randomAAAStep_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (st : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) :
    randomAAAStep F J st s =
      (st.1 - WithLp.toLp 2 (st.2⁻¹ *ᵥ (F st.1).ofLp), aaaUpdate st.2 (J st.1) s) := by
  unfold randomAAAStep; rfl

/-- Trajectory `(x_k(ω), B_k(ω))` of the **Random `AAA` method** (`\label{algo:aaa-greedy-random}`)
driven by a sequence `ω : ℕ → EuclideanSpace ℝ (Fin n)` of search directions. -/
def randomAAAIter
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (ω : ℕ → EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ
  | 0 => (x₀, B₀)
  | k + 1 => randomAAAStep F J (randomAAAIter F J x₀ B₀ ω k) (ω k)

/-- Base step of `randomAAAIter`. -/
@[simp] theorem randomAAAIter_zero
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (ω : ℕ → EuclideanSpace ℝ (Fin n)) :
    randomAAAIter F J x₀ B₀ ω 0 = (x₀, B₀) := by
  simp [randomAAAIter]

/-- Recursive step of `randomAAAIter`. -/
@[simp] theorem randomAAAIter_succ
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (ω : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    randomAAAIter F J x₀ B₀ ω (k + 1) =
      randomAAAStep F J (randomAAAIter F J x₀ B₀ ω k) (ω k) := by
  simp [randomAAAIter]

/-- Product probability measure of i.i.d. standard Gaussian directions `s_k ~ N(0, I_n)`
on `ℕ → EuclideanSpace ℝ (Fin n)`. -/
def gaussSeqMeasure (n : ℕ) : Measure (ℕ → EuclideanSpace ℝ (Fin n)) :=
  Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin n))

/-- Unfolding lemma for `gaussSeqMeasure`. -/
theorem gaussSeqMeasure_def (n : ℕ) :
    gaussSeqMeasure n = Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  unfold gaussSeqMeasure; rfl

/-- `gaussSeqMeasure n` is a probability measure. -/
instance isProbabilityMeasure_gaussSeqMeasure (n : ℕ) :
    IsProbabilityMeasure (gaussSeqMeasure n) := by
  unfold gaussSeqMeasure; infer_instance

/-- Shorthand `r(x, x*) = ‖x - x*‖` for iterate distance to `x*`. -/
def errRadius (x xStar : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x - xStar‖

/-- Unfolding lemma for `errRadius`. -/
theorem errRadius_def (x xStar : EuclideanSpace ℝ (Fin n)) :
    errRadius x xStar = ‖x - xStar‖ := by
  unfold errRadius; rfl

/-- Shorthand `σ(B, J*) = ‖B - J*‖_F` for Jacobian approximation error. -/
def jacErrNorm (B JStar : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  frobeniusNorm (B - JStar)

/-- Unfolding lemma for `jacErrNorm`. -/
theorem jacErrNorm_def (B JStar : Matrix (Fin n) (Fin n) ℝ) :
    jacErrNorm B JStar = frobeniusNorm (B - JStar) := by
  unfold jacErrNorm; rfl

/-- Shorthand `c(J*) = ‖J*⁻¹‖₂` for the spectral norm of `J*⁻¹`. -/
def invJacNorm (JStar : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  opNorm JStar⁻¹

/-- Unfolding lemma for `invJacNorm`. -/
theorem invJacNorm_def (JStar : Matrix (Fin n) (Fin n) ℝ) :
    invJacNorm JStar = opNorm JStar⁻¹ := by
  unfold invJacNorm; rfl

/-- Shorthand `R(B, J) = B - J` for the current Jacobian residual matrix. -/
def residualMat (B J : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  B - J

/-- Unfolding lemma for `residualMat`. -/
theorem residualMat_def (B J : Matrix (Fin n) (Fin n) ℝ) :
    residualMat B J = B - J := by
  unfold residualMat; rfl

/-- Contraction factor `ρ_t = (3/2) * (1 - 1/(4n))^t * c * (σ_0 + 3 M r_0)` (`\label{eq:rho}`). -/
def greedyRateFactor (n : ℕ) (c M σ₀ r₀ : ℝ) (t : ℕ) : ℝ :=
  (3 / 2 : ℝ) * (1 - 1 / (4 * (n : ℝ))) ^ t * c * (σ₀ + 3 * M * r₀)

/-- Unfolding lemma for `greedyRateFactor`. -/
theorem greedyRateFactor_def (n : ℕ) (c M σ₀ r₀ : ℝ) (t : ℕ) :
    greedyRateFactor n c M σ₀ r₀ t =
      (3 / 2 : ℝ) * (1 - 1 / (4 * (n : ℝ))) ^ t * c * (σ₀ + 3 * M * r₀) := by
  unfold greedyRateFactor; rfl

/-- High-probability contraction factor
`ρ'_t = min { 24 n² δ⁻¹ (1 - 1 / (4 n + 1))^t c (σ_0 + 3 M r_0), 1 / 2 }`. -/
def randomRateFactor (n : ℕ) (δ c M σ₀ r₀ : ℝ) (t : ℕ) : ℝ :=
  min (24 * (n : ℝ) ^ 2 * δ⁻¹ * (1 - 1 / (4 * (n : ℝ) + 1)) ^ t * c * (σ₀ + 3 * M * r₀)) (1 / 2)

/-- Unfolding lemma for `randomRateFactor`. -/
theorem randomRateFactor_def (n : ℕ) (δ c M σ₀ r₀ : ℝ) (t : ℕ) :
    randomRateFactor n δ c M σ₀ r₀ t =
      min (24 * (n : ℝ) ^ 2 * δ⁻¹ * (1 - 1 / (4 * (n : ℝ) + 1)) ^ t * c * (σ₀ + 3 * M * r₀))
        (1 / 2) := by
  unfold randomRateFactor; rfl

end Updates

end Papers.arxiv_2403_16734
