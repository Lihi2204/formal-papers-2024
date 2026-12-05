module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, "Local ultrametric
   approximation of graph distance based Laplacian diffusion", arXiv:2412.20591,
   https://arxiv.org/abs/2412.20591. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Papers.arxiv_2412_20591.HypergeometricCoefficients

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Affine-Linear Matrix Perturbations and Bamieh Recursive Coefficient Bounds

This module formalizes affine-linear Hermitian matrix pencils, Bamieh's higher-order eigenpair
recursion, recursive Frobenius norm bounds, and the weighted-graph spectral-gap counterexample
from Section 2 and Subsection 2.1 of Patrick Erik Bradley, *Local ultrametric approximation of
graph distance based Laplacian diffusion* (`arXiv:2412.20591`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_20591.affineLinearPencil` and
  `Papers.arxiv_2412_20591.IsPositivePerturbation`: the affine-linear pencil `A(t) = A₀ + t • A₁`
  and positive perturbations (`A₀` symmetric, `A₁` positive semidefinite).
* `Papers.arxiv_2412_20591.diagPart`, `Papers.arxiv_2412_20591.frobenius_norm_diagPart_le`,
  `Papers.arxiv_2412_20591.frobenius_norm_mul_le`, and orthogonal Frobenius norm invariance
  (`frobenius_norm_mul_of_transpose_mul_self`,
  `frobenius_norm_transpose_mul_of_transpose_mul_self`,
  `frobenius_norm_mul_right_of_transpose_mul_self`,
  `frobenius_norm_conj_of_transpose_mul_self`).
* `Papers.arxiv_2412_20591.spectralGapMatrix`, `Papers.arxiv_2412_20591.minSpectralGap`,
  `Papers.arxiv_2412_20591.hermitianMinSpectralGap`,
  `Papers.arxiv_2412_20591.abs_spectralGapMatrix_le`, and
  `Papers.arxiv_2412_20591.frobenius_norm_hadamard_spectralGapMatrix_le`: the off-diagonal
  reciprocal eigenvalue-difference matrix `Π^{†0}` and minimal nontrivial spectral distance `d_min`.
* `Papers.arxiv_2412_20591.bamiehPair`, `Papers.arxiv_2412_20591.bamiehV`, and
  `Papers.arxiv_2412_20591.bamiehLambda`: Bamieh's higher-order eigenvector and diagonal
  eigenvalue coefficient matrices `(V_k, Λ_k)`.
* `Papers.arxiv_2412_20591.frobenius_norm_bamiehV_le` and
  `Papers.arxiv_2412_20591.frobenius_norm_bamiehLambda_succ_le`: recursive Frobenius norm bounds
  in terms of `perturbationCoeff k`, `(minSpectralGap lam₀)⁻¹`, and `‖A₁‖`, together with the
  weighted-graph counterexample
  `Papers.arxiv_2412_20591.smallestPosEntry_counterexample_bamiehV_one`.

## Source correspondence

* Affine-linear pencil — `affineLinearPencil`, `IsPositivePerturbation`
* Bamieh's higher-order recursion — `diagPart`,
  `spectralGapMatrix`, `minSpectralGap`, `bamiehPair`, `bamiehV`, `bamiehLambda`
* Proposition 2.1 — `frobenius_norm_bamiehV_le`,
  `smallestPosEntry_counterexample_bamiehV_one`
* Corollary 2.2 — `frobenius_norm_bamiehLambda_one_le`, `frobenius_norm_bamiehLambda_succ_le`,
  `IsPositivePerturbation.frobenius_norm_bamiehLambda_succ_le`

## Formalization Notes

Before Proposition 2.1 (line 404), `d_min` is described in prose as the smallest positive entry of
the adjacency matrix `A₀`, whereas Definition 2.9 (line 789) and Bamieh's derivation define
`d_min` as the minimal nontrivial spectral distance `min_{λ_{0i} ≠ λ_{0j}} |λ_{0i} - λ_{0j}|`.
`smallestPosEntry_counterexample_bamiehV_one` exhibits a symmetric `3 × 3` weighted simple-graph
adjacency matrix `A₀` whose smallest positive entry is `1` and a nonzero positive-semidefinite
perturbation `A₁` for which `‖V₁‖_F > c(1) · 1⁻¹ · ‖A₁‖_F`; `frobenius_norm_bamiehV_le` proves
Proposition 2.1 with `minSpectralGap lam₀`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius Topology RealInnerProductSpace

namespace Papers.arxiv_2412_20591

/-! ### Affine-linear pencils, diagonal extraction, and orthogonal Frobenius norm invariance -/

/-- Affine-linear matrix pencil `A(t) = A₀ + t • A₁`. -/
def affineLinearPencil {n : Type*} (A₀ A₁ : Matrix n n ℝ) (t : ℝ) : Matrix n n ℝ :=
  A₀ + t • A₁

/-- Unfolding identity for `affineLinearPencil`. -/
theorem affineLinearPencil_def {n : Type*} (A₀ A₁ : Matrix n n ℝ) (t : ℝ) :
    affineLinearPencil A₀ A₁ t = A₀ + t • A₁ :=
  rfl

@[simp, grind =]
theorem affineLinearPencil_zero {n : Type*} (A₀ A₁ : Matrix n n ℝ) :
    affineLinearPencil A₀ A₁ 0 = A₀ := by
  simp [affineLinearPencil]

@[simp, grind =]
theorem affineLinearPencil_one {n : Type*} (A₀ A₁ : Matrix n n ℝ) :
    affineLinearPencil A₀ A₁ 1 = A₀ + A₁ := by
  simp [affineLinearPencil]

@[simp, grind =]
theorem affineLinearPencil_apply {n : Type*} (A₀ A₁ : Matrix n n ℝ) (t : ℝ) (i j : n) :
    affineLinearPencil A₀ A₁ t i j = A₀ i j + t * A₁ i j :=
  rfl

/-- Predicate expressing that `A₀ + t • A₁` is a positive perturbation: `A₀` is real symmetric and
`A₁` is positive semidefinite. -/
def IsPositivePerturbation {n : Type*} (A₀ A₁ : Matrix n n ℝ) : Prop :=
  A₀.IsSymm ∧ A₁.PosSemidef

/-- Unfolding identity for `IsPositivePerturbation`. -/
theorem isPositivePerturbation_def {n : Type*} (A₀ A₁ : Matrix n n ℝ) :
    IsPositivePerturbation A₀ A₁ = (A₀.IsSymm ∧ A₁.PosSemidef) :=
  rfl

@[simp, grind =]
theorem isPositivePerturbation_iff {n : Type*} {A₀ A₁ : Matrix n n ℝ} :
    IsPositivePerturbation A₀ A₁ ↔ A₀.IsSymm ∧ A₁.PosSemidef :=
  Iff.rfl

/-- Under `IsPositivePerturbation A₀ A₁`, the pencil `affineLinearPencil A₀ A₁ t` is Hermitian
(equivalently real symmetric) for every real parameter `t`. -/
theorem IsPositivePerturbation.isHermitian_affineLinearPencil {n : Type*}
    {A₀ A₁ : Matrix n n ℝ} (h : IsPositivePerturbation A₀ A₁) (t : ℝ) :
    (affineLinearPencil A₀ A₁ t).IsHermitian := by
  have hA₀ : A₀.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact h.1
  have hA₁ : (t • A₁).IsHermitian := by
    change (t • A₁)ᴴ = t • A₁
    rw [Matrix.conjTranspose_smul, star_trivial, h.2.isHermitian.eq]
  exact hA₀.add hA₁

/-- Extraction of the diagonal part `Matrix.diagonal M.diag` of a square real matrix `M`. -/
def diagPart {n : Type*} [DecidableEq n] (M : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.diagonal M.diag

/-- Unfolding identity for `diagPart`. -/
theorem diagPart_def {n : Type*} [DecidableEq n] (M : Matrix n n ℝ) :
    diagPart M = Matrix.diagonal M.diag :=
  rfl

@[simp, grind =]
theorem diagPart_apply_diag {n : Type*} [DecidableEq n] (M : Matrix n n ℝ) (i : n) :
    diagPart M i i = M i i := by
  simp [diagPart]

@[simp, grind =]
theorem diagPart_apply_of_ne {n : Type*} [DecidableEq n] (M : Matrix n n ℝ) {i j : n}
    (hij : i ≠ j) : diagPart M i j = 0 := by
  simp [diagPart, hij]

@[simp, grind =]
theorem diagPart_zero {n : Type*} [DecidableEq n] :
    diagPart (0 : Matrix n n ℝ) = 0 := by
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma frobenius_norm_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp [sq]

/-- Extracting the diagonal part of a square matrix contracts the Frobenius norm. -/
theorem frobenius_norm_diagPart_le {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    ‖diagPart M‖ ≤ ‖M‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq, frobenius_norm_sq]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, sq_nonneg (M i j)]

/-- Submultiplicativity of the Frobenius norm on finite real matrices. -/
theorem frobenius_norm_mul_le {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (M : Matrix l m ℝ) (N : Matrix m n ℝ) : ‖M * N‖ ≤ ‖M‖ * ‖N‖ :=
  Matrix.frobenius_norm_mul M N

/-- Left multiplication by a column-orthonormal matrix `V₀` (`V₀ᵀ * V₀ = 1`) preserves the
Frobenius norm. -/
theorem frobenius_norm_mul_of_transpose_mul_self {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] {V₀ : Matrix n n ℝ} (hV₀ : V₀ᵀ * V₀ = 1) (M : Matrix n m ℝ) :
    ‖V₀ * M‖ = ‖M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq (V₀ * M), ← real_inner_self_eq_norm_sq M,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc V₀ᵀ V₀ M, hV₀, Matrix.one_mul]

/-- Left multiplication by `V₀ᵀ` preserves the Frobenius norm whenever `V₀ᵀ * V₀ = 1`. -/
theorem frobenius_norm_transpose_mul_of_transpose_mul_self {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] {V₀ : Matrix n n ℝ} (hV₀ : V₀ᵀ * V₀ = 1) (M : Matrix n m ℝ) :
    ‖V₀ᵀ * M‖ = ‖M‖ := by
  have hV₀' : (V₀ᵀ)ᵀ * V₀ᵀ = 1 := by
    rw [Matrix.transpose_transpose]
    exact mul_eq_one_comm.mp hV₀
  exact frobenius_norm_mul_of_transpose_mul_self hV₀' M

/-- Right multiplication by `V₀` preserves the Frobenius norm whenever `V₀ᵀ * V₀ = 1`. -/
theorem frobenius_norm_mul_right_of_transpose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {V₀ : Matrix n n ℝ} (hV₀ : V₀ᵀ * V₀ = 1) (M : Matrix m n ℝ) :
    ‖M * V₀‖ = ‖M‖ := by
  rw [← Matrix.frobenius_norm_transpose (M * V₀), Matrix.transpose_mul,
    frobenius_norm_transpose_mul_of_transpose_mul_self hV₀, Matrix.frobenius_norm_transpose]

/-- Orthogonal conjugation `V₀ᵀ * A₁ * V₀` preserves the Frobenius norm whenever `V₀ᵀ * V₀ = 1`. -/
theorem frobenius_norm_conj_of_transpose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {V₀ : Matrix n n ℝ} (hV₀ : V₀ᵀ * V₀ = 1) (A₁ : Matrix n n ℝ) :
    ‖V₀ᵀ * A₁ * V₀‖ = ‖A₁‖ := by
  rw [frobenius_norm_mul_right_of_transpose_mul_self hV₀,
    frobenius_norm_transpose_mul_of_transpose_mul_self hV₀]

/-! ### Spectral gap matrix `Π^{†0}` and minimal nontrivial spectral distance `d_min` -/

/-- Bamieh's spectral gap matrix `Π^{†0}` associated with an eigenvalue tuple `lam₀ : n → ℝ`, with
`(i, j)`-entry `(lam₀ i - lam₀ j)⁻¹` when `lam₀ i ≠ lam₀ j` and `0` when `lam₀ i = lam₀ j`. -/
noncomputable def spectralGapMatrix {n : Type*} (lam₀ : n → ℝ) : Matrix n n ℝ :=
  by classical exact Matrix.of fun i j ↦ if lam₀ i ≠ lam₀ j then (lam₀ i - lam₀ j)⁻¹ else 0

/-- Unfolding characterization of the `(i, j)` entry of `spectralGapMatrix`. -/
theorem spectralGapMatrix_def {n : Type*} (lam₀ : n → ℝ) (i j : n) :
    spectralGapMatrix lam₀ i j =
      by classical exact if lam₀ i ≠ lam₀ j then (lam₀ i - lam₀ j)⁻¹ else 0 := by
  classical simp [spectralGapMatrix]

@[simp, grind =]
theorem spectralGapMatrix_diag {n : Type*} (lam₀ : n → ℝ) (i : n) :
    spectralGapMatrix lam₀ i i = 0 := by
  classical simp [spectralGapMatrix]

theorem spectralGapMatrix_of_eq {n : Type*} (lam₀ : n → ℝ) {i j : n} (h : lam₀ i = lam₀ j) :
    spectralGapMatrix lam₀ i j = 0 := by
  classical simp [spectralGapMatrix, h]

@[simp, grind =]
theorem spectralGapMatrix_of_ne {n : Type*} (lam₀ : n → ℝ) {i j : n} (h : lam₀ i ≠ lam₀ j) :
    spectralGapMatrix lam₀ i j = (lam₀ i - lam₀ j)⁻¹ := by
  classical simp [spectralGapMatrix, h]

@[simp]
theorem spectralGapMatrix_hadamard_diagonal {n : Type*} [DecidableEq n] (lam₀ d : n → ℝ) :
    spectralGapMatrix lam₀ ⊙ Matrix.diagonal d = 0 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

@[simp]
theorem spectralGapMatrix_hadamard_diagPart {n : Type*} [DecidableEq n] (lam₀ : n → ℝ)
    (M : Matrix n n ℝ) : spectralGapMatrix lam₀ ⊙ diagPart M = 0 :=
  spectralGapMatrix_hadamard_diagonal lam₀ M.diag

/-- Minimal nontrivial spectral distance `d_min = min_{lam₀ i ≠ lam₀ j} |lam₀ i - lam₀ j|`, equal to
`0` when `lam₀` is constant on `n`. -/
noncomputable def minSpectralGap {n : Type*} [Fintype n] (lam₀ : n → ℝ) : ℝ := by
  classical
  exact
    if h : ∃ p : n × n, lam₀ p.1 ≠ lam₀ p.2 then
      (Finset.univ.filter fun p : n × n ↦ lam₀ p.1 ≠ lam₀ p.2).inf'
        (let ⟨p, hp⟩ := h; ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩)
        (fun p ↦ |lam₀ p.1 - lam₀ p.2|)
    else 0

/-- Unfolding identity for `minSpectralGap`. -/
theorem minSpectralGap_def {n : Type*} [Fintype n] (lam₀ : n → ℝ) :
    minSpectralGap lam₀ = by
      classical
      exact
        if h : ∃ p : n × n, lam₀ p.1 ≠ lam₀ p.2 then
          (Finset.univ.filter fun p : n × n ↦ lam₀ p.1 ≠ lam₀ p.2).inf'
            (let ⟨p, hp⟩ := h; ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩)
            (fun p ↦ |lam₀ p.1 - lam₀ p.2|)
        else 0 :=
  rfl

/-- Minimal nontrivial spectral distance of a Hermitian matrix `A`, defined on `hA.eigenvalues`. -/
noncomputable def hermitianMinSpectralGap {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) : ℝ :=
  minSpectralGap hA.eigenvalues

/-- Unfolding identity for `hermitianMinSpectralGap`. -/
theorem hermitianMinSpectralGap_def {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    hermitianMinSpectralGap hA = minSpectralGap hA.eigenvalues :=
  rfl

/-- `minSpectralGap lam₀` is always nonnegative. -/
theorem minSpectralGap_nonneg {n : Type*} [Fintype n] (lam₀ : n → ℝ) : 0 ≤ minSpectralGap lam₀ := by
  classical
  unfold minSpectralGap
  split_ifs with h
  · exact Finset.le_inf' _ _ fun p _ ↦ abs_nonneg _
  · exact le_rfl

/-- `minSpectralGap lam₀` bounds from below every distinct-value gap `|lam₀ i - lam₀ j|`. -/
theorem minSpectralGap_le_abs_sub {n : Type*} [Fintype n] {lam₀ : n → ℝ} {i j : n}
    (hij : lam₀ i ≠ lam₀ j) : minSpectralGap lam₀ ≤ |lam₀ i - lam₀ j| := by
  classical
  have hex : ∃ p : n × n, lam₀ p.1 ≠ lam₀ p.2 := ⟨(i, j), hij⟩
  unfold minSpectralGap
  simp only [hex, ↓reduceDIte]
  exact Finset.inf'_le (fun p : n × n ↦ |lam₀ p.1 - lam₀ p.2|)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)

/-- `minSpectralGap lam₀` is strictly positive if and only if `lam₀` takes at least two distinct
values. -/
theorem minSpectralGap_pos_iff {n : Type*} [Fintype n] (lam₀ : n → ℝ) :
    0 < minSpectralGap lam₀ ↔ ∃ i j : n, lam₀ i ≠ lam₀ j := by
  classical
  unfold minSpectralGap
  constructor
  · intro hpos
    split_ifs at hpos with h
    · obtain ⟨⟨i, j⟩, hij⟩ := h
      exact ⟨i, j, hij⟩
    · exact (lt_irrefl 0 hpos).elim
  · rintro ⟨i, j, hij⟩
    have hex : ∃ p : n × n, lam₀ p.1 ≠ lam₀ p.2 := ⟨(i, j), hij⟩
    simp only [hex, ↓reduceDIte, Finset.lt_inf'_iff]
    intro p hp
    exact abs_sub_pos.mpr (Finset.mem_filter.mp hp).2

/-- If `n` has at least two elements and `lam₀` is injective (simple spectrum), then
`0 < minSpectralGap lam₀`. -/
theorem minSpectralGap_pos_of_injective {n : Type*} [Fintype n] [Nontrivial n] {lam₀ : n → ℝ}
    (hinj : Function.Injective lam₀) : 0 < minSpectralGap lam₀ := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne n
  exact (minSpectralGap_pos_iff lam₀).mpr ⟨i, j, hinj.ne hij⟩

/-- `minSpectralGap` depends only on the set of values `Set.range` of the eigenvalue family. -/
theorem minSpectralGap_eq_of_range_eq {m n : Type*} [Fintype m] [Fintype n]
    {μ : m → ℝ} {ν : n → ℝ} (hrange : Set.range μ = Set.range ν) :
    minSpectralGap μ = minSpectralGap ν := by
  classical
  have hex_iff : (∃ p : m × m, μ p.1 ≠ μ p.2) ↔ ∃ q : n × n, ν q.1 ≠ ν q.2 := by
    constructor
    · rintro ⟨⟨i, j⟩, hij⟩
      obtain ⟨i', hi'⟩ : μ i ∈ Set.range ν := hrange ▸ Set.mem_range_self i
      obtain ⟨j', hj'⟩ : μ j ∈ Set.range ν := hrange ▸ Set.mem_range_self j
      exact ⟨(i', j'), by rw [hi', hj']; exact hij⟩
    · rintro ⟨⟨i, j⟩, hij⟩
      obtain ⟨i', hi'⟩ : ν i ∈ Set.range μ := hrange.symm ▸ Set.mem_range_self i
      obtain ⟨j', hj'⟩ : ν j ∈ Set.range μ := hrange.symm ▸ Set.mem_range_self j
      exact ⟨(i', j'), by rw [hi', hj']; exact hij⟩
  by_cases hm : ∃ p : m × m, μ p.1 ≠ μ p.2
  · have hn : ∃ q : n × n, ν q.1 ≠ ν q.2 := hex_iff.mp hm
    refine le_antisymm ?_ ?_
    · unfold minSpectralGap
      simp only [hm, hn, ↓reduceDIte]
      refine Finset.le_inf' _ _ fun q hq ↦ ?_
      have hq_ne : ν q.1 ≠ ν q.2 := (Finset.mem_filter.mp hq).2
      obtain ⟨i, hi⟩ : ν q.1 ∈ Set.range μ := hrange.symm ▸ Set.mem_range_self q.1
      obtain ⟨j, hj⟩ : ν q.2 ∈ Set.range μ := hrange.symm ▸ Set.mem_range_self q.2
      rw [← hi, ← hj] at hq_ne ⊢
      exact Finset.inf'_le (fun p : m × m ↦ |μ p.1 - μ p.2|)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), (hq_ne : μ (i, j).1 ≠ μ (i, j).2)⟩)
    · unfold minSpectralGap
      simp only [hm, hn, ↓reduceDIte]
      refine Finset.le_inf' _ _ fun p hp ↦ ?_
      have hp_ne : μ p.1 ≠ μ p.2 := (Finset.mem_filter.mp hp).2
      obtain ⟨i, hi⟩ : μ p.1 ∈ Set.range ν := hrange ▸ Set.mem_range_self p.1
      obtain ⟨j, hj⟩ : μ p.2 ∈ Set.range ν := hrange ▸ Set.mem_range_self p.2
      rw [← hi, ← hj] at hp_ne ⊢
      exact Finset.inf'_le (fun q : n × n ↦ |ν q.1 - ν q.2|)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), (hp_ne : ν (i, j).1 ≠ ν (i, j).2)⟩)
  · have hn : ¬ ∃ q : n × n, ν q.1 ≠ ν q.2 := mt hex_iff.mpr hm
    unfold minSpectralGap
    simp only [hm, hn, ↓reduceDIte]

/-- When `A₀ * V₀ = V₀ * Matrix.diagonal lam₀` for an orthogonal matrix `V₀` (`V₀ᵀ * V₀ = 1`),
`hermitianMinSpectralGap hA₀` agrees with `minSpectralGap lam₀`. -/
theorem hermitianMinSpectralGap_eq_minSpectralGap {n : Type*} [Fintype n] [DecidableEq n]
    {A₀ V₀ : Matrix n n ℝ} {lam₀ : n → ℝ} (hA₀_herm : A₀.IsHermitian)
    (hA₀ : A₀ * V₀ = V₀ * Matrix.diagonal lam₀) (hV₀ : V₀ᵀ * V₀ = 1) :
    hermitianMinSpectralGap hA₀_herm = minSpectralGap lam₀ := by
  have hV₀_right : V₀ * V₀ᵀ = 1 := mul_eq_one_comm.mp hV₀
  have hA₀_eq : A₀ = V₀ * Matrix.diagonal lam₀ * V₀ᵀ := by
    calc
      A₀ = A₀ * (V₀ * V₀ᵀ) := by rw [hV₀_right, Matrix.mul_one]
      _ = (A₀ * V₀) * V₀ᵀ := (Matrix.mul_assoc A₀ V₀ V₀ᵀ).symm
      _ = V₀ * Matrix.diagonal lam₀ * V₀ᵀ := by rw [hA₀]
  have hchar : A₀.charpoly = (Matrix.diagonal lam₀).charpoly := by
    rw [hA₀_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hV₀, Matrix.one_mul]
  have heig : hA₀_herm.eigenvalues = (Matrix.isHermitian_diagonal lam₀).eigenvalues :=
    (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff hA₀_herm
      (Matrix.isHermitian_diagonal lam₀)).mpr hchar
  rw [hermitianMinSpectralGap, heig]
  refine minSpectralGap_eq_of_range_eq ?_
  rw [← (Matrix.isHermitian_diagonal lam₀).spectrum_real_eq_range_eigenvalues]
  by_cases hne : Nonempty n
  · simp
  · rw [not_nonempty_iff] at hne
    ext x
    simp [spectrum]

/-- Uniform entrywise bound `|(Π^{†0})_{ij}| ≤ d_min⁻¹` whenever `0 < minSpectralGap lam₀`. -/
theorem abs_spectralGapMatrix_le {n : Type*} [Fintype n] {lam₀ : n → ℝ}
    (hgap : 0 < minSpectralGap lam₀) (i j : n) :
    |spectralGapMatrix lam₀ i j| ≤ (minSpectralGap lam₀)⁻¹ := by
  by_cases hij : lam₀ i = lam₀ j
  · rw [spectralGapMatrix_of_eq lam₀ hij, abs_zero]
    exact inv_nonneg.mpr hgap.le
  · rw [spectralGapMatrix_of_ne lam₀ hij, abs_inv]
    exact inv_anti₀ hgap (minSpectralGap_le_abs_sub hij)

/-- Hadamard multiplication by `spectralGapMatrix lam₀` scales the Frobenius norm by at most
`(minSpectralGap lam₀)⁻¹`. -/
theorem frobenius_norm_hadamard_spectralGapMatrix_le {n : Type*} [Fintype n] {lam₀ : n → ℝ}
    (hgap : 0 < minSpectralGap lam₀) (M : Matrix n n ℝ) :
    ‖spectralGapMatrix lam₀ ⊙ M‖ ≤ (minSpectralGap lam₀)⁻¹ * ‖M‖ := by
  have hinv_nonneg : 0 ≤ (minSpectralGap lam₀)⁻¹ := inv_nonneg.mpr hgap.le
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hinv_nonneg (norm_nonneg _))).mp ?_
  rw [frobenius_norm_sq, mul_pow, frobenius_norm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Matrix.hadamard_apply, mul_pow]
  have hentry : (spectralGapMatrix lam₀ i j) ^ 2 ≤ ((minSpectralGap lam₀)⁻¹) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_spectralGapMatrix_le hgap i j) 2
  exact mul_le_mul_of_nonneg_right hentry (sq_nonneg (M i j))

/-! ### Bamieh's higher-order perturbation recursion, Proposition 2.1, and Corollary 2.2 -/

/-- Simultaneous recursive definition of Bamieh's eigenvector-coefficient matrix `V_k` and diagonal
eigenvalue-coefficient matrix `Λ_k` for all perturbation orders `k : ℕ`. -/
noncomputable def bamiehPair {n : Type*} [Fintype n] [DecidableEq n]
    (V₀ A₁ : Matrix n n ℝ) (lam₀ : n → ℝ) : ℕ → Matrix n n ℝ × Matrix n n ℝ
  | 0 => (V₀, Matrix.diagonal lam₀)
  | k + 1 =>
    let Λ_next := diagPart (V₀ᵀ * A₁ * (bamiehPair V₀ A₁ lam₀ k).1)
    let S := (Finset.range (k + 1)).attach.sum fun i ↦
      (bamiehPair V₀ A₁ lam₀ i.1).1 *
        if _ : i.1 = 0 then Λ_next else (bamiehPair V₀ A₁ lam₀ (k + 1 - i.1)).2
    let V_next := V₀ * (spectralGapMatrix lam₀ ⊙ (V₀ᵀ * (S - A₁ * (bamiehPair V₀ A₁ lam₀ k).1)))
    (V_next, Λ_next)
termination_by k => k
decreasing_by
  · simp_wf
  · have hi_lt : i.1 < k + 1 := Finset.mem_range.mp i.2; omega
  · simp_wf; omega

/-- Bamieh's `k`-th order eigenvector perturbation coefficient matrix `V_k`. -/
noncomputable def bamiehV {n : Type*} [Fintype n] [DecidableEq n]
    (V₀ A₁ : Matrix n n ℝ) (lam₀ : n → ℝ) (k : ℕ) : Matrix n n ℝ :=
  (bamiehPair V₀ A₁ lam₀ k).1

/-- Bamieh's `k`-th order diagonal eigenvalue perturbation coefficient matrix `Λ_k`. -/
noncomputable def bamiehLambda {n : Type*} [Fintype n] [DecidableEq n]
    (V₀ A₁ : Matrix n n ℝ) (lam₀ : n → ℝ) (k : ℕ) : Matrix n n ℝ :=
  (bamiehPair V₀ A₁ lam₀ k).2

/-- Unfolding identity for `bamiehV`. -/
theorem bamiehV_def {n : Type*} [Fintype n] [DecidableEq n]
    (V₀ A₁ : Matrix n n ℝ) (lam₀ : n → ℝ) (k : ℕ) :
    bamiehV V₀ A₁ lam₀ k = (bamiehPair V₀ A₁ lam₀ k).1 :=
  rfl

/-- Unfolding identity for `bamiehLambda`. -/
theorem bamiehLambda_def {n : Type*} [Fintype n] [DecidableEq n]
    (V₀ A₁ : Matrix n n ℝ) (lam₀ : n → ℝ) (k : ℕ) :
    bamiehLambda V₀ A₁ lam₀ k = (bamiehPair V₀ A₁ lam₀ k).2 :=
  rfl

@[simp, grind =]
theorem bamiehPair_zero {n : Type*} [Fintype n] [DecidableEq n]
    (V₀ A₁ : Matrix n n ℝ) (lam₀ : n → ℝ) :
    bamiehPair V₀ A₁ lam₀ 0 = (V₀, Matrix.diagonal lam₀) := by
  rw [bamiehPair.eq_1]

@[simp, grind =]
theorem bamiehV_zero {n : Type*} [Fintype n] [DecidableEq n]
    (V₀ A₁ : Matrix n n ℝ) (lam₀ : n → ℝ) :
    bamiehV V₀ A₁ lam₀ 0 = V₀ := by
  simp [bamiehV]

@[simp, grind =]
theorem bamiehLambda_zero {n : Type*} [Fintype n] [DecidableEq n]
    (V₀ A₁ : Matrix n n ℝ) (lam₀ : n → ℝ) :
    bamiehLambda V₀ A₁ lam₀ 0 = Matrix.diagonal lam₀ := by
  simp [bamiehLambda]

@[simp, grind =]
theorem bamiehLambda_succ {n : Type*} [Fintype n] [DecidableEq n]
    (V₀ A₁ : Matrix n n ℝ) (lam₀ : n → ℝ) (k : ℕ) :
    bamiehLambda V₀ A₁ lam₀ (k + 1) = diagPart (V₀ᵀ * A₁ * bamiehV V₀ A₁ lam₀ k) := by
  unfold bamiehLambda bamiehV
  conv_lhs => rw [bamiehPair.eq_2]

/-- Positive-index unfolding equation `Λ_k = diagPart (V₀ᵀ * A₁ * V_{k - 1})` for `1 ≤ k`. -/
theorem bamiehLambda_of_pos {n : Type*} [Fintype n] [DecidableEq n]
    (V₀ A₁ : Matrix n n ℝ) (lam₀ : n → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    bamiehLambda V₀ A₁ lam₀ k = diagPart (V₀ᵀ * A₁ * bamiehV V₀ A₁ lam₀ (k - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp

@[simp, grind =]
theorem bamiehV_succ {n : Type*} [Fintype n] [DecidableEq n]
    (V₀ A₁ : Matrix n n ℝ) (lam₀ : n → ℝ) (k : ℕ) :
    bamiehV V₀ A₁ lam₀ (k + 1) =
      V₀ * (spectralGapMatrix lam₀ ⊙
        (V₀ᵀ * ((∑ ℓ ∈ Finset.range (k + 1),
          bamiehV V₀ A₁ lam₀ ℓ * bamiehLambda V₀ A₁ lam₀ (k + 1 - ℓ)) -
            A₁ * bamiehV V₀ A₁ lam₀ k))) := by
  unfold bamiehV
  conv_lhs => rw [bamiehPair.eq_2]
  have hattach :
      ((Finset.range (k + 1)).attach.sum fun i ↦
        (bamiehPair V₀ A₁ lam₀ i.1).1 *
          if _ : i.1 = 0 then diagPart (V₀ᵀ * A₁ * (bamiehPair V₀ A₁ lam₀ k).1)
          else (bamiehPair V₀ A₁ lam₀ (k + 1 - i.1)).2) =
        (Finset.range (k + 1)).attach.sum fun i ↦
          bamiehV V₀ A₁ lam₀ i.1 * bamiehLambda V₀ A₁ lam₀ (k + 1 - i.1) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h0 : i.1 = 0
    · simp [h0, bamiehV]
    · simp [h0, bamiehV, bamiehLambda]
  dsimp only
  rw [hattach,
    Finset.sum_attach _ fun ℓ ↦ bamiehV V₀ A₁ lam₀ ℓ * bamiehLambda V₀ A₁ lam₀ (k + 1 - ℓ)]
  rfl

/-- Positive-index unfolding equation for Bamieh's compact eigenvector formula when `1 ≤ k`. -/
theorem bamiehV_of_pos {n : Type*} [Fintype n] [DecidableEq n]
    (V₀ A₁ : Matrix n n ℝ) (lam₀ : n → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    bamiehV V₀ A₁ lam₀ k =
      V₀ * (spectralGapMatrix lam₀ ⊙
        (V₀ᵀ * ((∑ ℓ ∈ Finset.range k,
          bamiehV V₀ A₁ lam₀ ℓ * bamiehLambda V₀ A₁ lam₀ (k - ℓ)) -
            A₁ * bamiehV V₀ A₁ lam₀ (k - 1)))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp

@[simp]
theorem bamiehLambda_apply_of_ne {n : Type*} [Fintype n] [DecidableEq n]
    (V₀ A₁ : Matrix n n ℝ) (lam₀ : n → ℝ) (k : ℕ) {i j : n} (hij : i ≠ j) :
    bamiehLambda V₀ A₁ lam₀ k i j = 0 := by
  rcases k with _ | k <;> simp [hij]

/-- Every `bamiehLambda` matrix is equal to the diagonal matrix of its diagonal entries. -/
theorem bamiehLambda_eq_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (V₀ A₁ : Matrix n n ℝ) (lam₀ : n → ℝ) (k : ℕ) :
    bamiehLambda V₀ A₁ lam₀ k = Matrix.diagonal (bamiehLambda V₀ A₁ lam₀ k).diag := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Bamieh's orthogonality gauge condition `(V₀ᵀ * V_k)_{ii} = 0` for all `k ≥ 1` when
`V₀ᵀ * V₀ = 1`. -/
theorem transpose_mul_bamiehV_diag_of_pos {n : Type*} [Fintype n] [DecidableEq n]
    {V₀ : Matrix n n ℝ} (hV₀ : V₀ᵀ * V₀ = 1) (A₁ : Matrix n n ℝ) (lam₀ : n → ℝ)
    {k : ℕ} (hk : 1 ≤ k) (i : n) :
    (V₀ᵀ * bamiehV V₀ A₁ lam₀ k) i i = 0 := by
  rw [bamiehV_of_pos V₀ A₁ lam₀ hk, ← Matrix.mul_assoc, hV₀, Matrix.one_mul,
    Matrix.hadamard_apply, spectralGapMatrix_diag, zero_mul]

/-- First-order eigenvalue perturbation Frobenius norm bound `‖Λ₁‖ ≤ ‖A₁‖`. -/
theorem frobenius_norm_bamiehLambda_one_le {n : Type*} [Fintype n] [DecidableEq n]
    {V₀ : Matrix n n ℝ} (hV₀ : V₀ᵀ * V₀ = 1) (A₁ : Matrix n n ℝ) (lam₀ : n → ℝ) :
    ‖bamiehLambda V₀ A₁ lam₀ 1‖ ≤ ‖A₁‖ := by
  rw [bamiehLambda_succ, bamiehV_zero]
  exact (frobenius_norm_diagPart_le _).trans_eq (frobenius_norm_conj_of_transpose_mul_self hV₀ A₁)

private lemma hadamard_neg_right {n : Type*} (A B : Matrix n n ℝ) : A ⊙ (-B) = -(A ⊙ B) := by
  ext i j; simp

private lemma bamiehV_succ_cancel_diag {n : Type*} [Fintype n] [DecidableEq n]
    {V₀ : Matrix n n ℝ} (hV₀ : V₀ᵀ * V₀ = 1) (A₁ : Matrix n n ℝ) (lam₀ : n → ℝ) (k : ℕ) :
    bamiehV V₀ A₁ lam₀ (k + 1) =
      V₀ * (spectralGapMatrix lam₀ ⊙
        ((∑ m ∈ Finset.range k,
          (V₀ᵀ * bamiehV V₀ A₁ lam₀ (m + 1)) * bamiehLambda V₀ A₁ lam₀ (k - m)) -
            (V₀ᵀ * A₁) * bamiehV V₀ A₁ lam₀ k)) := by
  rw [bamiehV_succ, Finset.sum_range_succ']
  simp only [bamiehV_zero, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
  have hexpand :
      V₀ᵀ * (((∑ m ∈ Finset.range k,
          bamiehV V₀ A₁ lam₀ (m + 1) * bamiehLambda V₀ A₁ lam₀ (k - m)) +
            V₀ * bamiehLambda V₀ A₁ lam₀ (k + 1)) - A₁ * bamiehV V₀ A₁ lam₀ k) =
        bamiehLambda V₀ A₁ lam₀ (k + 1) +
          ((∑ m ∈ Finset.range k,
            (V₀ᵀ * bamiehV V₀ A₁ lam₀ (m + 1)) * bamiehLambda V₀ A₁ lam₀ (k - m)) -
              (V₀ᵀ * A₁) * bamiehV V₀ A₁ lam₀ k) := by
    rw [Matrix.mul_sub, Matrix.mul_add, ← Matrix.mul_assoc V₀ᵀ V₀, hV₀, Matrix.one_mul,
      Finset.mul_sum, ← Matrix.mul_assoc V₀ᵀ A₁]
    have hsum :
        (∑ x ∈ Finset.range k,
            V₀ᵀ * (bamiehV V₀ A₁ lam₀ (x + 1) * bamiehLambda V₀ A₁ lam₀ (k - x))) =
          ∑ x ∈ Finset.range k,
            (V₀ᵀ * bamiehV V₀ A₁ lam₀ (x + 1)) * bamiehLambda V₀ A₁ lam₀ (k - x) :=
      Finset.sum_congr rfl fun x _ ↦ (Matrix.mul_assoc _ _ _).symm
    rw [hsum]
    abel
  rw [hexpand, Matrix.hadamard_add, bamiehLambda_succ, spectralGapMatrix_hadamard_diagPart,
    zero_add]

/-- Explicit simplified formula `V₁ = -(V₀ * (Π^{†0} ⊙ (V₀ᵀ * A₁ * V₀)))` when `V₀ᵀ * V₀ = 1`. -/
theorem bamiehV_one_eq {n : Type*} [Fintype n] [DecidableEq n]
    {V₀ : Matrix n n ℝ} (hV₀ : V₀ᵀ * V₀ = 1) (A₁ : Matrix n n ℝ) (lam₀ : n → ℝ) :
    bamiehV V₀ A₁ lam₀ 1 = -(V₀ * (spectralGapMatrix lam₀ ⊙ (V₀ᵀ * A₁ * V₀))) := by
  rw [bamiehV_succ_cancel_diag hV₀ A₁ lam₀ 0, Finset.range_zero, Finset.sum_empty, zero_sub,
    bamiehV_zero, hadamard_neg_right, Matrix.mul_neg]

/-- First-order eigenvector perturbation Frobenius norm bound `‖V₁‖ ≤ d_min⁻¹ * ‖A₁‖`. -/
theorem frobenius_norm_bamiehV_one_le {n : Type*} [Fintype n] [DecidableEq n]
    {V₀ : Matrix n n ℝ} (hV₀ : V₀ᵀ * V₀ = 1) (A₁ : Matrix n n ℝ) {lam₀ : n → ℝ}
    (hgap : 0 < minSpectralGap lam₀) :
    ‖bamiehV V₀ A₁ lam₀ 1‖ ≤ (minSpectralGap lam₀)⁻¹ * ‖A₁‖ := by
  rw [bamiehV_one_eq hV₀, norm_neg, frobenius_norm_mul_of_transpose_mul_self hV₀]
  exact (frobenius_norm_hadamard_spectralGapMatrix_le hgap _).trans_eq
    (by rw [frobenius_norm_conj_of_transpose_mul_self hV₀ A₁])

/-- Recursive Frobenius norm bound on Bamieh's eigenvector perturbation matrices `V_k`:
for every orthogonal `V₀` (`V₀ᵀ * V₀ = 1`), matrix `A₁`, `0 < minSpectralGap lam₀`, and `1 ≤ k`,
`‖bamiehV V₀ A₁ lam₀ k‖ ≤ perturbationCoeff k * (minSpectralGap lam₀)⁻¹ ^ k * ‖A₁‖ ^ k`. -/
theorem frobenius_norm_bamiehV_le {n : Type*} [Fintype n] [DecidableEq n]
    {V₀ : Matrix n n ℝ} (hV₀ : V₀ᵀ * V₀ = 1) (A₁ : Matrix n n ℝ) {lam₀ : n → ℝ}
    (hgap : 0 < minSpectralGap lam₀) {k : ℕ} (hk : 1 ≤ k) :
    ‖bamiehV V₀ A₁ lam₀ k‖ ≤
      (perturbationCoeff k : ℝ) * (minSpectralGap lam₀)⁻¹ ^ k * ‖A₁‖ ^ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · omega
    · simpa using frobenius_norm_bamiehV_one_le hV₀ A₁ hgap
    · let d := minSpectralGap lam₀
      have hd_inv : 0 ≤ d⁻¹ := inv_nonneg.mpr hgap.le
      have hLambda : ∀ j ≤ m,
          ‖bamiehLambda V₀ A₁ lam₀ (j + 1)‖ ≤
            (perturbationCoeff j : ℝ) * d⁻¹ ^ j * ‖A₁‖ ^ (j + 1) := by
        intro j hj
        rcases j with _ | r
        · simpa using frobenius_norm_bamiehLambda_one_le hV₀ A₁ lam₀
        · rw [bamiehLambda_succ, Matrix.mul_assoc]
          calc
            ‖diagPart (V₀ᵀ * (A₁ * bamiehV V₀ A₁ lam₀ (r + 1)))‖
              ≤ ‖V₀ᵀ * (A₁ * bamiehV V₀ A₁ lam₀ (r + 1))‖ := frobenius_norm_diagPart_le _
            _ = ‖A₁ * bamiehV V₀ A₁ lam₀ (r + 1)‖ :=
                frobenius_norm_transpose_mul_of_transpose_mul_self hV₀ _
            _ ≤ ‖A₁‖ * ‖bamiehV V₀ A₁ lam₀ (r + 1)‖ := Matrix.frobenius_norm_mul _ _
            _ ≤ ‖A₁‖ * ((perturbationCoeff (r + 1) : ℝ) * d⁻¹ ^ (r + 1) * ‖A₁‖ ^ (r + 1)) :=
                mul_le_mul_of_nonneg_left (ih (r + 1) (by omega) (by omega)) (norm_nonneg _)
            _ = (perturbationCoeff (r + 1) : ℝ) * d⁻¹ ^ (r + 1) * ‖A₁‖ ^ (r + 2) := by ring
      have hsum_bound :
          ‖∑ j ∈ Finset.range (m + 1),
              (V₀ᵀ * bamiehV V₀ A₁ lam₀ (j + 1)) * bamiehLambda V₀ A₁ lam₀ (m + 1 - j)‖ ≤
            (∑ j ∈ Finset.range (m + 1),
              (perturbationCoeff (j + 1) : ℝ) * (perturbationCoeff (m - j) : ℝ)) *
              (d⁻¹ ^ (m + 1) * ‖A₁‖ ^ (m + 2)) := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : m + 1 - j = (m - j) + 1 := by omega
        rw [hsub]
        calc
          ‖(V₀ᵀ * bamiehV V₀ A₁ lam₀ (j + 1)) * bamiehLambda V₀ A₁ lam₀ ((m - j) + 1)‖
            ≤ ‖V₀ᵀ * bamiehV V₀ A₁ lam₀ (j + 1)‖ * ‖bamiehLambda V₀ A₁ lam₀ ((m - j) + 1)‖ :=
              Matrix.frobenius_norm_mul _ _
          _ = ‖bamiehV V₀ A₁ lam₀ (j + 1)‖ * ‖bamiehLambda V₀ A₁ lam₀ ((m - j) + 1)‖ := by
              rw [frobenius_norm_transpose_mul_of_transpose_mul_self hV₀]
          _ ≤ ((perturbationCoeff (j + 1) : ℝ) * d⁻¹ ^ (j + 1) * ‖A₁‖ ^ (j + 1)) *
                ((perturbationCoeff (m - j) : ℝ) * d⁻¹ ^ (m - j) * ‖A₁‖ ^ (m - j + 1)) :=
              mul_le_mul (ih (j + 1) (by omega) (by omega)) (hLambda (m - j) (by omega))
                (norm_nonneg _) (by positivity)
          _ = (perturbationCoeff (j + 1) : ℝ) * (perturbationCoeff (m - j) : ℝ) *
                (d⁻¹ ^ (m + 1) * ‖A₁‖ ^ (m + 2)) := by
              have h1 : (j + 1) + (m - j) = m + 1 := by omega
              have h2 : (j + 1) + (m - j + 1) = m + 2 := by omega
              rw [← h1, pow_add d⁻¹, ← h2, pow_add ‖A₁‖]
              ring
      have hsub_term :
          ‖(V₀ᵀ * A₁) * bamiehV V₀ A₁ lam₀ (m + 1)‖ ≤
            (perturbationCoeff (m + 1) : ℝ) * (d⁻¹ ^ (m + 1) * ‖A₁‖ ^ (m + 2)) := by
        calc
          ‖(V₀ᵀ * A₁) * bamiehV V₀ A₁ lam₀ (m + 1)‖
            ≤ ‖V₀ᵀ * A₁‖ * ‖bamiehV V₀ A₁ lam₀ (m + 1)‖ := Matrix.frobenius_norm_mul _ _
          _ = ‖A₁‖ * ‖bamiehV V₀ A₁ lam₀ (m + 1)‖ := by
              rw [frobenius_norm_transpose_mul_of_transpose_mul_self hV₀]
          _ ≤ ‖A₁‖ * ((perturbationCoeff (m + 1) : ℝ) * d⁻¹ ^ (m + 1) * ‖A₁‖ ^ (m + 1)) :=
              mul_le_mul_of_nonneg_left (ih (m + 1) (by omega) (by omega)) (norm_nonneg _)
          _ = (perturbationCoeff (m + 1) : ℝ) * (d⁻¹ ^ (m + 1) * ‖A₁‖ ^ (m + 2)) := by ring
      have hcoeff :
          (∑ j ∈ Finset.range (m + 1),
              (perturbationCoeff (j + 1) : ℝ) * (perturbationCoeff (m - j) : ℝ)) +
              (perturbationCoeff (m + 1) : ℝ) ≤
            (perturbationCoeff (m + 2) : ℝ) := by
        have hrec := congrArg (Nat.cast (R := ℝ)) (perturbationCoeff_add_two m)
        push_cast at hrec
        rw [Finset.sum_range_succ'] at hrec
        simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, perturbationCoeff_zero, Nat.cast_one,
          one_mul] at hrec
        have hnonneg : 0 ≤ (perturbationCoeff (m + 1) : ℝ) := Nat.cast_nonneg _
        linarith
      rw [bamiehV_succ_cancel_diag hV₀ A₁ lam₀ (m + 1),
        frobenius_norm_mul_of_transpose_mul_self hV₀]
      calc
        ‖spectralGapMatrix lam₀ ⊙
            ((∑ j ∈ Finset.range (m + 1),
              (V₀ᵀ * bamiehV V₀ A₁ lam₀ (j + 1)) * bamiehLambda V₀ A₁ lam₀ (m + 1 - j)) -
                (V₀ᵀ * A₁) * bamiehV V₀ A₁ lam₀ (m + 1))‖
          ≤ d⁻¹ * ‖(∑ j ∈ Finset.range (m + 1),
              (V₀ᵀ * bamiehV V₀ A₁ lam₀ (j + 1)) * bamiehLambda V₀ A₁ lam₀ (m + 1 - j)) -
                (V₀ᵀ * A₁) * bamiehV V₀ A₁ lam₀ (m + 1)‖ :=
            frobenius_norm_hadamard_spectralGapMatrix_le hgap _
        _ ≤ d⁻¹ * (‖∑ j ∈ Finset.range (m + 1),
              (V₀ᵀ * bamiehV V₀ A₁ lam₀ (j + 1)) * bamiehLambda V₀ A₁ lam₀ (m + 1 - j)‖ +
                ‖(V₀ᵀ * A₁) * bamiehV V₀ A₁ lam₀ (m + 1)‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) hd_inv
        _ ≤ d⁻¹ * (((∑ j ∈ Finset.range (m + 1),
              (perturbationCoeff (j + 1) : ℝ) * (perturbationCoeff (m - j) : ℝ)) +
                (perturbationCoeff (m + 1) : ℝ)) * (d⁻¹ ^ (m + 1) * ‖A₁‖ ^ (m + 2))) := by
            refine mul_le_mul_of_nonneg_left ?_ hd_inv
            linarith [hsum_bound, hsub_term]
        _ = (((∑ j ∈ Finset.range (m + 1),
              (perturbationCoeff (j + 1) : ℝ) * (perturbationCoeff (m - j) : ℝ)) +
                (perturbationCoeff (m + 1) : ℝ))) * (d⁻¹ ^ (m + 2) * ‖A₁‖ ^ (m + 2)) := by
            ring
        _ ≤ (perturbationCoeff (m + 2) : ℝ) * (d⁻¹ ^ (m + 2) * ‖A₁‖ ^ (m + 2)) :=
            mul_le_mul_of_nonneg_right hcoeff (by positivity)
        _ = (perturbationCoeff (m + 2) : ℝ) * d⁻¹ ^ (m + 2) * ‖A₁‖ ^ (m + 2) := by ring

/-- Frobenius norm bound on higher-order eigenvalue perturbation matrices `Λ_{k + 1}` for `1 ≤ k`:
`‖bamiehLambda V₀ A₁ lam₀ (k + 1)‖ ≤
  perturbationCoeff k * (minSpectralGap lam₀)⁻¹ ^ k * ‖A₁‖ ^ (k + 1)`. -/
theorem frobenius_norm_bamiehLambda_succ_le {n : Type*} [Fintype n] [DecidableEq n]
    {V₀ : Matrix n n ℝ} (hV₀ : V₀ᵀ * V₀ = 1) (A₁ : Matrix n n ℝ) {lam₀ : n → ℝ}
    (hgap : 0 < minSpectralGap lam₀) {k : ℕ} (hk : 1 ≤ k) :
    ‖bamiehLambda V₀ A₁ lam₀ (k + 1)‖ ≤
      (perturbationCoeff k : ℝ) * (minSpectralGap lam₀)⁻¹ ^ k * ‖A₁‖ ^ (k + 1) := by
  rw [bamiehLambda_succ, Matrix.mul_assoc]
  calc
    ‖diagPart (V₀ᵀ * (A₁ * bamiehV V₀ A₁ lam₀ k))‖
      ≤ ‖V₀ᵀ * (A₁ * bamiehV V₀ A₁ lam₀ k)‖ := frobenius_norm_diagPart_le _
    _ = ‖A₁ * bamiehV V₀ A₁ lam₀ k‖ := frobenius_norm_transpose_mul_of_transpose_mul_self hV₀ _
    _ ≤ ‖A₁‖ * ‖bamiehV V₀ A₁ lam₀ k‖ := Matrix.frobenius_norm_mul _ _
    _ ≤ ‖A₁‖ * ((perturbationCoeff k : ℝ) * (minSpectralGap lam₀)⁻¹ ^ k * ‖A₁‖ ^ k) :=
        mul_le_mul_of_nonneg_left (frobenius_norm_bamiehV_le hV₀ A₁ hgap hk) (norm_nonneg _)
    _ = (perturbationCoeff k : ℝ) * (minSpectralGap lam₀)⁻¹ ^ k * ‖A₁‖ ^ (k + 1) := by ring

/-- Specialization of `frobenius_norm_bamiehLambda_succ_le` to a positive perturbation
`IsPositivePerturbation A₀ A₁` with diagonalizing orthogonal eigenbasis `V₀` of `A₀`. -/
theorem IsPositivePerturbation.frobenius_norm_bamiehLambda_succ_le
    {n : Type*} [Fintype n] [DecidableEq n] {A₀ A₁ V₀ : Matrix n n ℝ} {lam₀ : n → ℝ}
    (hpert : IsPositivePerturbation A₀ A₁) (hA₀ : A₀ * V₀ = V₀ * Matrix.diagonal lam₀)
    (hV₀ : V₀ᵀ * V₀ = 1) (hgap : 0 < minSpectralGap lam₀) {k : ℕ} (hk : 1 ≤ k) :
    ‖bamiehLambda V₀ A₁ lam₀ (k + 1)‖ ≤
      (perturbationCoeff k : ℝ) *
        (hermitianMinSpectralGap (show A₀.IsHermitian by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
          exact hpert.1))⁻¹ ^ k *
          ‖A₁‖ ^ (k + 1) := by
  have hA₀_herm : A₀.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hpert.1
  rw [hermitianMinSpectralGap_eq_minSpectralGap hA₀_herm hA₀ hV₀]
  exact Papers.arxiv_2412_20591.frobenius_norm_bamiehLambda_succ_le hV₀ A₁ hgap hk

/-! ### Counterexample to replacing `minSpectralGap` with the smallest positive adjacency entry -/

/-- Counterexample showing that if `d_min` is interpreted literally as the smallest positive entry
of a weighted simple-graph adjacency matrix `A₀` rather than `minSpectralGap lam₀`, the first-order
bound `‖V₁‖_F ≤ c(1) · d_min⁻¹ · ‖A₁‖_F` fails on a symmetric `3 × 3` weighted triangle graph
with smallest positive entry `1`, simple rational spectrum, and a nonzero positive-semidefinite
perturbation `A₁`. -/
theorem smallestPosEntry_counterexample_bamiehV_one :
    ∃ (A₀ V₀ A₁ : Matrix (Fin 3) (Fin 3) ℝ) (lam₀ : Fin 3 → ℝ),
      IsPositivePerturbation A₀ A₁ ∧
      (∀ i : Fin 3, A₀ i i = 0) ∧
      (∀ i j : Fin 3, i ≠ j → 1 ≤ A₀ i j) ∧
      A₀ 0 1 = 1 ∧
      Function.Injective lam₀ ∧
      A₀ * V₀ = V₀ * Matrix.diagonal lam₀ ∧
      V₀ᵀ * V₀ = 1 ∧
      A₁ ≠ 0 ∧
      (perturbationCoeff 1 : ℝ) * (1 : ℝ)⁻¹ * ‖A₁‖ < ‖bamiehV V₀ A₁ lam₀ 1‖ := by
  let s : ℝ := Real.sqrt 2
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let A₀ : Matrix (Fin 3) (Fin 3) ℝ :=
    !![0, 1, 1; 1, 0, 511 / 340; 1, 511 / 340, 0]
  let V₀ : Matrix (Fin 3) (Fin 3) ℝ :=
    !![0, -40 / (33 * s), 17 / 33;
       1 / s, 17 / (33 * s), 20 / 33;
       -1 / s, 17 / (33 * s), 20 / 33]
  let lam₀ : Fin 3 → ℝ := ![-511 / 340, -17 / 20, 40 / 17]
  let u : Fin 3 → ℝ := V₀ *ᵥ ![1 / s, 1 / s, 0]
  let A₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.vecMulVec u u
  refine ⟨A₀, V₀, A₁, lam₀, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ⟨?_, fun x ↦ ?_⟩⟩
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [A₀]
    · ext i j; simp [A₁, Matrix.vecMulVec_apply, mul_comm]
    · have hdot : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * A₁ i j * xj) =
          (x.sum fun i xi ↦ xi * u i) ^ 2 := by
        simp only [A₁, Matrix.vecMulVec_apply, Finsupp.sum_mul, Finsupp.mul_sum, sq, star_trivial]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hdot]
      exact sq_nonneg _
  · intro i; fin_cases i <;> norm_num [A₀]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [A₀] <;> norm_num
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [lam₀] <;> norm_num at *
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A₀, V₀, lam₀, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp <;> ring
  · have hV₀ : V₀ᵀ * V₀ = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [V₀, Matrix.mul_apply, Fin.sum_univ_three] <;>
        field_simp <;> nlinarith [hs_sq]
    exact hV₀
  · have hV₀ : V₀ᵀ * V₀ = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [V₀, Matrix.mul_apply, Fin.sum_univ_three] <;>
        field_simp <;> nlinarith [hs_sq]
    have hconj : V₀ᵀ * A₁ * V₀ = !![1 / 2, 1 / 2, 0; 1 / 2, 1 / 2, 0; 0, 0, 0] := by
      have hvec : V₀ᵀ *ᵥ u = ![1 / s, 1 / s, 0] := by
        dsimp [u]
        rw [Matrix.mulVec_mulVec, hV₀, Matrix.one_mulVec]
      have hmul : V₀ᵀ * A₁ * V₀ = Matrix.vecMulVec (V₀ᵀ *ᵥ u) (V₀ᵀ *ᵥ u) := by
        ext i j
        simp [A₁, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
        ring
      rw [hmul, hvec]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply] <;>
        field_simp <;> nlinarith [hs_sq]
    intro hA₁_zero
    rw [hA₁_zero, Matrix.mul_zero, Matrix.zero_mul] at hconj
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) hconj
    norm_num at h00
  · have hV₀ : V₀ᵀ * V₀ = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [V₀, Matrix.mul_apply, Fin.sum_univ_three] <;>
        field_simp <;> nlinarith [hs_sq]
    have hconj : V₀ᵀ * A₁ * V₀ = !![1 / 2, 1 / 2, 0; 1 / 2, 1 / 2, 0; 0, 0, 0] := by
      have hvec : V₀ᵀ *ᵥ u = ![1 / s, 1 / s, 0] := by
        dsimp [u]
        rw [Matrix.mulVec_mulVec, hV₀, Matrix.one_mulVec]
      have hmul : V₀ᵀ * A₁ * V₀ = Matrix.vecMulVec (V₀ᵀ *ᵥ u) (V₀ᵀ *ᵥ u) := by
        ext i j
        simp [A₁, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
        ring
      rw [hmul, hvec]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply] <;>
        field_simp <;> nlinarith [hs_sq]
    have hnorm_A₁ : ‖A₁‖ ^ 2 = 1 := by
      rw [← frobenius_norm_conj_of_transpose_mul_self hV₀ A₁, hconj, frobenius_norm_sq]
      simp [Fin.sum_univ_three]
      norm_num
    have hnorm_V₁ : ‖bamiehV V₀ A₁ lam₀ 1‖ ^ 2 = 14450 / 12321 := by
      rw [bamiehV_one_eq hV₀, norm_neg, frobenius_norm_mul_of_transpose_mul_self hV₀, hconj,
        frobenius_norm_sq]
      simp [Fin.sum_univ_three, lam₀]
      norm_num
    rw [perturbationCoeff_one, Nat.cast_one, inv_one, one_mul, one_mul]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

end Papers.arxiv_2412_20591
