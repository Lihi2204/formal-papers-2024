module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akram Aldroubi, Victor Bailey, Ilya
   Krishtal, Brendan Miller, Armenak Petrosyan, "Reconstructing Graph Signals from Noisy
   Dynamical Samples", arXiv:2411.12670 (v1), https://arxiv.org/abs/2411.12670v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Graph Laplacian, Unitary Spectral Synthesis, and Graph Operators

This module formalizes the graph-theoretic operator foundations from Section 1 of Aldroubi, Bailey,
Krishtal, Miller, and Petrosyan, *Reconstructing Graph Signals from Noisy Dynamical Samples*
(`arXiv:2411.12670v1`), on canonical `SimpleGraph`, `Matrix.unitaryGroup V ℂ`, and
`EuclideanSpace ℂ V` ($\ell^2(V)$) carriers:

1. **Complex Graph Laplacian $\Delta = D - C$**:
   Decomposition `lapMatrix_complex_eq`, Hermiticity `isHermitian_lapMatrix_complex`, edge-wise
   Dirichlet quadratic form $x^* \Delta x = \frac{1}{2} \sum_{i \sim j} \|x_i - x_j\|^2$
   (`star_dotProduct_lapMatrix_mulVec`), and positive semidefiniteness
   (`posSemidef_lapMatrix_complex`).
2. **Unitary Spectral Synthesis $B^* \mathrm{diag}(d) B$**:
   Isometric action of `B ∈ Matrix.unitaryGroup V ℂ` on `EuclideanSpace ℂ V`, synthesis operator
   `spectralMatrix B d`, Hermiticity, positive semidefiniteness for nonnegative profiles, linearity,
   multiplicativity, commutativity, and power law
   $(B^* \mathrm{diag}(d) B)^m = B^* \mathrm{diag}(d^m) B$.
3. **Graph Operators and Spectral Block Projections**:
   Predicates `IsGraphOperatorWithBasis` and `IsGraphOperator`, proof that $\Delta$ itself is a
   graph operator (`isGraphOperator_lapMatrix`), and spectral block/Paley-Wiener projection matrices
   $P_j$ (`coordBlockProj`), `coordPWProj`, $Q_j = B^* P_j B$ (`eigenspaceProj`), and $\Pi_k$
   (`pwProj`).

## Main declarations

* `Papers.arxiv_2411_12670.spectralMatrix`: Unitary spectral synthesis $B^* \mathrm{diag}(d) B$.
* `Papers.arxiv_2411_12670.IsGraphOperatorWithBasis`,
  `Papers.arxiv_2411_12670.IsGraphOperator`: Positive semidefinite operators sharing a unitary
  eigenbasis with the graph Laplacian $\Delta$.
* `Papers.arxiv_2411_12670.isGraphOperator_lapMatrix`: Every complex graph Laplacian $\Delta$ is a
  graph operator.
* `Papers.arxiv_2411_12670.coordBlockProj`, `Papers.arxiv_2411_12670.coordPWProj`,
  `Papers.arxiv_2411_12670.eigenspaceProj`, `Papers.arxiv_2411_12670.pwProj`:
  Spectral block and Paley-Wiener orthogonal projection matrices.

## Source correspondence

* Section 1.2 (`main.tex` lines 156–159): `lapMatrix_complex_eq`, `isHermitian_lapMatrix_complex`,
  `star_dotProduct_lapMatrix_mulVec`, `posSemidef_lapMatrix_complex`.
* Section 1.2, Definition 1 (`\label{IVPG}`, `main.tex` lines 178–186):
  `conjTranspose_mem_unitaryGroup`, `inner_toEuclideanLin_of_mem_unitaryGroup`,
  `norm_toEuclideanLin_of_mem_unitaryGroup`, `spectralMatrix`, `IsGraphOperatorWithBasis`,
  `IsGraphOperator`, `isGraphOperatorWithBasis_iff`, `IsGraphOperator.isHermitian`,
  `IsGraphOperator.posSemidef`, `IsGraphOperator.commute_lapMatrix`, `isGraphOperator_lapMatrix`.
* Section 2 (`main.tex` lines 225–226 & 268–274): `coordBlockProj`, `coordPWProj`,
  `eigenspaceProj`, `pwProj`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_12670

open Finset Matrix SimpleGraph
open scoped ComplexOrder InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The complex graph Laplacian $\Delta = D - C$ is the difference between the degree matrix and
the adjacency matrix over $\mathbb{C}$. -/
theorem lapMatrix_complex_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lapMatrix ℂ = G.degMatrix ℂ - G.adjMatrix ℂ :=
  rfl

/-- The complex graph Laplacian $\Delta$ is Hermitian. -/
theorem isHermitian_lapMatrix_complex (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℂ).IsHermitian :=
  G.isHermitian_lapMatrix ℂ

private lemma star_sub_mul_self_eq_norm_sq (a b : ℂ) :
    star a * a + star b * b - star a * b - star b * a = (‖a - b‖ : ℂ) ^ 2 := by
  have h1 : star (a - b) * (a - b) = (‖a - b‖ : ℂ) ^ 2 := by
    rw [RCLike.star_def, RCLike.conj_mul]
    rfl
  rw [← h1, star_sub]
  ring

/-- Quadratic form identity for the complex graph Laplacian:
$$x^* \Delta x = \frac{1}{2} \sum_{i \in V} \sum_{j \in V} \mathbf{1}_{i \sim j} \|x_i - x_j\|^2.$$
-/
theorem star_dotProduct_lapMatrix_mulVec (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℂ) :
    star x ⬝ᵥ (G.lapMatrix ℂ *ᵥ x) =
      (∑ i : V, ∑ j : V, if G.Adj i j then (‖x i - x j‖ : ℂ) ^ 2 else 0) / 2 := by
  have hdeg : star x ⬝ᵥ (G.degMatrix ℂ *ᵥ x) =
      ∑ i : V, ∑ j : V, if G.Adj i j then star (x i) * x i else 0 := by
    simp only [dotProduct, degMatrix_mulVec_apply, Pi.star_apply,
      SimpleGraph.degree_eq_sum_if_adj, sum_mul, ite_mul, one_mul, zero_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have hadj : star x ⬝ᵥ (G.adjMatrix ℂ *ᵥ x) =
      ∑ i : V, ∑ j : V, if G.Adj i j then star (x i) * x j else 0 := by
    simp only [dotProduct, mulVec, adjMatrix_apply, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [lapMatrix_complex_eq, sub_mulVec, dotProduct_sub, hdeg, hadj, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib, ite_sub_ite, sub_zero]
  rw [← add_self_div_two (∑ i : V, ∑ j : V, if G.Adj i j then
    (star (x i) * x i - star (x i) * x j) else 0)]
  congr 1
  conv_lhs =>
    enter [2, 2, i, 2, j]
    rw [if_congr (G.adj_comm i j) rfl rfl]
  conv_lhs =>
    enter [2]
    rw [Finset.sum_comm]
  simp_rw [← sum_add_distrib, ite_add_ite, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h
  · rw [← star_sub_mul_self_eq_norm_sq]
    ring
  · rfl

/-- The complex graph Laplacian $\Delta$ of any finite simple graph is positive semidefinite. -/
theorem posSemidef_lapMatrix_complex (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℂ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (G.isHermitian_lapMatrix ℂ) fun x ↦ ?_
  rw [star_dotProduct_lapMatrix_mulVec]
  have hsum : (0 : ℂ) ≤ ∑ i : V, ∑ j : V, if G.Adj i j then (‖x i - x j‖ : ℂ) ^ 2 else 0 := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    split_ifs
    · exact_mod_cast sq_nonneg ‖x i - x j‖
    · exact le_rfl
  have hhalf : (0 : ℂ) ≤ (2 : ℂ)⁻¹ :=
    Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [div_eq_mul_inv]
  exact mul_nonneg hsum hhalf

private lemma mul_conjTranspose_of_mem_unitaryGroup {B : Matrix V V ℂ}
    (hB : B ∈ Matrix.unitaryGroup V ℂ) : B * Bᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp hB

private lemma conjTranspose_mul_of_mem_unitaryGroup {B : Matrix V V ℂ}
    (hB : B ∈ Matrix.unitaryGroup V ℂ) : Bᴴ * B = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp hB

/-- The conjugate transpose of a unitary matrix belongs to `Matrix.unitaryGroup V ℂ`. -/
theorem conjTranspose_mem_unitaryGroup {B : Matrix V V ℂ}
    (hB : B ∈ Matrix.unitaryGroup V ℂ) : Bᴴ ∈ Matrix.unitaryGroup V ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
  exact conjTranspose_mul_of_mem_unitaryGroup hB

/-- Unitary matrices preserve the inner product on $\ell^2(V)$ (`EuclideanSpace ℂ V`). -/
theorem inner_toEuclideanLin_of_mem_unitaryGroup {B : Matrix V V ℂ}
    (hB : B ∈ Matrix.unitaryGroup V ℂ) (x y : EuclideanSpace ℂ V) :
    ⟪B.toEuclideanLin x, B.toEuclideanLin y⟫_ℂ = ⟪x, y⟫_ℂ := by
  calc
    ⟪B.toEuclideanLin x, B.toEuclideanLin y⟫_ℂ
      = ⟪LinearMap.adjoint B.toEuclideanLin (B.toEuclideanLin x), y⟫_ℂ :=
        (LinearMap.adjoint_inner_left B.toEuclideanLin y (B.toEuclideanLin x)).symm
    _ = ⟪(Bᴴ * B).toEuclideanLin x, y⟫_ℂ := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.comp_apply,
          ← Matrix.toLpLin_mul_same 2]
    _ = ⟪x, y⟫_ℂ := by rw [conjTranspose_mul_of_mem_unitaryGroup hB]; simp

/-- Unitary matrices preserve the $\ell^2(V)$ norm on `EuclideanSpace ℂ V`. -/
theorem norm_toEuclideanLin_of_mem_unitaryGroup {B : Matrix V V ℂ}
    (hB : B ∈ Matrix.unitaryGroup V ℂ) (x : EuclideanSpace ℂ V) :
    ‖B.toEuclideanLin x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
    inner_toEuclideanLin_of_mem_unitaryGroup hB]

/-- Unitary spectral synthesis matrix $B^* \mathrm{diag}(d) B$ associated with a matrix $B$ and a
real spectral profile $d : V \to \mathbb{R}$. -/
def spectralMatrix (B : Matrix V V ℂ) (d : V → ℝ) : Matrix V V ℂ :=
  Bᴴ * Matrix.diagonal (fun i ↦ (d i : ℂ)) * B

theorem spectralMatrix_def (B : Matrix V V ℂ) (d : V → ℝ) :
    spectralMatrix B d = Bᴴ * Matrix.diagonal (fun i ↦ (d i : ℂ)) * B := by
  rfl

/-- Entrywise expansion of `spectralMatrix B d`. -/
@[simp, grind =]
theorem spectralMatrix_apply (B : Matrix V V ℂ) (d : V → ℝ) (i j : V) :
    spectralMatrix B d i j = ∑ k : V, star (B k i) * (d k : ℂ) * B k j := by
  simp [spectralMatrix, Matrix.mul_apply, Matrix.diagonal]

/-- Every matrix synthesized as $B^* \mathrm{diag}(d) B$ with real diagonal entries $d$ is
Hermitian. -/
theorem isHermitian_spectralMatrix (B : Matrix V V ℂ) (d : V → ℝ) :
    (spectralMatrix B d).IsHermitian := by
  refine isHermitian_conjTranspose_mul_mul B ?_
  rw [isHermitian_diagonal_iff]
  intro i
  simp [IsSelfAdjoint]

/-- Every matrix synthesized as $B^* \mathrm{diag}(d) B$ with nonnegative real entries $d_i \ge 0$
is positive semidefinite. -/
theorem posSemidef_spectralMatrix_of_nonneg (B : Matrix V V ℂ) {d : V → ℝ}
    (hd : ∀ i : V, 0 ≤ d i) :
    (spectralMatrix B d).PosSemidef := by
  refine (PosSemidef.diagonal ?_).conjTranspose_mul_mul_same B
  intro i
  simpa using hd i

/-- Spectral synthesis with the zero spectral profile yields the zero matrix. -/
@[simp, grind =]
theorem spectralMatrix_zero (B : Matrix V V ℂ) :
    spectralMatrix B 0 = 0 := by
  ext i j
  simp

/-- Spectral synthesis with the unit profile $d \equiv 1$ yields $B^* B$. -/
theorem spectralMatrix_one_eq (B : Matrix V V ℂ) :
    spectralMatrix B 1 = Bᴴ * B := by
  simp [spectralMatrix]

/-- When $B$ is unitary, spectral synthesis with the unit profile $d \equiv 1$ yields $I$. -/
theorem spectralMatrix_one {B : Matrix V V ℂ} (hB : B ∈ Matrix.unitaryGroup V ℂ) :
    spectralMatrix B 1 = 1 := by
  rw [spectralMatrix_one_eq, conjTranspose_mul_of_mem_unitaryGroup hB]

/-- Spectral synthesis is additive in the spectral profile $d$. -/
theorem spectralMatrix_add (B : Matrix V V ℂ) (d₁ d₂ : V → ℝ) :
    spectralMatrix B (d₁ + d₂) = spectralMatrix B d₁ + spectralMatrix B d₂ := by
  ext i j
  simp only [spectralMatrix_apply, Pi.add_apply, Complex.ofReal_add, Matrix.add_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Spectral synthesis is $\mathbb{R}$-homogeneous in the spectral profile $d$. -/
theorem spectralMatrix_smul (B : Matrix V V ℂ) (c : ℝ) (d : V → ℝ) :
    spectralMatrix B (c • d) = (c : ℂ) • spectralMatrix B d := by
  ext i j
  simp only [spectralMatrix_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    Matrix.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- When $B B^* = I$, spectral synthesis is multiplicative:
$(B^* \mathrm{diag}(d_1) B)(B^* \mathrm{diag}(d_2) B) = B^* \mathrm{diag}(d_1 d_2) B$. -/
theorem spectralMatrix_mul_spectralMatrix {B : Matrix V V ℂ} (hB : B * Bᴴ = 1)
    (d₁ d₂ : V → ℝ) :
    spectralMatrix B d₁ * spectralMatrix B d₂ = spectralMatrix B (d₁ * d₂) := by
  have hmid :
      Bᴴ * Matrix.diagonal (fun i ↦ (d₁ i : ℂ)) * B *
        (Bᴴ * Matrix.diagonal (fun i ↦ (d₂ i : ℂ)) * B) =
      Bᴴ * (Matrix.diagonal (fun i ↦ (d₁ i : ℂ)) *
        Matrix.diagonal (fun i ↦ (d₂ i : ℂ))) * B := by
    calc
      Bᴴ * Matrix.diagonal (fun i ↦ (d₁ i : ℂ)) * B *
          (Bᴴ * Matrix.diagonal (fun i ↦ (d₂ i : ℂ)) * B)
        = Bᴴ * Matrix.diagonal (fun i ↦ (d₁ i : ℂ)) *
            ((B * Bᴴ) * Matrix.diagonal (fun i ↦ (d₂ i : ℂ))) * B := by
          simp only [Matrix.mul_assoc]
      _ = Bᴴ * (Matrix.diagonal (fun i ↦ (d₁ i : ℂ)) *
            Matrix.diagonal (fun i ↦ (d₂ i : ℂ))) * B := by
          rw [hB, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
  rw [spectralMatrix_def, spectralMatrix_def, spectralMatrix_def, hmid,
    Matrix.diagonal_mul_diagonal]
  simp

/-- Two spectral matrices sharing a common co-isometric factor $B$ ($B B^* = I$) commute. -/
theorem commute_spectralMatrix {B : Matrix V V ℂ} (hB : B * Bᴴ = 1) (d₁ d₂ : V → ℝ) :
    Commute (spectralMatrix B d₁) (spectralMatrix B d₂) := by
  rw [Commute, SemiconjBy, spectralMatrix_mul_spectralMatrix hB,
    spectralMatrix_mul_spectralMatrix hB, mul_comm d₁ d₂]

/-- For a unitary matrix $B \in \mathrm{U}(V, \mathbb{C})$, powers of a spectral matrix satisfy
$(B^* \mathrm{diag}(d) B)^m = B^* \mathrm{diag}(d^m) B$. -/
theorem spectralMatrix_pow {B : Matrix V V ℂ} (hB : B ∈ Matrix.unitaryGroup V ℂ)
    (d : V → ℝ) (m : ℕ) :
    (spectralMatrix B d) ^ m = spectralMatrix B (d ^ m) := by
  induction m with
  | zero => rw [pow_zero, pow_zero, spectralMatrix_one hB]
  | succ m ih =>
    rw [pow_succ, ih, spectralMatrix_mul_spectralMatrix (Matrix.mem_unitaryGroup_iff.mp hB),
      ← pow_succ]

/-- An operator $A \in \mathbb{C}^{V \times V}$ is a graph operator associated with $G$ with
respect to a unitary eigenbasis $B \in \mathrm{U}(V, \mathbb{C})$ and spectral profiles
$(d_\Delta, d_A)$ if $\Delta = B^* \mathrm{diag}(d_\Delta) B$, $A = B^* \mathrm{diag}(d_A) B$, and
$d_A \ge 0$. -/
def IsGraphOperatorWithBasis (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Matrix V V ℂ) (dΔ dA : V → ℝ) (A : Matrix V V ℂ) : Prop :=
  B ∈ Matrix.unitaryGroup V ℂ ∧ G.lapMatrix ℂ = spectralMatrix B dΔ ∧
    A = spectralMatrix B dA ∧ ∀ i : V, 0 ≤ dA i

theorem isGraphOperatorWithBasis_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Matrix V V ℂ) (dΔ dA : V → ℝ) (A : Matrix V V ℂ) :
    IsGraphOperatorWithBasis G B dΔ dA A =
      (B ∈ Matrix.unitaryGroup V ℂ ∧ G.lapMatrix ℂ = spectralMatrix B dΔ ∧
        A = spectralMatrix B dA ∧ ∀ i : V, 0 ≤ dA i) := by
  rfl

/-- Given a unitary matrix $B$ diagonalizing the graph Laplacian $\Delta = B^* D_\Delta B$, an
operator $A$ is a graph operator with respect to $(B, d_\Delta, d_A)$ if and only if
$A = B^* \mathrm{diag}(d_A) B$ with $d_A \ge 0$. -/
theorem isGraphOperatorWithBasis_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Matrix V V ℂ} {dΔ : V → ℝ} (hB : B ∈ Matrix.unitaryGroup V ℂ)
    (hΔ : G.lapMatrix ℂ = spectralMatrix B dΔ) (dA : V → ℝ) (A : Matrix V V ℂ) :
    IsGraphOperatorWithBasis G B dΔ dA A ↔
      A = Bᴴ * Matrix.diagonal (fun i ↦ (dA i : ℂ)) * B ∧ ∀ i : V, 0 ≤ dA i := by
  rw [IsGraphOperatorWithBasis, spectralMatrix_def]
  exact ⟨fun h ↦ ⟨h.2.2.1, h.2.2.2⟩, fun h ↦ ⟨hB, hΔ, h.1, h.2⟩⟩

/-- An operator $A \in \mathbb{C}^{V \times V}$ is a graph operator associated with $G$ if it is
positive semidefinite and shares a unitary eigenbasis with the graph Laplacian $\Delta$. -/
def IsGraphOperator (G : SimpleGraph V) [DecidableRel G.Adj] (A : Matrix V V ℂ) : Prop :=
  ∃ (B : Matrix V V ℂ) (dΔ dA : V → ℝ), IsGraphOperatorWithBasis G B dΔ dA A

theorem isGraphOperator_def (G : SimpleGraph V) [DecidableRel G.Adj] (A : Matrix V V ℂ) :
    IsGraphOperator G A =
      ∃ (B : Matrix V V ℂ) (dΔ dA : V → ℝ), IsGraphOperatorWithBasis G B dΔ dA A := by
  rfl

namespace IsGraphOperatorWithBasis

variable {G : SimpleGraph V} [DecidableRel G.Adj] {B : Matrix V V ℂ} {dΔ dA : V → ℝ}
  {A : Matrix V V ℂ}

/-- Unitarity $B \in \mathrm{U}(V, \mathbb{C})$ of the shared eigenbasis. -/
theorem mem_unitaryGroup (h : IsGraphOperatorWithBasis G B dΔ dA A) :
    B ∈ Matrix.unitaryGroup V ℂ :=
  h.1

/-- Spectral synthesis $\Delta = B^* \mathrm{diag}(d_\Delta) B$ of the graph Laplacian. -/
theorem lapMatrix_eq (h : IsGraphOperatorWithBasis G B dΔ dA A) :
    G.lapMatrix ℂ = spectralMatrix B dΔ :=
  h.2.1

/-- Spectral synthesis $A = B^* \mathrm{diag}(d_A) B$ of the graph operator. -/
theorem eq_spectralMatrix (h : IsGraphOperatorWithBasis G B dΔ dA A) :
    A = spectralMatrix B dA :=
  h.2.2.1

/-- Nonnegativity of the eigenvalues $d_A(i) \ge 0$. -/
theorem eigenvalues_nonneg (h : IsGraphOperatorWithBasis G B dΔ dA A) (i : V) :
    0 ≤ dA i :=
  h.2.2.2 i

/-- Forgetting the specific eigenbasis yields `IsGraphOperator G A`. -/
theorem isGraphOperator (h : IsGraphOperatorWithBasis G B dΔ dA A) :
    IsGraphOperator G A :=
  ⟨B, dΔ, dA, h⟩

/-- A graph operator is Hermitian ($A^* = A$). -/
theorem isHermitian (h : IsGraphOperatorWithBasis G B dΔ dA A) :
    A.IsHermitian := by
  rw [h.eq_spectralMatrix]
  exact isHermitian_spectralMatrix B dA

/-- A graph operator is positive semidefinite. -/
theorem posSemidef (h : IsGraphOperatorWithBasis G B dΔ dA A) :
    A.PosSemidef := by
  rw [h.eq_spectralMatrix]
  exact posSemidef_spectralMatrix_of_nonneg B h.eigenvalues_nonneg

/-- A graph operator commutes with the graph Laplacian $\Delta$. -/
theorem commute_lapMatrix (h : IsGraphOperatorWithBasis G B dΔ dA A) :
    Commute A (G.lapMatrix ℂ) := by
  rw [h.eq_spectralMatrix, h.lapMatrix_eq]
  exact commute_spectralMatrix (Matrix.mem_unitaryGroup_iff.mp h.mem_unitaryGroup) dA dΔ

end IsGraphOperatorWithBasis

namespace IsGraphOperator

variable {G : SimpleGraph V} [DecidableRel G.Adj] {A : Matrix V V ℂ}

/-- Any graph operator is Hermitian. -/
theorem isHermitian (h : IsGraphOperator G A) : A.IsHermitian := by
  rcases h with ⟨_, _, _, hA⟩
  exact hA.isHermitian

/-- Any graph operator is positive semidefinite. -/
theorem posSemidef (h : IsGraphOperator G A) : A.PosSemidef := by
  rcases h with ⟨_, _, _, hA⟩
  exact hA.posSemidef

/-- Any graph operator commutes with the graph Laplacian $\Delta$. -/
theorem commute_lapMatrix (h : IsGraphOperator G A) : Commute A (G.lapMatrix ℂ) := by
  rcases h with ⟨_, _, _, hA⟩
  exact hA.commute_lapMatrix

end IsGraphOperator

/-- The complex graph Laplacian $\Delta$ of any finite simple graph $G$ is itself a graph operator
associated with $G$. -/
theorem isGraphOperator_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsGraphOperator G (G.lapMatrix ℂ) := by
  let hL := G.isHermitian_lapMatrix ℂ
  let U : Matrix V V ℂ := (hL.eigenvectorUnitary : Matrix V V ℂ)
  have hU : U ∈ Matrix.unitaryGroup V ℂ := hL.eigenvectorUnitary.prop
  have hspec : G.lapMatrix ℂ = spectralMatrix Uᴴ hL.eigenvalues := by
    have hst := hL.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hst
    simpa [spectralMatrix, U, Function.comp_def, Matrix.star_eq_conjTranspose] using hst
  exact ⟨Uᴴ, hL.eigenvalues, hL.eigenvalues, conjTranspose_mem_unitaryGroup hU, hspec, hspec,
    (posSemidef_lapMatrix_complex G).eigenvalues_nonneg⟩

/-!
## Spectral Block and Paley-Wiener Projection Matrices
-/

variable {n : ℕ}

/-- Coordinate orthogonal projection $P_j$ onto the $j$-th spectral block $\{i \in V \mid
\mathrm{block}(i) = j\}$. -/
def coordBlockProj (block : V → Fin n) (j : Fin n) : Matrix V V ℂ :=
  Matrix.diagonal (fun i ↦ if block i = j then (1 : ℂ) else 0)

omit [Fintype V] in
theorem coordBlockProj_def (block : V → Fin n) (j : Fin n) :
    coordBlockProj block j = Matrix.diagonal (fun i ↦ if block i = j then (1 : ℂ) else 0) := by
  rfl

omit [Fintype V] in
@[simp, grind =]
theorem coordBlockProj_apply (block : V → Fin n) (j : Fin n) (i₁ i₂ : V) :
    coordBlockProj block j i₁ i₂ =
      if i₁ = i₂ then (if block i₁ = j then (1 : ℂ) else 0) else 0 := by
  simp [coordBlockProj, Matrix.diagonal]

@[simp, grind =]
theorem coordBlockProj_mulVec (block : V → Fin n) (j : Fin n) (x : V → ℂ) (i : V) :
    (coordBlockProj block j *ᵥ x) i = if block i = j then x i else 0 := by
  simp [coordBlockProj, mulVec_diagonal]

omit [Fintype V] in
/-- The coordinate block projection $P_j$ is Hermitian. -/
theorem isHermitian_coordBlockProj (block : V → Fin n) (j : Fin n) :
    (coordBlockProj block j).IsHermitian := by
  rw [coordBlockProj, isHermitian_diagonal_iff]
  intro i; split_ifs <;> simp

omit [Fintype V] in
/-- The coordinate block projection $P_j$ is positive semidefinite. -/
theorem posSemidef_coordBlockProj (block : V → Fin n) (j : Fin n) :
    (coordBlockProj block j).PosSemidef := by
  rw [coordBlockProj, posSemidef_diagonal_iff]
  intro i; split_ifs <;> simp

/-- The coordinate block projection $P_j$ is idempotent: $P_j^2 = P_j$. -/
@[simp, grind =]
theorem coordBlockProj_mul_self (block : V → Fin n) (j : Fin n) :
    coordBlockProj block j * coordBlockProj block j = coordBlockProj block j := by
  rw [coordBlockProj, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; split_ifs <;> simp

/-- Distinct coordinate block projections are mutually orthogonal: $P_j P_{j'} = 0$ for
$j \ne j'$. -/
theorem coordBlockProj_mul_of_ne (block : V → Fin n) {j j' : Fin n} (h : j ≠ j') :
    coordBlockProj block j * coordBlockProj block j' = 0 := by
  rw [coordBlockProj, coordBlockProj, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
  congr 1; ext i
  by_cases hj : block i = j <;> simp [hj, h]

omit [Fintype V] in
/-- The coordinate block projections form a resolution of the identity: $\sum_j P_j = I$. -/
theorem sum_coordBlockProj (block : V → Fin n) :
    ∑ j : Fin n, coordBlockProj block j = 1 := by
  ext i₁ i₂
  rw [Matrix.sum_apply]
  by_cases h : i₁ = i₂
  · subst h; simp [coordBlockProj_apply]
  · simp [coordBlockProj_apply, h]

/-- Action of $D = \mathrm{diag}(\lambda_{\mathrm{block}(i)})$ on $P_j$: $D P_j = \lambda_j P_j$. -/
theorem diagonal_mul_coordBlockProj (eig : Fin n → ℂ) (block : V → Fin n) (j : Fin n) :
    Matrix.diagonal (fun i ↦ eig (block i)) * coordBlockProj block j =
      eig j • coordBlockProj block j := by
  rw [coordBlockProj, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
  congr 1; ext i
  by_cases h : block i = j <;> simp [h]

/-- Action of powers of $D$ on $P_j$: $D^m P_j = \lambda_j^m P_j$. -/
theorem diagonal_pow_mul_coordBlockProj (eig : Fin n → ℂ) (block : V → Fin n) (j : Fin n)
    (m : ℕ) :
    (Matrix.diagonal (fun i ↦ eig (block i))) ^ m * coordBlockProj block j =
      (eig j ^ m) • coordBlockProj block j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, diagonal_mul_coordBlockProj,
      smul_smul, ← pow_succ]

/-- Coordinate Paley-Wiener projection onto the first $k$ spectral blocks
$\{i \in V \mid \mathrm{block}(i) < k\}$. -/
def coordPWProj (block : V → Fin n) (k : ℕ) : Matrix V V ℂ :=
  Matrix.diagonal (fun i ↦ if (block i).val < k then (1 : ℂ) else 0)

omit [Fintype V] in
theorem coordPWProj_def (block : V → Fin n) (k : ℕ) :
    coordPWProj block k = Matrix.diagonal (fun i ↦ if (block i).val < k then (1 : ℂ) else 0) := by
  rfl

omit [Fintype V] in
@[simp, grind =]
theorem coordPWProj_apply (block : V → Fin n) (k : ℕ) (i₁ i₂ : V) :
    coordPWProj block k i₁ i₂ =
      if i₁ = i₂ then (if (block i₁).val < k then (1 : ℂ) else 0) else 0 := by
  simp [coordPWProj, Matrix.diagonal]

@[simp, grind =]
theorem coordPWProj_mulVec (block : V → Fin n) (k : ℕ) (x : V → ℂ) (i : V) :
    (coordPWProj block k *ᵥ x) i = if (block i).val < k then x i else 0 := by
  simp [coordPWProj, mulVec_diagonal]

omit [Fintype V] in
/-- The coordinate Paley-Wiener projection is Hermitian. -/
theorem isHermitian_coordPWProj (block : V → Fin n) (k : ℕ) :
    (coordPWProj block k).IsHermitian := by
  rw [coordPWProj, isHermitian_diagonal_iff]
  intro i; split_ifs <;> simp

/-- The coordinate Paley-Wiener projection is idempotent. -/
@[simp, grind =]
theorem coordPWProj_mul_self (block : V → Fin n) (k : ℕ) :
    coordPWProj block k * coordPWProj block k = coordPWProj block k := by
  rw [coordPWProj, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; split_ifs <;> simp

omit [Fintype V] in
/-- The coordinate Paley-Wiener projection is the sum of $P_j$ for $j < k$. -/
theorem coordPWProj_eq_sum_coordBlockProj (block : V → Fin n) (k : ℕ) :
    coordPWProj block k =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), coordBlockProj block j := by
  ext i₁ i₂
  rw [Matrix.sum_apply]
  by_cases h : i₁ = i₂
  · subst h; simp [coordPWProj_apply, coordBlockProj_apply]
  · simp [coordPWProj_apply, coordBlockProj_apply, h]

/-- For $j < k$, $P_j$ is absorbed on the right by `coordPWProj block k`. -/
theorem coordBlockProj_mul_coordPWProj (block : V → Fin n) {j : Fin n} {k : ℕ}
    (hjk : j.val < k) :
    coordBlockProj block j * coordPWProj block k = coordBlockProj block j := by
  rw [coordBlockProj, coordPWProj, Matrix.diagonal_mul_diagonal]
  congr 1; ext i
  by_cases hj : block i = j
  · subst hj; simp [hjk]
  · simp [hj]

/-- For $j < k$, `coordPWProj block k` absorbs $P_j$ on the right. -/
theorem coordPWProj_mul_coordBlockProj (block : V → Fin n) {j : Fin n} {k : ℕ}
    (hjk : j.val < k) :
    coordPWProj block k * coordBlockProj block j = coordBlockProj block j := by
  rw [coordBlockProj, coordPWProj, Matrix.diagonal_mul_diagonal]
  congr 1; ext i
  by_cases hj : block i = j
  · subst hj; simp [hjk]
  · simp [hj]

/-- Operator eigenspace orthogonal projection $Q_j = B^* P_j B$ onto the $j$-th eigenspace of
$A = B^* D B$. -/
def eigenspaceProj (B : Matrix V V ℂ) (block : V → Fin n) (j : Fin n) : Matrix V V ℂ :=
  Bᴴ * coordBlockProj block j * B

theorem eigenspaceProj_def (B : Matrix V V ℂ) (block : V → Fin n) (j : Fin n) :
    eigenspaceProj B block j = Bᴴ * coordBlockProj block j * B := by
  rfl

/-- `eigenspaceProj B block j` is a `spectralMatrix` with indicator profile
$\mathbf{1}_{\mathrm{block}(i) = j}$. -/
theorem eigenspaceProj_eq_spectralMatrix (B : Matrix V V ℂ) (block : V → Fin n) (j : Fin n) :
    eigenspaceProj B block j =
      spectralMatrix B (fun i ↦ if block i = j then (1 : ℝ) else 0) := by
  have hdiag :
      coordBlockProj block j =
        Matrix.diagonal (fun i ↦ ((if block i = j then (1 : ℝ) else 0 : ℝ) : ℂ)) := by
    rw [coordBlockProj]; congr 1; ext i; split_ifs <;> simp
  rw [eigenspaceProj, spectralMatrix, hdiag]

/-- The eigenspace projection $Q_j$ is Hermitian. -/
theorem isHermitian_eigenspaceProj (B : Matrix V V ℂ) (block : V → Fin n) (j : Fin n) :
    (eigenspaceProj B block j).IsHermitian := by
  rw [eigenspaceProj_eq_spectralMatrix]; exact isHermitian_spectralMatrix B _

/-- The eigenspace projection $Q_j$ is positive semidefinite. -/
theorem posSemidef_eigenspaceProj (B : Matrix V V ℂ) (block : V → Fin n) (j : Fin n) :
    (eigenspaceProj B block j).PosSemidef := by
  rw [eigenspaceProj_eq_spectralMatrix]
  refine posSemidef_spectralMatrix_of_nonneg B fun i ↦ ?_
  split_ifs <;> norm_num

/-- When $B$ is unitary, $Q_j$ is idempotent: $Q_j^2 = Q_j$. -/
theorem eigenspaceProj_mul_self {B : Matrix V V ℂ} (hB : B ∈ Matrix.unitaryGroup V ℂ)
    (block : V → Fin n) (j : Fin n) :
    eigenspaceProj B block j * eigenspaceProj B block j = eigenspaceProj B block j := by
  rw [eigenspaceProj_eq_spectralMatrix,
    spectralMatrix_mul_spectralMatrix (mul_conjTranspose_of_mem_unitaryGroup hB)]
  congr 1; ext i; by_cases h : block i = j <;> simp [h]

/-- When $B$ is unitary, distinct eigenspace projections are orthogonal: $Q_j Q_{j'} = 0$. -/
theorem eigenspaceProj_mul_of_ne {B : Matrix V V ℂ} (hB : B ∈ Matrix.unitaryGroup V ℂ)
    (block : V → Fin n) {j j' : Fin n} (h : j ≠ j') :
    eigenspaceProj B block j * eigenspaceProj B block j' = 0 := by
  rw [eigenspaceProj_eq_spectralMatrix, eigenspaceProj_eq_spectralMatrix,
    spectralMatrix_mul_spectralMatrix (mul_conjTranspose_of_mem_unitaryGroup hB),
    ← spectralMatrix_zero B]
  congr 1; ext i; by_cases hj : block i = j <;> simp [hj, h]

/-- When $B$ is unitary, $\sum_j Q_j = I$. -/
theorem sum_eigenspaceProj {B : Matrix V V ℂ} (hB : B ∈ Matrix.unitaryGroup V ℂ)
    (block : V → Fin n) :
    ∑ j : Fin n, eigenspaceProj B block j = 1 := by
  simp_rw [eigenspaceProj_def, ← Finset.sum_mul, ← Finset.mul_sum, sum_coordBlockProj,
    Matrix.mul_one, conjTranspose_mul_of_mem_unitaryGroup hB]

/-- Orthogonal projection $\Pi_k = B^* (\sum_{j < k} P_j) B$ onto the Paley-Wiener space $PW_k$. -/
def pwProj (B : Matrix V V ℂ) (block : V → Fin n) (k : ℕ) : Matrix V V ℂ :=
  Bᴴ * coordPWProj block k * B

theorem pwProj_def (B : Matrix V V ℂ) (block : V → Fin n) (k : ℕ) :
    pwProj B block k = Bᴴ * coordPWProj block k * B := by
  rfl

/-- `pwProj B block k` is a `spectralMatrix` with indicator profile
$\mathbf{1}_{\mathrm{block}(i) < k}$. -/
theorem pwProj_eq_spectralMatrix (B : Matrix V V ℂ) (block : V → Fin n) (k : ℕ) :
    pwProj B block k =
      spectralMatrix B (fun i ↦ if (block i).val < k then (1 : ℝ) else 0) := by
  have hdiag :
      coordPWProj block k =
        Matrix.diagonal (fun i ↦ ((if (block i).val < k then (1 : ℝ) else 0 : ℝ) : ℂ)) := by
    rw [coordPWProj]; congr 1; ext i; split_ifs <;> simp
  rw [pwProj, spectralMatrix, hdiag]

/-- The Paley-Wiener projection $\Pi_k$ is Hermitian. -/
theorem isHermitian_pwProj (B : Matrix V V ℂ) (block : V → Fin n) (k : ℕ) :
    (pwProj B block k).IsHermitian := by
  rw [pwProj_eq_spectralMatrix]; exact isHermitian_spectralMatrix B _

/-- When $B$ is unitary, $\Pi_k$ is idempotent: $\Pi_k^2 = \Pi_k$. -/
theorem pwProj_mul_self {B : Matrix V V ℂ} (hB : B ∈ Matrix.unitaryGroup V ℂ)
    (block : V → Fin n) (k : ℕ) :
    pwProj B block k * pwProj B block k = pwProj B block k := by
  rw [pwProj_eq_spectralMatrix,
    spectralMatrix_mul_spectralMatrix (mul_conjTranspose_of_mem_unitaryGroup hB)]
  congr 1; ext i; by_cases h : (block i).val < k <;> simp [h]

/-- Every spectral matrix $A = B^* \mathrm{diag}(d) B$ commutes with $\Pi_k$. -/
theorem commute_spectralMatrix_pwProj {B : Matrix V V ℂ} (hB : B ∈ Matrix.unitaryGroup V ℂ)
    (d : V → ℝ) (block : V → Fin n) (k : ℕ) :
    Commute (spectralMatrix B d) (pwProj B block k) := by
  rw [pwProj_eq_spectralMatrix]
  exact commute_spectralMatrix (mul_conjTranspose_of_mem_unitaryGroup hB) d _

end Papers.arxiv_2411_12670
