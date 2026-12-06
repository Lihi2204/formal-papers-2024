module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Miniguano-Trujillo, John W.
   Pearson, Benjamin D. Goddard, "Efficient nonlocal linear image denoising: Bilevel
   optimization with Nonequispaced Fast Fourier Transform and matrix-free preconditioning",
   arXiv:2407.06834 (v2), https://arxiv.org/abs/2407.06834v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Papers.arxiv_2407_06834.ChangeOfBasis
public import Papers.arxiv_2407_06834.UnitaryBasis

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Graph Laplacians, Hadamard–Reams Spectral Bounds, and Leverage Operator

This module formalizes under standard Lean axioms the discrete nonlocal graph Laplacian setup,
Hadamard/Reams spectral product theorem, spectral-radius and condition-number bounds, specialized
change-of-basis matrices on `1_n`, and the leverage operator from Section 2.6 and Section 4.2 of
Miniguano-Trujillo, Pearson, and Goddard (`arXiv:2407.06834v2`):

1. **Graph Laplacian and nonlocal system**:
   `GraphLaplacianKernel`, `etaVec`, `laplacianMatrix`, `scaledLaplacian`,
   `nonlocalSystemMatrix`, positive semidefiniteness of `L`, positive definiteness of `A`, and
   simplicity of the `0`-eigenspace of `L` and `λ`-eigenspace of `A` spanned by `1_n`.
2. **Hadamard–Reams spectral product inequality and spectral radius bounds**:
   `hadamard_loewner_bounds`, `spectralRadius_laplacian_bounds`,
   `spectralRadius_laplacian_lt_of_not_isBipartite`, `not_isBipartite_of_complete`, and
   `condNumber_nonlocalSystemMatrix`.
3. **Specialized `Q`, `U` on `1_n` and leverage operator**:
   `onesBasisMatrixQ`, `onesBasisMatrixQInv`, `onesUnitaryMatrixU`, `deflatedLaplacianBlock`, and
   `leverageOp`.

## Main declarations

* `Papers.arxiv_2407_06834.GraphLaplacianKernel`, `Papers.arxiv_2407_06834.etaVec`,
  `Papers.arxiv_2407_06834.laplacianMatrix`, `Papers.arxiv_2407_06834.nonlocalSystemMatrix`
* `Papers.arxiv_2407_06834.hadamard_loewner_bounds`,
  `Papers.arxiv_2407_06834.spectralRadius_laplacian_bounds`,
  `Papers.arxiv_2407_06834.spectralRadius_laplacian_lt_of_not_isBipartite`,
  `Papers.arxiv_2407_06834.condNumber_nonlocalSystemMatrix`
* `Papers.arxiv_2407_06834.onesBasisMatrixQ`, `Papers.arxiv_2407_06834.onesUnitaryMatrixU`,
  `Papers.arxiv_2407_06834.deflatedLaplacianBlock`, `Papers.arxiv_2407_06834.leverageOp`

## Source correspondence

* Section 4.2, Eq. (4.35) (`ex_article.tex:1131–1145`): `GraphLaplacianKernel`,
  `laplacianMatrix`, `nonlocalSystemMatrix`, `laplacianMatrix_posSemidef`,
  `nonlocalSystemMatrix_posDef`, `laplacianMatrix_mulVec_eq_zero_iff`,
  `disconnected_indefinite_kernel_witness`.
* Section 4.2, Theorem 4.2 and Eq. (4.36)
  (`ex_article.tex:1148–1170`): `hadamard_loewner_bounds`, `spectralRadius_laplacian_bounds`,
  `spectralRadius_laplacian_lt_of_not_isBipartite`, `condNumber_nonlocalSystemMatrix`.
* Section 4.2, Eqs. (4.37)–(4.45)
  (`ex_article.tex:1172–1314`): `onesBasisMatrixQ`, `onesUnitaryMatrixU`,
  `deflatedLaplacianBlock`, `onesBasisMatrixQInv_mul_laplacian_mul_Q`, `leverageOp`,
  `leverage_conj_eq`.

## Formalization Notes

* In `ex_article.tex:1136–1140`, the bulleted list writes that the
  entrywise and indefiniteness assumptions on `Γ` (symmetric, entries in `[0, 1]`, zero diagonal,
  and at least one strictly positive off-diagonal entry per row) imply that `L` is the graph
  Laplacian of a connected graph, while the footnote at `ex_article.tex:1140` notes restricting to
  connected components in the disconnected case. For `n = 4` (`K₂ ⊔ K₂`), all entrywise and
  indefiniteness conditions hold on a disconnected graph (`disconnected_indefinite_kernel_witness`),
  so `GraphLaplacianKernel` records `connected` explicitly.
-/

public section

open scoped Matrix ComplexConjugate

namespace Papers.arxiv_2407_06834

/-- Underlying unweighted simple graph of strictly positive entries in a symmetric matrix `M`. -/
def supportSimpleGraph {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hSymm : M.IsSymm) :
    SimpleGraph (Fin (m + 1)) where
  Adj i j := i ≠ j ∧ 0 < M i j
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [← hSymm.apply]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem supportSimpleGraph_adj {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hSymm : M.IsSymm) (i j : Fin (m + 1)) :
    (supportSimpleGraph M hSymm).Adj i j ↔ i ≠ j ∧ 0 < M i j := by
  rfl

/-- Valid discrete nonlocal affinity kernel `Γ ∈ ℝ^{(m+1)×(m+1)}`: symmetric with entries in
`[0, 1]`, zero diagonal, at least one strictly positive off-diagonal entry per row, and connected
weighted support graph. -/
@[ext]
structure GraphLaplacianKernel (m : ℕ) where
  /-- Underlying affinity weight matrix `Γ`. -/
  mat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ
  /-- Symmetry `Γᵀ = Γ`. -/
  symm : mat.IsSymm
  /-- Nonnegativity `0 ≤ Γ i j`. -/
  entry_nonneg : ∀ i j, 0 ≤ mat i j
  /-- Unit upper bound `Γ i j ≤ 1`. -/
  entry_le_one : ∀ i j, mat i j ≤ 1
  /-- Zero diagonal `Γ i i = 0`. -/
  diag_zero : ∀ i, mat i i = 0
  /-- At least one strictly positive off-diagonal weight per row. -/
  row_nonempty : ∀ i, ∃ j, j ≠ i ∧ 0 < mat i j
  /-- Connectedness of the positive-weight support graph. -/
  connected : (supportSimpleGraph mat symm).Connected

namespace GraphLaplacianKernel

variable {m : ℕ} (G : GraphLaplacianKernel m)

/-- Underlying unweighted simple graph of strictly positive weights in `G.mat`. -/
def supportGraph : SimpleGraph (Fin (m + 1)) :=
  supportSimpleGraph G.mat G.symm

@[simp, grind =]
theorem supportGraph_adj (i j : Fin (m + 1)) :
    G.supportGraph.Adj i j ↔ i ≠ j ∧ 0 < G.mat i j := by
  rfl

theorem supportGraph_connected : G.supportGraph.Connected := by
  exact G.connected

/-- Row-sum degree vector `η = Γ 1_n`. -/
def etaVec : Fin (m + 1) → ℝ :=
  G.mat *ᵥ (fun _ ↦ 1)

@[simp, grind =]
theorem etaVec_apply (i : Fin (m + 1)) :
    G.etaVec i = ∑ j : Fin (m + 1), G.mat i j := by
  simp [etaVec, Matrix.mulVec, dotProduct]

theorem etaVec_pos (i : Fin (m + 1)) : 0 < G.etaVec i := by
  rw [etaVec_apply]
  obtain ⟨j, _, hj⟩ := G.row_nonempty i
  exact lt_of_lt_of_le hj (Finset.single_le_sum (fun k _ ↦ G.entry_nonneg i k) (Finset.mem_univ j))

end GraphLaplacianKernel

/-- Row-sum degree vector `η(Γ) = Γ 1_n`. -/
def etaVec {m : ℕ} (Γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Fin (m + 1) → ℝ :=
  Γ *ᵥ (fun _ ↦ 1)

@[simp, grind =]
theorem etaVec_apply {m : ℕ} (Γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (i : Fin (m + 1)) :
    etaVec Γ i = ∑ j : Fin (m + 1), Γ i j := by
  simp [etaVec, Matrix.mulVec, dotProduct]

/-- Graph Laplacian `L = diag(η) - Γ`. -/
def laplacianMatrix {m : ℕ} (Γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.diagonal (etaVec Γ) - Γ

theorem laplacianMatrix_def {m : ℕ} (Γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    laplacianMatrix Γ = Matrix.diagonal (etaVec Γ) - Γ := by
  rfl

@[simp, grind =]
theorem laplacianMatrix_apply {m : ℕ} (Γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (i j : Fin (m + 1)) :
    laplacianMatrix Γ i j = (if i = j then etaVec Γ i else 0) - Γ i j := by
  simp [laplacianMatrix, Matrix.diagonal_apply]

/-- Scaled graph Laplacian `B = μ L`. -/
def scaledLaplacian {m : ℕ} (μ : ℝ) (Γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  μ • laplacianMatrix Γ

theorem scaledLaplacian_def {m : ℕ} (μ : ℝ) (Γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    scaledLaplacian μ Γ = μ • laplacianMatrix Γ := by
  rfl

@[simp, grind =]
theorem scaledLaplacian_apply {m : ℕ} (μ : ℝ) (Γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (i j : Fin (m + 1)) :
    scaledLaplacian μ Γ i j = μ * laplacianMatrix Γ i j := by
  rfl

/-- Regularized nonlocal system matrix `A = λ I + μ L = λ I + B`. -/
def nonlocalSystemMatrix {m : ℕ} (lam μ : ℝ) (Γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  lam • 1 + scaledLaplacian μ Γ

theorem nonlocalSystemMatrix_def {m : ℕ} (lam μ : ℝ)
    (Γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    nonlocalSystemMatrix lam μ Γ = lam • 1 + scaledLaplacian μ Γ := by
  rfl

/-- All-ones vector `1_n : Fin (m + 1) → ℝ`. -/
def onesVec (m : ℕ) : Fin (m + 1) → ℝ := fun _ ↦ 1

@[simp, grind =]
theorem onesVec_apply (m : ℕ) (i : Fin (m + 1)) : onesVec m i = 1 := by rfl

/-- Constant matrix `1_{n,n}` of all ones. -/
def onesMatrix (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun _ _ ↦ 1

@[simp, grind =]
theorem onesMatrix_apply (m : ℕ) (i j : Fin (m + 1)) : onesMatrix m i j = 1 := by rfl

section LaplacianBasics

variable {m : ℕ}

theorem isSymm_laplacianMatrix (G : GraphLaplacianKernel m) : (laplacianMatrix G.mat).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, laplacianMatrix_apply, G.symm.apply]
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, Ne.symm hij]

theorem isHermitian_laplacianMatrix (G : GraphLaplacianKernel m) :
    (laplacianMatrix G.mat).IsHermitian := by
  exact isSymm_laplacianMatrix G

theorem isHermitian_nonlocalSystemMatrix (G : GraphLaplacianKernel m) (lam μ : ℝ) :
    (nonlocalSystemMatrix lam μ G.mat).IsHermitian := by
  rw [nonlocalSystemMatrix_def, scaledLaplacian]
  exact ((Matrix.isHermitian_one (n := Fin (m + 1)) (α := ℝ)).smul (isSelfAdjoint_iff.mpr rfl)).add
    ((isHermitian_laplacianMatrix G).smul (isSelfAdjoint_iff.mpr rfl))

@[simp, grind =]
theorem laplacianMatrix_mulVec_ones (G : GraphLaplacianKernel m) :
    laplacianMatrix G.mat *ᵥ onesVec m = 0 := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  calc ∑ j : Fin (m + 1), laplacianMatrix G.mat i j * onesVec m j
      = ∑ j : Fin (m + 1), laplacianMatrix G.mat i j := by simp
    _ = 0 := by simp [etaVec_apply]

@[simp, grind =]
theorem nonlocalSystemMatrix_mulVec_ones (G : GraphLaplacianKernel m) (lam μ : ℝ) :
    nonlocalSystemMatrix lam μ G.mat *ᵥ onesVec m = lam • onesVec m := by
  rw [nonlocalSystemMatrix_def, scaledLaplacian, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, laplacianMatrix_mulVec_ones G, smul_zero, add_zero]

/-- Quadratic form identity `xᵀ L x = (1 / 2) ∑_{i,j} Γ_{i,j} (x_i - x_j)^2`. -/
theorem dotProduct_laplacianMatrix_mulVec (G : GraphLaplacianKernel m) (x : Fin (m + 1) → ℝ) :
    x ⬝ᵥ (laplacianMatrix G.mat *ᵥ x) =
      (1 / 2 : ℝ) * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * (x i - x j) ^ 2 := by
  have h1 :
      x ⬝ᵥ (laplacianMatrix G.mat *ᵥ x) =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * (x i ^ 2 - x i * x j) := by
    simp only [dotProduct, Matrix.mulVec, laplacianMatrix_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiag : (∑ j : Fin (m + 1), (if i = j then etaVec G.mat i else 0) * x j) =
        G.etaVec i * x i := by
      rw [Finset.sum_eq_single i]
      · simp [GraphLaplacianKernel.etaVec_apply, etaVec_apply]
      · intro j _ hji
        simp [Ne.symm hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hsub :
        ∑ j : Fin (m + 1), ((if i = j then etaVec G.mat i else 0) - G.mat i j) * x j =
          G.etaVec i * x i - ∑ j : Fin (m + 1), G.mat i j * x j := by
      simp only [sub_mul, Finset.sum_sub_distrib, hdiag]
    rw [hsub, G.etaVec_apply, Finset.sum_mul, mul_sub, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h2 :
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * (x i - x j) ^ 2 =
        2 * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * (x i ^ 2 - x i * x j) := by
    have hsplit :
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * (x i - x j) ^ 2 =
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * (x i ^ 2 - x i * x j)) +
            ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * (x j ^ 2 - x j * x i) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hswap :
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * (x j ^ 2 - x j * x i) =
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * (x i ^ 2 - x i * x j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← G.symm.apply i j]
    rw [hsplit, hswap, two_mul]
  rw [h1, h2]
  ring

theorem laplacianMatrix_posSemidef (G : GraphLaplacianKernel m) :
    (laplacianMatrix G.mat).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_laplacianMatrix G, fun x ↦ ?_⟩
  rw [star_trivial, dotProduct_laplacianMatrix_mulVec G]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  exact mul_nonneg (G.entry_nonneg i j) (sq_nonneg _)

theorem nonlocalSystemMatrix_posDef (G : GraphLaplacianKernel m) {lam μ : ℝ}
    (hlam : 0 < lam) (hμ : 0 ≤ μ) :
    (nonlocalSystemMatrix lam μ G.mat).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_nonlocalSystemMatrix G lam μ, fun x hx ↦ ?_⟩
  rw [star_trivial, nonlocalSystemMatrix_def, scaledLaplacian, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hxx : 0 < x ⬝ᵥ x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hle : x i * x i ≤ ∑ k : Fin (m + 1), x k * x k :=
      Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (x k)) (Finset.mem_univ i)
    exact lt_of_lt_of_le (mul_self_pos.mpr hi) hle
  have hL : 0 ≤ x ⬝ᵥ (laplacianMatrix G.mat *ᵥ x) := by
    simpa [star_trivial] using (laplacianMatrix_posSemidef G).dotProduct_mulVec_nonneg x
  exact add_pos_of_pos_of_nonneg (mul_pos hlam hxx) (mul_nonneg hμ hL)

/-- Because `G.supportGraph` is connected, `L x = 0` holds iff `x` is a constant multiple of
`onesVec m`. -/
theorem laplacianMatrix_mulVec_eq_zero_iff (G : GraphLaplacianKernel m) (x : Fin (m + 1) → ℝ) :
    laplacianMatrix G.mat *ᵥ x = 0 ↔ ∃ c : ℝ, x = c • onesVec m := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hq : x ⬝ᵥ (laplacianMatrix G.mat *ᵥ x) = 0 := by simp [hx]
    rw [dotProduct_laplacianMatrix_mulVec G] at hq
    have hsum :
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * (x i - x j) ^ 2 = 0 := by
      linarith
    have hterm : ∀ i j : Fin (m + 1), G.mat i j * (x i - x j) ^ 2 = 0 := by
      intro i j
      have hi :
          ∑ k : Fin (m + 1), G.mat i k * (x i - x k) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
          Finset.sum_nonneg fun b _ ↦ mul_nonneg (G.entry_nonneg a b) (sq_nonneg _)).mp
          hsum i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
        mul_nonneg (G.entry_nonneg i b) (sq_nonneg _)).mp hi j (Finset.mem_univ j)
    have hadj : ∀ i j : Fin (m + 1), G.supportGraph.Adj i j → x i = x j := by
      intro i j hij
      have h0 := hterm i j
      have hpos : 0 < G.mat i j := hij.2
      have hsq : (x i - x j) ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hpos.ne'
      linarith [sq_eq_zero_iff.mp hsq]
    have hreach : ∀ i j : Fin (m + 1), G.supportGraph.Reachable i j → x i = x j := by
      rintro i j ⟨w⟩
      induction w with
      | nil => rfl
      | cons h _ ih => exact (hadj _ _ h).trans ih
    refine ⟨x 0, funext fun i ↦ ?_⟩
    simp only [Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one]
    exact hreach i 0 (G.supportGraph_connected i 0)
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, laplacianMatrix_mulVec_ones G, smul_zero]

/-- On a connected `GraphLaplacianKernel`, the smallest eigenvalue of `L` is `0` and has
multiplicity `1` (the `λ`-eigenspace of `A` is spanned by `onesVec m`). -/
theorem nonlocalSystemMatrix_mulVec_eq_smul_iff (G : GraphLaplacianKernel m) {lam μ : ℝ}
    (hμ : 0 < μ) (x : Fin (m + 1) → ℝ) :
    nonlocalSystemMatrix lam μ G.mat *ᵥ x = lam • x ↔ ∃ c : ℝ, x = c • onesVec m := by
  have hiff : nonlocalSystemMatrix lam μ G.mat *ᵥ x = lam • x ↔
      laplacianMatrix G.mat *ᵥ x = 0 := by
    rw [nonlocalSystemMatrix_def, scaledLaplacian, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, add_eq_left, smul_eq_zero]
    exact or_iff_right hμ.ne'
  exact hiff.trans (laplacianMatrix_mulVec_eq_zero_iff G x)

/-- `M`-matrix sign pattern and diagonal dominance for `L = diag(η) - Γ`: positive diagonal,
nonpositive off-diagonal entries, and exact row diagonal dominance `∑_{j ≠ i} |L_{ij}| = L_{ii}`.
-/
theorem laplacianMatrix_entry_sign_and_diagDom (G : GraphLaplacianKernel m) (i : Fin (m + 1)) :
    0 < laplacianMatrix G.mat i i ∧
      (∀ j : Fin (m + 1), i ≠ j → laplacianMatrix G.mat i j ≤ 0) ∧
      ∑ j ∈ Finset.univ.erase i, |laplacianMatrix G.mat i j| = laplacianMatrix G.mat i i := by
  have hdiag : laplacianMatrix G.mat i i = G.etaVec i := by
    simp [laplacianMatrix_apply, G.diag_zero i, GraphLaplacianKernel.etaVec_apply, etaVec_apply]
  refine ⟨hdiag.symm ▸ G.etaVec_pos i, ?_, ?_⟩
  · intro j hij
    simp [laplacianMatrix_apply, hij, G.entry_nonneg i j]
  · have hsum : ∑ j ∈ Finset.univ.erase i, |laplacianMatrix G.mat i j| =
        ∑ j ∈ Finset.univ.erase i, G.mat i j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [laplacianMatrix_apply, hij, abs_of_nonneg (G.entry_nonneg i j)]
    rw [hsum, hdiag, G.etaVec_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      G.diag_zero i, zero_add]

/-- Strict diagonal dominance and `M`-matrix sign pattern for `A = λ I + μ L` when `λ > 0`
and `μ ≥ 0`. -/
theorem nonlocalSystemMatrix_entry_sign_and_strictDiagDom (G : GraphLaplacianKernel m)
    {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ) (i : Fin (m + 1)) :
    0 < nonlocalSystemMatrix lam μ G.mat i i ∧
      (∀ j : Fin (m + 1), i ≠ j → nonlocalSystemMatrix lam μ G.mat i j ≤ 0) ∧
      ∑ j ∈ Finset.univ.erase i, |nonlocalSystemMatrix lam μ G.mat i j| <
        nonlocalSystemMatrix lam μ G.mat i i := by
  obtain ⟨hL_pos, hL_off, hL_dom⟩ := laplacianMatrix_entry_sign_and_diagDom G i
  have hdiag : nonlocalSystemMatrix lam μ G.mat i i = lam + μ * laplacianMatrix G.mat i i := by
    simp [nonlocalSystemMatrix_def, scaledLaplacian_apply]
  refine ⟨hdiag.symm ▸ add_pos_of_pos_of_nonneg hlam (mul_nonneg hμ hL_pos.le), ?_, ?_⟩
  · intro j hij
    simp only [nonlocalSystemMatrix_def, scaledLaplacian_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hij, smul_eq_mul, mul_zero, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos hμ (hL_off j hij)
  · have hsum : ∑ j ∈ Finset.univ.erase i, |nonlocalSystemMatrix lam μ G.mat i j| =
        μ * ∑ j ∈ Finset.univ.erase i, |laplacianMatrix G.mat i j| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp only [nonlocalSystemMatrix_def, scaledLaplacian_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero, zero_add,
        abs_mul, abs_of_nonneg hμ]
    rw [hsum, hL_dom, hdiag]
    linarith

/-- Concrete `4 × 4` weight matrix `Γ` (adjacency matrix of `K₂ ⊔ K₂`) satisfying symmetry,
entries in `[0, 1]`, zero diagonal, at least one positive off-diagonal entry per row, and
indefiniteness (`uᵀ Γ u > 0` and `vᵀ Γ v < 0`), whose support graph is nevertheless disconnected
and whose Laplacian kernel has dimension greater than `1`. -/
theorem disconnected_indefinite_kernel_witness :
    let Γ : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of fun i j ↦ if i.1 / 2 = j.1 / 2 ∧ i ≠ j then 1 else 0
    ∃ hSymm : Γ.IsSymm,
      (∀ i j, 0 ≤ Γ i j ∧ Γ i j ≤ 1) ∧
      (∀ i, Γ i i = 0) ∧
      (∀ i, ∃ j, j ≠ i ∧ 0 < Γ i j) ∧
      (∃ u : Fin 4 → ℝ, 0 < u ⬝ᵥ (Γ *ᵥ u)) ∧
      (∃ v : Fin 4 → ℝ, v ⬝ᵥ (Γ *ᵥ v) < 0) ∧
      ¬ (supportSimpleGraph Γ hSymm).Connected ∧
      (∃ x : Fin 4 → ℝ, laplacianMatrix Γ *ᵥ x = 0 ∧ ¬ ∃ c : ℝ, x = c • onesVec 3) := by
  intro Γ
  have hSymm : Γ.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Γ]
  refine ⟨hSymm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    by_cases h : i.1 / 2 = j.1 / 2 ∧ i ≠ j <;> simp [Γ, h]
  · intro i
    simp [Γ]
  · intro i
    fin_cases i
    · exact ⟨1, by decide, by simp [Γ]⟩
    · exact ⟨0, by decide, by simp [Γ]⟩
    · exact ⟨3, by decide, by simp [Γ]⟩
    · exact ⟨2, by decide, by simp [Γ]⟩
  · refine ⟨![1, 1, 0, 0], ?_⟩
    simp [Γ, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · refine ⟨![1, -1, 0, 0], ?_⟩
    simp [Γ, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · intro hconn
    have hreach : (supportSimpleGraph Γ hSymm).Reachable 0 2 := hconn 0 2
    have hpres : ∀ i j : Fin 4, (supportSimpleGraph Γ hSymm).Reachable i j → i.1 / 2 = j.1 / 2 := by
      rintro i j ⟨w⟩
      induction w with
      | nil => rfl
      | @cons a b c hadj _ ih =>
        have hpos : 0 < Γ a b := ((supportSimpleGraph_adj Γ hSymm a b).mp hadj).2
        by_cases hdiv : a.1 / 2 = b.1 / 2
        · exact hdiv.trans ih
        · simp [Γ, hdiv] at hpos
    have h02 := hpres 0 2 hreach
    norm_num at h02
  · refine ⟨![1, 1, 0, 0], ?_, ?_⟩
    · have heta : ∀ i : Fin 4, etaVec Γ i = 1 := fun i ↦ by
        rw [etaVec_apply, Fin.sum_univ_four]
        fin_cases i <;> norm_num [Γ]
      ext i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      fin_cases i <;> norm_num [laplacianMatrix_apply, -etaVec_apply, heta, Γ]
    · rintro ⟨c, hc⟩
      have h0 := congr_fun hc 0
      have h2 := congr_fun hc 2
      simp [onesVec_apply] at h0 h2
      linarith

end LaplacianBasics

section SpectralOrderHelpers

/-- Canonical `Fin (Fintype.card (Fin (m + 1)))` index from `Fin (m + 1)`. -/
private def finToCard {m : ℕ} (i : Fin (m + 1)) : Fin (Fintype.card (Fin (m + 1))) :=
  finCongr (Fintype.card_fin (m + 1)).symm i

/-- Largest eigenvalue `max Σ(A)` of a real Hermitian matrix on `Fin (m + 1)`. -/
noncomputable def maxEig {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : A.IsHermitian) : ℝ :=
  hA.eigenvalues₀ 0

theorem maxEig_def {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : A.IsHermitian) :
    maxEig hA = hA.eigenvalues₀ 0 := by
  rfl

/-- Smallest eigenvalue `min Σ(A)` of a real Hermitian matrix on `Fin (m + 1)`. -/
noncomputable def minEig {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : A.IsHermitian) : ℝ :=
  hA.eigenvalues₀ (finToCard (Fin.last m))

theorem minEig_def {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : A.IsHermitian) :
    minEig hA = hA.eigenvalues₀ (finCongr (Fintype.card_fin (m + 1)).symm (Fin.last m)) := by
  rfl

/-- Spectral radius `ρ(A) = max_i |λ_i(A)|` of a real Hermitian matrix on `Fin (m + 1)`. -/
noncomputable def spectralRadiusHerm {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : A.IsHermitian) : ℝ :=
  max |minEig hA| |maxEig hA|

theorem eigenvalues₀_le_maxEig {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : A.IsHermitian) (i : Fin (Fintype.card (Fin (m + 1)))) :
    hA.eigenvalues₀ i ≤ maxEig hA := by
  exact hA.eigenvalues₀_antitone (Fin.zero_le i)

theorem minEig_le_eigenvalues₀ {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : A.IsHermitian) (i : Fin (Fintype.card (Fin (m + 1)))) :
    minEig hA ≤ hA.eigenvalues₀ i := by
  refine hA.eigenvalues₀_antitone ?_
  change i.1 ≤ (finToCard (Fin.last m)).1
  have hi : i.1 < Fintype.card (Fin (m + 1)) := i.2
  have hcard : Fintype.card (Fin (m + 1)) = m + 1 := Fintype.card_fin (m + 1)
  have hlast : (finToCard (Fin.last m)).1 = m := rfl
  rw [hlast]
  omega

/-- Every Rayleigh quotient of a real symmetric matrix lies between `minEig` and `maxEig`. -/
theorem minEig_mul_le_dotProduct_mulVec_le_maxEig {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A.IsHermitian) (x : Fin (m + 1) → ℝ) :
    minEig hA * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) ∧ x ⬝ᵥ (A *ᵥ x) ≤ maxEig hA * (x ⬝ᵥ x) := by
  let b := hA.eigenvectorBasis
  let xE : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 x
  have hnorm : x ⬝ᵥ x = ∑ i : Fin (m + 1), (b.repr xE i) ^ 2 := by
    have h1 : x ⬝ᵥ x = ‖xE‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [xE, dotProduct, sq]
    have h2 : ‖xE‖ ^ 2 = ‖b.repr xE‖ ^ 2 := by rw [b.repr.norm_map xE]
    rw [h1, h2, PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]
  have hspec :
      x ⬝ᵥ (A *ᵥ x) = ∑ i : Fin (m + 1), hA.eigenvalues i * (b.repr xE i) ^ 2 := by
    have hlin : x ⬝ᵥ (A *ᵥ x) = @inner ℝ _ _ xE (Matrix.toEuclideanLin A xE) := by
      rw [PiLp.inner_apply, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change x i * (A *ᵥ x) i = inner ℝ (xE i) ((WithLp.toLp 2 (A *ᵥ x)) i)
      simp [xE, inner, mul_comm]
    have hsum : xE = ∑ i : Fin (m + 1), (b.repr xE i) • b i :=
      (b.sum_repr xE).symm
    have hmap : Matrix.toEuclideanLin A xE =
        ∑ i : Fin (m + 1), (b.repr xE i * hA.eigenvalues i) • b i := by
      nth_rw 1 [hsum]
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heig : (Matrix.toEuclideanLin A) (b i) = hA.eigenvalues i • b i :=
        congrArg (WithLp.toLp 2) (hA.mulVec_eigenvectorBasis i)
      rw [heig, smul_smul, mul_comm]
    rw [hlin, hmap]
    nth_rw 1 [hsum]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      b.inner_eq_ite]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [sq]; ring
    · intro j _ hji
      simp [hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have heig_bounds : ∀ i : Fin (m + 1),
      minEig hA ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ maxEig hA := by
    intro i
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1))))
    have heq : hA.eigenvalues i = hA.eigenvalues₀ (e.symm i) := by
      rw [← hA.eigenvalues_apply_equivOfCardEq (e.symm i), Equiv.apply_symm_apply]
    rw [heq]
    exact ⟨minEig_le_eigenvalues₀ hA _, eigenvalues₀_le_maxEig hA _⟩
  rw [hnorm, hspec, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun i _ ↦ ?_, Finset.sum_le_sum fun i _ ↦ ?_⟩
  · exact mul_le_mul_of_nonneg_right (heig_bounds i).1 (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (heig_bounds i).2 (sq_nonneg _)

theorem maxEig_smul_sub_posSemidef {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A.IsHermitian) :
    (maxEig hA • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) - A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨((Matrix.isHermitian_one (n := Fin (m + 1)) (α := ℝ)).smul
    (isSelfAdjoint_iff.mpr rfl)).sub hA, fun x ↦ ?_⟩
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg]
  exact (minEig_mul_le_dotProduct_mulVec_le_maxEig hA x).2

theorem sub_minEig_smul_posSemidef {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A.IsHermitian) :
    (A - minEig hA • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hA.sub ((Matrix.isHermitian_one (n := Fin (m + 1)) (α := ℝ)).smul
    (isSelfAdjoint_iff.mpr rfl)), fun x ↦ ?_⟩
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg]
  exact (minEig_mul_le_dotProduct_mulVec_le_maxEig hA x).1

/-- Hadamard–Reams–Schur spectral product bounds: for real symmetric matrices `C, D` with `C ≽ 0`,
`min Σ(D) * diag(C) ≼ C ⊙ D ≼ max Σ(D) * diag(C)`. -/
theorem hadamard_loewner_bounds {m : ℕ} {C D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hC : C.PosSemidef) (hD : D.IsHermitian) :
    (C ⊙ D - minEig hD • Matrix.diagonal (Matrix.diag C)).PosSemidef ∧
      (maxEig hD • Matrix.diagonal (Matrix.diag C) - C ⊙ D).PosSemidef := by
  have h1 :
      C ⊙ D - minEig hD • Matrix.diagonal (Matrix.diag C) =
        C ⊙ (D - minEig hD • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_sub, mul_comm]
    · simp [hij]
  have h2 :
      maxEig hD • Matrix.diagonal (Matrix.diag C) - C ⊙ D =
        C ⊙ (maxEig hD • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) - D) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_sub, mul_comm]
    · simp [hij]
  rw [h1, h2]
  exact ⟨hC.hadamard (sub_minEig_smul_posSemidef hD),
    hC.hadamard (maxEig_smul_sub_posSemidef hD)⟩

theorem spectralRadiusHerm_eq_maxEig_of_posSemidef {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A.PosSemidef) :
    spectralRadiusHerm hA.isHermitian = maxEig hA.isHermitian := by
  rw [spectralRadiusHerm]
  have hmin : 0 ≤ minEig hA.isHermitian := hA.eigenvalues₀_nonneg (finToCard (Fin.last m))
  have hmax : minEig hA.isHermitian ≤ maxEig hA.isHermitian :=
    minEig_le_eigenvalues₀ hA.isHermitian 0
  rw [abs_of_nonneg hmin, abs_of_nonneg (le_trans hmin hmax)]
  exact max_eq_right hmax

theorem maxEig_nonneg_of_posSemidef {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A.PosSemidef) :
    0 ≤ maxEig hA.isHermitian := by
  exact hA.eigenvalues₀_nonneg 0

end SpectralOrderHelpers

section SpectralRadiusBounds

variable {m : ℕ}

/-- Maximum entry of a vector `x : Fin (m + 1) → ℝ`. -/
def vecMax (x : Fin (m + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty x

theorem vecMax_def (x : Fin (m + 1) → ℝ) :
    vecMax x = Finset.univ.sup' Finset.univ_nonempty x := by
  rfl

/-- Minimum entry of a vector `x : Fin (m + 1) → ℝ`. -/
def vecMin (x : Fin (m + 1) → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty x

theorem vecMin_def (x : Fin (m + 1) → ℝ) :
    vecMin x = Finset.univ.inf' Finset.univ_nonempty x := by
  rfl

theorem le_vecMax (x : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : x i ≤ vecMax x := by
  exact Finset.le_sup' x (Finset.mem_univ i)

theorem vecMin_le (x : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : vecMin x ≤ x i := by
  exact Finset.inf'_le x (Finset.mem_univ i)

theorem exists_eq_vecMax (x : Fin (m + 1) → ℝ) : ∃ i, x i = vecMax x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  exact ⟨i, hi.symm⟩

theorem exists_eq_vecMin (x : Fin (m + 1) → ℝ) : ∃ i, x i = vecMin x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
  exact ⟨i, hi.symm⟩

private lemma mulVec_eigenvector_of_isHermitian {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A.IsHermitian)
    (i : Fin (Fintype.card (Fin (m + 1)))) :
    let j := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1)))) i
    let v := hA.eigenvectorBasis j
    A *ᵥ WithLp.ofLp v = hA.eigenvalues₀ i • WithLp.ofLp v ∧
      (WithLp.ofLp v) ⬝ᵥ (WithLp.ofLp v) = 1 := by
  intro j v
  have hv := hA.mulVec_eigenvectorBasis j
  rw [hA.eigenvalues_apply_equivOfCardEq i] at hv
  refine ⟨hv, ?_⟩
  have h1 : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 j
  have h2 : (WithLp.ofLp v) ⬝ᵥ (WithLp.ofLp v) = ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [dotProduct, sq]
  rw [h2, h1, one_pow]

/-- Spectral radius bounds on a graph Laplacian `L = diag(η) - Γ`:
`max η ≤ ρ(L) ≤ 2 max η`. -/
theorem spectralRadius_laplacian_bounds (G : GraphLaplacianKernel m) :
    vecMax G.etaVec ≤ spectralRadiusHerm (isHermitian_laplacianMatrix G) ∧
      spectralRadiusHerm (isHermitian_laplacianMatrix G) ≤ 2 * vecMax G.etaVec := by
  have hL_psd := laplacianMatrix_posSemidef G
  rw [spectralRadiusHerm_eq_maxEig_of_posSemidef hL_psd]
  refine ⟨?_, ?_⟩
  · obtain ⟨i₀, hi₀⟩ := exists_eq_vecMax G.etaVec
    have hdiag_psd :=
      (hadamard_loewner_bounds (Matrix.PosSemidef.one (n := Fin (m + 1)) (R := ℝ))
        (isHermitian_laplacianMatrix G)).2
    have hquad := hdiag_psd.dotProduct_mulVec_nonneg (Pi.single i₀ (1 : ℝ))
    have hone :
        (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ⊙ laplacianMatrix G.mat =
          Matrix.diagonal G.etaVec := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [G.diag_zero i, GraphLaplacianKernel.etaVec_apply, etaVec_apply]
      · simp [hij]
    have hdiag1 : Matrix.diag (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) = fun _ ↦ 1 := by
      ext i; simp
    rw [hone, hdiag1, Matrix.diagonal_one, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hquad
    have hlhs : (Pi.single i₀ (1 : ℝ)) ⬝ᵥ (Matrix.diagonal G.etaVec *ᵥ Pi.single i₀ (1 : ℝ)) =
        G.etaVec i₀ := by
      simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
    have hrhs : (Pi.single i₀ (1 : ℝ)) ⬝ᵥ Pi.single i₀ (1 : ℝ) = 1 := by
      simp [dotProduct, Pi.single_apply]
    rw [hlhs, hrhs, mul_one, hi₀] at hquad
    exact hquad
  · have hsub :
        ((2 * vecMax G.etaVec) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) -
          laplacianMatrix G.mat).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      have hherm :
          ((2 * vecMax G.etaVec) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) -
            laplacianMatrix G.mat).IsHermitian :=
        ((Matrix.isHermitian_one (n := Fin (m + 1)) (α := ℝ)).smul
          (isSelfAdjoint_iff.mpr rfl)).sub (isHermitian_laplacianMatrix G)
      refine ⟨hherm, fun x ↦ ?_⟩
      rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, sub_nonneg, dotProduct_laplacianMatrix_mulVec G]
      have hsq : ∀ i j : Fin (m + 1), (x i - x j) ^ 2 ≤ 2 * (x i ^ 2 + x j ^ 2) := fun i j ↦ by
        nlinarith [sq_nonneg (x i + x j)]
      calc
        (1 / 2 : ℝ) * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * (x i - x j) ^ 2
            ≤ (1 / 2 : ℝ) * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
                G.mat i j * (2 * (x i ^ 2 + x j ^ 2)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
                Finset.sum_le_sum fun j _ ↦
                  mul_le_mul_of_nonneg_left (hsq i j) (G.entry_nonneg i j)) (by positivity)
        _ = (∑ i : Fin (m + 1), G.etaVec i * x i ^ 2) +
              ∑ j : Fin (m + 1), G.etaVec j * x j ^ 2 := by
              have hA :
                  ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * x i ^ 2 =
                    ∑ i : Fin (m + 1), G.etaVec i * x i ^ 2 := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [← Finset.sum_mul, G.etaVec_apply]
              have hB :
                  ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * x j ^ 2 =
                    ∑ j : Fin (m + 1), G.etaVec j * x j ^ 2 := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                have hcol : ∑ i : Fin (m + 1), G.mat i j = G.etaVec j := by
                  rw [G.etaVec_apply]
                  refine Finset.sum_congr rfl fun i _ ↦ G.symm.apply j i
                rw [← Finset.sum_mul, hcol]
              have hsplit :
                  (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * (2 * (x i ^ 2 + x j ^ 2))) =
                    2 * ((∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * x i ^ 2) +
                      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * x j ^ 2) := by
                have hinner : ∀ i : Fin (m + 1),
                    (∑ j : Fin (m + 1), G.mat i j * (2 * (x i ^ 2 + x j ^ 2))) =
                      2 * (∑ j : Fin (m + 1), G.mat i j * x i ^ 2) +
                        2 * (∑ j : Fin (m + 1), G.mat i j * x j ^ 2) := fun i ↦ by
                  calc
                    ∑ j : Fin (m + 1), G.mat i j * (2 * (x i ^ 2 + x j ^ 2))
                        = ∑ j : Fin (m + 1), (2 * (G.mat i j * x i ^ 2) +
                            2 * (G.mat i j * x j ^ 2)) :=
                          Finset.sum_congr rfl fun j _ ↦ by ring
                    _ = (∑ j : Fin (m + 1), 2 * (G.mat i j * x i ^ 2)) +
                          ∑ j : Fin (m + 1), 2 * (G.mat i j * x j ^ 2) :=
                          Finset.sum_add_distrib
                    _ = 2 * (∑ j : Fin (m + 1), G.mat i j * x i ^ 2) +
                          2 * (∑ j : Fin (m + 1), G.mat i j * x j ^ 2) := by
                          rw [← Finset.mul_sum, ← Finset.mul_sum]
                calc
                  ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * (2 * (x i ^ 2 + x j ^ 2))
                      = ∑ i : Fin (m + 1), (2 * (∑ j : Fin (m + 1), G.mat i j * x i ^ 2) +
                          2 * (∑ j : Fin (m + 1), G.mat i j * x j ^ 2)) :=
                        Finset.sum_congr rfl fun i _ ↦ hinner i
                  _ = (∑ i : Fin (m + 1), 2 * (∑ j : Fin (m + 1), G.mat i j * x i ^ 2)) +
                        ∑ i : Fin (m + 1), 2 * (∑ j : Fin (m + 1), G.mat i j * x j ^ 2) :=
                        Finset.sum_add_distrib
                  _ = 2 * ((∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * x i ^ 2) +
                        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * x j ^ 2) := by
                        rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
              rw [hsplit, hA, hB]
              ring
        _ ≤ (∑ i : Fin (m + 1), vecMax G.etaVec * x i ^ 2) +
              ∑ j : Fin (m + 1), vecMax G.etaVec * x j ^ 2 := by
              refine add_le_add
                (Finset.sum_le_sum fun i _ ↦
                  mul_le_mul_of_nonneg_right (le_vecMax G.etaVec i) (sq_nonneg _))
                (Finset.sum_le_sum fun j _ ↦
                  mul_le_mul_of_nonneg_right (le_vecMax G.etaVec j) (sq_nonneg _))
        _ = 2 * vecMax G.etaVec * (x ⬝ᵥ x) := by
              simp only [← Finset.mul_sum, dotProduct, sq]
              ring
    obtain ⟨heigTop_mv, hvTop_norm⟩ :=
      mulVec_eigenvector_of_isHermitian (isHermitian_laplacianMatrix G) 0
    let j0 := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1)))) 0
    let vTop := (isHermitian_laplacianMatrix G).eigenvectorBasis j0
    have htop := hsub.dotProduct_mulVec_nonneg (WithLp.ofLp vTop)
    have heig0 : (isHermitian_laplacianMatrix G).eigenvalues₀ 0 =
        maxEig (isHermitian_laplacianMatrix G) := rfl
    rw [heig0] at heigTop_mv
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heigTop_mv,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, hvTop_norm, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one, sub_nonneg] at htop
    exact htop

/-- Strict non-bipartite spectral-radius upper bound: if `G.supportGraph` is not bipartite
(`¬ G.supportGraph.Colorable 2`), then `ρ(L) < 2 * max η`. -/
theorem spectralRadius_laplacian_lt_of_not_isBipartite (G : GraphLaplacianKernel m)
    (hnb : ¬ G.supportGraph.Colorable 2) :
    spectralRadiusHerm (isHermitian_laplacianMatrix G) < 2 * vecMax G.etaVec := by
  have hle := (spectralRadius_laplacian_bounds G).2
  refine lt_of_le_of_ne hle fun heq ↦ hnb ?_
  rw [spectralRadiusHerm_eq_maxEig_of_posSemidef (laplacianMatrix_posSemidef G)] at heq
  obtain ⟨heigTop_mv, hvTop_norm⟩ :=
    mulVec_eigenvector_of_isHermitian (isHermitian_laplacianMatrix G) 0
  let j0 := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1)))) 0
  let vTop := (isHermitian_laplacianMatrix G).eigenvectorBasis j0
  let x : Fin (m + 1) → ℝ := WithLp.ofLp vTop
  have hx_ne : x ≠ 0 := by
    intro h0
    have hdot0 : x ⬝ᵥ x = 0 := by simp [h0]
    rw [hvTop_norm] at hdot0
    norm_num at hdot0
  have heig0 : (isHermitian_laplacianMatrix G).eigenvalues₀ 0 =
      maxEig (isHermitian_laplacianMatrix G) := rfl
  have hLx : laplacianMatrix G.mat *ᵥ x = (2 * vecMax G.etaVec) • x := by
    rw [heig0, heq] at heigTop_mv
    exact heigTop_mv
  have hquad :
      x ⬝ᵥ (laplacianMatrix G.mat *ᵥ x) = 2 * vecMax G.etaVec * (x ⬝ᵥ x) := by
    rw [hLx, dotProduct_smul, smul_eq_mul]
  have hsum_sq :
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * (x i + x j) ^ 2 +
        4 * ∑ i : Fin (m + 1), (vecMax G.etaVec - G.etaVec i) * x i ^ 2 = 0 := by
    have hexpand :
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * (x i + x j) ^ 2 =
          2 * ∑ i : Fin (m + 1), G.etaVec i * x i ^ 2 +
            2 * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * (x i * x j) := by
      have h1 :
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * (x i + x j) ^ 2 =
            (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * x i ^ 2) +
              (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * x j ^ 2) +
                2 * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * (x i * x j) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hA : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * x i ^ 2 =
          ∑ i : Fin (m + 1), G.etaVec i * x i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, G.etaVec_apply]
      have hB : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * x j ^ 2 =
          ∑ j : Fin (m + 1), G.etaVec j * x j ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcol : ∑ i : Fin (m + 1), G.mat i j = G.etaVec j := by
          rw [G.etaVec_apply]
          exact Finset.sum_congr rfl fun i _ ↦ G.symm.apply j i
        rw [← Finset.sum_mul, hcol]
      rw [h1, hA, hB]
      ring
    have hquad2 :
        x ⬝ᵥ (laplacianMatrix G.mat *ᵥ x) =
          (∑ i : Fin (m + 1), G.etaVec i * x i ^ 2) -
            ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * (x i * x j) := by
      rw [dotProduct_laplacianMatrix_mulVec G]
      have hsplit :
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * (x i - x j) ^ 2 =
            (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * x i ^ 2) +
              (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * x j ^ 2) -
                2 * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * (x i * x j) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hA : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * x i ^ 2 =
          ∑ i : Fin (m + 1), G.etaVec i * x i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, G.etaVec_apply]
      have hB : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * x j ^ 2 =
          ∑ j : Fin (m + 1), G.etaVec j * x j ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcol : ∑ i : Fin (m + 1), G.mat i j = G.etaVec j := by
          rw [G.etaVec_apply]
          exact Finset.sum_congr rfl fun i _ ↦ G.symm.apply j i
        rw [← Finset.sum_mul, hcol]
      rw [hsplit, hA, hB]
      ring
    have hdot_sq : x ⬝ᵥ x = ∑ i : Fin (m + 1), x i ^ 2 := by
      simp [dotProduct, sq]
    have hdiff : ∑ i : Fin (m + 1), (vecMax G.etaVec - G.etaVec i) * x i ^ 2 =
        vecMax G.etaVec * (∑ i : Fin (m + 1), x i ^ 2) -
          ∑ i : Fin (m + 1), G.etaVec i * x i ^ 2 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * (x i + x j) ^ 2 +
        4 * ∑ i : Fin (m + 1), (vecMax G.etaVec - G.etaVec i) * x i ^ 2 = 0
    have hAB : (∑ j : Fin (m + 1), G.etaVec j * x j ^ 2) =
        ∑ i : Fin (m + 1), G.etaVec i * x i ^ 2 := rfl
    have hquad' :
        x ⬝ᵥ (laplacianMatrix G.mat *ᵥ x) = 2 * vecMax G.etaVec * ∑ i : Fin (m + 1), x i ^ 2 := by
      rw [hquad, hdot_sq]
    linarith [hexpand, hquad2, hquad', hdiff]
  have hsum1_nonneg : 0 ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * (x i + x j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (G.entry_nonneg i j) (sq_nonneg _)
  have hsum2_nonneg : 0 ≤ 4 * ∑ i : Fin (m + 1), (vecMax G.etaVec - G.etaVec i) * x i ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (sub_nonneg.mpr (le_vecMax G.etaVec i)) (sq_nonneg _))
  have hsum1_zero : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * (x i + x j) ^ 2 = 0 := by
    linarith
  have hadj_neg : ∀ i j : Fin (m + 1), G.supportGraph.Adj i j → x i = -x j := by
    intro i j hij
    have hi : ∑ k : Fin (m + 1), G.mat i k * (x i + x k) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ mul_nonneg (G.entry_nonneg a b) (sq_nonneg _)).mp
        hsum1_zero i (Finset.mem_univ i)
    have h0 : G.mat i j * (x i + x j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
        mul_nonneg (G.entry_nonneg i b) (sq_nonneg _)).mp hi j (Finset.mem_univ j)
    have hsq : (x i + x j) ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hij.2.ne'
    linarith [sq_eq_zero_iff.mp hsq]
  have hx_nonzero_all : ∀ i : Fin (m + 1), x i ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx_ne
    have hreach_ne : ∀ i j : Fin (m + 1), G.supportGraph.Reachable i j → (x i ≠ 0 ↔ x j ≠ 0) := by
      rintro i j ⟨w⟩
      induction w with
      | nil => exact Iff.rfl
      | cons h _ ih =>
        rw [hadj_neg _ _ h, neg_ne_zero]
        exact ih
    intro i
    exact (hreach_ne i i₀ (G.supportGraph_connected i i₀)).mpr hi₀
  refine ⟨SimpleGraph.Coloring.mk (fun i ↦ if 0 < x i then (0 : Fin 2) else 1) fun {i j} hij ↦ ?_⟩
  have hne := hx_nonzero_all i
  have hneg := hadj_neg i j hij
  rcases lt_or_gt_of_ne hne with hi_neg | hi_pos
  · have hj_pos : 0 < x j := by linarith
    simp [hi_neg.not_gt, hj_pos]
  · have hj_neg : x j < 0 := by linarith
    simp [hi_pos, hj_neg.not_gt]

/-- A complete graph with `n ≥ 3` (`m ≥ 2`) and strictly positive off-diagonal weights is not
bipartite. -/
theorem not_isBipartite_of_complete (G : GraphLaplacianKernel m) (hm : 2 ≤ m)
    (hcomp : ∀ i j, i ≠ j → 0 < G.mat i j) :
    ¬ G.supportGraph.Colorable 2 := by
  rintro ⟨c⟩
  let i0 : Fin (m + 1) := ⟨0, by omega⟩
  let i1 : Fin (m + 1) := ⟨1, by omega⟩
  let i2 : Fin (m + 1) := ⟨2, by omega⟩
  have h01 : c i0 ≠ c i1 := c.valid ⟨by simp [i0, i1], hcomp i0 i1 (by simp [i0, i1])⟩
  have h02 : c i0 ≠ c i2 := c.valid ⟨by simp [i0, i2], hcomp i0 i2 (by simp [i0, i2])⟩
  have h12 : c i1 ≠ c i2 := c.valid ⟨by simp [i1, i2], hcomp i1 i2 (by simp [i1, i2])⟩
  have h01' : (c i0).1 ≠ (c i1).1 := fun h ↦ h01 (Fin.ext h)
  have h02' : (c i0).1 ≠ (c i2).1 := fun h ↦ h02 (Fin.ext h)
  have h12' : (c i1).1 ≠ (c i2).1 := fun h ↦ h12 (Fin.ext h)
  omega

/-- Condition number `κ(A) = maxEig(A) / minEig(A)` of a real Hermitian matrix. -/
noncomputable def condNumberHerm {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : A.IsHermitian) : ℝ :=
  maxEig hA / minEig hA

/-- Definitional unfolding lemma for `condNumberHerm`. -/
theorem condNumberHerm_def {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : A.IsHermitian) :
    condNumberHerm hA = maxEig hA / minEig hA := by
  rfl

theorem minEig_nonlocalSystemMatrix (G : GraphLaplacianKernel m) {lam μ : ℝ}
    (hμ : 0 ≤ μ) :
    minEig (isHermitian_nonlocalSystemMatrix G lam μ) = lam := by
  have hA := isHermitian_nonlocalSystemMatrix G lam μ
  refine le_antisymm ?_ ?_
  · have hq := (minEig_mul_le_dotProduct_mulVec_le_maxEig hA (onesVec m)).1
    rw [nonlocalSystemMatrix_mulVec_ones G, dotProduct_smul, smul_eq_mul] at hq
    have hpos : 0 < onesVec m ⬝ᵥ onesVec m := by
      have h1 : onesVec m ⬝ᵥ onesVec m = (m + 1 : ℝ) := by simp [onesVec, dotProduct]
      rw [h1]
      positivity
    exact le_of_mul_le_mul_right hq hpos
  · have hpos : (nonlocalSystemMatrix lam μ G.mat - lam • 1).PosSemidef := by
      have heq : nonlocalSystemMatrix lam μ G.mat - lam • 1 = μ • laplacianMatrix G.mat := by
        simp [nonlocalSystemMatrix_def, scaledLaplacian]
      rw [heq]
      exact (laplacianMatrix_posSemidef G).smul hμ
    obtain ⟨hAv, hv_norm⟩ := mulVec_eigenvector_of_isHermitian hA (finToCard (Fin.last m))
    let jL := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1))))
      (finToCard (Fin.last m))
    let vL := hA.eigenvectorBasis jL
    have hq := hpos.dotProduct_mulVec_nonneg (WithLp.ofLp vL)
    have hmin : hA.eigenvalues₀ (finToCard (Fin.last m)) = minEig hA := rfl
    rw [hmin] at hAv
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAv,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, hv_norm, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one, sub_nonneg] at hq
    exact hq

theorem maxEig_nonlocalSystemMatrix (G : GraphLaplacianKernel m) {lam μ : ℝ} (hμ : 0 ≤ μ) :
    maxEig (isHermitian_nonlocalSystemMatrix G lam μ) =
      lam + μ * spectralRadiusHerm (isHermitian_laplacianMatrix G) := by
  have hA := isHermitian_nonlocalSystemMatrix G lam μ
  have hL := isHermitian_laplacianMatrix G
  rw [spectralRadiusHerm_eq_maxEig_of_posSemidef (laplacianMatrix_posSemidef G)]
  refine le_antisymm ?_ ?_
  · obtain ⟨hAv, hv_norm⟩ := mulVec_eigenvector_of_isHermitian hA 0
    let j0 := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1)))) 0
    let v0 := hA.eigenvectorBasis j0
    have hq1 : (WithLp.ofLp v0) ⬝ᵥ (nonlocalSystemMatrix lam μ G.mat *ᵥ WithLp.ofLp v0) =
        maxEig hA := by
      rw [hAv, dotProduct_smul, hv_norm, smul_eq_mul, mul_one]; rfl
    have hq2 := (minEig_mul_le_dotProduct_mulVec_le_maxEig hL (WithLp.ofLp v0)).2
    rw [hv_norm, mul_one] at hq2
    have hdecomp :
        (WithLp.ofLp v0) ⬝ᵥ (nonlocalSystemMatrix lam μ G.mat *ᵥ WithLp.ofLp v0) =
          lam + μ * ((WithLp.ofLp v0) ⬝ᵥ (laplacianMatrix G.mat *ᵥ WithLp.ofLp v0)) := by
      rw [nonlocalSystemMatrix_def, scaledLaplacian, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
        hv_norm, smul_eq_mul, smul_eq_mul, mul_one]
    linarith [mul_le_mul_of_nonneg_left hq2 hμ]
  · obtain ⟨hLw, hw_norm⟩ := mulVec_eigenvector_of_isHermitian hL 0
    let j0 := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1)))) 0
    let w0 := hL.eigenvectorBasis j0
    have hq := (minEig_mul_le_dotProduct_mulVec_le_maxEig hA (WithLp.ofLp w0)).2
    have hL0 : hL.eigenvalues₀ 0 = maxEig hL := rfl
    rw [hL0] at hLw
    rw [hw_norm, mul_one] at hq
    have hq' : (WithLp.ofLp w0) ⬝ᵥ
        ((lam • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) +
          μ • laplacianMatrix G.mat) *ᵥ WithLp.ofLp w0) ≤ maxEig hA := by
      simpa [nonlocalSystemMatrix_def, scaledLaplacian] using hq
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hLw,
      dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul, hw_norm, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hq'
    exact hq'

/-- Condition number identity `κ(A) = 1 + (μ / λ) ρ(L)` for the regularized nonlocal system. -/
theorem condNumber_nonlocalSystemMatrix (G : GraphLaplacianKernel m) {lam μ : ℝ}
    (hlam : 0 < lam) (hμ : 0 ≤ μ) :
    condNumberHerm (isHermitian_nonlocalSystemMatrix G lam μ) =
      1 + (μ / lam) * spectralRadiusHerm (isHermitian_laplacianMatrix G) := by
  rw [condNumberHerm, minEig_nonlocalSystemMatrix G hμ, maxEig_nonlocalSystemMatrix G hμ]
  field_simp

theorem condNumber_nonlocalSystemMatrix_bounds (G : GraphLaplacianKernel m) {lam μ : ℝ}
    (hlam : 0 < lam) (hμ : 0 < μ) (hnb : ¬ G.supportGraph.Colorable 2) :
    1 + (μ * vecMax G.etaVec) / lam ≤
        condNumberHerm (isHermitian_nonlocalSystemMatrix G lam μ) ∧
      condNumberHerm (isHermitian_nonlocalSystemMatrix G lam μ) <
        1 + 2 * (μ * vecMax G.etaVec) / lam := by
  rw [condNumber_nonlocalSystemMatrix G hlam hμ.le]
  have h1 := (spectralRadius_laplacian_bounds G).1
  have h2 := spectralRadius_laplacian_lt_of_not_isBipartite G hnb
  have hfac : 0 < μ / lam := div_pos hμ hlam
  refine ⟨?_, ?_⟩
  · have hmul : (μ / lam) * vecMax G.etaVec ≤
        (μ / lam) * spectralRadiusHerm (isHermitian_laplacianMatrix G) :=
      mul_le_mul_of_nonneg_left h1 hfac.le
    calc
      1 + (μ * vecMax G.etaVec) / lam = 1 + (μ / lam) * vecMax G.etaVec := by ring
      _ ≤ 1 + (μ / lam) * spectralRadiusHerm (isHermitian_laplacianMatrix G) := by linarith
  · have hmul : (μ / lam) * spectralRadiusHerm (isHermitian_laplacianMatrix G) <
        (μ / lam) * (2 * vecMax G.etaVec) := mul_lt_mul_of_pos_left h2 hfac
    calc
      1 + (μ / lam) * spectralRadiusHerm (isHermitian_laplacianMatrix G) <
          1 + (μ / lam) * (2 * vecMax G.etaVec) := by linarith
      _ = 1 + 2 * (μ * vecMax G.etaVec) / lam := by ring

end SpectralRadiusBounds

section SpecializedBasisAndLeverage

/-- Specialized basis matrix `Q` for the all-ones vector `v = 1_n`. -/
def onesBasisMatrixQ (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  hermitianBasisMatrix (onesVec m)

theorem onesBasisMatrixQ_def (m : ℕ) :
    onesBasisMatrixQ m = hermitianBasisMatrix (onesVec m) := by
  rfl

/-- Specialized inverse basis matrix `Q⁻¹ = n⁻¹ 1_{n,n} - diag(0, 1_{n-1})`. -/
noncomputable def onesBasisMatrixQInv (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  (hermitianBasisMatrix (onesVec m))⁻¹

theorem onesBasisMatrixQInv_def (m : ℕ) :
    onesBasisMatrixQInv m = (hermitianBasisMatrix (onesVec m))⁻¹ := by
  rfl

theorem onesBasisMatrixQInv_eq_formula (m : ℕ) :
    onesBasisMatrixQInv m =
      ((m + 1 : ℝ)⁻¹ • onesMatrix m) - Matrix.diagonal (Fin.cases (0 : ℝ) (fun _ ↦ 1)) := by
  have h1 : onesVec m 0 ≠ 0 := by simp [onesVec]
  rw [onesBasisMatrixQInv, inv_hermitianBasisMatrix (𝕜 := ℝ) (v := onesVec m) h1 rfl]
  have hnorm : (‖WithLp.toLp 2 (onesVec m)‖ ^ 2 : ℝ) = (m + 1 : ℝ) := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [onesVec]
  have hnorm_cast : ((‖WithLp.toLp 2 (onesVec m)‖ ^ 2 : ℝ) : ℝ) = (m + 1 : ℝ) := hnorm
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [hnorm_cast, Matrix.vecMulVec_apply, Matrix.diagonal_apply, onesVec, onesMatrix,
      Fin.ext_iff]

theorem onesBasisMatrixQ_mul_inv (m : ℕ) :
    onesBasisMatrixQ m * onesBasisMatrixQInv m = 1 := by
  rw [onesBasisMatrixQ, onesBasisMatrixQInv, inv_hermitianBasisMatrix (𝕜 := ℝ) (v := onesVec m)
    one_ne_zero rfl]
  exact hermitianBasisMatrix_mul_compact_inv (𝕜 := ℝ) (v := onesVec m) one_ne_zero rfl

theorem onesBasisMatrixQInv_mul (m : ℕ) :
    onesBasisMatrixQInv m * onesBasisMatrixQ m = 1 := by
  exact mul_eq_one_comm.mp (onesBasisMatrixQ_mul_inv m)

/-- Specialized unitary matrix `U` for the all-ones vector `v = 1_n`. -/
noncomputable def onesUnitaryMatrixU (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  unitaryBasisMatrix (onesVec m)

theorem onesUnitaryMatrixU_def (m : ℕ) :
    onesUnitaryMatrixU m = unitaryBasisMatrix (onesVec m) := by
  rfl

theorem onesUnitaryMatrixU_mem_unitaryGroup (m : ℕ) :
    onesUnitaryMatrixU m ∈ Matrix.unitaryGroup (Fin (m + 1)) ℝ := by
  exact unitaryBasisMatrix_mem_unitaryGroup (𝕜 := ℝ) (v := onesVec m) one_ne_zero

theorem onesUnitaryMatrixU_mul_transpose (m : ℕ) :
    onesUnitaryMatrixU m * (onesUnitaryMatrixU m)ᵀ = 1 := by
  rw [onesUnitaryMatrixU]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    unitaryBasisMatrix_mul_conjTranspose (𝕜 := ℝ) (v := onesVec m) one_ne_zero

theorem transpose_mul_onesUnitaryMatrixU (m : ℕ) :
    (onesUnitaryMatrixU m)ᵀ * onesUnitaryMatrixU m = 1 := by
  rw [onesUnitaryMatrixU]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    conjTranspose_mul_unitaryBasisMatrix (𝕜 := ℝ) (v := onesVec m) one_ne_zero

/-- Explicit `(k - 1)`-vs-`k` square-root entry factorization of `onesUnitaryMatrixU m`. -/
theorem onesUnitaryMatrixU_eq_explicit (m : ℕ) :
    onesUnitaryMatrixU m =
      (Matrix.of fun i j ↦ Fin.cases (1 : ℝ) (fun j' : Fin m ↦
        if i.1 ≤ j'.1 then 1 else if i = j'.succ then -((j'.1 + 1 : ℝ)) else 0) j) *
      Matrix.diagonal (Fin.cases ((Real.sqrt (m + 1 : ℝ))⁻¹)
        fun j' : Fin m ↦ Real.sqrt (1 / (((j'.1 + 2 : ℝ)) * (j'.1 + 1 : ℝ)))) := by
  have hp : ∀ k : ℕ, k ≤ m → prefixNorm (onesVec m) k = Real.sqrt (k + 1 : ℝ) := by
    intro k hk
    rw [prefixNorm_def, prefixNormSq_def]
    have hcard : (Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k)).card = k + 1 := by
      let emb : Fin (k + 1) ↪ Fin (m + 1) :=
        ⟨fun i ↦ ⟨i.1, by omega⟩, fun a b h ↦ Fin.ext (by
          have := congrArg Fin.val h; exact this)⟩
      have hset :
          Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k) = Finset.univ.map emb := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
        refine ⟨fun hi ↦ ⟨⟨i.1, by omega⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ ↦ ?_⟩
        rw [← ha]; exact Nat.le_of_lt_succ a.2
      rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hsum :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k), ‖onesVec m i‖ ^ 2 =
          (k + 1 : ℝ) := by
      simp [onesVec, hcard]
    rw [hsum]
  have hnorm : ‖WithLp.toLp 2 (onesVec m)‖ = Real.sqrt (m + 1 : ℝ) := by
    rw [← prefixNorm_last (onesVec m)]
    exact hp m (le_refl m)
  ext i col
  rw [onesUnitaryMatrixU, unitaryBasisMatrix_apply, Matrix.mul_diagonal]
  refine Fin.cases ?_ (fun j ↦ ?_) col
  · simp [unitaryBasisCol_zero, onesVec_apply, hnorm]
  · have hp0 : prefixNorm (onesVec m) j.1 = Real.sqrt (j.1 + 1 : ℝ) := hp j.1 j.2.le
    have hp1 : prefixNorm (onesVec m) (j.1 + 1) = Real.sqrt (j.1 + 2 : ℝ) := by
      have := hp (j.1 + 1) j.2
      push_cast at this
      simpa [add_assoc, one_add_one_eq_two] using this
    have hj1_pos : (0 : ℝ) < (j.1 + 1 : ℝ) := by positivity
    have hj2_pos : (0 : ℝ) < (j.1 + 2 : ℝ) := by positivity
    simp only [unitaryBasisCol_succ, Pi.smul_apply, Pi.sub_apply, prefixTrunc_apply,
      Pi.single_apply, smul_eq_mul, onesVec_apply, star_one, hp0, hp1, Matrix.of_apply,
      Fin.cases_succ]
    have hsqrt_prod :
        Real.sqrt (1 / (((j.1 : ℝ) + 2) * ((j.1 : ℝ) + 1))) =
          (Real.sqrt ((j.1 : ℝ) + 2))⁻¹ * (Real.sqrt ((j.1 : ℝ) + 1))⁻¹ := by
      rw [one_div, Real.sqrt_inv, Real.sqrt_mul hj2_pos.le, mul_inv]
    rw [hsqrt_prod]
    by_cases hle : i.1 ≤ j.1
    · have hne : i ≠ j.succ := fun h ↦ by subst h; simp [Fin.val_succ] at hle
      simp only [hle, ↓reduceIte, hne, mul_zero, sub_zero, one_mul]
      change (Real.sqrt ((j.1 : ℝ) + 2))⁻¹ * (1 / Real.sqrt ((j.1 : ℝ) + 1) * 1) =
        (Real.sqrt ((j.1 : ℝ) + 2))⁻¹ * (Real.sqrt ((j.1 : ℝ) + 1))⁻¹
      rw [one_div, mul_one]
    · by_cases heq : i = j.succ
      · subst heq
        simp only [hle, ↓reduceIte, mul_zero, zero_sub, mul_one]
        have hsq : Real.sqrt ((j.1 : ℝ) + 1) * (Real.sqrt ((j.1 : ℝ) + 1))⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hj1_pos)
        have hsq2 : Real.sqrt ((j.1 : ℝ) + 1) * Real.sqrt ((j.1 : ℝ) + 1) = (j.1 : ℝ) + 1 :=
          Real.mul_self_sqrt hj1_pos.le
        have h2 :
            Real.sqrt ((j.1 : ℝ) + 1) * (Real.sqrt ((j.1 : ℝ) + 1))⁻¹ *
              Real.sqrt ((j.1 : ℝ) + 1) =
              ((j.1 : ℝ) + 1) * (Real.sqrt ((j.1 : ℝ) + 1))⁻¹ := by
          calc
            Real.sqrt ((j.1 : ℝ) + 1) * (Real.sqrt ((j.1 : ℝ) + 1))⁻¹ *
                Real.sqrt ((j.1 : ℝ) + 1)
                = (Real.sqrt ((j.1 : ℝ) + 1) * Real.sqrt ((j.1 : ℝ) + 1)) *
                    (Real.sqrt ((j.1 : ℝ) + 1))⁻¹ := by ring
            _ = ((j.1 : ℝ) + 1) * (Real.sqrt ((j.1 : ℝ) + 1))⁻¹ := by rw [hsq2]
        calc
          (Real.sqrt ((j.1 : ℝ) + 2))⁻¹ * -(Real.sqrt ((j.1 : ℝ) + 1))
              = -((Real.sqrt ((j.1 : ℝ) + 2))⁻¹ * (Real.sqrt ((j.1 : ℝ) + 1) *
                  (Real.sqrt ((j.1 : ℝ) + 1))⁻¹ * Real.sqrt ((j.1 : ℝ) + 1))) := by
                rw [hsq, one_mul]; ring
          _ = -((Real.sqrt ((j.1 : ℝ) + 2))⁻¹ *
                  (((j.1 : ℝ) + 1) * (Real.sqrt ((j.1 : ℝ) + 1))⁻¹)) := by rw [h2]
          _ = -((j.1 : ℝ) + 1) *
                ((Real.sqrt ((j.1 : ℝ) + 2))⁻¹ * (Real.sqrt ((j.1 : ℝ) + 1))⁻¹) := by ring
      · simp [hle, heq]

/-- Bottom-right `(m × m)` block of `Q⁻¹ L Q`:
`E = L_{2:n,2:n} + Γ_{2:n,1} 1_{n-1}ᵀ`. -/
def deflatedLaplacianBlock {m : ℕ} (Γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (laplacianMatrix Γ).submatrix Fin.succ Fin.succ +
    Matrix.vecMulVec (fun i : Fin m ↦ Γ i.succ 0) (fun _ ↦ 1)

theorem deflatedLaplacianBlock_def {m : ℕ}
    (Γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    deflatedLaplacianBlock Γ =
      (laplacianMatrix Γ).submatrix Fin.succ Fin.succ +
        Matrix.vecMulVec (fun i : Fin m ↦ Γ i.succ 0) (fun _ ↦ 1) := by
  rfl

theorem onesBasisMatrixQInv_mul_laplacian_mul_Q {m : ℕ} (G : GraphLaplacianKernel m) :
    onesBasisMatrixQInv m * laplacianMatrix G.mat * onesBasisMatrixQ m =
      blockDiagScalar 0 (deflatedLaplacianBlock G.mat) := by
  have hL_left :
      onesBasisMatrixQInv m * laplacianMatrix G.mat =
        Matrix.of fun i j ↦ Fin.cases (0 : ℝ) (fun i' ↦ -laplacianMatrix G.mat i'.succ j) i := by
    rw [onesBasisMatrixQInv_eq_formula, Matrix.sub_mul, Matrix.smul_mul]
    have hone_L : onesMatrix m * laplacianMatrix G.mat = 0 := by
      ext i j
      rw [Matrix.mul_apply]
      have hcol : ∑ k : Fin (m + 1), laplacianMatrix G.mat k j = 0 := by
        have h := congr_fun (laplacianMatrix_mulVec_ones G) j
        simp only [Matrix.mulVec, dotProduct, onesVec_apply, mul_one, Pi.zero_apply] at h
        rw [← h]
        refine Finset.sum_congr rfl fun k _ ↦ (isSymm_laplacianMatrix G).apply j k
      simpa [onesMatrix] using hcol
    rw [hone_L, smul_zero, zero_sub]
    ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> simp [Matrix.diagonal_mul]
  rw [hL_left]
  ext a b
  rw [Matrix.mul_apply]
  refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b
  · simp [blockDiagScalar_zero_zero]
  · simp [blockDiagScalar_zero_succ]
  · simp only [Matrix.of_apply, Fin.cases_succ, onesBasisMatrixQ, hermitianBasisMatrix_col_zero,
      onesVec_apply, blockDiagScalar_succ_zero]
    have h0 := congr_fun (laplacianMatrix_mulVec_ones G) i.succ
    simp only [Matrix.mulVec, dotProduct, onesVec_apply, Pi.zero_apply, mul_one] at h0
    simp only [Finset.sum_neg_distrib, neg_eq_zero, mul_one]
    exact h0
  · simp only [Matrix.of_apply, Fin.cases_succ, onesBasisMatrixQ,
      blockDiagScalar_succ_succ, deflatedLaplacianBlock_def, Matrix.add_apply,
      Matrix.submatrix_apply, Matrix.vecMulVec_apply, mul_one]
    rw [Fin.sum_univ_succ]
    have hrest :
        ∑ x : Fin m, -laplacianMatrix G.mat i.succ x.succ *
            hermitianBasisMatrix (onesVec m) x.succ j.succ =
          laplacianMatrix G.mat i.succ j.succ := by
      have hterm : ∀ x : Fin m,
          hermitianBasisMatrix (onesVec m) x.succ j.succ = if x = j then -1 else 0 := fun x ↦ by
        rw [hermitianBasisMatrix_succ_succ]
        simp [onesVec]
      simp_rw [hterm]
      rw [Finset.sum_eq_single j]
      · simp
      · intro x _ hxj; simp [hxj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have h0 : -laplacianMatrix G.mat i.succ 0 * hermitianBasisMatrix (onesVec m) 0 j.succ =
        G.mat i.succ 0 := by
      rw [hermitianBasisMatrix_zero_succ, onesVec_apply, star_one, mul_one]
      simp [laplacianMatrix_apply]
    rw [h0, hrest, add_comm]

theorem onesBasisMatrixQInv_mul_nonlocalSystem_mul_Q {m : ℕ} (G : GraphLaplacianKernel m)
    (lam μ : ℝ) :
    onesBasisMatrixQInv m * nonlocalSystemMatrix lam μ G.mat * onesBasisMatrixQ m =
      blockDiagScalar lam (μ • deflatedLaplacianBlock G.mat + lam • 1) := by
  rw [nonlocalSystemMatrix_def, scaledLaplacian, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, onesBasisMatrixQInv_mul,
    Matrix.mul_smul, Matrix.smul_mul, onesBasisMatrixQInv_mul_laplacian_mul_Q]
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [blockDiagScalar_zero_zero]
  · simp [blockDiagScalar_zero_succ, (Fin.succ_ne_zero j').symm]
  · simp [blockDiagScalar_succ_zero]
  · simp [blockDiagScalar_succ_succ, Matrix.one_apply]
    ring

/-- Leverage operator `P_{ℓ(λ)} = diag(ℓ₁, ℓ₂ 1_{n-1})`. -/
def leverageOp (m : ℕ) (l₁ l₂ : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.diagonal (Fin.cases l₁ (fun _ ↦ l₂))

theorem leverageOp_def (m : ℕ) (l₁ l₂ : ℝ) :
    leverageOp m l₁ l₂ = Matrix.diagonal (Fin.cases l₁ (fun _ ↦ l₂)) := by rfl

/-- Similarity identity `Q P_{ℓ(λ)} (Q⁻¹ A Q) Q⁻¹ = (1/n)(λ ℓ₁ - λ) 1_{n,n} + A` for `ℓ₂ = 1`. -/
theorem leverage_conj_eq {m : ℕ} (G : GraphLaplacianKernel m) (lam μ l₁ : ℝ) :
    onesBasisMatrixQ m *
        (leverageOp m l₁ 1 *
          (onesBasisMatrixQInv m * nonlocalSystemMatrix lam μ G.mat * onesBasisMatrixQ m)) *
        onesBasisMatrixQInv m =
      (((lam * l₁ - lam) / (m + 1 : ℝ)) • onesMatrix m) + nonlocalSystemMatrix lam μ G.mat := by
  let S := onesBasisMatrixQInv m * nonlocalSystemMatrix lam μ G.mat * onesBasisMatrixQ m
  have hP_split : leverageOp m l₁ 1 = 1 + Matrix.diagonal (Fin.cases (l₁ - 1) (fun _ ↦ 0)) := by
    ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [leverageOp]
    · simp [leverageOp, (Fin.succ_ne_zero j').symm]
    · simp [leverageOp, Fin.succ_ne_zero i']
    · by_cases hij : i' = j' <;> simp [leverageOp, hij]
  have hS : S = blockDiagScalar lam (μ • deflatedLaplacianBlock G.mat + lam • 1) :=
    onesBasisMatrixQInv_mul_nonlocalSystem_mul_Q G lam μ
  have hPS :
      Matrix.diagonal (Fin.cases (l₁ - 1) (fun _ ↦ 0)) * S =
        Matrix.diagonal (Fin.cases (lam * (l₁ - 1)) (fun _ ↦ 0)) := by
    rw [hS]
    ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [Matrix.diagonal_mul, blockDiagScalar_zero_zero, mul_comm]
    · simp [Matrix.diagonal_mul, blockDiagScalar_zero_succ, (Fin.succ_ne_zero j').symm]
    · simp [Matrix.diagonal_mul, blockDiagScalar_succ_zero, Fin.succ_ne_zero i']
    · simp [Matrix.diagonal_mul, Matrix.diagonal_apply, blockDiagScalar_succ_succ]
  have hQ_conj :
      onesBasisMatrixQ m * Matrix.diagonal (Fin.cases (lam * (l₁ - 1)) (fun _ ↦ 0)) *
          onesBasisMatrixQInv m =
        ((lam * l₁ - lam) / (m + 1 : ℝ)) • onesMatrix m := by
    rw [onesBasisMatrixQInv_eq_formula]
    let QD := onesBasisMatrixQ m * Matrix.diagonal (Fin.cases (lam * (l₁ - 1)) (fun _ ↦ 0))
    let R := ((m + 1 : ℝ)⁻¹ • onesMatrix m -
      Matrix.diagonal (Fin.cases (0 : ℝ) (fun _ ↦ 1)))
    change QD * R = ((lam * l₁ - lam) / (m + 1 : ℝ)) • onesMatrix m
    ext i j
    have hQD : ∀ k : Fin (m + 1), QD i k = if k = 0 then lam * (l₁ - 1) else 0 := by
      intro k
      dsimp [QD]
      rw [Matrix.mul_diagonal]
      refine Fin.cases ?_ (fun k' ↦ ?_) k
      · simp [onesBasisMatrixQ, hermitianBasisMatrix_col_zero, onesVec]
      · simp [Fin.succ_ne_zero k']
    rw [Matrix.mul_apply]
    simp_rw [hQD]
    rw [Fin.sum_univ_succ]
    have h0' :
        (∑ x : Fin m, (if x.succ = 0 then lam * (l₁ - 1) else 0) * R x.succ j) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [Fin.succ_ne_zero]
    have h0'' : (if (0 : Fin (m + 1)) = 0 then lam * (l₁ - 1) else 0) = lam * (l₁ - 1) := by
      simp
    rw [h0', add_zero, h0'']
    simp only [R, Matrix.sub_apply, Matrix.smul_apply, onesMatrix_apply, smul_eq_mul, mul_one,
      Matrix.diagonal_apply]
    by_cases hj0 : (0 : Fin (m + 1)) = j
    · subst hj0; simp; ring
    · simp [hj0]; ring
  calc
    onesBasisMatrixQ m * (leverageOp m l₁ 1 * S) * onesBasisMatrixQInv m
        = onesBasisMatrixQ m * ((1 + Matrix.diagonal (Fin.cases (l₁ - 1) (fun _ ↦ 0))) * S) *
            onesBasisMatrixQInv m := by rw [hP_split]
    _ = onesBasisMatrixQ m * S * onesBasisMatrixQInv m +
          onesBasisMatrixQ m * Matrix.diagonal (Fin.cases (lam * (l₁ - 1)) (fun _ ↦ 0)) *
            onesBasisMatrixQInv m := by
          rw [add_mul, one_mul, Matrix.mul_add, Matrix.add_mul, hPS]
    _ = (((lam * l₁ - lam) / (m + 1 : ℝ)) • onesMatrix m) + nonlocalSystemMatrix lam μ G.mat := by
          have hback : onesBasisMatrixQ m * S * onesBasisMatrixQInv m =
              nonlocalSystemMatrix lam μ G.mat := by
            dsimp [S]
            calc
              onesBasisMatrixQ m *
                  (onesBasisMatrixQInv m * nonlocalSystemMatrix lam μ G.mat * onesBasisMatrixQ m) *
                  onesBasisMatrixQInv m
                  = (onesBasisMatrixQ m * onesBasisMatrixQInv m) *
                      nonlocalSystemMatrix lam μ G.mat *
                      (onesBasisMatrixQ m * onesBasisMatrixQInv m) := by
                        simp only [Matrix.mul_assoc]
              _ = nonlocalSystemMatrix lam μ G.mat := by
                    rw [onesBasisMatrixQ_mul_inv, one_mul, Matrix.mul_one]
          rw [hback, hQ_conj]
          exact add_comm _ _

end SpecializedBasisAndLeverage

end Papers.arxiv_2407_06834
