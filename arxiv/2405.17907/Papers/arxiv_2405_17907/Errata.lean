module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Abramov, "Biunits of ternary algebra
   of hypermatrices", arXiv:2405.17907v1, https://arxiv.org/abs/2405.17907v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17907.Biunits
public import PaperLib.Algebra.Semiheap.ContractionDiagram
public import PaperLib.Algebra.Semiheap.HypermatrixBiunit

import Mathlib.Tactic

/-!
# Counterexamples and Sharp Repaired Statements for Source Discrepancies (`arXiv:2405.17907v1`)

Records compiling counterexamples on genuine carriers satisfying all standing assumptions of
Viktor Abramov, *"Biunits of ternary algebra of hypermatrices"* (`arXiv:2405.17907v1`), together
with the corresponding sharp repaired theorems:

1. **Weight-$1$ subspace parametrization (Section 3, unnumbered display, lines 403–423)**: the
   single-vector ansatz $T_{ijk} = \delta_{ij} T_k + \delta_{ik} T_j + \delta_{jk} T_i$
   (`subspaceW1Single`) has dimension $3$ rather than $9$ and fails to complement
   `subspaceTraceless` (`weightOneSingleCounterexample_not_mem_sup`); the $9$-dimensional
   complement is the three-vector delta contraction subspace `subspaceW1`
   (`isCompl_subspaceW1_traceless`).
2. **Uniqueness of generalized-associative ternary products (Section 1, Theorem 1)**: without
   admissibility conditions on $9$-slot contraction diagrams, generalized associativity admits
   additional ternary products such as entrywise Hadamard multiplication and argument-reversed
   contractions (`Hypermatrix.hadamardTernaryProd_counterexample`,
   `Hypermatrix.diagramRev₁_counterexample`). Restricting to admissible $9$-slot contraction
   diagrams yields the exact $4$-diagram classification
   `contractionDiagram_classification_diagrams`.
3. **Determinant transformation law for $\tilde K = \mathtt{U}^{\mathsf{T}} K \mathtt{U}$
   (Section 4, eq. (24))**: for a general unitary matrix $\mathtt{U} \in \mathrm{U}(5)$,
   $\det(\mathtt{U}^{\mathsf{T}} K \mathtt{U}) = (\det \mathtt{U})^2 \det(K)$ rather
   than $\det(K) = e^{i\pi/3}$, as witnessed by
   $\mathtt{U} = \mathrm{diag}(i, 1, 1, 1, 1) \in \mathrm{U}(5)$.
   Invariance $\det(\tilde K) = e^{i\pi/3}$ holds precisely when $(\det \mathtt{U})^2 = 1$ (in
   particular for all $\mathtt{U} \in \mathrm{SU}(5)$ or $\mathtt{O}(5)$).
-/

@[expose] public section

namespace Papers.arxiv_2405_17907

open scoped BigOperators Matrix

/-! ### 1. Weight-1 Subspace Parametrization (Section 3, unnumbered display, lines 403–423) -/

section ErratumWeightOne

/-- Summary of the counterexample and sharp repair for the weight-$1$ subspace $\mathfrak{T}^3_1$:
the single-vector subspace `subspaceW1Single` has dimension $3$ and does not complement
`subspaceTraceless`, whereas the three-vector subspace `subspaceW1` has dimension $9$ and
complements `subspaceTraceless`. -/
theorem erratum_weightOne_counterexample_and_repair :
    Module.finrank ℂ subspaceW1Single.toSubmodule = 3 ∧
    ¬ IsCompl subspaceW1Single.toSubmodule subspaceTraceless.toSubmodule ∧
    Module.finrank ℂ subspaceW1.toSubmodule = 9 ∧
    IsCompl subspaceW1.toSubmodule subspaceTraceless.toSubmodule :=
  ⟨finrank_subspaceW1Single, not_isCompl_subspaceW1Single_traceless,
   finrank_subspaceW1, isCompl_subspaceW1_traceless⟩

end ErratumWeightOne

/-! ### 2. Generalized-Associative Ternary Hypermatrix Products (Section 1, Theorem 1) -/

section ErratumTernaryProducts

/-- Summary of the counterexample and sharp repair for Theorem 1: entrywise Hadamard
multiplication on hypermatrices satisfies generalized associativity without coinciding with any of
the four canonical contraction products, whereas restricting to admissible $9$-slot contraction
diagrams recovers the exact four-diagram classification. -/
theorem erratum_ternaryProducts_counterexample_and_repair :
    (∀ A B C F G : T3,
      Hypermatrix.hadamardTernaryProd (Hypermatrix.hadamardTernaryProd A B C) F G =
        Hypermatrix.hadamardTernaryProd A (Hypermatrix.hadamardTernaryProd F C B) G ∧
      Hypermatrix.hadamardTernaryProd A (Hypermatrix.hadamardTernaryProd F C B) G =
        Hypermatrix.hadamardTernaryProd A B (Hypermatrix.hadamardTernaryProd C F G)) ∧
    (∀ d : Hypermatrix.ContractionDiagram,
      (Hypermatrix.hadamardTernaryProd :
        Hypermatrix 3 (Fin 2) ℕ → Hypermatrix 3 (Fin 2) ℕ →
          Hypermatrix 3 (Fin 2) ℕ → Hypermatrix 3 (Fin 2) ℕ) ≠ d.eval) ∧
    (∀ d : Hypermatrix.ContractionDiagram, d.IsAdmissible → d.IsGenAssoc →
      (d.out = Hypermatrix.ContractionDiagram.diagram₁.out ∧
        ∀ p q, d.Paired p q ↔ Hypermatrix.ContractionDiagram.diagram₁.Paired p q) ∨
      (d.out = Hypermatrix.ContractionDiagram.diagram₂.out ∧
        ∀ p q, d.Paired p q ↔ Hypermatrix.ContractionDiagram.diagram₂.Paired p q) ∨
      (d.out = Hypermatrix.ContractionDiagram.diagram₃.out ∧
        ∀ p q, d.Paired p q ↔ Hypermatrix.ContractionDiagram.diagram₃.Paired p q) ∨
      (d.out = Hypermatrix.ContractionDiagram.diagram₄.out ∧
        ∀ p q, d.Paired p q ↔ Hypermatrix.ContractionDiagram.diagram₄.Paired p q)) :=
  ⟨Hypermatrix.hadamardTernaryProd_counterexample.1 (Fin 3) ℂ,
   fun d h ↦ Hypermatrix.hadamardTernaryProd_counterexample.{0, 0}.2
     ⟨d, fun A B C ↦ congrFun (congrFun (congrFun h.symm A) B) C⟩,
   fun d hd hass ↦ Hypermatrix.ContractionDiagram.contractionDiagram_classification_diagrams
     d hd hass⟩

end ErratumTernaryProducts

/-! ### 3. Determinant Transformation Law for $\tilde K = \mathtt{U}^{\mathsf{T}} K \mathtt{U}$
(Section 4, eq. (24)) -/

section ErratumDetMatK

/-- Diagonal unitary matrix $\mathtt{U}_0 = \mathrm{diag}(i, 1, 1, 1, 1) \in \mathrm{U}(5)$ with
$(\det \mathtt{U}_0)^2 = -1$. -/
noncomputable def unitaryCounterexampleU : Matrix.unitaryGroup (Fin 5) ℂ :=
  ⟨Matrix.diagonal ![Complex.I, 1, 1, 1, 1], by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_five]⟩

theorem unitaryCounterexampleU_det_sq : unitaryCounterexampleU.1.det ^ 2 = -1 := by
  have hdet : unitaryCounterexampleU.1.det = Complex.I := by
    simp [unitaryCounterexampleU, Matrix.det_diagonal, Fin.prod_univ_five]
  rw [hdet, Complex.I_sq]

/-- Counterexample showing that for $\mathtt{U}_0 \in \mathrm{U}(5)$,
$\det(\mathtt{U}_0^{\mathsf{T}} K \mathtt{U}_0) = -\det(K) \neq e^{i\pi/3}$. -/
theorem erratum_det_matK_counterexample :
    let K' := unitaryCounterexampleU.1ᵀ * matK * unitaryCounterexampleU.1
    K'.det = -Complex.exp (Real.pi * Complex.I / 3) ∧
      K'.det ≠ Complex.exp (Real.pi * Complex.I / 3) := by
  dsimp only
  have hcov := (matK_unitary_covariance unitaryCounterexampleU).2.2
  rw [unitaryCounterexampleU_det_sq, det_matK] at hcov
  have hne : -Complex.exp (Real.pi * Complex.I / 3) ≠ Complex.exp (Real.pi * Complex.I / 3) := by
    intro h
    have hz : Complex.exp (Real.pi * Complex.I / 3) = 0 := by
      have : (2 : ℂ) * Complex.exp (Real.pi * Complex.I / 3) = 0 := by linear_combination -h
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    exact Complex.exp_ne_zero _ hz
  exact ⟨by linear_combination hcov, by rw [hcov, neg_one_mul]; exact hne⟩

/-- Sharp repaired statement: for any $\mathtt{U} \in \mathrm{U}(5)$,
$\det(\mathtt{U}^{\mathsf{T}} K \mathtt{U}) = e^{i\pi/3}$ if and only if
$(\det \mathtt{U})^2 = 1$. -/
theorem det_matK_unitary_congruence_iff (U : Matrix.unitaryGroup (Fin 5) ℂ) :
    (U.1ᵀ * matK * U.1).det = Complex.exp (Real.pi * Complex.I / 3) ↔ U.1.det ^ 2 = 1 := by
  rw [(matK_unitary_covariance U).2.2, det_matK]
  constructor
  · intro h
    have hexp : Complex.exp (Real.pi * Complex.I / 3) ≠ 0 := Complex.exp_ne_zero _
    exact mul_right_cancel₀ hexp (by linear_combination h)
  · intro h; rw [h, one_mul]

end ErratumDetMatK

end Papers.arxiv_2405_17907
