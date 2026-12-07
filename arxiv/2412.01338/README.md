# Simultaneously Optimizing Symmetry Shifts and Tensor Factorizations (`arXiv:2412.01338`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical theory in Konrad Deka and Emil Zak,
*"Simultaneously optimizing symmetry shifts and tensor factorizations for cost-efficient
Fault-Tolerant Quantum Simulations of electronic Hamiltonians"* (`arXiv:2412.01338`).

## Source & Attribution

- **Title**: *Simultaneously optimizing symmetry shifts and tensor factorizations for cost-efficient Fault-Tolerant Quantum Simulations of electronic Hamiltonians*
- **Author(s)**: Konrad Deka, Emil Zak
- **Copyright**: Copyright © 2024 Konrad Deka, Emil Zak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.01338 (`arXiv:2412.01338v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All mathematical definitions, algebraic identities, propositions, and constructions in Sections 2–5
and Appendix A of `arXiv:2412.01338` are proved unconditionally under standard Lean axioms inside
`namespace Papers.arxiv_2412_01338`. Section 6 (Table 1) reports numerical Python/JAX
optimization experiments on external molecular integral datasets (FeMoCo and cytochrome P450 Cpd I)
and is not a mathematical theorem-proving component.

The formalization reuses canonical upstream declarations from:

- **Mathlib**: `Matrix.IsSymm`, `Matrix.IsHermitian`, `Matrix.unitaryGroup`,
  `Matrix.IsHermitian.spectral_theorem`, `Matrix.PosSemidef`, `Matrix.vecMulVec`, `Fin.append`.
- **CslibFrontier**: `Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliZ`
  (`CslibFrontier.Foundations.Quantum.Pauli`),
  `Matrix.exists_unitary_mul_eq_of_conjTranspose_mul_eq`
  (`CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition`), and
  `Matrix.IsHermitian.mem_unitaryGroup_of_mul_self`
  (`CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup`).
- **PaperLib**: `Matrix.OrderedSVD.singVal`, `Matrix.OrderedSVD.nuclearNorm`,
  `Matrix.OrderedSVD.rectDiag`, `Matrix.OrderedSVD.exists_svd_factorization`,
  `Matrix.OrderedSVD.singVal_rectDiag`, and
  `Matrix.OrderedSVD.nuclearNorm_unitary_mul_mul_unitary`
  (`PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic`).

## Module Structure & Paper Correspondence

| Module | Source section / labels | Key declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2412_01338.BlockEncoding` | Sec. 2.2 (`eq:block-encoding`, `prop:block-encodings`) | `IsBlockEncoding`, `IsBlockEncodable`, `isBlockEncoding_self`, `isBlockEncodable_linearCombination`, `isBlockEncoding_chebyshevT2_of_isHermitian`, `not_isBlockEncodable_chebyshevT2_counterexample` |
| `Papers.arxiv_2412_01338.JordanWigner` | Sec. 2.1–2.2 (`eq:commutation-relations-a`, `eq:annihilation-creation`, `eq:orbital-excitation`, `eq:B-op`) | `annihilationOp`, `creationOp`, `anticomm_annihilation_creation_self`, `anticomm_annihilation_of_ne`, `orbitalExcitation`, `numberOp`, `numberOp_eq_diagonal`, `orbitalExcitation_comm_numberOp`, `rotatedAnnihilation`, `rotatedUnitary_mem_unitaryGroup`, `rotatedUnitary_eq_I_mul_majorana` |
| `Papers.arxiv_2412_01338.NuclearNormOpt` | Appendix A (`thm:eigval_decomp_is_optimal`, `eq:D-matrix`) | `IsUnitVec`, `rankOneSymm`, `trace_eq_sum_of_rankOneDecomp`, `nuclearNorm_le_sum_abs_of_rankOneDecomp`, `nuclearNorm_eq_sum_abs_eigenvalues`, `exists_eigvalDecomp_achieving_nuclearNorm`, `lambdaDF_nuclearNorm_le` |
| `Papers.arxiv_2412_01338.DoubleFactorization` | Sec. 2.2 & 3 (`eq:general_form_of_hamiltonian`, `eq:first_decomp_step`, `eq:hamiltonian_form_SF`, `eq:one-to-B`, `eq:temp1`, `eqn:block-enc-one`, `eq:almost-tbt`, `eq:temp2`, `eq:lambda_DF`) | `HasEightfoldSymm`, `oneBodyOp`, `electronicHamiltonian`, `singleFactorizedHamiltonian_eq`, `blockEncodedOneBody`, `isBlockEncodable_blockEncodedOneBody`, `blockEncodedTwoBodyTerm`, `isBlockEncodable_blockEncodedTwoBodyTerm`, `sum_trace_mul_oneBodyOp`, `isBlockEncodable_doubleFactorizedHamiltonian_of_decomps`, `isBlockEncodable_doubleFactorizedHamiltonian_nuclearNorm` |
| `Papers.arxiv_2412_01338.SymmetryShift` | Sec. 4 & 5 (`eq:Htilde_form`, `problem2`, `eqn:err_and_lambda`) | `symmetryShiftedHamiltonian`, `symmetryShiftedHamiltonian_isHermitian`, `symmetryShiftedHamiltonian_eq_on_sector`, `symmetrized_excitation_mul_numberShift`, `shiftedTwoBody_hasEightfoldSymm`, `symmetryShiftedHamiltonian_eq_canonical`, `exists_standardDF_initialization`, `exists_blockEncoding_symmetryShifted_doubleFactorized`, `witness_twoOrbital_joint_and_strict_reduction` |
| `Papers.arxiv_2412_01338` | Root export module | Re-exports all five modules above |

## Formalization Notes

- **Clarified Hermiticity hypothesis in Proposition 1(ii) (`prop:block-encodings`,
  `main.tex:380`, `arXiv:2412.01338`):**
  The statement of Proposition 1(ii) writes that if a matrix `A` is block-encoded, then
  `2 A² - I` can be block-encoded, without explicitly stating that `A` is Hermitian. Without
  Hermiticity this statement does not hold in general: the `2 × 2` real orthogonal matrix
  `A = [[0, 1], [-1, 0]]` (`nonHermitianCounterexample`) is unitary and hence its own block
  encoding (`isBlockEncodable_nonHermitianCounterexample`), yet `2 A² - I = -3 I` has spectral
  norm `3 > 1` and cannot be block-encoded by any unitary of any dimension
  (`not_isBlockEncodable_chebyshevT2_counterexample`). Under the sharp hypothesis `A.IsHermitian`
  — which holds for every operator `T₁(A)` to which Proposition 1(ii) is applied in the paper —
  the reflection-sandwich unitary `Uᴴ * ancillaReflect m a * U` block-encodes `2 A² - I` for any
  unitary block encoding `U` of `A` (`isBlockEncoding_chebyshevT2_of_isHermitian`), and simplifies
  to `U * ancillaReflect m a * U` (two applications of `U`) when `U` itself is Hermitian
  (`isBlockEncoding_chebyshevT2_of_unitary_isHermitian`).
- **Minor notation clarifications in compiled TeX:**
  1. In eq. (`eq:block-encoding`, `main.tex:370`), the bra and ket are printed in reversed order;
     matrix dimensions require `(⟨0^{n-m}| ⊗ I) U (|0^{n-m}⟩ ⊗ I) = A`.
  2. Line 400 mentions `R ≤ N` in prose while line 407 and Table 1 use `R = 4N–6N`; our
     formalization keeps the truncation rank `R : ℕ` completely unrestricted.
  3. On line 570, the displayed identity for `(E_{ij} + E_{ji})(N_e - n_e)` prints the upper
     summation index as `R - 1` rather than `N - 1`; since `N_e = ∑_{r=0}^{N-1} E_{rr}`,
     `symmetrized_excitation_mul_numberShift` sums over `r : Fin N`.

## Verification

```bash
lake build
```
