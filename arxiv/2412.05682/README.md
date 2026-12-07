# On the Rank of a Bicomplex Matrix (`arXiv:2412.05682`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the Rank of a bicomplex matrix* by Amita, Mamta Amol Wagh, Suman
Kumar, and Akhil Prakash (`arXiv:2412.05682`), proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2412_05682`.

## Formalization Notes

None.

All numbered definitions, theorems, propositions, corollaries, remarks, and examples in
`main.tex` (`arXiv:2412.05682`) hold as stated. (In the proof of
Proposition 2.45, lines 782–789 contain a typographical misprint writing
`1_V e_2 \cap 2_V e_2` for `1_V e_1 \cap 2_V e_2`; the proposition statement itself is exact.)

## Source & Attribution

- **Title**: *On the Rank of a bicomplex matrix*
- **Author(s)**: Amita, Mamta Amol Wagh, Suman Kumar, Akhil Prakash
- **Copyright**: Copyright © 2024 Amita, Mamta Amol Wagh, Suman Kumar, Akhil Prakash (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.05682 (`arXiv:2412.05682v1`); arXiv math.RA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- **`Papers/arxiv_2412_05682.lean`**: Root umbrella module re-exporting all submodules below.
- **`Papers/arxiv_2412_05682/Preliminaries.lean`**: Section 1 preliminaries on bicomplex numbers
  `ℂ₂ = Multicomplex ℝ 2`, canonical orthogonal idempotents `e₁`, `e₂`, complex projections
  `1_ξ`, `2_ξ`, principal ideals `I₁`, `I₂`, singular elements `O₂` (Theorems 1.2–1.3),
  `ℂ₂^n` and `ℂ₂^{n × m}` idempotent decompositions (Definition 1.4, Remark 1.5, Definition 1.6),
  and determinant splitting `det(A) = det(1_A) e₁ + det(2_A) e₂` (Definition 1.7, Theorem 1.8,
  Corollaries 1.9–1.10).
- **`Papers/arxiv_2412_05682/MatrixRank.lean`**: Section 2 matrix rank theory, including
  `e₁`-matrices, `e₂`-matrices, and `e₁e₂`-matrices (Definitions 2.2–2.4, Remark 2.5),
  submatrices and projection stability (Theorem 2.6, Remark 2.7), bicomplex matrix rank `ρ(A)` via
  nested chains of non-singular square submatrices (Definition 2.8, Remark 2.9), the vanishing
  criterion `ρ(A) = 0 ↔ A is an e₁e₂-matrix` (Theorem 2.10), the upper bound
  `ρ(A) ≤ min(ρ(1_A), ρ(2_A))` (Theorem 2.13, Remark 2.14), full-rank characterization for square
  matrices (Theorem 2.15, Corollary 2.16, Remark 2.17), and full bicomplex rank `ρ(A) = n` for
  non-singular `n × n` matrices with `n ≤ 3` and entries outside `O₂` (Theorem 2.38).
- **`Papers/arxiv_2412_05682/RowColumnRank.lean`**: Section 2 row space, column space, row rank
  `ρ_r(A)`, and column rank `ρ_c(A)` (Definitions 2.11–2.12), separating examples showing
  `ρ_r(A)`, `ρ_c(A)`, and `ρ(A)` can differ pairwise and that full row/column rank does not
  imply non-singularity (Remarks 2.18, 2.20, 2.21, 2.23; Examples 2.19, 2.22, 2.24), and
  sufficient conditions for `ρ_r(A) = n`, `ρ_c(A) = m`, and `ρ(A) = ρ_c(A) = ρ_r(A)`
  (Theorems 2.29, 2.32; Remarks 2.30, 2.33; Corollaries 2.31, 2.34, 2.35, 2.36;
  Proposition 2.37).
- **`Papers/arxiv_2412_05682/IdempotentSpaces.lean`**: Section 2 idempotent multiples `V e₁`,
  `V e₂` of complex subspaces (Definition 2.1; Theorems 2.39–2.40; Proposition 2.41), idempotent
  row and column spaces and ranks `ρ_{ir}(A)`, `ρ_{ic}(A)` (Definitions 2.25–2.26; Remark 2.42),
  containments `rowSpace A ≤ idempotentRowSpace A` and `colSpace A ≤ idempotentColSpace A`
  (Theorems 2.27–2.28; Corollaries 2.43–2.44), trivial intersection `1_V e₁ ∩ 2_V e₂ = {0}` and
  internal direct-sum isomorphism `1_V e₁ + 2_V e₂ ≃ₗ[ℂ] 1_V e₁ × 2_V e₂` (Proposition 2.45;
  Corollary 2.46), dimension formulas `dim(V eᵢ) = dim(V)` and
  `dim(1_V e₁ + 2_V e₂) = dim(1_V) + dim(2_V)` (Theorems 2.47–2.49), and equality of idempotent
  row and column ranks `ρ_{ir}(A) = ρ_{ic}(A)` (Proposition 2.50).

## Scope & Open Problem Disclosure

- Every numbered definition, theorem, proposition, corollary, remark, and example in Sections 1–2
  of `arXiv:2412.05682` (`main.tex`) is formalized with complete
  proofs under standard Lean axioms.
- Section 2 concludes with an explicitly stated open research question (*Problem 1*, asking
  whether every non-singular `n × n` bicomplex matrix with all entries outside `O₂` satisfies
  `ρ(A) = n` for arbitrary `n`, extending Theorem 2.38 for `n ≤ 3`); as an open question rather
  than a theorem, it is not asserted.
