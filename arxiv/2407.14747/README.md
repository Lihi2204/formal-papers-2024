# Quadratic Formulation of Mutual Information for Sensor Placement Optimization (`arXiv:2407.14747`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical model, masking-matrix determinant identity,
Ising/QUBO formulation, 3-sensor toy-model optimality theorems, and 4-sensor higher-order
obstruction from *Quadratic Formulation of Mutual Information for Sensor Placement Optimization
using Ising and Quantum Annealing Machines* (`arXiv:2407.14747`), proved strictly under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Quadratic Formulation of Mutual Information for Sensor Placement Optimization using Ising and Quantum Annealing Machines*
- **Author(s)**: Yuta Nakano, Shigeyasu Uno
- **Copyright**: Copyright © 2024 Yuta Nakano, Shigeyasu Uno (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.14747 (`arXiv:2407.14747`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, algebraic derivations, exact toy-model
optimizations, and structural remarks in Sections 2–5 of `arXiv:2407.14747` on top of canonical
Mathlib and TauCeti carriers (`ProbabilityTheory.multivariateGaussian`,
`TauCeti.Probability.multivariateGaussianPDFReal`, `InformationTheory.klDiv`,
`Matrix.hadamard`, `Matrix.PosDef`, and `Matrix.PosSemidef.det_fromBlocks_le`):

- **Section 2 (Multivariate normal model, Eqs. (1)–(4))**: verifies that TauCeti's multivariate
  Gaussian density coincides identically with Equation (2) and identifies marginal distributions
  on arbitrary sensor subsets `S`.
- **Section 3 (Entropy, mutual information, masking matrix, and Ising objective, Eqs. (5)–(14),
  Figure 1)**: proves the multivariate Gaussian differential entropy formula (Eq. (5)) directly
  from the Gaussian integral, proves the mutual information formula (Eq. (6), repaired) and
  identifies it with Mathlib's Kullback–Leibler divergence between the joint Gaussian law and
  the product of its `S`- and `T`-marginals, proves nonnegativity via Fischer's inequality and
  monotonicity equivalence with `f(S, T) = det(Σ_{SS}) det(Σ_{TT})`, and proves the masking
  matrix, block-diagonal permutation, Leibniz expansion, Ising spin encoding, and general
  Ising polynomial identities (Eqs. (7)–(14) and Figure 1).
- **Section 4 (Three-sensor QUBO reduction and Toy Models A & B, Eqs. (15)–(19), Tables 1–4)**:
  proves the 6th-order and 4th-order spin reductions (Eq. (16)), derives the exact repaired
  quadratic Ising formula and explicit binary QUBO representation for `n = 3` (Eq. (17)),
  proves positive definiteness and characterizes all global optima (both for `-f(s)` and for
  Gaussian mutual information `I(S, Sᶜ)`) of Toy Models A and B, and verifies how the literal
  printed Eq. (17) expression reproduces the solver energy values in Tables 1–4.
- **Section 5 (Discussion)**: proves rigorously via Walsh–Fourier analysis that for `n = 4`
  sensors the Ising objective is genuinely higher-order (HOBO) and cannot agree with any
  quadratic Ising form on `{+1, -1}^4` without auxiliary variables, and verifies the `n = 3`
  complement-cardinality symmetry.

Hardware runtime timings and sample counts from Fixstars Amplify AE and the D-Wave Quantum
Annealer (the `Output count` columns in Tables 2 and 4) are empirical hardware measurements and
are not formalized.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2407_14747.MaskingIsing` | Principal submatrices, objective `f(S, Sᶜ)`, masking matrix `K` (Eq. (7)), masked matrix `A = Σ ⊙ K` (Eq. (8)), block-diagonal permutation `B` (Eq. (9)), determinant identity (Eq. (10)), Leibniz expansion (Eq. (11)), Ising spins & polynomial objective (Eqs. (12)–(14)), positive definiteness of `A`, Fischer's inequality, and Figure 1. |
| `Papers.arxiv_2407_14747.GaussianEntropy` | Multivariate Gaussian PDF match (Eq. (2)), differential entropy integral and closed form (Eq. (5)), mutual information formula (repaired Eq. (6)), measure-theoretic `InformationTheory.klDiv` identification, MI–objective monotonicity, and literal Eq. (6) counterexample. |
| `Papers.arxiv_2407_14747.ThreeSensorQubo` | 3-sensor 6th/4th-order reductions (Eq. (16)), exact repaired Eq. (17) quadratic Ising and QUBO forms, literal Eq. (17) value and argmax counterexamples, Toy Models A & B `PosDef` and optimality theorems (Eqs. (18)–(19), Tables 1–4), 4-sensor HOBO obstruction (§5), `n = 3` complement symmetry, and joint non-vacuity witness. |
| `Papers.arxiv_2407_14747` | Root re-export of all three modules. |

## Source-to-Lean Correspondence

| Paper Reference (`paper.md`) | Lean Declaration(s) (in `namespace Papers.arxiv_2407_14747`) |
| :--- | :--- |
| §2, Eq. (2) (`paper.md:37`) | `multivariateGaussianPDFReal_eq_paper`, `map_restrictMean_multivariateGaussian` |
| §3, Eq. (5) (`paper.md:66`) | `diffEntropy`, `diffEntropy_eq_integral_volume`, `diffEntropy_eq` |
| §3, Eq. (6) (`paper.md:72–75`) | `gaussianMutualInfo`, `gaussianMutualInfo_eq`, `klDiv_joint_prodMarginals_eq_gaussianMutualInfo`, `gaussianMutualInfo_nonneg`, `gaussianMutualInfo_le_iff_objectiveFun_le`, `paperEq6_counterexample` |
| §3, Eqs. (7)–(8) (`paper.md:78–88`) | `maskingMatrix`, `maskingMatrix_apply_of_mem`, `maskingMatrix_apply_of_not_mem`, `maskingMatrix_apply_of_mem_not_mem`, `maskedMatrix`, `maskedMatrix_apply`, `maskedMatrix_posDef` |
| §3, Eqs. (9)–(10) (`paper.md:92–101`) | `partitionEquiv`, `blockDiagMatrix`, `maskedMatrix_submatrix_partitionEquiv`, `det_maskedMatrix_eq_det_blockDiagMatrix`, `det_maskedMatrix_eq_objectiveFun` |
| §3, Eq. (11) (`paper.md:106`) | `det_maskedMatrix_eq_leibniz` |
| §3, Eqs. (12)–(13) (`paper.md:112–116`) | `IsIsingSpin`, `isingSpinOfSubset`, `subsetOfIsingSpin`, `maskingMatrix_eq_isingSpin` |
| §3, Eq. (14) (`paper.md:122–125`) | `isingObjective`, `objectiveFun_eq_leibniz_masking`, `objectiveFun_eq_isingObjective`, `isingObjective_eq_objectiveFun_of_isIsingSpin`, `isingObjective_neg` |
| §3, Fig. 1 (`paper.md:128–135`) | `figure1Subset`, `figure1_maskingMatrix_apply`, `figure1_det_maskedMatrix` |
| §4, Eqs. (15)–(16) (`paper.md:142–150`) | `prod_spin_mul_perm_eq_one`, `fin3_sixth_order_eq_one`, `paperEq16_fourth_order`, `fin3_fourth_order_isQuadraticIsing` |
| §4, Eq. (17) (`paper.md:155–161`) | `isingObjective_fin3_eq_general`, `isingObjective_fin3_eq_of_isSymm`, `threeSensorIsingForm`, `isingObjective_fin3_isQuadraticIsing`, `threeSensorQuboMatrix`, `neg_isingObjective_fin3_eq_qubo`, `paperEq17Formula`, `paperEq17_ne_isingObjective_on_toyModelA`, `paperEq17_wrong_argmax_posDef` |
| §4.1, Eq. (18), Tables 1–2 (`paper.md:167–207`) | `toyModelA`, `toyModelA_posDef`, `toyModelA_neg_isingObjective_values`, `toyModelA_min_neg_isingObjective`, `toyModelA_mutualInfo_optimal`, `toyModelA_paperEq17_table1_2` |
| §4.2, Eq. (19), Tables 3–4 (`paper.md:213–251`) | `toyModelB`, `toyModelB_posDef`, `toyModelB_neg_isingObjective_values`, `toyModelB_min_neg_isingObjective`, `toyModelB_mutualInfo_optimal`, `toyModelB_paperEq17_table3_4` |
| §5, Discussion (`paper.md:256–257`) | `fourSensorHoboMatrix`, `fourSensorHoboMatrix_posDef`, `isingObjective_fourSensorHoboMatrix_eq`, `exists_posDef_fin4_not_isQuadraticIsing`, `fin3_nontrivial_card_compl` |
| Joint non-vacuity witness | `main_theorems_joint_nonvacuity` |

## Formalization Notes

1. **Numerator index in Equation (6) (`paper.md:72`, `arXiv:2407.14747`)**: The printed
   right-hand side of Equation (6) writes
   `I(S, T) = (1/2) log((det(Σ_{SS}) det(Σ_{SS})) / det(Σ_{XX}))` with `Σ_{SS}` repeated in
   both factors of the numerator, whereas the immediately following text (`paper.md:75`) and
   Equation (10) (`paper.md:100`) use `det(Σ_{SS}) det(Σ_{TT})`. The theorem
   `Papers.arxiv_2407_14747.paperEq6_counterexample` verifies that the literal printed
   right-hand side differs from `H(S) + H(T) - H(X)` on the positive definite diagonal
   covariance matrix `diag(1, 2)` with `S = {0}` (giving `(1/2) log(1/2) < 0` instead of `0`).
   The repaired identity is proved in `Papers.arxiv_2407_14747.gaussianMutualInfo_eq` and
   connected to `InformationTheory.klDiv` in
   `Papers.arxiv_2407_14747.klDiv_joint_prodMarginals_eq_gaussianMutualInfo`.

2. **Transposition coefficients in Equation (17) and Tables 1–4 (`paper.md:155–156, 186–203,
   232–247`, `arXiv:2407.14747`)**: Expanding Equation (15) (`paper.md:142`) for a symmetric
   `3 × 3` covariance matrix `Σ` yields
   `-(1/2) Σ_{12}^2 Σ_{33} (1 + s_1 s_2) - (1/2) Σ_{23}^2 Σ_{11} (1 + s_2 s_3) -
   (1/2) Σ_{31}^2 Σ_{22} (1 + s_3 s_1)` for the three transposition terms, whereas the printed
   Equation (17) omits both the factor `1/2` and the squares on `Σ_{12}`, `Σ_{23}`, `Σ_{31}`,
   writing `-Σ_{12} Σ_{33} (1 + s_1 s_2) - Σ_{23} Σ_{11} (1 + s_2 s_3) -
   Σ_{31} Σ_{22} (1 + s_3 s_1)`.
   - On Toy Model A (`paper.md:167–171`) at `s = [1, 1, -1]`, Equation (15) evaluates to
     `-f = -7.98` (matching the theoretical value `-7.98` quoted at `paper.md:173` and
     `paper.md:219`), whereas the printed Equation (17) evaluates to `-7.60` (matching the
     output values `-7.60` in Tables 1–4, and similarly `-6.0` and `-4.0` in Table 4 rather than
     the exact `-7.50` and `-6.0`). This discrepancy is formally proved in
     `Papers.arxiv_2407_14747.paperEq17_ne_isingObjective_on_toyModelA`,
     `Papers.arxiv_2407_14747.toyModelA_paperEq17_table1_2`, and
     `Papers.arxiv_2407_14747.toyModelB_paperEq17_table3_4`.
   - On general positive definite covariance matrices with unequal diagonal variances, the
     omitted squares and `1/2` factors can also change which sensor partition is optimal;
     `Papers.arxiv_2407_14747.paperEq17_wrong_argmax_posDef` constructs a strictly positive
     definite `3 × 3` covariance matrix with strictly positive entries on which minimizing
     `-paperEq17Formula` prefers a strictly suboptimal partition over the true mutual
     information maximizer.
   - The qualitative QUBO reduction conclusion of Section 4 remains completely valid under the
     exact repaired formula proved in
     `Papers.arxiv_2407_14747.isingObjective_fin3_eq_general`,
     `Papers.arxiv_2407_14747.isingObjective_fin3_eq_of_isSymm`,
     `Papers.arxiv_2407_14747.isingObjective_fin3_isQuadraticIsing`, and
     `Papers.arxiv_2407_14747.neg_isingObjective_fin3_eq_qubo`.

3. **Standing covariance regularity**: The Gaussian density, differential entropy, and mutual
   information results assume that the covariance matrix `Σ` is symmetric positive definite
   (`Σ.PosDef`), which guarantees `0 < det(Σ)` and invertibility of `Σ` and all principal
   submatrices. The algebraic masking and Ising polynomial identities hold over any field with
   `2 ≠ 0` without positive definiteness.
