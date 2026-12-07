# A class of maximum-based iteration methods for the generalized absolute value equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Shiliang Wu, Deren Han, Cuixia Li
- **Source**: `arXiv:2404.11822v1` (https://arxiv.org/abs/2404.11822)

## Formalization Notes

1. **Section 3, Example 3.1, Equation (3.2) (`main.tex:364-366`, `arXiv:2404.11822v1`)**:
   - *Source statement*: Equation (3.2) prints strict componentwise inequalities in the linear complementarity problem:
     $$z > 0, \quad w = Rz + q > 0, \quad z^T w = 0.$$
   - *Discrepancy*: For every nonempty dimension $n \ge 1$, strict positivity $z > 0$ and $w > 0$ implies $z^T w = \sum_{i=1}^n z_i w_i > 0$, contradicting $z^T w = 0$. Moreover, the modulus substitution $w = |x| + x$, $z = |x| - x$ satisfies $z_i w_i = 0$ for each coordinate, and the planted solution in Examples 3.1 and 3.2 has $w^* = Rz^* + q = 0$. This is formally disproved under standard Lean axioms in `Papers.arxiv_2404_11822.not_exists_strict_eq_32` and `Papers.arxiv_2404_11822.not_strict_pos_lcpVecZ_and_lcpVecW`.
   - *Repair*: Replace the strict inequalities by the standard non-strict LCP conditions $z \ge 0$, $w = Rz + q \ge 0$, $z^T w = 0$ (`Complementarity.IsLCPSolution R q z`), under which the full bidirectional equivalence with GAVE (3.1) (`isGAVESolution_lcpMatrix_iff_isLCPSolution`, `isGAVESolution_lcpToGaveVec_of_isLCPSolution`) and the unique-solvability claims of Examples 3.1 and 3.2 hold (`example31_reducedMethod3_converges`, `example32_reducedMethod3_converges`).

2. **Section 3, Example 3.2 (`main.tex:389, 409`, `arXiv:2404.11822v1`)**:
   - *Source statement*: The text writes (duplicated across lines 389 and 409) $q = -Mz^*$ for $\mathrm{LCP}(q, R)$, where $M$ is not defined in Example 3.2.
   - *Repair*: Read $q = -Rz^*$ as in Example 3.1 (`main.tex:374`). With $q = -Rz^*$ and the nonsymmetric matrix $R = \hat{R} + \mu I$ ($\mu > 0$), $z^* = (1, 2, 1, 2, \dots)^T$ is the unique solution of $\mathrm{LCP}(q, R)$ and $x^* = (-0.5, -1, -0.5, -1, \dots)^T$ is the unique solution of GAVE (3.1), as proved in `Papers.arxiv_2404_11822.example32_reducedMethod3_converges`.

## Source & Attribution

- **Title**: *A class of maximum-based iteration methods for the generalized absolute value equation*
- **Author(s)**: Shiliang Wu, Deren Han, Cuixia Li
- **Copyright**: Copyright © 2024 Shiliang Wu, Deren Han, Cuixia Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.11822 (`arXiv:2404.11822v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, iteration schemes, lemmas, convergence theorems, sign-definite
linear system reductions, and linear complementarity problem (LCP) benchmark reformulations in
`arXiv:2404.11822v1` are formalized in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms or `megatheorem` dependencies. Two
minor typographical discrepancies in Section 3 (strict inequalities printed in Equation (3.2) and
`$q = -Mz^*$` for `$q = -Rz^*$` in Example 3.2) are disproved/repaired and documented in
`## Formalization Notes`. Empirical MATLAB timing and iteration-count tables (Tables 1
and 2) are numerical experiment logs; the underlying block-tridiagonal matrix constructions, their
$Z$-matrix, strict diagonal dominance, nonsingular $M$-matrix, and $H_+$-matrix properties, the
bidirectional LCP-to-GAVE equivalence, and the unique planted solutions of Examples 3.1 and 3.2
are formalized.

## Module Map

- `Papers/arxiv_2404_11822/Defs.lean`:
  - Equation (1.1): Generalized absolute value equation (GAVE) $Ax - B|x| = b$ (`gaveLHS`,
    `IsGAVESolution`).
  - Equation (1.2), Method 1: Modified Newton (MN) iteration (`method1Step`, `method1Seq`,
    `method1Step_fixed_iff_isGAVESolution`).
  - Equation (1.3), Method 2: Newton-based matrix splitting (NMS) iteration (`method2Step`,
    `method2Seq`, `method2Step_eq_method1Step`, `method2Step_fixed_iff_isGAVESolution`).
  - Section 2, Lemma 2.1: Frommer–Mayer $H$-matrix nonsingularity and inverse comparison inequality
    $|A^{-1}| \leq \langle A \rangle^{-1}$ (`lemma_2_1`).
  - Equation (2.1): Maximum identity $|x| = 2\max\{0, x\} - x$ (`vecPosPart`,
    `abs_eq_two_smul_vecPosPart_sub`, `abs_vecPosPart_sub_vecPosPart_le`) and equivalent GAVE
    reformulation $(A + B + \Omega)x = \Omega x + 2B\max\{0, x\} + b$ (`isGAVESolution_iff_max_eq`).
  - Equation (2.2), Method 3: Maximum-based iteration method (`method3Step`, `method3Seq`,
    `method3Step_fixed_iff_isGAVESolution`, `Method3Convergent`).
  - Sign-definite reductions to the linear systems $(A + B)x = b$ when $x \leq 0$ and
    $(A - B)x = b$ when $x \geq 0$ or $x > 0$ (`eq_21_iff_add_mulVec_eq_of_nonpos`,
    `isGAVESolution_iff_add_mulVec_eq_of_nonpos`, `eq_21_iff_sub_mulVec_eq_of_nonneg`,
    `isGAVESolution_iff_sub_mulVec_eq_of_nonneg`, `isGAVESolution_iff_sub_mulVec_eq_of_pos`).
- `Papers/arxiv_2404_11822/Convergence.lean`:
  - Modulus matrices $f_\Omega = |(A + B + \Omega)^{-1}\Omega|$ and
    $g_\Omega = 2|(A + B + \Omega)^{-1}B|$ (`fOmega`, `gOmega`), exact error identity
    Equation (2.4) (`method3Step_sub_eq_of_isGAVESolution`), and componentwise modulus contraction
    (`abs_method3Step_sub_method3Step_le`, `abs_method3Seq_sub_le_pow_mulVec`).
  - Theorem 2.1 (Equation (2.3)): Spectral-radius convergence criterion
    $\rho(f_\Omega + g_\Omega) < 1$ (`theorem_2_1`,
    `tendsto_method3Seq_of_perronRoot_lt_one`).
  - Euclidean 2-norm contraction condition
    $\|(A + B + \Omega)^{-1}\|_2 (\|\Omega\|_2 + 2\|B\|_2) < 1$
    (`method3Convergent_of_l2_opNorm_inv_mul_lt_one`).
  - Theorem 2.2 (Equation (2.5)): Banach perturbation convergence criterion
    $\|(A + B)^{-1}\|_2 < (2\|\Omega\|_2 + 2\|B\|_2)^{-1}$ (`theorem_2_2`,
    `banach_perturbation_bound_of_opNorm_inv_lt`).
  - Theorem 2.3 (Equation (2.6)): Symmetric positive definite $A + B$ convergence criterion
    $\tau = 2\|B\|_2 < \mu_{\min}(A + B)$ for $\Omega = \omega I$ with $\omega > 0$
    (`theorem_2_3`, `l2_opNorm_inv_mul_add_eq_div`).
  - Theorem 2.4: $H_+$-matrix convergence criterion when $A + B$ is an $H_+$-matrix, $\Omega$ is a
    positive diagonal matrix, and $\langle A + B \rangle - 2|B|$ is a nonsingular $M$-matrix
    (`theorem_2_4`), together with convergence of the reduced linear iteration in the nonpositive
    solution regime (`tendsto_reducedMethod3Seq_of_isHPlusMatrix`).
- `Papers/arxiv_2404_11822/Examples.lean`:
  - Section 3 relative residual error $\mathrm{RES} = \|Ax - B|x| - b\|_2 / \|b\|_2$
    (`gaveResidualVec`, `gaveRelResidual`).
  - Equations (3.1) and (3.2): Disproof of the literal strict-inequality typo in Equation (3.2)
    (`not_exists_strict_eq_32`, `not_strict_pos_lcpVecZ_and_lcpVecW`), full bidirectional
    equivalence between the repaired LCP (`Complementarity.IsLCPSolution`) and the GAVE with
    $A = R + I$, $B = R - I$, $w = |x| + x$, $z = |x| - x$, and $x = \frac{1}{2}((R - I)z + q)$
    (`isGAVESolution_lcpMatrix_iff`, `isLCPSolution_lcpVecZ_of_isGAVESolution`,
    `isGAVESolution_lcpToGaveVec_of_isLCPSolution`, `isGAVESolution_lcpMatrix_iff_isLCPSolution`),
    and $P$-matrix uniqueness (`eq_of_isGAVESolution_lcpMatrix_of_isPMatrix`).
  - Examples 3.1 and 3.2: Symmetric and nonsymmetric block-tridiagonal system matrices
    $R = \hat{R} + \mu I$, unique planted solutions $z^* = (1, 2, 1, 2, \dots)^T$ and
    $x^* = (-0.5, -1, -0.5, -1, \dots)^T$, proofs that $R$ and $A + B = 2R$ are nonsingular
    $M$-matrices and $H_+$-matrices for $\mu > 0$, and convergence of the reduced Method 3
    iteration with $\Omega = \mathrm{diag}(A)$ (`example31_reducedMethod3_converges`,
    `example32_reducedMethod3_converges`).
- `Papers/arxiv_2404_11822/Witnesses.lean`:
  - Concrete non-diagonal $2 \times 2$ joint-satisfiability witnesses invoking Theorems 2.1–2.4
    (`exists_theorem_2_1_witness_finTwo`, `exists_theorem_2_2_witness_finTwo`,
    `exists_spd_sum_not_posDef_summands_finTwo`, `exists_hPlus_sum_not_hPlus_summands_finTwo`),
    structural remark on $A$ being $H_+$ under Theorem 2.4
    (`isHPlusMatrix_left_of_comparisonMatrix_sub_two_abs_isNonsingularMMatrix`), and the
    singular-$M$-matrix sharpness witness (`exists_singularMMatrix_not_method3Convergent`).
- `Papers/arxiv_2404_11822.lean`: Umbrella module re-exporting `Defs`, `Convergence`, `Examples`,
  and `Witnesses`.
