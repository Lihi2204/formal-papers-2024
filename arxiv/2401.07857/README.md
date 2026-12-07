# Formalization of Borobia & Canogar (`arXiv:2401.07857v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"A simplification of the C-realizability criterion for the Nonnegative Inverse Eigenvalue Problem for integers"* by Alberto Borobia and Roberto Canogar (`arXiv:2401.07857v1`).

## Formalization Notes

**Paper**: Alberto Borobia and Roberto Canogar, *"A simplification of the C-realizability criterion for the Nonnegative Inverse Eigenvalue Problem for integers"*, `arXiv:2401.07857v1` (https://arxiv.org/abs/2401.07857).

### 1. Positivity Condition `q > 0` in Lemma 29

- **Compiled location**: Subsection 8.1, Lemma 29 (, `main.tex`, lines 1724–1729 in `arXiv:2401.07857v1`).
- **Source statement**: *"Let $\{\lambda_1,\ldots,\lambda_n\}$ be a multiset of integers numbers that is $C_{\mathbb{Z},3}$-realizable, then for any integer $q$ the multiset $\{\frac{\lambda_1}{q},\ldots,\frac{\lambda_n}{q}\}$ is $C_{\mathbb{Q},3}$-realizable."*
- **Mathematical note**: The proof scales each shift in rules (ii) and (iii) of Theorem 10 by $\frac{1}{q}$. Because rules (ii) and (iii) of Theorem 7 (, `main.tex:227`) require a strictly positive shift parameter $\epsilon > 0$, introducing the factor $\epsilon = \frac{1}{q}$ requires $q > 0$. For negative nonzero integers $q < 0$, entrywise division by $q$ reverses signs and need not preserve ordered Perron dominance (or trace nonnegativity).
- **Counterexample (`Papers/arxiv_2401_07857/RationalScaling.lean`)**: The zero-sum integer multiset $\Lambda = \{2, -1, -1\}$ is $C_{\mathbb{Z},3}$-realizable (`Papers.arxiv_2401_07857.isCZ3Realizable_two_neg_one_neg_one`), whereas for the nonzero integer $q = -1$, the divided rational multiset $\{\frac{2}{-1}, \frac{-1}{-1}, \frac{-1}{-1}\} = \{-2, 1, 1\}$ admits no ordered Perron root $r \ge |-2| = 2$ and is therefore not $C_{\mathbb{Q},3}$-realizable (`Papers.arxiv_2401_07857.not_isCS3Realizable_div_neg_one_two_neg_one_neg_one` and `Papers.arxiv_2401_07857.exists_cz3_and_ne_zero_not_cs3_div`).
- **Formalized statement**: `Papers.arxiv_2401_07857.IsCZ3Realizable.div_int_pos` and `Papers.arxiv_2401_07857.isCS3Realizable_rat_div_of_isCZ3Realizable` include the hypothesis `0 < q`.

## Source & Attribution

- **Title**: *A simplification of the C-realizability criterion for the Nonnegative Inverse Eigenvalue Problem for integers*
- **Author(s)**: Alberto Borobia, Roberto Canogar
- **Copyright**: Copyright © 2024 Alberto Borobia, Roberto Canogar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.07857 (`arXiv:2401.07857v1`); arXiv math.SP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint `arXiv:2401.07857v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, theorems, corollaries, concrete examples, counterexamples, and diagram trajectories of `arXiv:2401.07857v1`—together with the cited classical NIEP background results (spectrum union, Brauer's Perron-root shift, Guo's 1997 compensation theorem, and Borobia–Moro–Soto 2008 $C$-realizability soundness)—are formalized and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems or custom axioms:

- **Main Theorem (, Section 7)**: A multiset of integers is $C_{\mathbb{Z},6}$-realizable if and only if it is $C_{\mathbb{Z},3}$-realizable (`Papers.arxiv_2401_07857.isCZ6Realizable_iff_isCZ3Realizable`, `Papers.arxiv_2401_07857.isCZ6Realizable_ofFn_iff_isCZ3Realizable_ofFn`, and `Papers.arxiv_2401_07857.isCRealizable_int_iff_isCZ3Realizable`).
- **Extension to Rationals and Open Conjecture 31 (, Subsection 8.1)**:
  - Conjecture 31 (characterizing $C_{\mathbb{Q},3}$-realizability of $\{\lambda_1/\alpha_1, \dots, \lambda_n/\alpha_n\}$ via integer $C_{\mathbb{Z},3}$-realizability after clearing by $p = \mathrm{lcm}(\alpha_1, \dots, \alpha_n)$ alone) is an open problem in `arXiv:2401.07857v1`. Its canonical integer homogeneous descent formulation is defined as the `Prop` predicate `Matrix.CompensationIntegerDescentConjecture`, and `MainTheorem.lean` / `RationalScaling.lean` prove under standard Lean axioms that `Matrix.CompensationIntegerDescentConjecture` is equivalent both to positive-integer $C_{\mathbb{Z},3}$ descent and to Conjecture 31 (`compensationIntegerDescentConjecture_iff_cz3_int_descent`, `compensationIntegerDescentConjecture_iff_rat_lcm`, `compensationIntegerDescentConjecture_iff_ratDen_lcm`), alongside conditional corollaries taking `(hConj : Matrix.CompensationIntegerDescentConjecture)` explicitly.
  - Independently of Conjecture 31, clearing shift and entry denominators simultaneously along a $C_{\mathbb{Q},6}$-derivation, applying Theorem 28 over $\mathbb{Z}$, and dividing back by the same positive common multiple establishes unconditionally under standard Lean axioms that $C_{\mathbb{Q},6}$-realizability and $C_{\mathbb{Q},3}$-realizability coincide on `Multiset ℚ` (`Papers.arxiv_2401_07857.isCS6Realizable_rat_iff_isCS3Realizable` and `Papers.arxiv_2401_07857.isCRealizable_rat_iff_isCS3Realizable`).
- **Statement Discrepancy Note (`## Formalization Notes`)**: Lemma 29 requires $q > 0$ when dividing a $C_{\mathbb{Z},3}$-realizable multiset by an integer $q$; see `## Formalization Notes` for the $q = -1$, $\Lambda = \{2, -1, -1\}$ counterexample.

## Module Map

### Shared `PaperLib` Background (`namespace Matrix`)
- `PaperLib/LinearAlgebra/Matrix/GuoCompensation.lean`: Rado's invariant-subspace perturbation, Brauer's rank-one shift, Frobenius reducible cut decomposition, Perron–Frobenius eigenvector and cospectral normalization, NIEP multiset union (`IsNonnegSpectrumRealizable.add`, Theorem 1), Brauer shift (`IsNonnegSpectrumRealizable.perron_shift`, Theorem 2), and Guo's compensation theorem (`IsNonnegSpectrumRealizable.guo_add`, `IsNonnegSpectrumRealizable.guo_sub`, Theorem 3).
- `PaperLib/LinearAlgebra/Matrix/CompensationRealizable.lean`: Ordered Perron roots (`IsOrderedPerronRoot`), Borobia–Moro–Soto $C$-realizability (`CRealizableStep`, `IsCRealizable`, Definition 4), NIEP soundness (`IsCRealizable.isNonnegSpectrumRealizable`, Theorem 5), functoriality and positive scalar homogeneity, and `CompensationIntegerDescentConjecture`.

### Paper Formalization (`namespace Papers.arxiv_2401_07857`)
- `Papers/arxiv_2401_07857.lean`: Top-level umbrella module re-exporting all paper modules.
- `Papers/arxiv_2401_07857/PartitionedRules.lean`: Section 2 sign-partitioned Guo steps (Theorem 6), ordered-ring realizability over $\mathbb{R}, \mathbb{Q}, \mathbb{Z}$ (Theorem 7), $C_{S,6}$- and $C_{S,3}$-realizability (Definitions 8–9), and Subsection 2.1 integer unit-step rules (Theorem 10, Definition 11, Corollary 12).
- `Papers/arxiv_2401_07857/Defs.lean`: Section 3 integer-tuple states $\mathbb{Z}^{n,p}$, flattening, position lookup, dominance (Definition 13), and the $\mathbb{Z}^{12,3}$ example.
- `Papers/arxiv_2401_07857/StateMoves.lean`: Section 3 moves $T_1, \dots, T_6$, admissibility, validity, invalidity (Definition 14), and the $\mathbb{Z}^{8,2}$ examples.
- `Papers/arxiv_2401_07857/MoveLaws.lean`: Subsection 3.1 permanence, dominance, and increasing-decreasing laws; Section 4 $C^*_{\mathbb{Z},6}$- and $C^*_{\mathbb{Z},3}$-realizability (Definition 15); and the `(1, -1, 1, -1)` vs. `(1, 1, -1, -1)` order-sensitivity benchmark.
- `Papers/arxiv_2401_07857/StateRealizability.lean`: Section 4 permutation equivalences between multiset $C_{\mathbb{Z},k}$-realizability and state $C^*_{\mathbb{Z},k}$-realizability (Lemmas 16–17) and the 10-entry untangled-tree trajectory from Figures 1 and 2.
- `Papers/arxiv_2401_07857/Swaps.lean`: Section 5 move-swap admissibility and commutativity (Lemma 18), valid type 2 swaps and prefix reordering (Lemma 19, Corollary 20), valid-with-invalid type 2 swap lemmas and sharpness examples (Lemmas 21–23, Corollary 24), and backward bubbling.
- `Papers/arxiv_2401_07857/Perturbation.lean`: Section 6 entry-perturbation validity lemmas (Lemma 25, Corollaries 26–27) and trajectory lifting.
- `Papers/arxiv_2401_07857/MoveElimination.lean`: Section 7 state-level case analysis (Cases 4A, 4B, 5, 6A, 6B.I, 6B.II) proving $C^*_{\mathbb{Z},6} \iff C^*_{\mathbb{Z},3}$.
- `Papers/arxiv_2401_07857/RationalScaling.lean`: Subsection 8.1 rational division scaling (`0 < q` repair of Lemma 29 and `q = -1` counterexample), shift-tracking LCM clearing into $\mathbb{Z}$ (Lemma 30), and homogeneous descent equivalences for Conjecture 31.
- `Papers/arxiv_2401_07857/MainTheorem.lean`: Section 7 multiset Theorem 28 ($C_{\mathbb{Z},6} \iff C_{\mathbb{Z},3}$), unconditional rational equivalence ($C_{\mathbb{Q},6} \iff C_{\mathbb{Q},3}$), and `Matrix.CompensationIntegerDescentConjecture` equivalences and conditional corollaries.
- `Papers/arxiv_2401_07857/CanonicalReordering.lean`: Subsection 8.2 canonical move ordering for $C^*_{\mathbb{Z},3}$-realizable states.
