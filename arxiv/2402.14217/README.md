# The Diagonal Derivative of a Skew Schur Polynomial (`arXiv:2402.14217v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every definition, lemma, theorem, corollary, example, and remark in
*The diagonal derivative of a skew Schur polynomial* by Darij Grinberg, Nazar Korniichuk,
Kostiantyn Molokanov, and Severyn Khomych (`arXiv:2402.14217v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero custom axioms and zero `sorry`s.

## Formalization Notes

The notes below record statement discrepancies identified between the compiled LaTeX source
(`main.tex`, `arXiv:2402.14217v1`, version 1.0, 21 February 2024)
and the Lean 4 formalization.

All main results of the paper — Theorem 2.1 (`thm.1`), Corollary 2.5 (`cor.2`), Lemmas 3.1,
4.1–4.6, and 5.1, Theorem 7.1 (`thm.3`), and Final Remarks 1–3 — hold as stated.

### 1. Typographical discrepancy in Example 2.2 (`main.tex`, line 274)

- **Location**: `main.tex`, Section 2, Example 2.2, line 274
  (`arXiv:2402.14217v1`).
- **Source statement**: For $N = 3$, $\lambda = (3, 2, 1)$, $\mu = (1, 1, 0)$, and integers $a, b$
  with $a + b = 2$, the final expanded line of Example 2.2 prints the first addend as
  $(2 + a) s_{(2, 1, 1)/(1, 1, 0)}$.
- **Note**: Decrementing the first entry of $\lambda = (3, 2, 1)$ gives
  $\lambda - e_1 = (2, 2, 1)$, not $(2, 1, 1)$. The skew Schur polynomial
  $s_{(2, 1, 1)/(1, 1, 0)} = (x_1 + x_2 + x_3)^2$ has homogeneous degree $2$, whereas
  $\nabla(s_{(3, 2, 1)/(1, 1, 0)})$ and every other addend have homogeneous degree $3$.
- **Counterexample**: At $a = 0$, $b = 2$ (which satisfies $a + b = N - 1 = 2$), the printed
  equality fails in $\mathbb{Z}[x_1, x_2, x_3]$ because comparing degree-$2$ homogeneous components
  yields $2 s_{(2, 1, 1)/(1, 1, 0)} = 0$, contradicting evaluation at $(1, 0, 0)$. This is proved in
  `Papers.arxiv_2402_14217.example_two_two_printed_false`
  (`Papers/arxiv_2402_14217/MainResults.lean`).
- **Corrected statement**: Replacing $(2, 1, 1)$ by $(2, 2, 1)$ in the first addend yields the true
  identity for all integers $a, b$ with $a + b = 2$, proved in
  `Papers.arxiv_2402_14217.example_two_two_corrected`
  (`Papers/arxiv_2402_14217/MainResults.lean`).

## Source & Attribution

- **Title**: *The diagonal derivative of a skew Schur polynomial*
- **Author(s)**: Darij Grinberg, Nazar Korniichuk, Kostiantyn Molokanov, Severyn Khomych
- **Copyright**: Copyright © 2024 Darij Grinberg, Nazar Korniichuk, Kostiantyn Molokanov, Severyn Khomych (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.14217 (`arXiv:2402.14217v1`, version 1.0, 21 February 2024); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

The formalization is built on the canonical multivariate polynomial, Young diagram, skew Schur
polynomial, Jacobi–Trudi, diagonal derivation, and symmetric function ring (`TauCeti.SymmetricFunction`)
interfaces, with all paper-specific declarations scoped inside `namespace Papers.arxiv_2402_14217`.

All main theorems, lemmas, corollaries, and final remarks hold verbatim as stated in
`arXiv:2402.14217v1`. A single typographical slip in Example 2.2 (`main.tex`, line 274), where
$\lambda - e_1 = (2, 2, 1)$ is printed as $(2, 1, 1)$, is documented in `## Formalization Notes`
together with both a disproof of the printed formula and a proof of the corrected identity.

## Module Structure

| Module | Sections covered | Key declarations |
|:--- |:--- |:--- |
| [`PartitionTuples.lean`](Papers/arxiv_2402_14217/PartitionTuples.lean) | Section 1 (`\mathcal{P}_N`, Young diagrams, `pf.thm.1.JT`, `pf.thm.1.s=0`) | `IsBoundedPartTuple`, `boundedPartTupleOrderIso`, `isBoundedPartTuple_sub_single_iff_corner`, `isBoundedPartTuple_add_single_iff_addable`, `shiftedPartTuple`, `tupleSkewSchurPoly`, `tupleSkewSchurPoly_eq_det_hsymmInt`, `tupleSkewSchurPoly_eq_zero_of_not_le` |
| [`Determinants.lean`](Papers/arxiv_2402_14217/Determinants.lean) | Sections 3–5 (`eq.def.hn`, `lem.Nabla-h`, `lem.det.s`, `lem.det1.rows`, `lem.det1.cols`, `lem.det0.rows`, `lem.det0.cols`, `lem.leib-n`, `lem.Dprod`) | `hsymmInt_eq_sum_piAntidiag`, `diagDeriv_hsymmInt_int`, `diagDeriv_hsymmInt`, `det_hsymmInt_shiftedPartTuple_eq_tupleSkewSchurPoly`, `det_hsymmInt_sub_single_eq_tupleSkewSchurPoly`, `det_hsymmInt_add_single_eq_tupleSkewSchurPoly`, `det_hsymmInt_sub_single_eq_zero`, `det_hsymmInt_add_single_eq_zero`, `bimoduleDerivation_prod_ofFn`, `diagDeriv_prod_Iio_Ioi`, `derivation_prod_seq_perm`, `diagDeriv_prod_hsymmInt_perm`, `derivation_det_seq` |
| [`MainResults.lean`](Papers/arxiv_2402_14217/MainResults.lean) | Sections 2, 6, 7 Remark 1 (`thm.1`, Example 2.2, Remarks 2.3–2.4, `cor.2`) | `diagDeriv_tupleSkewSchurPoly`, `diagDeriv_tupleSkewSchurPoly_int`, `diagDeriv_tupleSkewSchurPoly_filter_le`, `diagDeriv_skewSchurPoly`, `diagDeriv_tupleSkewSchurPoly_zero_right`, `diagDeriv_diagramSchurPoly_of_colLen_le`, `sum_tupleSkewSchurPoly_sub_single_eq_add_single`, `diagDeriv_tupleSkewSchurPoly_rhs_eq`, `example_two_two_corrected`, `example_two_two_printed_false` |
| [`SymmetricFunctions.lean`](Papers/arxiv_2402_14217/SymmetricFunctions.lean) | Section 7 Remark 2 (`thm.3`, $\nabla_q$ on $\Lambda_{\mathbf{k}}$) | `stableHsymmInt`, `ofStableSkewSchur`, `ofStableSkewSchur_eq_det_stableHsymmInt`, `stableDiagDeriv`, `stableDiagDeriv_stableHsymmInt`, `eq_stableDiagDeriv_of_apply_stableHsymm`, `diagDeriv_specialization_eq_specialization_stableDiagDeriv`, `stableDiagDeriv_ofStableSkewSchur`, `stableDiagDeriv_ofStableSkewSchur_rowIndex`, `sum_ofStableSkewSchur_corners_eq_addables`, `stableDiagDeriv_ofStableSkewSchur_poly` |
| [`HigherOrder.lean`](Papers/arxiv_2402_14217/HigherOrder.lean) | Section 7 Remark 3 ($\nabla'$, via `MvPolynomial.laplacian`, and Schur non-locality) | `laplacian_X_mul_X_ne`, `isSymmetric_laplacian`, `laplacian_mem_symmetricHomogeneousSubmodule`, `laplacian_diagramSchurPoly_five_three`, `schurPolyBasis_repr_laplacian_five_three_at_two_two_two`, `not_ofRowLens_two_two_two_le_five_three` |
| [`../arxiv-2402.14217.lean`](Papers/arxiv_2402_14217/) | Umbrella export | Re-exports all five modules above |
