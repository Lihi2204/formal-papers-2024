# Equidimensional Quiver Representations and Their $U$-Invariants (`arXiv:2405.07254v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of A. N. Panov, *"Equidimensional quiver representations and their
$U$-invariants"* (`arXiv:2405.07254v1`, *Journal of Algebraic Combinatorics*, 2025, DOI
`10.1007/s10801-025-01391-w`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

1. **Loop case in equation `(\ref{Pb-sal})` (`main.tex`, Section 3,
   line 437, `arXiv:2405.07254v1`)**:
   - **Note**: Equation `(\ref{Pb-sal})` defines
     $$\mathbb{P}_{s(\alpha)}(h) = \begin{cases} \varnothing, & \text{if } \alpha = \psi(s(\alpha)), \\ \mathbb{P}_{s(\alpha), \beta}(X_\alpha, X_\beta) \text{ where } \beta = \psi(s(\alpha)), & \text{if } \alpha \neq \psi(s(\alpha)). \end{cases}$$
     When $\alpha$ is a loop ($s(\alpha) = t(\alpha) = q$) with $\alpha = \psi(q)$, equation
     `(\ref{Sec-loop})` sets $\mathcal{S}_\alpha = \mathcal{S}^-(n)$, which has dimension
     $n(n + 1)/2$ rather than $n$, whereas $\mathbb{D}_\alpha$ has only $n$ elements and
     $\mathbb{P}_{t(\alpha)} = \varnothing$ by equation `(\ref{Pb-tal})`. In particular, for a
     quiver with a single vertex and a single loop $\alpha_1$ at $n = 2$ over $\mathbb{Q}$,
     $\mathrm{trdeg}_{\mathbb{Q}} \mathbb{Q}(\mathcal{H})^{U_Q} = \dim_{\mathbb{Q}} \mathcal{S} = 3$,
     whereas $|\mathbb{D}_{\alpha_1}| = 2$. In Example 3.8 (`main.tex`, line 678), the paper
     itself sets $\mathbb{P}_1 = \mathbb{P}(X_1, X_1)$ rather than $\varnothing$ for the loop
     $\alpha_1 = \psi(1)$.
   - **Counterexample and formalization**: In
     [FreeGenerators.lean](Papers/arxiv_2405_07254/FreeGenerators.lean), `loopErratumQuiver` (1 vertex, 1 loop $\alpha_1$),
     `loopErratumSelection` ($\psi(0) = \alpha_1$), and `loopErratum_card_sectionCoord_two`
     establish `Fintype.card (SectionCoord loopErratumQuiver loopErratumSelection 2) = 3` (whereas
     `Fintype.card (Fin 2) = 2` for $\mathbb{D}_{\alpha_1}$). Accordingly, `genPolyAux` uses the
     non-loop condition $s(\alpha) \neq t(\alpha) \wedge \psi(s(\alpha)) = \alpha$ (matching
     `inSectionCoord` and Example 3.8) so that $\mathbb{P}_{s(\alpha)} = \mathbb{P}(X_\alpha,
     X_\alpha)$ is included whenever $\alpha = \psi(s(\alpha))$ is a loop.

## Source & Attribution

- **Title**: *Equidimensional quiver representations and their $U$-invariants*
- **Author(s)**: A. N. Panov
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2405.07254 (`arXiv:2405.07254v1`); DOI: `10.1007/s10801-025-01391-w`; *Journal of Algebraic Combinatorics* (2025-02-22)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all definitions, lemmas, propositions, theorems, and Example 3.8 of
  `main.tex` (`arXiv:2405.07254v1`), including the matrix
  conjugacy slice (Section 1), the section subspace $\mathcal{S}$ and Zariski-density of
  $U_Q \cdot \mathcal{S}$ (Section 2, Proposition 2.1 and Corollary 2.2), and the explicit
  generating system $\bigcup_{\alpha \in A}(\mathbb{P}_\alpha \sqcup \mathbb{D}_\alpha)$ freely
  generating $K(\mathcal{H})^{U_Q}$ over any infinite field $K$ (Section 3, Lemmas 3.1–3.4,
  Propositions `prop-sal` and `prop-tal`, Theorem 3.7, and Example 3.8).

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1, anti-diagonal & anti-triangular subspaces ($\Lambda(n)$, $\mathcal{S}^+(n)$, $\mathcal{S}^-(n)$), $D_k(X)$ | [MatrixSlice.lean](Papers/arxiv_2405_07254/MatrixSlice.lean) | `IsAntiDiag`, `IsUpperAntiTriangular`, `IsLowerAntiTriangular`, `antiDiagSubmodule`, `upperAntiTriangularSubmodule`, `lowerAntiTriangularSubmodule`, `lowerLeftMinor`, `lowerLeftMinor_conj_upperUnitriangularGroup` |
| Section 1, Lemma 1.1 ($\mathrm{UT}(n)$-conjugacy slice) & triangular field transformations | [MatrixSlice.lean](Papers/arxiv_2405_07254/MatrixSlice.lean) | `exists_upperUnitriangularGroup_mul_inv_mem_antiDiag_of_ne_zero`, `EntryPrec`, `wellFounded_entryPrec`, `IsTriangularTransformFromVars`, `algEquivOfIsTriangularTransformFromVars` |
| Section 2, quiver representations $\mathcal{H}$, $\mathrm{GL}_Q$, $U_Q$, $K[\mathcal{H}]^{U_Q}$, $K(\mathcal{H})^{U_Q}$, $D_k(X_\alpha)$ | [QuiverAction.lean](Papers/arxiv_2405_07254/QuiverAction.lean) | `Quiver`, `RepSpace`, `GLQuiver`, `UTQuiver`, `glQuiverAct`, `utQuiverAct`, `polyInvariants`, `ratInvariants`, `minorDQuiver`, `minorDQuiver_mem_polyInvariants` |
| Section 2, section subspace $\mathcal{S} = \bigoplus_\alpha \mathcal{S}_\alpha$ and restriction map $\pi$ | [QuiverAction.lean](Papers/arxiv_2405_07254/QuiverAction.lean) | `sectionSubmodule`, `sectionSpace`, `inSectionCoord`, `SectionCoord`, `SectionPoly`, `SectionRatFunc`, `restrictPoly`, `restrictPoly_minorDQuiver` |
| Section 2, Proposition 2.1 ($U_Q \cdot \mathcal{S}$ Zariski-dense in $\mathcal{H}$) | [SectionRestriction.lean](Papers/arxiv_2405_07254/SectionRestriction.lean) | `minorOpenLocus`, `nonempty_minorOpenLocus`, `exists_utQuiver_smul_mem_sectionSpace`, `eq_zero_of_vanishes_on_utQuiver_orbit_sectionSpace` |
| Section 2, Corollary 2.2 (injectivity of $\pi$ and quotient representation $f / g$) | [SectionRestriction.lean](Papers/arxiv_2405_07254/SectionRestriction.lean) | `restrictPoly_injective_on_polyInvariants`, `exists_polyInvariants_div`, `restrictRat`, `restrictRat_injective`, `restrictRat_eq_div` |
| Section 3, bordered minors $M_{jk}(X)$ and $N_{jk}(X)$ (Lemma 3.1) | [BorderedMinors.lean](Papers/arxiv_2405_07254/BorderedMinors.lean) | `det_of_upperLeft_zero`, `det_of_lowerRight_zero`, `minorM`, `minorM_mul_left_of_isUpperUnitriangular`, `minorM_eq_zero_of_isUpperAntiTriangular`, `minorN`, `minorN_mul_right_of_isUpperUnitriangular`, `minorN_eq_zero_of_isLowerAntiTriangular` |
| Section 3, Cases 1–4 arrow-pair invariants $P_{ik}$, $R^-_{ik}$, $R^+_{ik}$ (Lemmas 3.1–3.4) | [ArrowInvariants.lean](Papers/arxiv_2405_07254/ArrowInvariants.lean) | `polyP`, `polyP_conj_upperUnitriangularGroup`, `polyP_of_isLowerAntiTriangular`, `polyP_of_isUpperAntiTriangular`, `polyRMinus`, `polyRMinus_conj_upperUnitriangularGroup`, `polyRMinus_of_isUpperAntiTriangular`, `polyRPlus`, `polyRPlus_conj_upperUnitriangularGroup`, `polyRPlus_of_isLowerAntiTriangular` |
| Section 3, triangular entry decompositions | [ArrowInvariants.lean](Papers/arxiv_2405_07254/ArrowInvariants.lean) | `IsTriangularEntry`, `isTriangularEntry_lowerLeftMinor`, `isTriangularEntry_minorM`, `isTriangularEntry_minorN`, `isTriangularEntry_minorBlockM`, `isTriangularEntry_minorBlockN` |
| Section 3, Lemmas 3.1(1)–3.4(1) (triangularity over companion matrix field) | [FreeGenerators.lean](Papers/arxiv_2405_07254/FreeGenerators.lean) | `isTriangularEntry_polyP_left`, `isTriangularEntry_polyP_right`, `isTriangularEntry_polyRMinus_left`, `isTriangularEntry_polyRPlus_right` |
| Section 3, Propositions `prop-sal` & `prop-tal`, Theorem 3.7 | [FreeGenerators.lean](Papers/arxiv_2405_07254/FreeGenerators.lean) | `IsIncidentSelection`, `genPolyAux`, `genPolyAux_mem_polyInvariants`, `genPoly`, `adjoin_range_restrictRat_genPoly_eq_top`, `restrictRatEquiv`, `isTranscendenceBasis_genPoly`, `algebraicIndependent_genPoly`, `adjoin_range_genPoly_eq_top`, `freeGeneratorsAlgEquiv` |
| Section 3, Example 3.8 & loop-case boundary witness | [FreeGenerators.lean](Papers/arxiv_2405_07254/FreeGenerators.lean) | `example38Quiver`, `example38Selection`, `example38_isIncidentSelection`, `example38_card_sectionCoord_two`, `example38AlgEquivTwo`, `loopErratumQuiver`, `loopErratumSelection`, `loopErratum_card_sectionCoord_two` |
