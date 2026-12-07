# Formalization of *Domains of quantum metrics on AF algebras* (`arXiv:2402.05520v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of *Domains of quantum metrics on AF algebras* by
Konrad Aguilar, Katrine von Bornemann Hjelmborg, and Frédéric Latrémolière (`arXiv:2402.05520v1`,
submitted 2024-02-08; published in *Oper. Theory Adv. Appl.*, vol. 307, Birkhäuser/Springer, Cham,
2025, pp. 1–14), compiled from `main3.tex`.

All definitions, lemmas, propositions, theorems, corollaries, and counterexamples are proved
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
additional axioms or `sorry`.

## Formalization Notes

The following two literal statement discrepancies were identified in the compiled LaTeX source
`main3.tex` (`arXiv:2402.05520v1`, submitted 2024-02-08) and resolved
with formal counterexamples and adjusted formulations under standard Lean axioms inside
`Papers/arxiv_2402_05520/StateDistance.lean`:

1. **Theorem 3.1 (`main3.tex:388-391`) — Missing unit-norm hypothesis
   $|\mu(\varphi_n)| = 1$ in the exact-equality clause**:
   - **Literal compiled claim**: Given $\mu, \nu \in S(A)$ agreeing on $A_n$ and satisfying
     $\mu(\varphi_n) = -\nu(\varphi_n)$, the final sentence asserts
     $mk_{L_\beta}(\mu, \nu) = 2\beta(n)$.
   - **Note**: From $\mu(\varphi_n) = -\nu(\varphi_n)$, the lower bound in
     `main3.tex:386` yields $\beta(n)|\mu(\varphi_n) - \nu(\varphi_n)| = 2\beta(n)|\mu(\varphi_n)|$,
     which equals $2\beta(n)$ only when $|\mu(\varphi_n)| = 1$ (tacitly assumed at
     `main3.tex:415`). If $|\mu(\varphi_n)| < 1$ — for instance when $\mu(\varphi_n) =
     \nu(\varphi_n) = 0$ — the strict inequality $mk_{L_\beta}(\mu, \nu) < 2\beta(n)$ can occur
     even for distinct states $\mu \ne \nu$.
   - **Formal counterexamples**:
     - `Papers.arxiv_2402_05520.state_calc_neg_without_unit_norm_counterexample`: exhibits
       distinct states $\mu = \tfrac{1}{2}(\delta_1 + \delta_{1/2})$ and
       $\nu = \tfrac{1}{2}(\delta_1 + \delta_0)$ on $C(\overline{\mathbb{N}}, \mathbb{C})$ with
       $\beta(k) = 2^{-k}$ and $n = 1$ satisfying all literal hypotheses of Theorem 3.1
       ($\mu \ne \nu$, agreement on $\mathcal{C}_1 = \mathbb{C}\mathds{1}$, and
       $\mu(\varphi_1) = 0 = -\nu(\varphi_1)$), yet $mk_{L_\beta}(\mu, \nu) = 1/4 < 1 = 2\beta(1)$.
     - `Papers.arxiv_2402_05520.state_calc_neg_without_unit_norm_diag_counterexample`: diagonal
       witness $\mu = \nu = \tau_v$ with $\tau_v(\varphi_1) = 0 = -\tau_v(\varphi_1)$ and
       $mk_{L_\beta}(\tau_v, \tau_v) = 0 < 2\beta(1)$.
   - **Formalization**: Adding the unit-norm hypothesis $\|\mu(\varphi_n)\| = 1$ yields
     $mk_{L_\beta}(\mu, \nu) = 2\beta(n)$, proved in
     `Papers.arxiv_2402_05520.mongeKantorovichEDist_state_calc_eq_two_mul` and
     `Papers.arxiv_2402_05520.mongeKantorovichDist_state_calc_eq_two_mul`. This hypothesis holds
     in the downstream application to pure states on $C(\overline{\mathbb{N}}, \mathbb{C})$
     (where $\delta_x(\varphi_n) = 1$ and $\delta_y(\varphi_n) = -1$ at `main3.tex:638`).

2. **Theorem 3.9 (unlabeled, `main3.tex:620-628`) — Missing distinctness hypothesis $x \ne y$**:
   - **Literal compiled claim**: For every $x, y \in \overline{\mathbb{N}}$,
     $mk_{L_\beta}(\delta_x, \delta_y) = 2\beta(\min\{1 - \log_2(y), 1 - \log_2(x)\})$ with
     $\log_2(0) = -\infty$.
   - **Note**: On the diagonal $x = y$, $mk_{L_\beta}(\delta_x, \delta_x) = 0$, whereas for
     $x = y = 1/2^{n-1}$ the right-hand side equals $2\beta(n) > 0$ (and for $x = y = 0$ the index
     $\min\{\infty, \infty\} = \infty$ lies outside the domain $\mathbb{N}$ of $\beta$). The
     paper's own proof (`main3.tex:630`) immediately assumes $x < y$.
   - **Formal counterexample**:
     `Papers.arxiv_2402_05520.evalState_distance_diag_counterexample` proves that for
     $\beta(k) = 2^{-k}$ and $x = y = 1 \in \overline{\mathbb{N}}$,
     $mk_{L_\beta}(\delta_1, \delta_1) = 0 \ne 1 = 2\beta(\min\{1 - \log_2(1), 1 - \log_2(1)\})$.
   - **Formalization**: Restricting to distinct points $x \ne y \in \overline{\mathbb{N}}$ yields
     the exact identity in
     `Papers.arxiv_2402_05520.mongeKantorovichDist_evalState_of_ne` and
     `Papers.arxiv_2402_05520.stateSpaceMetricSpace_dist_evalState_of_ne` (with explicit
     evaluations in `mongeKantorovichDist_evalState_quantizedInvPow` and
     `mongeKantorovichDist_evalState_quantizedZero`).

## Source & Attribution

- **Title**: *Domains of quantum metrics on AF algebras*
- **Author(s)**: Konrad Aguilar, Katrine von Bornemann Hjelmborg, Frédéric Latrémolière
- **Copyright**: Copyright © 2024 Konrad Aguilar, Katrine von Bornemann Hjelmborg, Frédéric
  Latrémolière (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.05520v1 (`arXiv:2402.05520v1`); *Oper. Theory Adv. Appl.*,
  307, Birkhäuser/Springer, Cham, 2025, 1–14.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2402_05520` and are exported through the
umbrella module [`Papers/arxiv_2402_05520.lean`](Papers/arxiv_2402_05520/):

- [`Defs.lean`](Papers/arxiv_2402_05520/Defs.lean): Section 1 definitions on canonical `Mathlib`, `TauCeti`, and
  `PaperLib` carriers (`CStarAlgebra`, `TauCeti.stateSpace`,
  `CStarAlgebra.ExtendedLipSeminorm`, `TauCeti.CStarConditionalExpectation`):
  - Definition 1.1 (`d:Statespace`): `mem_stateSpace_iff_positive_and_map_one`,
    `weakDualOfPositiveLinearMap`, `IsTracialState_mem_stateSpace`.
  - Definition 1.2 (`d:Comquametspa`): `selfAdjointDomain`, `selfAdjointSeminorm`,
    `dense_selfAdjointDomain_iff`, `IsClosedLSeminorm`,
    `mongeKantorovichEDist_eq_sSup_selfAdjointDomain`.
  - Definition 1.3 (`d:cond-exp`): `conditionalExpectation_idempotent`,
    `conditionalExpectation_norm_le`, `conditionalExpectation_bimodule`,
    `conditionalExpectation_isFaithful_iff`, `expectation_comp_eq_of_le`.
  - AF Lip-seminorm construction (`t:af-lip`): `afLipSeminorm`, `afStageLipSeminorm`,
    `isClosed_selfAdjointUnitBall_afLipSeminorm`, `afLipSeminorm_expectation_le`,
    `EquivalentLipSeminorm`.
- [`DomainDimension.lean`](Papers/arxiv_2402_05520/DomainDimension.lean): Theorem 1.4 and Section 2:
  - Theorem 1.4 (`t:af-lip`): `isClosedLSeminorm_afLipSeminorm`,
    `isClosedLSeminorm_afStageLipSeminorm`, Latrémolière's quantum bridge/trek/propinquity
    (`QuantumBridge`, `bridgeReach`, `bridgeHeight`, `bridgeLength`, `QuantumTrek`,
    `quantumPropinquity`), `quantumPropinquity_afStage_le_beta`, and
    `tendsto_quantumPropinquity_afStage_zero`.
  - Theorem 2.1 (`fd-qcms-thm`): `finiteDimensional_iff_domain_eq_top`.
  - Corollary 2.2 (`c:dom`): `finiteDimensional_iff_selfAdjointDomain_eq_top` and
    `finiteDimensional_iff_lipschitzSubmodule_eq_top`.
  - Lemma 2.3 (`l:af-domain`): `tendsto_norm_sub_expectation_zero`.
  - Theorem 2.4 (`t:af-domain`): `betaSeq`, `betaInftySeq`, `afLipSeminorm_betaSeq_self`,
    `afLipSeminorm_betaInftySeq_self`, `mem_selfAdjointDomain_betaSeq_self`,
    `not_mem_selfAdjointDomain_betaInftySeq_self`, `lipschitzSubmodule_betaSeq_ne_betaInftySeq`,
    and `not_equivalentLipSeminorm_betaSeq_betaInftySeq`.
- [`QuantizedInterval.lean`](Papers/arxiv_2402_05520/QuantizedInterval.lean): Quantized interval $\overline{\mathbb{N}}$
  and Section 3 orthogonal basis theory:
  - Compactness of `QuantizedInterval` and AF filtration `quantizedStageSubalgebra` ($\mathcal{C}_n$,
    Equation `(2.1)` / `eq:cn`), density `dense_iUnion_quantizedStageSubalgebra`.
  - Proposition 3.2 (`p:tracial-state`): `weightedTracialFunctional`, `weightedTracialState`,
    `weightedTracialFunctional_isTracialState`, `weightedTracialFunctional_isFaithful`,
    `weightedTracialFunctional_chiFunc`.
  - Characteristic and basis functions (`eq:phi`): `chiFunc`, `chiTailFunc`, `phiFunc`,
    `phiFunc_eq_one_sub_chiFunc_sub_sum`, `phiFunc_eq_chiTailFunc_sub_two_chiFunc`.
  - Lemma 3.3 (`l:chi-vhi`): `chiFunc_eq_linear_combination_phiFunc`.
  - Proposition 3.4 (`p:vhi-span`): `quantizedStageSubalgebra_toSubmodule_eq_span_phiFunc`.
  - Proposition 3.5 (`p:best-sequence`): `forall_weightedTracialFunctional_phiFunc_eq_zero_iff`,
    defining the dyadic weight `dyadicWeight` ($v_n = 2^{-n}$) and `dyadicTracialFunctional`.
  - Lemma 3.6 (`l:ortholemma`): `phiFunc_mul_phiFunc`, `phiFunc_mul_phiFunc_of_ne`,
    `phiFunc_mul_self`.
  - Theorem 3.7 (`t:ortho-basis`): `orthogonalBasis_quantizedStageSubalgebra`,
    `orthogonalBasis_quantizedStageSubalgebra_orthogonal`, `linearIndependent_phiFunc`.
- [`StateDistance.lean`](Papers/arxiv_2402_05520/StateDistance.lean): Section 3 state-distance bounds and explicit
  pure-state distances on $C(\overline{\mathbb{N}}, \mathbb{C})$:
  - Theorem 3.1 (`t:state-calc`): `mongeKantorovichEDist_state_calc_bounds`,
    `mongeKantorovichDist_state_calc_bounds`, and the repaired exact-equality results
    `mongeKantorovichEDist_state_calc_eq_two_mul`, `mongeKantorovichDist_state_calc_eq_two_mul`.
  - Explicit $\tau_v$-preserving conditional expectations `quantizedStageExpectation` and
    `quantizedAFExpectation`, with `quantizedStageExpectation_isTracePreserving`,
    `quantizedStageExpectation_phiFunc_eq_self`, and `quantizedStageExpectation_phiFunc_eq_zero`.
  - End of Section 2 coordinate example $p_1(x) = x$: `identityCoordFunc`,
    `identityCoordFunc_not_mem_iUnion_quantizedAFSeq`, `afLipSeminorm_betaSeq_identityCoordFunc`,
    `afLipSeminorm_betaInftySeq_identityCoordFunc`, `classicalLipSeminorm`,
    `classicalLipSeminorm_identityCoordFunc`.
  - Lemma 3.8 (`l:`): `quantizedAFLipSeminorm`, `isClosedLSeminorm_quantizedAFLipSeminorm`,
    `quantizedAFLipSeminorm_phiFunc`.
  - Theorem 3.9 (`main3.tex:620-645`): `evalState`, `quantizedIndex`,
    `quantizedIndex_eq_one_sub_logb`, `mongeKantorovichDist_evalState_of_ne`,
    `mongeKantorovichDist_evalState_quantizedInvPow`,
    `mongeKantorovichDist_evalState_quantizedZero`, and
    `stateSpaceMetricSpace_dist_evalState_of_ne`.
  - Formal counterexamples for the two minor statement omissions documented in
    [Formalization Notes](#formalization-notes): `state_calc_neg_without_unit_norm_counterexample`,
    `state_calc_neg_without_unit_norm_diag_counterexample`, and
    `evalState_distance_diag_counterexample`.

## Notes on Scope

Two minor missing hypotheses in the literal statements of Theorem 3.1 (`main3.tex:388-391`,
unit-norm condition $\|\mu(\varphi_n)\| = 1$ for exact equality) and Theorem 3.9
(`main3.tex:620-628`, distinctness $x \ne y$) are documented in [Formalization Notes](#formalization-notes), together
with formal counterexamples and adjusted formulations that carry through every downstream result. The
closing remark at `main3.tex:647` noting that Theorem 3.1 also recovers the Cantor-space theorem of
Aguilar–Latrémolière (2015) is prose commentary with no statement or proof in `main3.tex`.
