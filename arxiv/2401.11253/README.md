# Maximum Likelihood Estimators of Quantum Probabilities (`arXiv:2401.11253v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mirko Navara and Jan Ševic, *"Maximum Likelihood Estimators of Quantum
Probabilities"* (`arXiv:2401.11253v1`).

## Source & Attribution

- **Title**: *Maximum Likelihood Estimators of Quantum Probabilities*
- **Author(s)**: Mirko Navara, Jan Ševic
- **Copyright**: Copyright © 2024 Mirko Navara, Jan Ševic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.11253 (`arXiv:2401.11253v1`); arXiv quant-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, examples, figures (Figs. 1–9), and
theorems in `main.tex` (`arXiv:2401.11253v1`) are formalized in
`namespace Papers.arxiv_2401_11253` with zero `sorry`s, strictly **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), and without additional external axioms or
megatheorems.

Where the informal text omits hypotheses (existence of a probability state or a state strictly
positive on observed outcomes), states an over-broad boundary reduction (`n(x) = 0`), or states
slightly imprecise bounds on acyclic chain elimination (`B_i ∩ B_j = ∅` for all `i ≠ j`,
degree `m` vs. Fibonacci degree `F_{m+1}`, and univariate vs. joint `[0, 1]^m` uniqueness), the
formalized theorems carry sharp hypotheses and verified counterexamples are proved in
`Papers/arxiv_2401_11253/Errata.lean` and documented in [Formalization Notes](#formalization-notes).

## Canonical Upstream Carriers Reused

- **Hypergraphs, girth, acyclicity, and walks**: `Hypergraph`, `Hypergraph.IsLinear`,
  `Hypergraph.egirth`, `Hypergraph.IsAcyclic`, `Hypergraph.Walk.IsCycle`,
  `Hypergraph.IsConnected`, and `Hypergraph.Iso` from `Mathlib.Combinatorics.Hypergraph.Basic`,
  `PaperLib.Combinatorics.Hypergraph.Girth`, and `PaperLib.Combinatorics.Hypergraph.BergePath`.
- **Orthoposets and orthomodular structures**: `Orthoposet`, `OrthomodularPoset`,
  `Orthoposet.Orthogonal`, `OrthomodularPoset.orthJoin`, and `ModularM` from
  `PaperLib.Order.Orthoposet.Constructions`, instantiated on `Bool × ModularM (Fin 2 ⊕ Fin 2)`
  for the motivating example (Fig. 1).
- **Information-theoretic convexity & analysis**: `InformationTheory.sum_mul_log_div_le`,
  `InformationTheory.sum_mul_log_div_eq_iff`, `strictConcaveOn_log_Ioi`,
  `IsLocalMax.hasDerivAt_eq_zero`, and `intermediate_value_Icc`.
- **Algebraic elimination & irreducibility**: `Nat.fib`, univariate `Polynomial`, `ZMod 3`, and
  Gauss's Lemma (`Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast`).

## Module Inventory

| Module | Paper Section(s) / Reference(s) | Key Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2401_11253/Greechie.lean` | Sec. 3, Remark 1, Sec. 4 | Outcome hypergraphs, `(G1)`/`(G2)` linear Greechie OMP/OML (`IsLinearGreechieOMP`, `IsLinearGreechieOML`), `IsProb`, `ProbState`, `OrthoposetProbState`, orthomodular shared-complement laws, `classicalHypergraph`, `singleOutcome`, Remark 1 on `Bool` |
| `Papers/arxiv_2401_11253/Likelihood.lean` | Sec. 4, Eq. (6), Lemma 1, Sec. 10 | `likelihood` (Eq. (6)), `logLikelihood`, `IsMLE`, compactness existence `exists_isMLE_iff_exists_isProb`, log-likelihood equivalence, strict-concavity uniqueness, Lemma 1 (`sum_mul_log_le_empirical`), classical MLE |
| `Papers/arxiv_2401_11253/HorizontalSum.lean` | Sec. 5 (Eqs. (7)–(9)), Sec. 8 | `horizontalSum`, `subsetCount`, likelihood factorization, independent decomposition for quantum & classical horizontal sums |
| `Papers/arxiv_2401_11253/DirectProduct.lean` | Sec. 7, Eqs. (13)–(14) | `directProd`, `factorProb`, `condProb`, state gluing `isProb_directProd_glue`, two-step MLE decomposition |
| `Papers/arxiv_2401_11253/Constructible.lean` | Sec. 9, Sec. 10 | `IsConstructible` (Janowitz class), isomorphism invariance `IsConstructible.of_iso`, positive state & unique MLE existence, 1- and 2-block linear Greechie constructibility |
| `Papers/arxiv_2401_11253/MotivatingExample.lean` | Sec. 2, Sec. 3 (Fig. 1), Sec. 6–7 (Fig. 2) | `MotivatingOutcome`, `motivatingHypergraph`, `mo2Hypergraph`, horizontal-sum/product decompositions, `Bool × ModularM (Fin 2 ⊕ Fin 2)` state extension, closed-form two-step MLE for `n(e) > 0` and `n(e) = 0` |
| `Papers/arxiv_2401_11253/NonConstructible.lean` | Sec. 10, Figs. 3–5 | `piHypergraph`, `not_isConstructible_piHypergraph`, edge/vertex minimality (`V.ncard ≤ 6` constructible), `piTwoHypergraph`, `simplifiedPiHypergraph`, positive state & unique MLE existence |
| `Papers/arxiv_2401_11253/PiTwoQuadratic.lean` | Sec. 10 lines 715–822 | Quadratic elimination (`piTwoQuadA/B/C`, `piTwoSplitC2`, `piTwoSplitC1`), unique root in `(0, 1)` & `[0, 1]`, closed-form `piTwoMLEProb` optimality and ratio identities |
| `Papers/arxiv_2401_11253/AcyclicChains.lean` | Sec. 10 lines 830–831 | `IsChainBlocks`, `chainHypergraph`, leaf-peeling cycle exclusion `exists_two_other_edges_of_mem_edges_isCycle`, acyclicity, linear Greechie OML verification, unique MLE existence |
| `Papers/arxiv_2401_11253/ChainSplitting.lean` | Sec. 10 lines 823–836 | Horizontal-sum vertex-splitting equivalence `logLikelihood_chainHypergraph_eq_splitLogLikelihood`, Lemma-1 sufficiency, 1D perturbation KKT necessity, boundary non-optimality, unique existence in `[0, 1]^m` |
| `Papers/arxiv_2401_11253/ChainElimination.lean` | Sec. 10 lines 830–978, Figs. 6–9 | `chainElimPoly` and exact Fibonacci degree `Nat.fib (m + 1)` (`chainElimPoly_natDegree_eq_fib`), structural non-constructibility, `chainShortHypergraph` (Fig. 6), `combHypergraph` (Fig. 8), `fourCycleHypergraph` (Fig. 9, `egirth = 4`) |
| `Papers/arxiv_2401_11253/Errata.lean` | Sec. 4, Sec. 10 | Verified counterexamples for stateless/forced-zero Greechie OMPs, `n(x) = 0` boundary failure on `piHypergraph`, and degree-5 irreducible / 3-root 5-block chain `chain5Blocks` |
| `Papers/arxiv_2401_11253.lean` | — | Top-level re-export umbrella importing all 12 formalization modules |

## Formalization Notes

Source: Mirko Navara and Jan Ševic, *"Maximum Likelihood Estimators of Quantum Probabilities"*,
`arXiv:2401.11253v1`, `main.tex`. All counterexamples and repaired
statements below are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) in `Papers/arxiv_2401_11253/Errata.lean` and the companion modules.

### 1. General Existence and Positivity of MLEs on Finite Greechie Diagrams

- **Source reference**: `main.tex` Section 4 (lines 330–335) and Section 10 (line 985).
- **Source statement**: Line 330 asserts *"The maximum likelihood is positive and then we may
  equivalently maximize the log-likelihood"*, and line 985 concludes *"For the general case, MLE
  exists and can be approximated numerically"* (referring to finite Greechie diagrams /
  orthomodular posets).
- **Discrepancy**: Finite linear Greechie orthomodular poset diagrams (`IsLinearGreechieOMP`,
  satisfying `(G1)` and Berge girth `≥ 4`) need not admit any probability assignment at all; and
  even when a probability assignment exists, every probability assignment can force a fixed
  outcome to have probability `0`, making the likelihood `0` for every state when `n(x) > 0`.
- **Repaired formal statements**:
  - `Papers.arxiv_2401_11253.exists_isMLE_iff_exists_isProb` (`Likelihood.lean`): on any finite hypergraph, an MLE exists
    for `n` if and only if there exists at least one probability assignment `IsProb H p`.
  - `Papers.arxiv_2401_11253.IsMLE.likelihood_pos_of_exists_pos` and `Papers.arxiv_2401_11253.isMLE_iff_isMaxOn_logLikelihood` (`Likelihood.lean`):
    strict positivity of maximum likelihood and equivalence with log-likelihood maximization hold
    under the assumption that there exists `p₀` with `IsProb H p₀` and `∀ x ∈ V(H), 0 < n x → 0 < p₀ x`.
- **Verified counterexamples (`Errata.lean`)**:
  - `Papers.arxiv_2401_11253.statelessGridHypergraph` (`Fin 4 × Fin 3`, `4` row blocks of size `3` and `3` column blocks
    of size `4`): proved to satisfy `IsLinearGreechieOMP` (`4 ≤ egirth`, `(G1)`, linearity) while
    admitting no probability assignment (`Papers.arxiv_2401_11253.not_exists_isProb_statelessGridHypergraph`, `4 ≠ 3` sum
    contradiction) and hence no MLE (`Papers.arxiv_2401_11253.not_exists_isMLE_statelessGridHypergraph`).
  - `Papers.arxiv_2401_11253.forcedZeroGridHypergraph` (`(Fin 3 × Fin 3) ⊕ Unit`, `10` vertices, `3` row blocks and `3`
    column blocks): proved to satisfy `IsLinearGreechieOMP` and admit probability states, yet every
    valid probability state satisfies `p (.inr ()) = 0`, so whenever `0 < n (.inr ())` every
    probability state has `likelihood = 0` (`Papers.arxiv_2401_11253.exists_isProb_and_eq_zero_forcedZeroGridHypergraph`,
    `Papers.arxiv_2401_11253.likelihood_eq_zero_forcedZeroGridHypergraph`).

### 2. Boundary Maxima When an Observed Outcome Has Zero Frequency (`n(x) = 0`)

- **Source reference**: `main.tex` Section 4 (line 338 and footnote 4, lines 337–340).
- **Source statement**: *"If the absolute frequency `n(x) = 0` for some outcome `x`, its
  probability `p(x)` will not occur in the formula for likelihood. Maximal likelihood is achieved
  for `p(x) = 0` (leaving maximum freedom for the probabilities of other outcomes) and we may omit
  such outcomes in our analysis."*
- **Discrepancy**: In coupled quantum blocks, setting `p(x) = 0` tightens the normalization sum of
  every operation containing `x`, which can *decrease* the probability budget available for
  positive-count outcomes in intersecting blocks. On `piHypergraph` (`Fin 7`, Fig. 3),
  forcing `p(3) = 0` forces `p(2) + p(4) = 1`, whereas allowing `p(3) > 0` decreases `p(2) + p(4)`
  and increases `p(0) + p(1)` and `p(5) + p(6)`.
- **Repaired formal statements**:
  - General closed-form chain and `Π`-model results (`NonConstructible.lean`, `PiTwoQuadratic.lean`,
    `AcyclicChains.lean`, `ChainSplitting.lean`) explicitly assume `∀ x ∈ V(H), 0 < n x`, matching
    the convention at line 340.
  - Where an outcome `e` forms a singleton direct factor (`motivatingHypergraph`), setting
    `p(e) = 0` when `n(e) = 0` *does* yield the unique MLE, formalized in
    `Papers.arxiv_2401_11253.isMLE_motivatingHypergraph_iff_of_countE_eq_zero` (`MotivatingExample.lean`).
- **Verified counterexample (`Errata.lean`)**:
  - `Papers.arxiv_2401_11253.piHypergraph_zero_count_boundary_counterexample`: on the linear Greechie OML `piHypergraph`
    with counts `n = ![1, 1, 1, 0, 1, 1, 1]` (`n 3 = 0`), every probability assignment `p` with
    `p 3 = 0` satisfies `likelihood piHypergraph n p ≤ 1 / 1024`, whereas
    `pBetter = ![3 / 8, 3 / 8, 1 / 4, 1 / 2, 1 / 4, 3 / 8, 3 / 8]` satisfies `IsProb` and attains
    `likelihood piHypergraph n pBetter = 81 / 65536 > 1 / 1024`. Hence no state with `p 3 = 0` is
    an MLE.

### 3. Acyclic Chain Disjointness, Elimination Degree, and Univariate Root Multiplicity

- **Source reference**: `main.tex` Section 10 (lines 830–837).
- **Source statements & discrepancies**:
  1. **Non-adjacent disjointness (lines 830–831)**: The text writes *"B_i ∩ B_{i+1} = {y_i} for
     all but the last B_i, y_i ≠ y_j, and B_i ∩ B_j = ∅ for i ≠ j"*, omitting the non-adjacency
     condition `|i - j| ≥ 2`. Adjacent intersections cannot both equal `{y_i}` and `∅` for `m ≥ 1`
     (`Papers.arxiv_2401_11253.not_exists_chain_of_all_ne_disjoint` in `Errata.lean`; repaired via `i.1 + 2 ≤ j.1` in
     `IsChainBlocks`, `AcyclicChains.lean`).
  2. **Fibonacci elimination degree `F_{m+1}` vs. `m` (lines 831–832, 837)**: The text claims
     that eliminating `m` splitting parameters produces a univariate polynomial equation of degree
     `m`. Successive substitution yields exact degree `F_{m+1}` (`Papers.arxiv_2401_11253.chainElimPoly_natDegree_eq_fib`
     in `ChainElimination.lean`), which equals `m` for `m ∈ {1, 2, 3}` (`F_2 = 1, F_3 = 2, F_4 = 3`,
     covering Figs. 1, 4, and 6), but gives `F_5 = 5 > 4`
     for the four-parameter chain (Fig. 7, `m = 4`).
  3. **Univariate root multiplicity in `[0, 1]` (line 834)**: Immediately after eliminating to a
     univariate polynomial, the text remarks *"As we are maximizing a strictly concave function,
     there is exactly one solution in interval [0, 1]"*. Strictly concave uniqueness holds for the
     joint system in `[0, 1]^m` (`Papers.arxiv_2401_11253.existsUnique_chainSplitSolution` in `ChainSplitting.lean`),
     whereas the eliminated univariate polynomial in `c₀` can admit multiple roots inside `(0, 1)`
     corresponding to intermediate parameters `c_k` leaving `[0, 1]`.
- **Verified counterexamples (`Errata.lean`)**:
  - `Papers.arxiv_2401_11253.chain5Blocks` on `Fin 12` (`m = 4` splitting parameters, proved `IsChainBlocks` and
    `IsLinearGreechieOML`) with positive sample frequencies `chain5Counts` (`a = ![2, 1, 2, 1, 2]`,
    `b = ![1, 2, 1, 2]`):
    - `Papers.arxiv_2401_11253.chain5_elimPoly_degree_five_irreducible`: `(chainElimPoly a b).natDegree = 5` and
      `chainElimPoly a b = -2 * P5Int`, where
      `P5Int = 250 X^5 + 1245 X^4 + 74 X^3 - 2876 X^2 + 2012 X - 385` is primitive and irreducible
      over `ZMod 3`, `ℤ`, and `ℚ` (via Gauss's Lemma); consequently, **no** nonzero rational
      polynomial of degree `≤ 4` vanishes at the unique MLE parameter `c₀(0)`.
    - `Papers.arxiv_2401_11253.chain5_elimPoly_three_roots_in_Ioo`: intermediate value sign changes at `0`, `21/50`, `1/2`,
      and `1` (`-385`, `25501/125000`, `-25/8`, `320`) establish **three** distinct roots of
      `chainElimPoly a b` in `(0, 1)`.
