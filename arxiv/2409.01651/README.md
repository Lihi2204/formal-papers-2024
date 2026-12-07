# Formalization of `arXiv:2409.01651v1`: Improved Fewnomial Upper Bounds from Wronskians and Dessins d'Enfant

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Boulos El Hilany and Sébastien Tavenas, *"Improved fewnomial upper bounds
from Wronskians and dessins d'enfant"* (`arXiv:2409.01651v1`, compiled English LaTeX source
`trinomial_t-nomial.tex` with figures `Fleches_cropped.pdf`,
`TypeIa.tex`, `TypeIb.tex`, `type-II.tex`, and `fig-colored_graph.tex`; the uncompiled orphan
draft `With_Phi.tex` is not part of the compiled preprint).

## Formalization Notes

All compiled claims in `trinomial_t-nomial.tex` (`arXiv:2409.01651v1`,
Boulos El Hilany & Sébastien Tavenas, *"Improved fewnomial upper bounds from Wronskians and dessins
d'enfant"*) are formalized in `Papers.arxiv_2409_01651` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Two omitted non-degeneracy / topological hypotheses in the
compiled statements require mild repairs (each verified with explicit genuine-carrier
counterexamples in [`Errata.lean`](Papers/arxiv_2409_01651/Errata.lean)).

---

### 1. Non-identically-zero condition in Theorem 1.2 and Proposition 4.1

* **Source locations**: `trinomial_t-nomial.tex:191–194` and
  `trinomial_t-nomial.tex:433–439`.
* **Note**:
  1. Theorem 1.2 asserts that for arbitrary $P, Q \in \mathbb{R}[x]$ and $\alpha, \beta \in
     \mathbb{R}$, $x^\alpha (1 - x)^\beta P(x) - Q(x)$ has at most $\deg P + \deg Q + 2$ roots
     in $]0, 1[$, without excluding the identically-vanishing case $x^\alpha (1 - x)^\beta P(x)
     \equiv Q(x)$ on $]0, 1[$.
  2. Proposition 4.1 likewise asserts for *every* parameter
     tuple $\bm{p} \in M_{r, s}$ (where only $\bm{a} \neq 0$ and $\bm{b} \neq 0$ are required) that
     there exists $\bm{q} \in \mathbb{Q}^{r + s + 4} \cap M_{r, s}$ with odd-numerator,
     odd-denominator exponents $\alpha, \beta$ satisfying
     $\#\{x \in ]0, 1[ \mid \phi_{\bm{p}}(x) - 1 = 0\} \le \#\{x \in ]0, 1[ \mid \phi_{\bm{q}}(x)
     - 1 = 0\}$. Although the proof at line 443 adds *"As the result becomes trivial otherwise, we
     assume that $\phi_{\bm{c}}$ is not constant"*, the statement at lines 433–439 omits
     $\phi_{\bm{p}} \not\equiv 1$, and when $\phi_{\bm{p}} \equiv 1$ on $]0, 1[$ the left-hand side
     is infinite while odd-parity rationals at $r = s = 0$ yield at most $2$ roots.
* **Verified counterexamples (`Errata.lean`, standard Lean axioms)**:
  * `Papers.arxiv_2409_01651.degenerate_twoTerm_counterexample`: $(P, Q, \alpha, \beta) =
    (1, 1, 0, 0)$ satisfies $P \neq 0$, $Q \neq 0$, and `twoTermZeroSet 1 1 0 0 = Set.Ioo 0 1`,
    so the zero set is infinite (`encard = ⊤ > 2`) and contains explicit finite subsets of size
    `3 = deg P + deg Q + 3`.
  * `Papers.arxiv_2409_01651.posDeg_twoTerm_counterexample`: $(P, Q, \alpha, \beta) =
    (1, X - X^2, 1, 1)$ satisfies $P \neq 0$, $Q \neq 0$, $\mathrm{IsCoprime}\, P\, Q$,
    $\deg Q = 2$, and $\alpha = \beta = 1 \neq 0$, yet `twoTermZeroSet` is all of $]0, 1[$ and
    contains explicit finite subsets of size `5 = deg P + deg Q + 3`.
  * `Papers.arxiv_2409_01651.analytic_to_rational_deg_zero_counterexample` and
    `Papers.arxiv_2409_01651.not_exists_odd_rational_phiOneSet_ge`: at $r = s = 0$, the tuple
    $(1, 1, 0, 0) \in M_{0, 0}$ has `phiOneSet (C 1) (C 1) 0 0 = Set.Ioo 0 1` (`encard = ⊤`),
    whereas Rolle's theorem (`finite_phiOneSet_const_of_ne_zero`) forces every rational tuple
    $(a_0, b_0, \alpha, \beta) \in \mathbb{Q}^4 \cap M_{0, 0}$ with odd-numerator,
    odd-denominator exponents (`HasOddNumDen`) to have a finite level-$1$ set of cardinality at
    most $2 < \top$.
* **Resolution in the formalization**: `analytic_to_rational`
  ([`AnalyticPerturbation.lean`](Papers/arxiv_2409_01651/AnalyticPerturbation.lean)), `ncard_twoTermFun_le`,
  `ncard_phi_sub_one_le`, `multiplicitySumOnIoo_twoTermFun_le` ([`MainTheorem.lean`](Papers/arxiv_2409_01651/MainTheorem.lean))
  explicitly take the non-identically-zero hypothesis
  `∃ x ∈ Set.Ioo (0 : ℝ) 1, twoTermFun P Q α β x ≠ 0` (or the equivalent
  `Q.eval x ≠ 0 ∧ x ^ α * (1 - x) ^ β * P.eval x / Q.eval x ≠ 1` in
  `ncard_phi_sub_one_le_of_ne_one`). All downstream results including Theorem 1.1
  (`ncard_posSolSetGen_le`, `ncard_posSolSetMvPoly_le`) hold cleanly with non-identically-zero
  trinomial / nonzero polynomial `g`.

---

### 2. Disconnectedness of $\varphi^{-1}(\mathbb{RP}^1)$ for general coprime $A, B \in \mathbb{R}[X]$

* **Source location**: `trinomial_t-nomial.tex:301–302, 328`.
* **Note**: Section 3 defines $\Gamma := \varphi^{-1}(\mathbb{RP}^1) \subset \mathbb{CP}^1$
  for an arbitrary coprime pair $A, B \in \mathbb{R}[X]$ ($\varphi = A / B$) and treats $\Gamma$
  as a connected graph whose complement components $\mathbb{CP}^1 \setminus \Gamma$ are
  topological open disks (so each boundary is a single oriented cycle obeying the cycle rule). When
  $\varphi$ has non-real critical values or poles/zeros near the real locus, $\Gamma$ can be
  disconnected (possessing isolated ovals around non-real poles or zeros), and the surrounding
  component of $\mathbb{CP}^1 \setminus \Gamma$ can be annular rather than a topological disk.
* **Verified counterexamples (`Errata.lean`, standard Lean axioms)**:
  * Setting $P(X) = 100(X^2 + 1) + (1 - X)$, $Q(X) = 100(X^2 + 1)$,
    $A(X) = X(1 - X)P(X)$, and $B(X) = Q(X)$ gives coprime real polynomials
    (`isCoprime_disconnectedDessinA_B`) of the odd-exponent rational form $X^1(1 - X)^1 P^1 / Q^1$
    (`disconnectedDessin_odd_power_form`).
  * `Papers.arxiv_2409_01651.not_isConnected_disconnectedDessinSet` and
    `Papers.arxiv_2409_01651.connectedComponentIn_I_ne_infty_disconnectedDessinSet` prove that
    $\Gamma = \widehat{\varphi}^{-1}(\mathbb{RP}^1)$ is disconnected in $\mathbb{CP}^1$, with the
    pole $i \in \Gamma$ separated from $\mathbb{RP}^1 \subseteq \Gamma$ by the circle
    `upperSeparatingCircle` ($\|z - i\| = 1/5$, on which `im_div_ge_on_sphere_I` bounds
    $\mathrm{Im}(A(z)/B(z)) \ge 149/750 > 0$).
  * `Papers.arxiv_2409_01651.not_isConnected_compl_annularComplementComponent` and
    `Papers.arxiv_2409_01651.connectedComponentIn_compl_annularComplementComponent_ne` prove that
    the connected component `annularComplementComponent` of $\mathbb{CP}^1 \setminus \Gamma$
    containing $\|z - i\| = 1/5$ has a disconnected complement in $\mathbb{CP}^1$, so it is not
    homeomorphic to an open disk.
* **Resolution in the formalization**: Rather than assuming $\varphi^{-1}(\mathbb{RP}^1)$ is
  globally connected, [`RationalSlitGraphBase.lean`](Papers/arxiv_2409_01651/RationalSlitGraphBase.lean)–[`RationalDessinExtract.lean`](Papers/arxiv_2409_01651/RationalDessinExtract.lean)
  construct the slit-sphere planar ribbon graph `Φ.slitSphereRG` over $\mathbb{CP}^1$, delete all
  non-real slit edges (`realFullRG`), and extract specifically the connected planar ribbon-graph
  component `Φ.realComponentRG (Φ.srcEastDart 0)` containing $\mathbb{RP}^1$ (`realComponentDessin`).
  Its genus is proved to be $0$, every face is bounded by a single cycle obeying `p → q → r → p`,
  all $]0, 1[$ roots of $\varphi - 1$ lie on the real circle inside `realComponentRG`, and every
  special vertex of `realComponentRG` outside $\{0, 1, \infty\}$ corresponds injectively (`vertexProj`)
  to a root of $P$ or $Q$ with multiplicity divisible by $2m$, yielding the full bound
  `ncard_odd_rational_twoTermFun_le` without assuming global connectedness of $\varphi^{-1}(\mathbb{RP}^1)$.

## Source & Attribution

- **Title**: *Improved fewnomial upper bounds from Wronskians and dessins d'enfant*
- **Author(s)**: Boulos El Hilany, Sébastien Tavenas
- **Copyright**: Copyright © 2024 Boulos El Hilany, Sébastien Tavenas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.01651 (`arXiv:2409.01651v1`); arXiv math.AG
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

* **Coverage & statement repairs**: All compiled theorems, propositions, lemmas, definitions,
  comparisons (Table 1), and figure-driven dessin constructions in `trinomial_t-nomial.tex` are
  formalized in `namespace Papers.arxiv_2409_01651`. Two minor statement omissions in the
  preprint (`\label{Main.Th}`, and global connectedness of
  $\varphi^{-1}(\mathbb{RP}^1)$ in `\label{sec:dessins}`) are repaired cleanly and backed by
  genuine-carrier counterexamples in [Formalization Notes](#formalization-notes) and [`Errata.lean`](Papers/arxiv_2409_01651/Errata.lean).
* **Joint non-vacuity and sharpness**: Explicitly inhabited by
  `exists_twoTermFun_sharpness_witness` (`x(1-x) - 3/16 = 0` attains exact equality `2`),
  `exists_triangle_posSolSetGen_witness`, `exists_posSolSetGen_nonvacuity_witness`, and
  `exists_posSolSetMvPoly_nonvacuity_witness` (`u^2 + v^2 - 1/2 = u + v - 1 = 0` with unique
  positive solution `(1/2, 1/2)`).

## Main Results & Source Correspondence

| Compiled Source Item (`trinomial_t-nomial.tex`) | Lean Declaration(s) (`Papers.arxiv_2409_01651`) | Module |
|:--- |:--- |:--- |
| Theorem 1.1 (`\label{MAIN.TH}`, line 150): $\mathcal{S}_+(3, t) \le t^3/3 - 3t^2/2 + 25t/6 - 3$ | `ncard_posSolSetGen_le`, `ncard_posSolSetMvPoly_le`, `ncard_zeros_betaSum_le`, `multiplicitySumOnIoo_betaSum_le` | [`MainTheorem.lean`](Papers/arxiv_2409_01651/MainTheorem.lean) |
| Table 1 (`\label{tab:comparisons}`, lines 159–176) & comparisons with LRW03, KPT15, MR23 | `fewnomialUpperBoundNat_{three,four,five,six,ten}`, `fewnomialUpperBound_{three,four,five,six,ten}`, `liRojasWangBound_{three..ten}`, `koiranPortierTavenasBound_{three..ten}`, `mullerRegensburgerBound_{three..ten}`, `fewnomialUpperBound_{le,lt}_liRojasWang`, `fewnomialUpperBound_lt_koiranPortierTavenas`, `fewnomialUpperBound_{le,lt}_mullerRegensburger` | [`FewnomialReduction.lean`](Papers/arxiv_2409_01651/FewnomialReduction.lean) |
| Theorem 1.2 (`\label{Main.Th}`, line 191): roots of $x^\alpha (1 - x)^\beta P - Q$ on $]0, 1[$ (with `≢ 0` repair; see `## Formalization Notes`) | `ncard_twoTermFun_le`, `ncard_phi_sub_one_le`, `ncard_phi_sub_one_le_of_ne_one`, `ncard_phiParam_sub_one_le`, `multiplicitySumOnIoo_twoTermFun_le` | [`MainTheorem.lean`](Papers/arxiv_2409_01651/MainTheorem.lean) |
| Collinear vs triangular reduction & monomial diffeomorphism (`\label{Main_Poly}`, lines 215–231) | `ncard_posSolSetGen_collinear_le`, `monomialCoordEquiv`, `posSimplexEquivIoo`, `ncard_posSolSetGen_le_or_exists_betaSum`, `exists_posSolSetGen_eq_posSolSetMvPoly` | [`FewnomialReduction.lean`](Papers/arxiv_2409_01651/FewnomialReduction.lean) |
| Wronskian polynomial factorization & Lemma 2.1 (`\label{L:Recursion}`, lines 232–290) | `wronskianW`, `wronskianR`, `smoothWronskian_betaTerm_eq_wronskianPoly`, `multiplicitySumOnIoo_wronskianW_le`, `multiplicitySumOnIoo_wronskianR_le`, `multiplicitySumOnIoo_betaSum_le_of_wronskianR_sub_one_le` | [`WronskianRecursion.lean`](Papers/arxiv_2409_01651/WronskianRecursion.lean) |
| Section 3 real dessins, cycle rule & Fig. 1 (`\label{sec:dessins}`, lines 297–333; connected component extraction per `## Formalization Notes`) | `DessinLabel`, `CombinatorialDessin`, `cycle_rule`, `sum_half_vertexDegree_p_eq_q`, `sum_half_vertexDegree_q_eq_r`, `HalfDessin`, `HalfDessin.toCombinatorialDessin`, `CombinatorialDessin.isoToHalfToCombinatorial` | [`RealDessin.lean`](Papers/arxiv_2409_01651/RealDessin.lean), [`HalfDessin.lean`](Papers/arxiv_2409_01651/HalfDessin.lean), [`HalfDessinEquiv.lean`](Papers/arxiv_2409_01651/HalfDessinEquiv.lean) |
| Definitions 3.1 & 3.2 (`\label{Def_Neighbors}`, lines 334–357) | `CombinatorialDessin.{IsSpecial, IsRealVertex, IsNode, AreNeighbors, RealInterval, IsSimpleDessin, IsSimpleWrt}` | [`RealDessin.lean`](Papers/arxiv_2409_01651/RealDessin.lean) |
| Type (I)/(II) surgeries & Figures 2–4 | `splitRG`, `contractRG`, `normalizeTypeI`, `reduceTypeII` | [`SplitRibbonGraph.lean`](Papers/arxiv_2409_01651/SplitRibbonGraph.lean), [`ContractRibbonGraph.lean`](Papers/arxiv_2409_01651/ContractRibbonGraph.lean), [`DessinSurgeryTypeI.lean`](Papers/arxiv_2409_01651/DessinSurgeryTypeI.lean), [`DessinSurgeryTypeII.lean`](Papers/arxiv_2409_01651/DessinSurgeryTypeII.lean) |
| Lemma 3.3 (`\label{lem:to_simple}`, line 406): reduction to simple dessins | `exists_simpleWrt_of_dvd_special_degrees` | [`SimpleDessinReduction.lean`](Papers/arxiv_2409_01651/SimpleDessinReduction.lean) |
| Proposition 4.1 (`\label{prp:analytic_to_rational}`, lines 427–462; with `≢ 0` repair; see `## Formalization Notes`) | `ParamSpace`, `phiParam`, `twoTermFun`, `IsOddFraction`, `analytic_to_rational`, `analytic_to_rational_of_phiParam_ne_one` | [`AnalyticPerturbation.lean`](Papers/arxiv_2409_01651/AnalyticPerturbation.lean) |
| Multiplicity unfolding for $R_{t-1}$ / Theorem 1.2 (line 274 & lines 464–467) | `exists_distinct_roots_of_multiplicitySum_gt` | [`MultiplicityUnfolding.lean`](Papers/arxiv_2409_01651/MultiplicityUnfolding.lean) |
| Lemma 4.2 (`\label{L.no.p_0}`, line 474): neighbor nodes in $J$ share specialness | `CombinatorialDessin.isSpecial_iff_of_areNeighbors_mem_interval` | [`SimpleDessinBound.lean`](Papers/arxiv_2409_01651/SimpleDessinBound.lean) |
| Proposition 4.3 (`\label{prp:interior_exterior}`, lines 497–559) | `CombinatorialDessin.card_rVertices_add_one_le_card_specialVertices`, `CombinatorialDessin.card_rVertices_add_one_le_card_specialVertices_of_odd` | [`SimpleDessinBound.lean`](Papers/arxiv_2409_01651/SimpleDessinBound.lean) |
| Rational map slit-sphere dessin & odd-rational bound (lines 464–467, 563–571) | `RealHolomorphicCover`, `slitSphereRG`, `realComponentDessin`, `ncard_odd_rational_twoTermFun_le` | [`RationalSlitCover.lean`](Papers/arxiv_2409_01651/RationalSlitCover.lean)–[`RationalDessinExtract.lean`](Papers/arxiv_2409_01651/RationalDessinExtract.lean) |

## Module Structure

* Top-level export module: [`../arxiv-2409.01651.lean`](Papers/arxiv_2409_01651/) (`Papers.arxiv_2409_01651`, importing all 30 modules below).
* **Wronskian recursion & fewnomial reduction**:
  - [`WronskianRecursion.lean`](Papers/arxiv_2409_01651/WronskianRecursion.lean) — beta-monomial sums `betaTerm`/`betaSum`, Wronskians `W_j`/`R_j`, polynomial factorization `wronskianPoly`, Sylvester identity, and Lemma 2.1.
  - [`FewnomialReduction.lean`](Papers/arxiv_2409_01651/FewnomialReduction.lean) — collinear bound `2t - 2`, monomial diffeomorphism `monomialCoordEquiv` / `posSimplexEquivIoo`, `MvPolynomial (Fin 2) ℝ` support bridge, and Table 1 comparisons.
* **Analytic perturbation & multiplicity unfolding**:
  - [`AnalyticPerturbation.lean`](Papers/arxiv_2409_01651/AnalyticPerturbation.lean) — parameter space `ParamSpace`, Rolle finiteness, and Proposition 4.1 (`analytic_to_rational`).
  - [`MultiplicityUnfolding.lean`](Papers/arxiv_2409_01651/MultiplicityUnfolding.lean) — jet unfolding of higher-multiplicity roots into distinct simple roots on `]0, 1[`.
* **Combinatorial real dessins, surgeries & simple-dessin bound**:
  - [`RealDessin.lean`](Papers/arxiv_2409_01651/RealDessin.lean) — `DessinLabel`, `CombinatorialDessin`, cycle rule, global valency balance, real intervals, and simplicity predicates.
  - [`HalfDessin.lean`](Papers/arxiv_2409_01651/HalfDessin.lean), [`HalfDessinEquiv.lean`](Papers/arxiv_2409_01651/HalfDessinEquiv.lean) — upper half-disk dessins and equivalence with Schwarz reflection doubles.
  - [`SplitRibbonGraph.lean`](Papers/arxiv_2409_01651/SplitRibbonGraph.lean), [`ContractRibbonGraph.lean`](Papers/arxiv_2409_01651/ContractRibbonGraph.lean) — ribbon-graph vertex splitting (`splitRG`) and edge contraction (`contractRG`).
  - [`SimpleDessinState.lean`](Papers/arxiv_2409_01651/SimpleDessinState.lean), [`SimpleDessinStateBridge.lean`](Papers/arxiv_2409_01651/SimpleDessinStateBridge.lean), [`DessinSurgeryTypeI.lean`](Papers/arxiv_2409_01651/DessinSurgeryTypeI.lean), [`DessinSurgeryTypeII.lean`](Papers/arxiv_2409_01651/DessinSurgeryTypeII.lean), [`SimpleDessinReduction.lean`](Papers/arxiv_2409_01651/SimpleDessinReduction.lean) — Type (I) and Type (II) normalization establishing Lemma 3.3.
  - [`SimpleDessinBase.lean`](Papers/arxiv_2409_01651/SimpleDessinBase.lean), [`ChordSurgery.lean`](Papers/arxiv_2409_01651/ChordSurgery.lean), [`ChordSplitHalf.lean`](Papers/arxiv_2409_01651/ChordSplitHalf.lean), [`ChordSimpleProps.lean`](Papers/arxiv_2409_01651/ChordSimpleProps.lean), [`SimpleDessinBound.lean`](Papers/arxiv_2409_01651/SimpleDessinBound.lean) — chord duplication across the upper half-disk proving Lemma 4.2 and Proposition 4.3.
* **Rational branched cover to slit ribbon graph & `realComponentRG` extraction**:
  - [`RationalSlitCover.lean`](Papers/arxiv_2409_01651/RationalSlitCover.lean), [`RationalMonodromy.lean`](Papers/arxiv_2409_01651/RationalMonodromy.lean), [`RationalInftyMonodromy.lean`](Papers/arxiv_2409_01651/RationalInftyMonodromy.lean) — projective rational branched cover `RealHolomorphicCover` and slit-crossing monodromy permutations.
  - [`RationalSlitGraphBase.lean`](Papers/arxiv_2409_01651/RationalSlitGraphBase.lean), [`RationalSlitGraph.lean`](Papers/arxiv_2409_01651/RationalSlitGraph.lean), [`RationalSlitDeletion.lean`](Papers/arxiv_2409_01651/RationalSlitDeletion.lean), [`RationalRealIntervals.lean`](Papers/arxiv_2409_01651/RationalRealIntervals.lean), [`RationalRealCircle.lean`](Papers/arxiv_2409_01651/RationalRealCircle.lean), [`RationalDessinExtract.lean`](Papers/arxiv_2409_01651/RationalDessinExtract.lean) — slit-sphere ribbon graph `slitSphereRG`, planarity (`χ = 2`), slit deletion extracting `realComponentRG` containing $\mathbb{RP}^1$, and `ncard_odd_rational_twoTermFun_le`.
* **Main theorems & source counterexamples**:
  - [`MainTheorem.lean`](Papers/arxiv_2409_01651/MainTheorem.lean) — Theorems 1.2 and 1.1 together with joint non-vacuity and sharpness witnesses.
  - [`Errata.lean`](Papers/arxiv_2409_01651/Errata.lean) — self-contained genuine-carrier counterexamples documented in [Formalization Notes](#formalization-notes).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2409_01651'
lake exe axioms --module 'Papers.arxiv_2409_01651'
```
