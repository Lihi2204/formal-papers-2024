# Graph Polynomials: Some Questions on the Edge (`arXiv:2406.15746v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Graham Farr and Kerri Morgan, *"Graph polynomials: some questions on the
edge"* (`arXiv:2406.15746v1`, compiled LaTeX source
`gph-polys-qns-on-edge-v3.1.tex`, submitted 22 June 2024), carried
out entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
extra axioms or external `megatheorem` pillars.

## Formalization Notes

This document records statement discrepancies identified between Graham Farr and Kerri Morgan,
*"Graph polynomials: some questions on the edge"* (`arXiv:2406.15746v1`, compiled source
`gph-polys-qns-on-edge-v3.1.tex`), and the formalizations verified
under standard Lean axioms in `Papers/arxiv_2406_15746/`. Every discrepancy below is accompanied by a
compiling Lean counterexample constructed on the paper's intended multigraph, simple-graph, or
chromatically labelled graph carriers, together with the amended theorem.

---

### 1. Statement Discrepancies and Repaired Formalizations

### 1.1 Cocircuit definition wording (Section 3.3, line 724)

- **Compiled source**: Line 724 defines a *cocircuit* of $G$ as *"a minimal set of edges whose
  removal does not disconnect any component of $G$"*, immediately followed on line 725 by *"These
  are also the circuits of the dual of the cycle matroid of $G$."*
- **Note**: For any multigraph $G$, the unique minimal subset $X \subseteq E(G)$ satisfying
  $k(G \setminus X) = k(G)$ is `∅`, which is never a cocircuit of the cycle matroid of $G$. A
  cocircuit of `G.cycleMatroid` is instead a minimal subset $X \subseteq E(G)$ whose deletion
  *strictly increases* the number of connected components ($k(G \setminus X) > k(G)$).
- **Lean witness & repair** (`Papers/arxiv_2406_15746/LambdaTutteWhitney.lean`):
  - `Graph.minimal_componentCount_eq_iff_empty` and `Graph.not_isCocircuit_empty` prove that `∅` is
    the unique minimal component-preserving subset and is never a cocircuit.
  - `Graph.isCocircuit_cycleMatroid_iff_minimal_componentCount_lt` proves the matroid-theoretic
    equivalence.

### 1.2 Exponent in the $\lambda$-rank formula $(Q^{(\lambda)}f)(X)$ (Section 3.3, line 786 & Theorem 1, lines 812–820)

- **Compiled source**: Line 786 prints
  $$(Q^{(\lambda)}f)(X) = \log_2 \left( \frac{(1 + \lambda^*)^{|V|} \sum_{W \subseteq E} \lambda^{|W|} f(W)}{\sum_{W \subseteq E} \lambda^{|W \cap (E \setminus X)|} (\lambda^*)^{|W \cap X|} f(W)} \right),$$
  with exponent $|V|$ on $(1 + \lambda^*)$, and Theorem 1 (`\label{thm:lambda-del-con}`, lines
  812–820) asserts the $\lambda$-deletion–contraction identity for $R^{(\lambda)}(f; x, y)$ using
  this rank function.
- **Note**: Using $|V|$ in place of $|X|$ violates normalization $(Q^{(\lambda)}f)(\emptyset) = 0$
  and causes Theorem 1 to fail even for the graphic binary function of
  $G = K_2$.
- **Lean witness & repair** (`Papers/arxiv_2406_15746/LambdaTutteWhitney.lean`):
  - `Graph.paperPrintedLambdaRank_banana_empty_eq_two` evaluates the printed formula on $G = K_2$
    (`_root_.Graph.banana false true {()}`) with $|V| = 2$, $\lambda = 0$, obtaining
    $(Q^{(0)} f)(\emptyset) = 2 \neq 0$.
  - `Graph.paperPrintedLambdaTutteWhitney_banana_ne_add` disproves the printed
    $\lambda$-deletion–contraction identity on $K_2$ at $\lambda = 0$, $x = 2$, $y = 3$, both with
    fixed $|V| = 2$ on the right-hand side and with minor vertex counts $|V(G/e)| = 1$,
    $|V(G\setminus e)| = 2$.
  - Replacing $|V|$ by $|X|$ in `Graph.realLambdaRank` (matching the definition in Farr 2004)
    restores `Graph.realLambdaRank_empty`, graphic/cographic rank specializations
    (`Graph.realLambdaRank_graphic_one`, `Graph.realLambdaRank_graphic_zero`), rank duality
    (`Graph.realLambdaRank_realDualLambda`), and Theorem 1
    (`Graph.realLambdaTutteWhitney_eq_add_realLambdaReduce`,
    `Graph.realLambdaTutteWhitney_eq_add_of_nonneg`).

### 1.3 Sign in the $4$-state Potts specialization of $Z_{\mathrm{SymAT}}(G; K, K)$ (Section 3.2, line 700)

- **Compiled source**: Using $Z_{\mathrm{Potts}}(G; K, q) = \sum_{f: V \to [q]} e^{-K|E^-(f)|}$ (line
  494) and $Z_{\mathrm{SymAT}}(G; K, K') = e^{(2K+K')|E|} \sum_{\sigma, \tau : V \to \{\pm 1\}} e^{-2K|E^-(\sigma)| - 2K|E^-(\tau)| - 2K'|E^-(\sigma\tau)|}$
  (lines 679–685), line 700 prints $Z_{\mathrm{SymAT}}(G; K, K) = e^{-3K|E|} Z_{\mathrm{Potts}}(G; 4K, 4)$.
- **Note**: Because $|E^-(\sigma)| + |E^-(\tau)| + |E^-(\sigma\tau)| = 2|E^-((\sigma,\tau))|$,
  the prefactor at $K' = K$ is $e^{+(2K + K)|E|} = e^{+3K|E|}$, not $e^{-3K|E|}$ (while
  $Z_{\mathrm{Potts}}(G; 4K, 4) = e^{-3K|E|} Z_{\mathrm{SymAT}}(G; K, K)$).
- **Lean witness & repair** (`Papers/arxiv_2406_15746/AshkinTeller.lean`):
  - `symAshkinTellerPartition_self_printed_sign_ne` disproves the $-3K|E|$ prefactor on the
    two-edge loopless digon `_root_.Graph.banana false true (Set.univ : Set Bool)` at $K = \log 2$.
  - `symAshkinTellerPartition_self` and `pottsPartition_four_eq_exp_mul_symAshkinTellerPartition`
    prove the exact $+3K|E|$ and inverse $-3K|E|$ identities.

### 1.4 Dohmen–Pönitz–Tittmann change-of-variables exponent (Section 3.5, lines 990 and 994)

- **Compiled source**: Lines 990 and 994 print
  $$P(G; x, y) = \frac{\mathrm{PC}(G; x^{-1}, y)}{x^n}, \qquad \mathrm{PC}(G; p, \lambda) = \frac{P(G; p^{-1}, \lambda)}{p^n}.$$
- **Note**: Comparing $\sum_{C \subseteq V} P(G[C]; y)(x^{-1})^{|C|}(1 - y x^{-1})^{n-|C|}$
  against $P(G; x, y) = \sum_{C \subseteq V} P(G[C]; y)(x - y)^{n-|C|}$ yields multiplication by
  $x^n$ and $p^n$, rather than division.
- **Lean witness & repair** (`Papers/arxiv_2406_15746/PartialColourings.lean`):
  - `dptChromaticPoly_fin_one_ne_div` witnesses $P(K_1; 2, 1) = 2 \neq \tfrac{1}{2} = \mathrm{PC}(K_1; 2^{-1}, 1) / 2^1$.
  - `dptChromaticPoly_eval_eq_partialChromaticFun` and `partialChromaticFun_eq_dptChromaticPoly_eval`
    prove $P(G; x, q) = x^n \mathrm{PC}(G; x^{-1}, q)$ ($x \neq 0$) and $\mathrm{PC}(G; p, q) = p^n P(G; p^{-1}, q)$ ($p \neq 0$).

### 1.5 Unguarded quantification in Proposition 2 (Section 3.5, lines 1160–1163)

- **Compiled source**: Proposition 2 states that *"A partial $\lambda$-assignment $f$ forces a
  $\lambda$-colouring of $G$ if and only if it has no extension $g$ which is not total and forces
  no vertex outside $\dom g$"* (formalized literally in `PaperPrintedForcingCondition`).
- **Note**: Without restricting $g$ to sub-extensions $f \le g \le h$ lying below a total
  proper $\lambda$-colouring $h$ of $G$, both directions fail:
  1. *(Forward)* Choosing an optional colour outside a forcing path can create an unforced proper
     non-total extension $g \ge f$ even when $f$ forces a $\lambda$-colouring.
  2. *(Backward)* An improper total assignment $f$ has no non-total extension yet cannot force a
     proper $\lambda$-colouring.
- **Lean witnesses & repair** (`Papers/arxiv_2406_15746/ForcingDynamics.lean`):
  - `exists_forcesColoring_with_nontotal_unforced_extension` constructs a diamond graph $K_4 - e$
    with $q = 3$ where `{0 ↦ 0, 1 ↦ 1}` forces a $3$-colouring while its proper extension
    `{0 ↦ 0, 1 ↦ 1, 3 ↦ 2}` is non-total and forces no vertex.
  - `exists_not_forcesColoring_without_nontotal_extension` witnesses an improper total
    $2$-assignment on $K_2$ with no non-total extension.
  - `forcesColoring_iff_no_nontotal_unforced_subextension` and `forcesColoring_three_iff_sol`
    establish the repaired characterization and SOL equivalence.

### 1.6 Weighted recurrences for $\mathrm{EC}(G^{(C,U)})$ and $\mathrm{FC}(G^{(C,U)})$ (Section 5.4, lines 1546, 1549–1603)

- **Compiled source**: Lines 1546 and 1585 define $\mathrm{EC}(G^{(C,U)}; p, \lambda)$ and
  $\mathrm{FC}(G^{(C,U)}; p, \lambda)$ as joint probabilities requiring $C \subseteq \dom f \subseteq V \setminus U$,
  matching $\mathrm{PC}(G^{(C,U)}; p, \lambda)$ (line 1482). Theorems 5 and 6 (`\label{thm:redn-reln-ext-col-poly}`
  and `\label{thm:redn-reln-forced-col-poly}`) then state recurrences with coefficients $\lambda p$
  and $1 - \lambda p$ by conditioning on $C \subseteq \dom f \subseteq V \setminus U$ in the proof.
- **Note**: Under the joint-probability definitions (lines 1546, 1585), the exact recurrences
  are unweighted sums (analogous to Theorem 4), whereas the weighted $\lambda p$ and $1 - \lambda p$
  recurrences hold under the corresponding conditional probabilities given $C \subseteq \dom f \subseteq V \setminus U$.
- **Lean witnesses & repair** (`Papers/arxiv_2406_15746/ChromaticallyLabelled.lean`):
  - `labeledExtendableColoringFun_printed_weighted_ne` and
    `labeledForcedColoringFun_printed_weighted_ne` refute the $\lambda p$ / $(1 - \lambda p)$
    weighted recurrences for the joint-probability definitions on $K_1$ at $p = 1/4$, $\lambda = 2$.
  - `labeledExtendableColoringPoly_eq_add_color_uncolor` and
    `labeledForcedColoringPoly_eq_add_color_uncolor` prove the exact unweighted recurrences under the
    joint definitions; `condExtendableColoringFun_eq_weighted_add_color_uncolor` and
    `condForcedColoringFun_eq_weighted_add_color_uncolor` prove the weighted recurrences under the
    conditional probability model (`condExtendableColoringFun`, `condForcedColoringFun`) for $q \ge 1$.

### 1.7 Missing factor $p$ in the addition–identification recurrence for $\mathrm{EC}_\lambda$ (Section 6, line 1700)

- **Compiled source**: For non-adjacent $u, v \in C$, line 1700 prints
  $$\mathrm{EC}_\lambda(G^{(C,U)}; p) = \mathrm{EC}_\lambda(G^{(C,U)} + uv; p) + \mathrm{EC}_\lambda(G^{(C,U)} / uv; p).$$
- **Note**: Identifying $u, v \in C$ merges two coloured vertices into one, decreasing both
  $|V|$ and $|\dom f|$ by $1$; hence the identified term carries an extra factor $p$.
- **Lean witness & repair** (`Papers/arxiv_2406_15746/RecursionLevels.lean`):
  - `labeledExtendableColoringFun_add_identify_unscaled_ne` refutes the unscaled formula on
    $\overline{K_2}$ with $C = V$, $U = \emptyset$, $p = 1/4$, $\lambda = 2$.
  - `labeledExtendableColoringFun_eq_addEdge_add_mul_identifyColored` and
    `labeledForcedColoringFun_eq_addEdge_add_mul_identifyColored` (and their polynomial versions)
    prove the exact recurrence with factor $p$ (respectively $X$).

### 1.8 Omitted $(1 - \lambda p)^{|U|}$ factor in the totally labelled clique evaluation (Section 6, line 1721)

- **Compiled source**: For a totally chromatically labelled graph $H^{(D,U)}$ ($D \cup U = V$) in
  which $D$ induces a clique, lines 1710–1723 evaluate $\mathrm{EC}_\lambda(H^{(D,U)}; p)$ as
  $p^{|D|} (\lambda)_{|D|} \llbracket H \text{ is } \lambda\text{-colourable}\rrbracket$.
- **Note**: Every vertex in $U$ must remain uncoloured under $f$, contributing $(1 - \lambda p)^{|U|}$
  whenever $U \neq \emptyset$.
- **Lean witness & repair** (`Papers/arxiv_2406_15746/RecursionLevels.lean`):
  - `labeledExtendableColoringFun_clique_uncolored_ne` witnesses on $K_1$ with $D = \emptyset$,
    $U = \{0\}$, $p = 1/2$, $\lambda = 1$ that $\mathrm{EC}_1(K_1^{(\emptyset, \{0\})}; 1/2) = 1/2 \neq 1$.
  - `labeledExtendableColoringFun_of_isClique_of_isTotallyLabeled` (and the analogous
    `labeledForcedColoringFun_of_isClique_of_isTotallyLabeled`) includes $(1 - q p)^{|U|}$,
    specializing to the printed expression when $U = \emptyset$
    (`labeledExtendableColoringFun_of_isClique_of_uncolored_empty`).

---

### 2. Formalization Notes

These notes record domain hypotheses made explicit in Lean and minor typographical slips in
`gph-polys-qns-on-edge-v3.1.tex` whose intended readings are unambiguous:

- **Reduction denominators and log/power domain hypotheses** (`LambdaTutteWhitney.lean`): For
  arbitrary $f : 2^E \to \mathbb{R}$, $f(\emptyset) + \lambda f(\{e\})$ and partition sums can
  vanish (`Graph.exists_realLambdaReduce_denom_eq_zero`). `Graph.realLambdaTutteWhitney_eq_add_realLambdaReduce`
  states the nonzero-denominator, positivity, and $\lambda > -1$ hypotheses explicitly, and
  `Graph.realLambdaTutteWhitney_eq_add_of_nonneg` discharges them automatically for $\lambda \in [0, 1]$
  and nonnegative $f$ with $f(\emptyset) > 0$.
- **Complex $\lambda$ and self-dual locus in Theorem 3** (`AshkinTeller.lean`): As noted in Section
  5.2 (referencing Farr 2007b), $\lambda$ takes complex values when the quadratic discriminant is
  negative; `symAshkinTellerPartition_eq_hyperbolaLambdaTutteWhitney` covers the full $\mathbb{C}$
  hyperbola regime away from the self-dual curve `ashkinTellerQuadC K K' = 2 * Real.sqrt 2`
  ($K' \neq 0$), on which $\lambda = \sqrt{2} - 1 = \lambda^*$ gives $(Q^{(\lambda)}f)(X) = |X|/2$
  identically (`realLambdaRank_selfDual_eq`).
- **Minor typographical slips** in `gph-polys-qns-on-edge-v3.1.tex`:
  - Lines 719–720: $x_e = 1$ if $e \in E$ and $0$ if $e \notin E$ (intended $e \in X$ and $e \notin X$).
  - Line 959: "for all $i \in [\lambda]$" (intended $i \in [k]$).
  - Line 1030: "$\mathrm{EC}(G; 0, \lambda)$ is $1$ if $G$ is $3$-colourable" (intended $\lambda$-colourable).
  - Line 1118: "partial $3$-assignments that eventually force a $\lambda$-colouring" (intended $3$-colouring).
  - Lines 1186, 1188: $E$ written in place of the vertex set $V$ in the $\mathcal{FC}_3(G)$ SOL formula.

## Source & Attribution

- **Title**: *Graph polynomials: some questions on the edge*
- **Author(s)**: Graham Farr, Kerri Morgan
- **Copyright**: Copyright © 2024 Graham Farr, Kerri Morgan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.15746 (`arXiv:2406.15746v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers/arxiv_2406_15746/` live strictly inside `namespace Papers.arxiv_2406_15746`
and build on canonical multigraph, cycle-matroid, Tutte/Whitney polynomial, chromatic polynomial,
Potts/Ising partition-function, combinatorial embedding/ribbon-genus, and probability-mass-function
definitions from `Mathlib`, `TauCeti`, and `PaperLib`.

The formalization covers every compiled mathematical definition, proposition, theorem, partition
and polynomial identity, non-polynomiality proof, figure construction (the two Gray graphs of
Figure 1, the Ashkin–Teller spin configurations of Figures 2–3, and the Tutte equivalence
certificate schema of Figure 4), and certificate schema across Sections 2, 3, 5, 6, 7, and 8 of
`arXiv:2406.15746v1`, under standard Lean axioms. Narrative survey sections (Sections 1 and 4),
computational-complexity discussions (NP-completeness, P-completeness, `#P`-hardness), empirical
Galois-group remarks, and open research questions posed in prose are not modeled as formal
complexity reductions. Several statement discrepancies identified in `arXiv:2406.15746v1` are
documented with compiling counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

### Supporting `PaperLib` Modules

- `PaperLib/Combinatorics/Matroid/WhitneyPolynomial.lean`: matroid Whitney rank generating
  function (`Matroid.whitneyPoly`), dual-corank symmetry, Tutte–Whitney coordinate translations,
  matroid duality, and direct-sum multiplicativity.
- `PaperLib/Combinatorics/SimpleGraph/ChromaticPolynomial.lean` and
  `PaperLib/Combinatorics/GraphMinor/Contraction.lean`: canonical simple-graph chromatic
  polynomial (`SimpleGraph.chromaticPolynomial`), deletion–contraction, closed forms, and
  single-edge contraction (`SimpleGraph.contractEdge`, `SimpleGraph.contractProj`).
- `PaperLib/Combinatorics/SimpleGraph/CliqueGluing.lean`: Zykov addition–contraction
  (`SimpleGraph.chromaticPolynomial_eq_sup_edge_add_contractEdge`) and Whitney separating-clique
  factorization (`SimpleGraph.chromaticPolynomial_mul_complete_of_clique_sep`).
- `PaperLib/Combinatorics/SimpleGraph/MultigraphChromatic.lean`: multigraph proper vertex
  colourings (`Graph.Coloring`), Birkhoff's chromatic polynomial (`Graph.chromaticPoly`), Tutte
  specialization, spanning-subgraph expansion, deletion–contraction, disjoint-union
  multiplicativity, and line-graph edge colourings (`Graph.edgeChromaticPoly`).
- `PaperLib/Combinatorics/SimpleGraph/TutteWhitney.lean`: graphic Tutte and Whitney
  polynomials (`Graph.tuttePoly`, `Graph.whitneyPoly`), deletion–contraction, `1`-sum
  multiplicativity, Fortuin–Kasteleyn random-cluster expansions, and Potts/Ising partition
  functions (`Graph.pottsPartition`, `Graph.isingPartition`).

### Paper Modules (`Papers.arxiv_2406_15746`)

- `Papers/arxiv_2406_15746.lean`: top-level module exporting all ten section modules.
- `Papers/arxiv_2406_15746/Defs.lean`: Section 2 edge-subset invariants (`Graph.incidentVertices`,
  `Graph.nu`, `Graph.kappa`, `Graph.dualSetFun`), partial assignments (`PartialAssignment`,
  `PartialColorAssignment`), colour classes, chromons (`SimpleGraph.Chromon`), partial colourings
  (`SimpleGraph.IsPartialColoring`), and extension order.
- `Papers/arxiv_2406_15746/LambdaTutteWhitney.lean`: Section 3.3 graphic cocircuit spaces
  (`Graph.cocircuitSpace`, binary incidence row map, `2 ^ rank` counting), binary functions,
  $\lambda$-reductions (`Graph.lambdaReduce`, `Graph.realLambdaReduce`), repaired $\lambda$-rank
  (`Graph.realLambdaRank`), real and hyperbola $\lambda$-Tutte–Whitney deletion–contraction
  (Theorem 1 / `\label{thm:lambda-del-con}`), and printed $|V|$-exponent counterexamples.
- `Papers/arxiv_2406_15746/AshkinTeller.lean`: Section 3.2 symmetric Ashkin–Teller partition
  function (`symAshkinTellerPartition`), Ising ($K' = 0$) and $4$-state Potts ($K' = K$)
  specializations, M.C. Gray's non-isomorphic Tutte-equivalent multigraphs (`grayGraph₁`,
  `grayGraph₂`) with non-isomorphic cycle matroids and distinct Ashkin–Teller partition functions,
  and Section 5.2 $\lambda$-Tutte–Whitney reductions for $Z_{\mathrm{SymAT}}$ (Theorem 3 /
  `\label{thm:ashkin-teller-lambda-tutte-whitney}`).
- `Papers/arxiv_2406_15746/GoPolynomials.lean`: Section 3.4 free chromons (`IsFreeChromon`), legal
  Go positions (`IsLegalPosition`), counting and probabilistic Go polynomials (`goCountPoly`,
  `goBivarPoly`, `goProbPoly`), the $C_4$ benchmark $\mathrm{Go}^{\#}(C_4; q) = 1 + 14 q^2$, and
  random-assignment `PMF` correspondence.
- `Papers/arxiv_2406_15746/ForcingDynamics.lean`: Section 3.5 extendability (`IsExtendable`),
  immediate and eventual $q$-forcing (`IsImmediatelyForced`, `forceStep`, `EventuallyForces`,
  `ForcesColoring`), parallel forcing closure (`forceClose`), the repaired maximal-unforced
  subextension characterization (Proposition 2) and second-order logic (`SOL`) formulation for
  $q = 3$, plus counterexamples to the unguarded quantification.
- `Papers/arxiv_2406_15746/PartialColourings.lean`: Section 3.5 partial colouring functions and
  univariate polynomials (`partialChromaticFun`, `extendableColoringFun`, `forcedColoringFun`),
  non-polynomiality of $\mathrm{EC}(K_2; p, q)$ and $\mathrm{FC}(\overline{K_n}; p, q)$, bridges
  to the Dohmen–Pönitz–Tittmann and Borzacchini–Pulito polynomials, and all seven $\mathrm{FC}_3$
  identities.
- `Papers/arxiv_2406_15746/ChromaticallyLabelled.lean`: Section 5.4 chromatically labelled graphs
  (`ChromaticallyLabeledGraph`), unweighted and bivariate recurrences (Theorem 4 /
  `\label{thm:redn-reln-partial-chrom-poly}`), totally labelled `PC` reduction, joint vs.
  conditional weighted recurrences for `EC` and `FC` (Theorems 5–6 /
  `\label{thm:redn-reln-ext-col-poly}`), and
  joint-probability counterexamples.
- `Papers/arxiv_2406_15746/RecursionLevels.lean`: Section 6 addition–identification recurrences for
  `EC` and `FC` (including the missing factor $p$), totally labelled clique base-case formulas
  (including the $(1 - q p)^{|U|}$ factor), and colour-permutation equivariance of forcing.
- `Papers/arxiv_2406_15746/NonPolynomialInvariants.lean`: Section 7 cycle-homomorphism counts
  (`homCyc`, `surjHomCyc`, non-strongly-polynomiality of $C_n$), bounded-chromon $2$-assignments
  (`mcCount`), orientable $2$-cell embedding counts (`embCount`) via rotation-map genus, and
  Whitney's separating-clique chromatic factorization (`IsSeparatingClique`).
- `Papers/arxiv_2406_15746/Certificates.lean`: Section 5.1 edge-colouring deletion–identification and
  line-graph non-closure witness (`pawSourceTree`), together with Section 8 algebraic polynomial
  certificates (`GraphExpr`, `PolyCertificate`, `TutteCertificate`, `ChromaticCertificate`) over
  `FreeCommRing` and four instantiated schemas (`tutteEquivSchema` from Figure 4,
  `tutteBlockSchema`, `chromaticSchemaTwo`, and `chromaticSchemaOne`) on concrete non-isomorphic
  witness pairs.

## Verification

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2406_15746'
```
