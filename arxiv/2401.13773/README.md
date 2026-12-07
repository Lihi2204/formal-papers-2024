# New Sequence-Independent Lifting Techniques for Cutting Planes and When They Induce Facets (`arXiv:2401.13773`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all mathematical definitions, theorems, propositions,
worked examples, cover cut generation routines, and branch-and-cut node selection algorithms in
*New Sequence-Independent Lifting Techniques for Cutting Planes and When They Induce Facets*
(`arXiv:2401.13773`, 2024-01-24).

## Source & Attribution

- **Title**: *New Sequence-Independent Lifting Techniques for Cutting Planes and When They Induce Facets*
- **Author(s)**: Siddharth Prasad, Ellen Vitercik, Maria-Florina Balcan, Tuomas Sandholm
- **Copyright**: Copyright © 2024 Siddharth Prasad, Ellen Vitercik, Maria-Florina Balcan, Tuomas Sandholm (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.13773 (`arXiv:2401.13773v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems and lemmas in this formalization are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

**Scope note on experimental sections**: Section 3 and Appendix E report empirical CPLEX 20.1
branch-and-cut tree-size and runtime benchmark evaluations (`plots/`); those empirical benchmarks
lie outside the mathematical theorem scope of this formalization, while Figure 1
(`lifting_wide.pdf`, illustrating the interval-wise comparison between $g_0$ and $g_{1/\rho_1}$
and the Theorem 2.8 conditions) has its mathematical comparison and Theorem 2.8 conditions
formalized directly. All mathematical content of
Section 3—the five cover cut generation methods, Example 3.1 (worked eight-variable instance),
the three lifting dispatch methods (`GNS`, `PC`, `Smart`), Euclidean cut efficacy, and
Algorithm 1's validity, separation, and efficacy-maximality properties—is formalized directly.
Minor statement discrepancies identified during formalization (see [Formalization Notes](#formalization-notes)) are
proved alongside compiling counterexamples and repaired theorem statements.

## Module Map

### Reusable Knapsack-Cover Background (`PaperLib`)

- `PaperLib.Optimization.IntegerProgramming.KnapsackCover.Basic`: 0--1 knapsack polytope
  `knapsackPolytope`, polytopality and full-dimensionality, hyperplane face/facet span and
  annihilator criteria, minimal covers, cover-cut validity, maximal lifting function `liftingFn`,
  Balas (1975) closed-form piecewise formula, and Balas's exact-lifting facet theorem.
- `PaperLib.Optimization.IntegerProgramming.KnapsackCover.SequenceIndependent`: Wolsey (1977)
  superadditive lifting validity, undominatedness predicates (`IsUndominatedLiftingFnOn`,
  `IsUndominatedLiftingFn`), Gu--Nemhauser--Savelsbergh (2000) intervals `flatInterval` /
  `slopedInterval`, generalized step-sequence superadditivity, and canonical GNS superadditivity
  and undominatedness.
- `PaperLib.Optimization.IntegerProgramming.KnapsackCover.BalasZemel`: deterministic tier index
  `tierIndex`, `(balasZemelI, balasZemelJ)` partition, half-space polyhedron
  `balasZemelPolyhedron` bridged to `Matrix.halfspacePolyhedron` and `TauCeti.polyhedron`, extreme
  point characterization, and the Balas--Zemel (1978) lifted cover facet characterization.

### Paper Modules (`Papers.arxiv_2401_13773`)

- [Defs.lean](Papers/arxiv_2401_13773/Defs.lean): linear weight family `linearWeight`, `linearLiftingFn` (`g_k`),
  `pcLiftingFn` (`g_0`), `gnsPaperLiftingFn` (`g_{1/ρ₁}`), right-endpoint closure
  `closedLinearLiftingFn`, infinite-horizon extension `tildeStepLiftingFn`, and `[0, 1]^ι`
  halfspace cut domination (`unitCubeHalfspace` via `Optimization.IsUnitIntervalVec` and
  `Optimization.cutHalfspace`, `CutDominates`, `CutStrictlyDominates`).
- [Superadditive.lean](Papers/arxiv_2401_13773/Superadditive.lean): Appendix A counterexamples to GNS's symmetry remark
  (`stepWeight` and logistic `w_{0.9}`), Appendix B superadditivity of `tildeStepLiftingFn` (with
  convergent-horizon counterexample), Theorem 2.1 (superadditivity and undominatedness of `g_k` and
  `closedLinearLiftingFn`), exact superadditivity threshold when `μ₁ - λ < ρ₁`, Proposition 2.2,
  and Example 2.3.
- [Comparisons.lean](Papers/arxiv_2401_13773/Comparisons.lean): Proposition 2.4 and Appendix C (arbitrary ratio gap between
  PC and GNS lifting for `t ≥ 2` and `m ≥ 1`), repaired Proposition 2.5 (four-way cut-domination
  characterization with `Fin 6` Case 3 counterexample), and Example 2.6.
- [CoverGeneration.lean](Papers/arxiv_2401_13773/CoverGeneration.lean): Section 3 cover cut generation routines
  (`contiguousCovers`, `spreadCovers`, `heaviestContiguousCover`, `defaultCover`,
  `bangForBuckCover`), minimal cover soundness, Example 3.1 (worked eight-variable instance),
  lifting dispatch (`applyLiftingMethod`), and Algorithm 1 (`branchAndCutNodeCuts` and
  `branchAndCutNodeCuts_sound`, ranking by canonical Euclidean `Optimization.cutEfficacy` and
  certifying exact halfspace `Metric.infDist`).
- [Facets.lean](Papers/arxiv_2401_13773/Facets.lean): Theorem 2.7 (Balas--Zemel facet characterization), Appendix D
  prefix-sum lower bound (`facet_claim_prefixSum_gt`), Theorem 2.8 (PC lifting facet theorem),
  Example 2.9 (eight-item joint witness and strict domination), Balas--Zemel half-integral facet
  remark witness, and Proposition 2.10 (GNS facet condition and strict domination).

## Formalization Notes

This document records mathematical statement discrepancies identified between the compiled LaTeX
source of `arXiv:2401.13773` (2024-01-24) and the Lean 4 formalization in
`Papers/arxiv_2401_13773/`. Every item cites the exact source location, summarizes the mathematical
issue, gives a verified compiling counterexample under all standing assumptions of the paper, and
points to the repaired theorem proved in Lean under standard Lean axioms.

1. **Theorem 2.1 (`arxiv.tex:53-55`): Undominatedness at sloped right endpoints**
   - *Source statement*: Claims that whenever $\mu_1 - \lambda \ge \rho_1$ and $k \in [0, 1/\rho_1]$,
     the lifting function $g_k$ is both superadditive and undominated on $[0, b]$.
   - *Discrepancy*: Superadditivity holds on $[0, b]$, and $g_{1/\rho_1}$ is fully undominated,
     but for every $\rho_1 > 0$ and $k \in [0, 1/\rho_1)$ (in particular, PC lifting $k = 0$), $g_k$
     fails undominatedness at the sloped right endpoints
     $z = \mu_h - \lambda + \rho_h \in S_h$ ($1 \le h < |C|$, $\rho_h > 0$). At those points,
     $g_k(z) = h - (1 - k \rho_1)/2 < h = f(z)$, whereas the right-endpoint closure $\bar{g}_k$
     (`closedLinearLiftingFn`) setting $\bar{g}_k(\mu_h - \lambda + \rho_h) = h$ remains
     superadditive on $[0, b]$ with $g_k \le \bar{g}_k \le f$ and strictly increases $g_k$ at
     $\mu_1 - \lambda + \rho_1$.
   - *Counterexample & Repair*: Disproved generally in
     `Papers.arxiv_2401_13773.linearLiftingFn_not_undominated_of_lt` and concretely on
     Example 2.3 in `Papers.arxiv_2401_13773.example_running`. Repaired in
     `Papers.arxiv_2401_13773.linearLiftingFn_undominatedOn_compl` (undominatedness away from
     `slopedRightEndpoints`) and `Papers.arxiv_2401_13773.closedLinearLiftingFn_isSuperadditiveOn` /
     `closedLinearLiftingFn_isUndominatedLiftingFn` (full undominatedness of $\bar{g}_k$ on $[0, b]$).

2. **Remark after Theorem 2.1 (`arxiv.tex:57`): Superadditivity threshold when $\mu_1 - \lambda < \rho_1$**
   - *Source statement*: Claims that if $\mu_1 - \lambda < \rho_1$, then $g_k$ is superadditive if and
     only if $k = 1 / \rho_1$.
   - *Discrepancy*: For $\rho_1 > 0$, $\mu_1 - \lambda < \rho_1$, and $k \in [0, 1/\rho_1]$, $g_k$ is
     superadditive on $[0, b]$ if and only if
     $1 / (\rho_1 + 2(\mu_1 - \lambda)) \le k \le 1 / \rho_1$. Thus $k = 0$ (PC lifting) is never
     superadditive when $\mu_1 - \lambda < \rho_1$, and the characterization collapses to
     $k = 1/\rho_1$ only when $\mu_1 - \lambda = 0$; whenever $0 < \mu_1 - \lambda < \rho_1$, there
     exist parameters $k < 1 / \rho_1$ for which $g_k$ is still superadditive on $[0, b]$.
   - *Counterexample & Repair*: Verified on `a = ![5, 5]`, `b = 6`, `C = {0, 1}` at
     $k = 1/6 < 1/4 = 1/\rho_1$ in
     `Papers.arxiv_2401_13773.linearLiftingFn_superadditive_lt_inv_counterexample`; exact
     threshold equivalence proved in `Papers.arxiv_2401_13773.linearLiftingFn_superadditiveOn_iff_of_lt`
     and `Papers.arxiv_2401_13773.pcLiftingFn_not_superadditive_of_lt`.

3. **Example 2.3 (`arxiv.tex:82-84`): Arithmetic typo in $\mu_4$**
   - *Source statement*: Lists $\mu_4 = 48$ for cover weights $(16, 14, 13, 9)$ and capacity $44$.
   - *Discrepancy*: $\mu_4 = 16 + 14 + 13 + 9 = 52$ (not $48$); the subsequent value
     $\lambda = 8 = 52 - 44$ uses $52$.
   - *Verification*: Verified in `Papers.arxiv_2401_13773.example_running` (`prefixSum a C 4 = 52`
     and `prefixSum a C 4 ≠ 48`).

4. **Proposition 2.4 (`arxiv.tex:97-99`) and Appendix C (`appendix.tex:83-89`): Minimal cover size $t \ge 2$ and outer variable**
   - *Source statement*: Quantifies over all $t \in \mathbb{N}$ without constraining $t \ge 2$ or
     specifying at least one non-cover item for strict cut domination.
   - *Discrepancy*: Under the paper's standing hypothesis $0 < a_j \le b$ (`arxiv.tex:27`), no
     minimal cover has size $t < 2$, and the proof in Appendix C indexes both $a_1$ and $a_2$. In
     addition, strict cut domination (`CutStrictlyDominates`) when $\varepsilon < 1/2$ requires at
     least one non-cover variable ($m \ge 1$).
   - *Counterexample & Repair*: Minimal cover cardinality impossibility for $t < 2$ is proved in
     `Papers.arxiv_2401_13773.prop_domination_impossible_of_lt_two`; the explicit construction for
     all $\varepsilon > 0$, $t \ge 2$, and $m \ge 1$ is proved in
     `Papers.arxiv_2401_13773.prop_domination`.

5. **Proposition 2.5 (`arxiv.tex:103-111`): Mixed midpoint and upper sloped weights in Case 3**
   - *Source statement*: Case 3 requires every sloped weight $a_j \in S_h$ with $\rho_h > \rho_1 / 2$
     to satisfy the strict inequality $a_j > \mu_h - \lambda + \rho_h - \rho_1 / 2$, routing all
     remaining configurations to Case 4 (incomparability).
   - *Discrepancy*: When one sloped variable sits at the exact midpoint
     $a_j = \mu_h - \lambda + \rho_h - \rho_1 / 2$ (where GNS and PC match at $1/2$ modulo $h - 1$)
     and another lies strictly above it, Cases 1, 2, and literal Case 3 all fail, so literal Case 4
     would assert incomparability even though GNS strictly dominates PC.
   - *Counterexample & Repair*: Disproved on `a = ![16, 14, 13, 9, 11, 12]`, `b = 44`,
     `C = {0, 1, 2, 3}` (where $a_5 = 11$ is the midpoint of $S_1$ and $a_6 = 12$) in
     `Papers.arxiv_2401_13773.general_domination_case3_counterexample`; repaired exact four-way
     equivalences proved in `Papers.arxiv_2401_13773.general_domination_case1` through
     `general_domination_case4` and `general_domination_iff`.

6. **Proposition 2.10 (`arxiv.tex:191-193`): Nonemptiness of sloped locus for strict domination**
   - *Source statement*: Claims unconditionally that if every $j \notin C$ with $a_j \in S_h$
     satisfies $a_j = \mu_h - \lambda + \rho_h$, then GNS lifting defines a facet and strictly
     dominates PC lifting.
   - *Discrepancy*: Facetness, coincidence with `liftingFn`, and weak domination over PC lifting hold
     unconditionally, whereas strict domination invokes Proposition 2.5 Case 3 and requires at least
     one non-cover item in a sloped interval ($\{j \notin C : \exists h \in [1, |C|),\; a_j \in S_h\} \ne \emptyset$).
     When this locus is empty, the premise holds vacuously yet GNS and PC produce the exact same
     cut.
   - *Counterexample & Repair*: Counterexample on `a = ![16, 14, 13, 9, 17]`, `b = 44`,
     `C = {0, 1, 2, 3}` proved in `Papers.arxiv_2401_13773.gns_facet_empty_sloped_counterexample`;
     unconditional facetness/weak domination proved in
     `Papers.arxiv_2401_13773.gns_isFacet_and_dominates_pc` and strict domination under the
     nonemptiness hypothesis proved in
     `Papers.arxiv_2401_13773.gns_strictlyDominates_pc_and_isFacet`.

7. **Appendix B Lemma (`appendix.tex:21-27`): Divergent prefix sums for $[0, \infty)$ domain**
   - *Source statement*: Defines $\tilde{g}_k$ piecewise over the flat and sloped intervals
     $(M_h, M_h + u_{h+1}]$ and $(M_h + u_{h+1}, M_{h+1}]$ and states that $\tilde{g}_k$ is
     superadditive on $[0, \infty)$ whenever $u_1 \ge v_1$ and $k \in [0, 1/v_1]$.
   - *Discrepancy*: The piecewise clauses cover $[0, M_\infty)$, where $M_\infty = \sup_h M_h$. When
     $\sum_{i=1}^\infty (u_i + v_i)$ converges ($M_\infty < \infty$), points $z \ge M_\infty$ lie in
     none of the flat or sloped intervals; thus the superadditivity argument holds on $[0, M_\infty)$,
     and extends to $[0, \infty)$ under the divergence condition $\forall B \in \mathbb{R},\; \exists h,\; B \le M_h$.
   - *Counterexample & Repair*: Counterexample `u i = v i = (1 / 2) ^ i` (with $M_h < 4$ for all $h$,
     $\tilde{g}_0(5/2) = 1$, and $5 \notin \bigcup_h [0, M_h]$) proved in
     `Papers.arxiv_2401_13773.tildeStepLiftingFn_finite_horizon_counterexample`; repaired
     domain-accurate versions proved in
     `Papers.arxiv_2401_13773.tildeStepLiftingFn_isSuperadditiveOn_reachable` and
     `Papers.arxiv_2401_13773.tildeStepLiftingFn_isSuperadditiveOn_Ici`.
