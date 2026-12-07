# Formalization of `arXiv:2408.05424` — *Bounds on the Inverse symmetric division deg index and the relation with other topological indices of graphs*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of all results in Kinkar Chandra Das,
B. R. Rakshith, and Wojciech Macek, *Bounds on the Inverse symmetric division deg index and the
relation with other topological indices of graphs* (`arXiv:2408.05424`, submitted 2024-08-09).

- **Root umbrella**: `Papers/arxiv_2408_05424.lean` (`Papers.arxiv_2408_05424`)
- **Axiom & Scope Status**: `0` errors, `0` warnings, `0` `sorry`s, strictly in Lean with
  standard axioms (`[propext, Classical.choice, Quot.sound]`). All compiled statements from
  Sections 1–3 and the explicit extremal graphs $H_1, H_2, H_3$ from Figures 1–3 are formalized
  on Mathlib's `SimpleGraph`, with four equality-characterization statement discrepancies
  documented, shown not to hold as stated via counterexample, and amended in
  `## Formalization Notes`.

## Formalization Notes

**Source**: Kinkar Chandra Das, B. R. Rakshith, and Wojciech Macek, *Bounds on the Inverse symmetric
division deg index and the relation with other topological indices of graphs*
([arXiv:2408.05424](https://arxiv.org/abs/2408.05424), submitted 2024-08-09;
`main.tex`).

The notes below record four equality-characterization statement discrepancies identified during
formalization in `main.tex`, together with compiling Lean
counterexamples on finite simple graphs satisfying all standing assumptions of the paper and the
corresponding sharp amended theorems. Routine domain guards for denominators and duplicate source
labels are listed briefly under [Formalization Notes](#formalization-notes).

---

### Discrepancy 1 — Equality Case of the Second-Minimum Edge Weight Bound (Lemma 2.2)

1. **Source location**: `main.tex`, Section 2, Lemma 2.2
   (lines 156–159, and proof lines 217–231):
   > For any edge $v_i v_j \in E(G)$ with $(d_i, d_j) \neq (\Delta, \delta)$,
   > $$\frac{d_i d_j}{d_i^2 + d_j^2} \ge \frac{(\Delta - 1)\delta}{(\Delta - 1)^2 + \delta^2}.$$
   > Moreover, the equality holds if and only if $(d_i, d_j) = (\Delta - 1, \delta)$.

2. **Statement discrepancy & counterexample**:
   In the proof of Claim 1 (line 217), the paper notes that when $\Delta = \delta + 1$ the left
   inequality
   $$\frac{(\Delta - 1)\delta}{(\Delta - 1)^2 + \delta^2} \le \frac{\Delta(\delta + 1)}{\Delta^2 + (\delta + 1)^2}$$
   holds with equality (both sides equal $1/2$). Consequently, Case 2 edges with
   $(d_i, d_j) = (\Delta, \delta + 1) = (\Delta, \Delta)$ satisfy $(d_i, d_j) \neq (\Delta, \delta)$
   and also attain equality $1/2$ in Lemma 2.2, even though
   $(\Delta, \Delta) \neq (\Delta - 1, \delta) = (\delta, \delta)$.

   Concrete witness on the 4-vertex path $P_4$ (`pathGraph 4`, $\Delta = 2$, $\delta = 1$): the
   central edge $\{1, 2\}$ has endpoint degrees $(d_1, d_2) = (2, 2) \neq (2, 1)$ and attains
   $\frac{2 \cdot 2}{2^2 + 2^2} = \frac{1}{2} = \frac{(2 - 1)\cdot 1}{(2 - 1)^2 + 1^2}$, whereas
   $(2, 2) \neq (1, 1)$.

3. **Compiled Lean counterexample** (`Papers/arxiv_2408_05424/DegreeBounds.lean`):
   - `Papers.arxiv_2408_05424.not_isddWeight_secondMin_eq_iff_literal_pathGraph_four`

4. **Sharp repaired Lean theorems** (`Papers/arxiv_2408_05424/DegreeBounds.lean`):
   - `Papers.arxiv_2408_05424.isddWeight_secondMin_eq_iff` (and
     `isddWeight_secondMin_eq_iff_of_minDegree_pos`,
     `isddWeight_secondMin_eq_iff_of_edgeDegPair_ne`): equality holds if and only if
     `(d_u, d_v) = (Δ - 1, δ)` or `(Δ = δ + 1 ∧ d_u = Δ ∧ d_v = Δ)`.
   - `Papers.arxiv_2408_05424.isddWeight_secondMin_eq_iff_of_add_two_le` (and variants): under
     `δ + 2 ≤ Δ`, equality holds if and only if `(d_u, d_v) = (Δ - 1, δ)`.

---

### Discrepancy 2 — Connected Equality Case of the $(\Delta, \delta, m, \ell)$ Lower Bound (Theorem 2.4)

1. **Source location**: `main.tex`, Section 2, Theorem 2.4
   (lines 320–323, and proof lines 345–349):
   > Moreover, if $G$ is connected, then the equality holds if and only if $G$ is a regular graph or
   > $G$ is a $(\Delta, \delta)$-semiregular bipartite graph or $G \in \Gamma_1$.

2. **Statement discrepancy & counterexample**:
   Whenever $G$ is connected and $\Delta = \delta + 1$, every edge has degree pair
   $(\Delta, \delta)$, $(\Delta, \Delta)$, or $(\delta, \delta)$. Both $(\Delta, \Delta)$ and
   $(\delta, \delta)$ contribute $\frac{1}{2} = \frac{(\Delta - 1)\delta}{(\Delta - 1)^2 + \delta^2}$,
   so every connected graph with $\Delta = \delta + 1$ attains equality in the lower bound,
   including graphs containing $(\Delta, \Delta)$ edges that are neither regular, nor
   $(\Delta, \delta)$-semiregular bipartite, nor in $\Gamma_1$.

   Concrete witness on $P_4$ (`pathGraph 4`): $P_4$ is connected with $m = 3$, $\Delta = 2$,
   $\delta = 1$, and $\ell = 2$. One has
   $$ISDD(P_4) = 2 \cdot \frac{2}{5} + 1 \cdot \frac{1}{2} = \frac{13}{10},$$
   matching the lower bound $\frac{2 \cdot 1}{2^2 + 1^2}\cdot 2 + \frac{1 \cdot 1}{1^2 + 1^2}\cdot 1$,
   yet $P_4$ is not regular (degrees $1, 2, 2, 1$), not $(2, 1)$-semiregular bipartite (edge
   $\{1, 2\}$ has degrees $(2, 2)$), and not in $\Gamma_1$ (the edge $\{1, 2\}$ does not have
   degree pair $(1, 1)$).

3. **Compiled Lean counterexample** (`Papers/arxiv_2408_05424/DegreeBounds.lean`):
   - `Papers.arxiv_2408_05424.not_maxMin_bound_eq_iff_literal_pathGraph_four`

4. **Sharp repaired Lean theorems** (`Papers/arxiv_2408_05424/DegreeBounds.lean`):
   - `Papers.arxiv_2408_05424.Connected.inverseSymmetricDivisionDegIndex_eq_maxMin_bound_iff`: on
     a connected graph with `G.edgeFinset.Nonempty`, equality holds if and only if `G.IsRegular`,
     `G.IsSemiregularBipartite G.maxDegree G.minDegree`, `IsInGammaOne G`, or
     `G.maxDegree = G.minDegree + 1`.
   - `Papers.arxiv_2408_05424.Connected.inverseSymmetricDivisionDegIndex_eq_maxMin_bound_iff_of_add_two_le`:
     under the gap condition `G.minDegree + 2 ≤ G.maxDegree`, the three-class equivalence holds
     as stated.

---

### Discrepancy 3 — Equality Case of the $ISDD$–$GA$–$M_2$ Bound (Theorem 3.3, Eq. (8))

1. **Source location**: `main.tex`, Section 3, Theorem 3.3 at lines
   527–532 (Eq. (8), and proof Eq. (11) at line 550):
   > Let $G$ be graph with $m$ edges and maximum degree $\Delta$. Then
   > $$ISDD(G) \ge \frac{\Delta^2 GA^2(G)}{4m \Delta^2 - 2 M_2(G)}$$
   > with equality if and only if $G$ is a regular graph.

2. **Statement discrepancy & counterexample**:
   In the proof (Eq. (11), line 550), equality is asserted to hold if and only if
   $d_i = \Delta$ for all $v_i \in V(G)$. Because the sum runs over edges $v_i v_j \in E(G)$,
   isolated vertices contribute no terms, so equality holds whenever every non-isolated vertex has
   degree $\Delta$. Unlike Section 2 and Lemma 3.6, the theorem does not assume $G$ is
   connected or has $\delta(G) \ge 1$.

   Concrete witness on $G = K_3 \sqcup K_1$ (`erratum1Counterexample : SimpleGraph (Fin 4)`):
   $m = 3 > 0$, $\Delta = 2$, $GA(G) = 3$, $M_2(G) = 12$, the denominator
   $4m\Delta^2 - 2M_2(G) = 24 > 0$ is strictly positive, and
   $$ISDD(G) = \frac{3}{2} = \frac{2^2 \cdot 3^2}{4 \cdot 3 \cdot 2^2 - 2 \cdot 12},$$
   yet $G$ is not regular (degrees are $2, 2, 2, 0$).

3. **Compiled Lean counterexamples** (`Papers/arxiv_2408_05424/IndexRelations.lean`):
   - `Papers.arxiv_2408_05424.erratum1Counterexample`,
     `Papers.arxiv_2408_05424.erratum1Counterexample_den_pos`,
     `Papers.arxiv_2408_05424.erratum1Counterexample_equality`,
     `Papers.arxiv_2408_05424.erratum1Counterexample_not_isRegular`

4. **Sharp repaired Lean theorems** (`Papers/arxiv_2408_05424/IndexRelations.lean`):
   - `Papers.arxiv_2408_05424.inverseSymmetricDivisionDegIndex_eq_ga_bound_iff`: for any graph
     with `G.edgeFinset.Nonempty`, equality holds if and only if `∀ v, 0 < G.degree v →
     G.degree v = G.maxDegree`.
   - `Papers.arxiv_2408_05424.inverseSymmetricDivisionDegIndex_eq_ga_bound_iff_isRegular_of_minDegree_pos`
     and `Papers.arxiv_2408_05424.Connected.inverseSymmetricDivisionDegIndex_eq_ga_bound_iff_isRegular`:
     under `0 < G.minDegree` or `G.Connected` (with `G.edgeFinset.Nonempty`), equality holds if
     and only if `G.IsRegular`.

---

### Discrepancy 4 — Equality Case of the $ISDD$–$M_1$–$F$ Bound (Theorem 3.8)

1. **Source location**: `main.tex`, Section 3, Theorem 3.8 at lines
   918–921 (and proof line 944):
   > Let $G$ be a graph with $m$ edges. Then
   > $$ISDD(G) \ge \frac{M_1(G)^2}{2 F(G)} - \frac{m}{2}$$
   > with equality if and only if $G$ is a regular graph or $G$ is a semiregular bipartite graph or
   > $G \in \Gamma_3$.

2. **Statement discrepancy & counterexample**:
   On line 944, the proof invokes Lemma 3.6 (which explicitly assumes $G$ is connected)
   without requiring $G$ to be connected in the theorem statement. Any graph with nonempty edge set
   whose edges all share the same value of $(d_i + d_j) / (d_i^2 + d_j^2)$ attains equality in
   weighted AM–HM, even across disconnected components of different types.

   Concrete witness with no isolated vertices ($\delta = 3 > 0$): let
   $G = K_{3, 6} \sqcup K_6$ (`erratum2Counterexample : SimpleGraph ((Fin 3 ⊕ Fin 6) ⊕ Fin 6)`).
   Every edge of $K_{3, 6}$ has degrees $(6, 3)$ with ratio $\frac{6 + 3}{6^2 + 3^2} = \frac{1}{5}$,
   and every edge of $K_6$ has degrees $(5, 5)$ with ratio $\frac{5 + 5}{5^2 + 5^2} = \frac{1}{5}$.
   One has $m = 33$, $M_1(G) = 312$, $F(G) = 1560 > 0$, and
   $$ISDD(G) = 18 \cdot \frac{2}{5} + 15 \cdot \frac{1}{2} = \frac{147}{10}
   = \frac{312^2}{2 \cdot 1560} - \frac{33}{2},$$
   yet $G$ is not regular (degrees $3, 5, 6$), not bipartite (contains $K_6$), hence neither
   semiregular bipartite nor in $\Gamma_3$.

3. **Compiled Lean counterexamples** (`Papers/arxiv_2408_05424/IndexRelations.lean`):
   - `Papers.arxiv_2408_05424.erratum2Counterexample`,
     `Papers.arxiv_2408_05424.erratum2Counterexample_minDegree_pos`,
     `Papers.arxiv_2408_05424.erratum2Counterexample_forgottenIndex_pos`,
     `Papers.arxiv_2408_05424.erratum2Counterexample_equality`,
     `Papers.arxiv_2408_05424.erratum2Counterexample_isdd_eq`,
     `Papers.arxiv_2408_05424.erratum2Counterexample_not_extremal`

4. **Sharp repaired Lean theorems** (`Papers/arxiv_2408_05424/IndexRelations.lean`):
   - `Papers.arxiv_2408_05424.inverseSymmetricDivisionDegIndex_eq_zagreb_forgotten_bound_iff_edgeDegRatio_const`:
     for any graph with `G.edgeFinset.Nonempty`, equality holds if and only if `(d_u + d_v) /
     (d_u^2 + d_v^2)` is constant across all edges of `G`.
   - `Papers.arxiv_2408_05424.Connected.inverseSymmetricDivisionDegIndex_eq_zagreb_forgotten_bound_iff`:
     under `G.Connected` and `G.edgeFinset.Nonempty`, equality holds if and only if `G.IsRegular`,
     `G.IsSemiregularBipartiteGraph`, or `IsInGammaThree G`.

---

### Formalization Notes

- **Nonempty-graph and denominator guards**: In Section 2, Lemma 2.2 and the general
  Theorem 2.4 lower bound include the nonzero-denominator guard `0 < (Δ - 1)^2 + δ^2`
  (avoiding division by zero when $(\Delta, \delta) = (1, 0)$), while the connected Theorem 2.4
  lower bound and equality characterization require `G.edgeFinset.Nonempty` (since on $K_1$ one has
  $\Delta = \delta = 0$). In Section 3 (Lemma 3.1, Theorem 3.3, Remark 3.5, and Theorem 3.8),
  nonempty edge-set (`G.edgeFinset.Nonempty`) hypotheses are stated explicitly to avoid division by
  zero on edgeless graphs. Likewise, the classical Radon and weighted AM–HM inequalities
  (Lemma 3.2, Lemma 3.7) include explicit positivity hypotheses on weights/terms and
  nonemptiness on the index set (`PaperLib/Analysis/Real/Radon.lean`).
- **Ordered endpoint degrees**: In Lemma 2.2 and Corollary 2.3, the paper's notation
  $(d_i, d_j) \neq (\Delta, \delta)$ for an edge $v_i v_j$ follows the convention $d_i \ge d_j$
  stated in Lemma 2.1 and the proofs; the formalization provides both the explicit ordered
  version `G.degree v ≤ G.degree u` and the unordered `Papers.arxiv_2408_05424.edgeDegPair`
  version.
- **Duplicate source labels**: `main.tex` reuses duplicate LaTeX labels for
  Theorem 2.4 and Theorem 2.6, and for Lemma 2.1 and Corollary 2.7; both
  pairs are distinguished by their compiled item numbers in `README.md` and module docstrings.

## Source & Attribution

- **Title**: Bounds on the Inverse symmetric division deg index and the relation with other
  topological indices of graphs
- **Authors**: Kinkar Chandra Das, B. R. Rakshith, Wojciech Macek
- **Copyright**: Copyright © 2024 Kinkar Chandra Das, B. R. Rakshith, and Wojciech Macek (retained
  under the source paper license)
- **Source**: [arXiv:2408.05424v1](https://arxiv.org/abs/2408.05424) (`arXiv:2408.05424`,
  submitted 2024-08-09; `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source preprint and this formalization are provided as-is
  without warranties of any kind (see Section 5 of CC BY 4.0,
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2408_05424/`
  (together with `Papers/arxiv_2408_05424.lean`, and `README.md`) are an AI-generated
  formalization adapted from the source preprint, translating its definitions, theorems, proofs, and
  figure constructions into Lean 4 and documenting four equality-characterization discrepancies in
  `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Reusable Theory Used

- `PaperLib.Analysis.Real.Radon`: finite-sum Radon inequality (`p > 0`) with strict-convexity
  proportionality equality, Titu's / Engel's lemma (`p = 1`), and weighted AM–HM inequality.
- `PaperLib.Combinatorics.TopologicalIndex.Degree` &
  `PaperLib.Combinatorics.TopologicalIndex.Ratio`: canonical Zagreb and forgotten indices
  (`firstZagrebIndex`, `secondZagrebIndex`, `forgottenIndex`), degree-ratio weights (`isddWeight`,
  `sddWeight`, `gaWeight`), degree-ratio indices (`geometricArithmeticIndex`,
  `symmetricDivisionDegIndex`, `inverseSymmetricDivisionDegIndex`), `IsSemiregularBipartite`,
  Das's edge lower bound (Lemma 2.1), and Ghorbani et al.'s $GA$–$ISDD$ bound (Lemma 3.1).

## Mathematical Overview

1. **Extremal Graph Classes & Edge Invariants (`ExtremalClasses.lean`)**:
   - Models unordered endpoint degree pairs `Papers.arxiv_2408_05424.edgeDegPair`, counts
     `Papers.arxiv_2408_05424.maxMinEdgeCount` ($\ell$) and
     `Papers.arxiv_2408_05424.equalDegEdgeCount` ($k$), the edge invariant
     `Papers.arxiv_2408_05424.edgeDegRatio` ($(d_u + d_v)/(d_u^2 + d_v^2)$), and the three extremal
     families `Papers.arxiv_2408_05424.IsInGammaOne` ($\Gamma_1$),
     `Papers.arxiv_2408_05424.IsInGammaTwo` ($\Gamma_2$), and
     `Papers.arxiv_2408_05424.IsInGammaThree` ($\Gamma_3$), with isomorphism invariance, exact $ISDD$
     and edge-ratio formulas, and non-vacuity witnesses (`gammaOneWitness`, `pathGraph 4`,
     `gammaThreeWitness`).
2. **Degree-Based Bounds on $ISDD$ (`DegreeBounds.lean`)**:
   - Formalizes Lemma 2.1, Claim 1 and Lemma 2.2, tree Corollary 2.3, the $(\Delta, \delta, m, \ell)$
     lower bound Theorem 2.4, upper edge bound Lemma 2.5, the $(\Delta, m, k)$ upper bound
     Theorem 2.6, and the order-$n$ upper bound Corollary 2.7.
   - Identifies and repairs the $\Delta = \delta + 1$ equality-characterization gap in Lemma 2.2 and
     Theorem 2.4 via `pathGraph 4` (`not_isddWeight_secondMin_eq_iff_literal_pathGraph_four`,
     `not_maxMin_bound_eq_iff_literal_pathGraph_four`).
3. **Relations with $GA$, $M_1$, $M_2$, and $F$ (`IndexRelations.lean`)**:
   - Formalizes Theorem 3.3 (Eq. (8)), Remarks 3.4–3.5, the connected edge-ratio characterization
     Lemma 3.6, and Theorem 3.8 via weighted AM–HM (Lemma 3.7).
   - Identifies and repairs the missing isolated-vertex / connectedness hypotheses in Theorem 3.3
     (refuted by $K_3 \sqcup K_1$, `erratum1Counterexample`) and Theorem 3.8 (refuted by
     $K_{3,6} \sqcup K_6$, `erratum2Counterexample`, with $\delta = 3 > 0$).
4. **Figures 1–3 Constructions (`FigureWitnesses.lean`)**:
   - Explicitly constructs `figOneGraph` ($H_1$ on 19 vertices, 24 edges, $ISDD = 672/65$),
     `figTwoGraph` ($H_2$ on 14 vertices, 37 edges, $ISDD = 2237/122$), and `figThreeGraph`
     ($H_3$ on 30 vertices, 162 edges, $ISDD = 297/5$), proving connectedness, membership in
     $\Gamma_1, \Gamma_2, \Gamma_3$, exclusion from regular and semiregular bipartite graphs, and
     exact equality in Theorems 2.4, 2.6, Lemma 3.6, and Theorem 3.8.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Indices & semiregular bipartite (L118–141) | `TopologicalIndex/Ratio.lean` | `inverseSymmetricDivisionDegIndex`, `symmetricDivisionDegIndex`, `geometricArithmeticIndex`, `IsSemiregularBipartite` |
| Sec. 2, Lemma 2.1 (L151–154) | `TopologicalIndex/Ratio.lean` | `isddWeight_minDegree_maxDegree_le`, `isddWeight_minDegree_maxDegree_eq_iff` |
| Sec. 2, Lemma 2.2 & Claim 1 (L156–232) | `DegreeBounds.lean` | `claim_one_isddWeight_le`, `isddWeight_secondMin_le`, `isddWeight_secondMin_eq_iff`, `isddWeight_secondMin_eq_iff_of_add_two_le`, `not_isddWeight_secondMin_eq_iff_literal_pathGraph_four` |
| Sec. 2, Corollary 2.3 (L235–252) | `DegreeBounds.lean` | `IsTree.four_le_card_of_adj_ne`, `IsTree.isddWeight_ge_card_sub_two` |
| Sec. 2, Fig. 1 & $\Gamma_1$ (L254–319) | `ExtremalClasses.lean`, `FigureWitnesses.lean` | `IsInGammaOne`, `figOneGraph`, `figOneGraph_isInGammaOne`, `figOneGraph_eq_maxMin_bound` |
| Sec. 2, Theorem 2.4 (L320–371) | `DegreeBounds.lean` | `inverseSymmetricDivisionDegIndex_ge_maxMin_bound`, `Connected.inverseSymmetricDivisionDegIndex_eq_maxMin_bound_iff`, `not_maxMin_bound_eq_iff_literal_pathGraph_four` |
| Sec. 2, Fig. 2 & $\Gamma_2$ (L373–452) | `ExtremalClasses.lean`, `FigureWitnesses.lean` | `IsInGammaTwo`, `figTwoGraph`, `figTwoGraph_isInGammaTwo`, `figTwoGraph_eq_equalDeg_bound` |
| Sec. 2, Lemma 2.5 (L447–450) | `DegreeBounds.lean` | `isddWeight_le_maxDegree_sub_one`, `isddWeight_eq_maxDegree_sub_one_iff` |
| Sec. 2, Theorem 2.6 (L453–499) | `DegreeBounds.lean` | `inverseSymmetricDivisionDegIndex_le_equalDeg_bound`, `Connected.inverseSymmetricDivisionDegIndex_eq_equalDeg_bound_iff` |
| Sec. 2, Corollary 2.7 (L501–509) | `DegreeBounds.lean` | `inverseSymmetricDivisionDegIndex_le_order_maxDegree_bound`, `Connected.inverseSymmetricDivisionDegIndex_eq_order_maxDegree_bound_iff` |
| Sec. 3, Lemma 3.1 (L516) | `TopologicalIndex/Ratio.lean` | `ga_sq_div_four_mul_card_le_inverseSymmetricDivisionDegIndex` |
| Sec. 3, Lemma 3.2 (Radon, L520–524) | `Analysis/Real/Radon.lean` | `Real.rpow_sum_div_sum_rpow_le`, `Real.rpow_sum_div_sum_rpow_eq_iff`, `Real.sq_sum_div_sum_le_sum_sq_div` |
| Sec. 3, Theorem 3.3 & Eq. (8) (L527–566) | `IndexRelations.lean` | `ga_sq_mul_maxDegree_sq_div_le_inverseSymmetricDivisionDegIndex`, `inverseSymmetricDivisionDegIndex_eq_ga_bound_iff`, `Connected.inverseSymmetricDivisionDegIndex_eq_ga_bound_iff_isRegular`, `erratum1Counterexample` |
| Sec. 3, Remarks 3.4–3.5 (L568–574) | `IndexRelations.lean` | `ga_sq_div_four_mul_card_le_ga_maxDegree_bound`, `ga_sq_div_four_mul_card_lt_ga_maxDegree_bound`, `ga_sq_div_four_mul_card_lt_inverseSymmetricDivisionDegIndex` |
| Sec. 3, Fig. 3 & $\Gamma_3$ (L579–853) | `ExtremalClasses.lean`, `FigureWitnesses.lean` | `IsInGammaThree`, `figThreeGraph`, `figThreeGraph_isInGammaThree`, `figThreeGraph_eq_zagreb_forgotten_bound` |
| Sec. 3, Lemma 3.6 (L855–910) | `IndexRelations.lean` | `Connected.forall_edgeDegRatio_eq_iff` |
| Sec. 3, Lemma 3.7 (AM–HM, L912–916) | `Analysis/Real/Radon.lean` | `Real.weightedHarmonicMean_le_weightedArithmeticMean`, `Real.weightedHarmonicMean_eq_weightedArithmeticMean_iff_of_pos` |
| Sec. 3, Theorem 3.8 (L918–945) | `IndexRelations.lean` | `firstZagrebIndex_sq_div_two_forgottenIndex_sub_le_inverseSymmetricDivisionDegIndex`, `inverseSymmetricDivisionDegIndex_eq_zagreb_forgotten_bound_iff_edgeDegRatio_const`, `Connected.inverseSymmetricDivisionDegIndex_eq_zagreb_forgotten_bound_iff`, `erratum2Counterexample` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv_2408_05424/ExtremalClasses.lean` | 1,033 |
| `Papers/arxiv_2408_05424/DegreeBounds.lean` | 1,421 |
| `Papers/arxiv_2408_05424/IndexRelations.lean` | 1,249 |
| `Papers/arxiv_2408_05424/FigureWitnesses.lean` | 786 |
| `Papers/arxiv_2408_05424.lean` | 98 |
| **Total (`Papers/arxiv_2408_05424*`)** | **4,587** |
