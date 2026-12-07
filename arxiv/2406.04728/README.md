# Monotonic Decompositions of Submodular Set Functions (`arXiv:2406.04728`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Monotonic Decompositions of Submodular Set Functions*
(`arXiv:2406.04728`, Kristóf Bérczi, Boglárka Gehér, András Imolay, László Lovász, and
Tamás Schwarcz; note `NOTICE` records bare `arXiv:2406.04728`
without a version suffix) inside `namespace Papers.arxiv_2406_04728`, built on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers and proved entirely **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

All compiled theorems, propositions, lemmas, corollaries, examples, and remarks in Sections 2–7 are
proved unconditionally under standard Lean axioms; the three open problems posed in Section 8
(`CutSumDecompMonotonicityConjecture`, arbitrary planar graphs beyond triangulations, and
`BoundedVariationDiffSubmodularConjecture`) are formalized as `Prop` statements together with
conditional implications and finite/planar/non-triangulation test instances. Eight minor compiled
source statement discrepancies identified during formalization are documented with verified Lean
counterexamples, witnesses, and sharp repairs under `## Formalization Notes` below.

## Source & Attribution

- **Title**: *Monotonic Decompositions of Submodular Set Functions*
- **Author(s)**: Kristóf Bérczi, Boglárka Gehér, András Imolay, László Lovász, Tamás Schwarcz
- **Copyright**: Copyright © 2026 Kristóf Bérczi, Boglárka Gehér, András Imolay, László Lovász, Tamás Schwarcz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.04728 (`arXiv:2406.04728v1`); DOI: https://doi.org/10.1137/24m1675357; SIAM Journal on Discrete Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2406_04728.CutSumDecompMonotonicityConjecture` (Open Problem 1, Section 8) is passed as an explicit `(hconj : CutSumDecompMonotonicityConjecture)` hypothesis to `Papers.arxiv_2406_04728.cutSumDecompMonotonicityConjecture_implies_triCover_sandwich` and `Papers.arxiv_2406_04728.cutSumDecompMonotonicityConjecture_implies_intTriCover_sandwich`; `Papers.arxiv_2406_04728.BoundedVariationDiffSubmodularConjecture` (Open Problem 3, Section 8) is defined as a `Prop` statement.

## Formalization Notes

During formalization, eight local discrepancies in `decomposition.tex` (`arXiv:2406.04728`) were identified, witnessed with formal counterexamples, and repaired sharply so all downstream results hold as stated:

1. **Endpoint discontinuity in the concave Lebesgue example (`decomposition.tex:250`, Section 2)**:
   The text asserts that for a concave, non-monotone, non-antitone function $h \colon [0, 1] \to \mathbb{R}_+$ with $h(0) = 0$, one may set $x_0 = \mathrm{argmax}(h)$. Because $h$ is only assumed concave on $[0, 1]$ and need not be continuous at the endpoints, $h$ need not attain a maximum on $[0, 1]$: for `discontConcaveH` ($x$ on $[0, 1)$ and $0$ at $x = 1$), `Papers.arxiv_2406_04728.discontConcaveH_no_maxOn` verifies $h(0) = 0$, $h \ge 0$, concavity on $[0, 1]$, failure of monotonicity and antitonicity, and nonexistence of a maximum on $[0, 1]$. The $1$-bounded monotonic sum-decomposition theorem still holds unconditionally (`Papers.arxiv_2406_04728.exists_one_bounded_sumDecomp_concave_lebesgue` and `Papers.arxiv_2406_04728.discontConcaveH_has_one_bounded_sumDecomp`) via a three-way branch on $(0, 1)$ using $M := \sup_{t \in (0, 1)} h(t)$.

2. **Canonical double dual (`decomposition.tex:311`, Section 3.2)**:
   The discussion following the definition of $\varphi^*$ writes $\varphi^{**} := (\varphi^*)^* = 0$ and $\overline{\varphi^*} = 0$. While this holds for charges, it fails for general strongly bounded increasing submodular functions: on `MeasureTheory.finThreeCapTwo` ($U_{2,3}$ rank function on `Fin 3`), `Papers.arxiv_2406_04728.canonDual_finThreeCapTwo_counterexample` proves that $\overline{\varphi^*}(\text{univ}) = 3 \neq 0$ and $\varphi^{**} = \varphi \neq 0$. The identity $\underline{\varphi} = \varphi - \varphi^{**} = \overline{\varphi} - \overline{\varphi^*}$ and Theorem 3.1 remain valid (`Papers.arxiv_2406_04728.canonDual_double_apply` and `Papers.arxiv_2406_04728.theorem_lowerChargeOn_characterization`).

3. **Nonemptiness hypothesis in Lemma 4.9 (`lem:extremal 2`, `decomposition.tex:481–483`, Section 4.1)**:
   Lemma 4.9 states that for $\varphi = \sum_{\emptyset \neq A \subseteq J,\, |A| \le \ell} \varphi_A$ and any pairwise disjoint $A_0, A_1, \dots, A_k \subseteq J$, one has $V_\varphi(A_0; A_1, \dots, A_k) = 0$ if and only if $k > \ell$. If some $A_i = \emptyset$ ($1 \le i \le k$) with $1 \le k \le \ell$, the alternating sum vanishes identically even though $k \le \ell$: `Papers.arxiv_2406_04728.lemma_4_9_empty_set_counterexample` verifies this on `Fin 1` with $\ell = k = 1$ and $A_0 = A_1 = \emptyset$. Requiring each $A_i$ ($1 \le i \le k$) to be nonempty repairs the equivalence (`Papers.arxiv_2406_04728.alternatingSum_sumHitIndicatorLe_eq_zero_iff`).

4. **Additive charge term in the Section 4.3 converse characterizations (`decomposition.tex:574`)**:
   The prose asserts that Examples 4.14 (`ex:modular`) and 4.15 (`ex:cutfn`) characterize $\infty$-alternating and weakly $\infty$-alternating functions with vanishing alternating sums for $k \ge 3$ on pairwise disjoint sets. Without an additive charge term, these converses fail: on `Fin 2`, `hitIndicator {0}` is $\infty$-alternating with vanishing alternating sums for all $k \ge 3$ yet equals no graph incident function $e_{G,w}$ (`Papers.arxiv_2406_04728.finTwo_hitIndicator_zero_witness`), and $X \mapsto |X|$ is weakly $\infty$-alternating with vanishing alternating sums for all $k \ge 2$ yet equals no graph cut function $d_{G,w}$ (`Papers.arxiv_2406_04728.finTwo_ncard_witness`). Including an additive nonnegative charge (resp. signed charge) yields exact characterizations (`Papers.arxiv_2406_04728.isInfAlternatingOn_univ_and_alternatingSum_three_eq_zero_iff` and `Papers.arxiv_2406_04728.isWeaklyInfAlternatingOn_univ_and_alternatingSum_three_eq_zero_iff`).

5. **Nonnegativity clamping in the second proof of Theorem 4.18 (`decomposition.tex:621–628`, Section 4.4)**:
   The second proof sets $m := \max \{ V_\varphi(A_0; A_1, \dots, A_k) \}$ and claims $\varphi_2 := m \sum_{\emptyset \neq A \subseteq J} \varphi_A$ is $\infty$-alternating. When $\varphi$ is already $\infty$-alternating with strictly negative alternating sums, $m < 0$: on `Fin 2` with `sumHitIndicatorLe (Fin 2) 2`, `Papers.arxiv_2406_04728.rawUniformShiftConst_fin_two_neg` verifies $m \le -1 < 0$ and shows the unclamped shift fails to be $\infty$-alternating. Taking $\max(0, m)$ (`uniformShiftConst`) repairs the construction (`Papers.arxiv_2406_04728.uniformDiff_isInfAlternatingOn_and_isDiffDecompOn`).

6. **Boundary condition $n \ge 2$ in Remark 5.13 (`decomposition.tex:852–854`, Section 5.3)**:
   Remark 5.13 symmetrizes the Theorem 5.10 construction via $\tilde{\varphi}(X) = \varphi(X) + \varphi(J \setminus X) + 1$ on $J = \mathrm{Fin}\, n$ and inherits $\varphi_1(J), \varphi_2(J) \ge n$ and $\|\tilde{\varphi}\| = 1$. At $n = 1$, every subset of $\mathrm{Fin}\, 1$ is $\emptyset$ or $\mathrm{univ}$, so $\tilde{\varphi} \equiv 0$, $\|\tilde{\varphi}\| = 0 \neq 1$, and the trivial decomposition $(0, 0)$ satisfies $\varphi_1(J) = 0 < 1$ (`Papers.arxiv_2406_04728.symDiffCounterexample_one_counterexample`). For all $n \ge 2$, both $\|\tilde{\varphi}\| = 1$ (`Papers.arxiv_2406_04728.supNormOn_symDiffCounterexample`) and $\varphi_1(J), \varphi_2(J) \ge n$ (`Papers.arxiv_2406_04728.le_univ_of_isDiffDecompOn_symDiffCounterexample`) hold as stated.

7. **Normalization sign in the proof of Theorem 6.2 (`thm:weakly`, `decomposition.tex:879`, Section 6)**:
   The proof writes that by "decreasing $\alpha_{\{a\}}$ and increasing $\mu$ for all sets containing $a$ by the same constant, we may assume that $\mu(a) \cdot \alpha_{\{a\}} = 0$". Since $\psi = \varphi - \mu$, preserving $\varphi - \mu$ requires *decreasing* both $\alpha_{\{a\}}$ and $\mu$ on sets containing $a$ by the same constant $c_a = \min(\mu(\{a\}), \alpha_{\{a\}})$ (increasing $\mu$ instead yields $\varphi - \mu - 2c_a \varphi_{\{a\}} \neq \psi$). Subtracting $c_a \varphi_{\{a\}}$ from both $\varphi$ and $\mu$ preserves $\varphi - \mu = \psi$, nonnegativity of $\varphi$ and $\mu$, and gives $\mu(\{a\}) \cdot \alpha_{\{a\}} = 0$ (`Papers.arxiv_2406_04728.exists_normalized_infAlternating_sub_nonnegCharge` and `Papers.arxiv_2406_04728.exists_cBounded_decomps_of_isWeaklyInfAlternatingOn`).

8. **Inequality direction in the Corollary 7.5 bridge (`decomposition.tex:1003`, Section 7.1)**:
   The prose preceding Corollary 7.5 writes that for any $c < 2$ there exists a triangle-free simple graph $G = (V, E)$ with $\max_{X \subseteq V} d(X) > c \cdot |E|$. Since every graph cut satisfies $d(X) \le |E|$ (`Papers.arxiv_2406_04728.graphCut_one_le_card_edgeFinset`), `Papers.arxiv_2406_04728.not_mul_card_edgeFinset_lt_supNormOn_graphCut_one` shows $c \cdot |E| < \|d_1\|$ cannot hold for any $c \ge 1$. Proposition 7.1 (`prop:erdos`, $b(G) \le \tfrac{1}{2} + \varepsilon$) instead gives the intended bound $c \cdot \max_{X \subseteq V} d(X) < |E|$ (`Papers.arxiv_2406_04728.exists_cliqueFree_three_mul_supNormOn_graphCut_one_lt`), from which Corollary 7.5 follows (`Papers.arxiv_2406_04728.exists_graphCut_no_cBoundedSumDecomp_of_lt_two`).

## Module Overview

All modules live under `Papers/arxiv-2406.04728/` and are re-exported by
`Papers/arxiv-2406.04728.lean`:

| Module | Paper Scope | Key Declarations (`Papers.arxiv_2406_04728.*`) |
| :--- | :--- | :--- |
| `CutFunctions.lean` | §2 hypergraph/graph cut, induced, incident functions & finite warm-up | `hypergraphCut_add`, `hypergraphInduced_add`, `hypergraphIncident_add`, `isSubmodularOn_hypergraphCut`, `graphIncident_add_graphInduced_eq_sum_singleton_cut`, `finite_warmup_monotonic_decompositions` |
| `ConcaveLebesgue.lean` | §2 concave functions of Lebesgue measure on `[0, 1]` | `isSubmodularOn_comp_lebesgueIcc01_iff_concaveOn`, `exists_one_bounded_sumDecomp_concave_lebesgue`, `discontConcaveH_no_maxOn`, `discontConcaveH_has_one_bounded_sumDecomp` |
| `StronglyBounded.lean` | §3.1–3.2 upper/lower charges, duality, strong maps | `upperCharge_canonical_sumDecomp_unique`, `upperCharge_countablyAdditive_of_continuousFromBelow`, `continuousFromAbove_of_continuousFromBelow_of_stronglyBounded`, `canonDual_finThreeCapTwo_counterexample`, `theorem_lowerChargeOn_characterization`, `infLowerCharge_characterization`, `remark_diverging_upper_and_lower` |
| `AlternatingTheory.lean` | §4.1–4.2 Choquet cone, coverage/partition matroid, weak–strong equivalence & strict hierarchy | `isInfAlternatingOn_univ_iff_isCoverageFunction`, `isInfAlternatingOn_univ_iff_mem_unitPartitionMatroid_cone`, `exists_isNormalizedExtremalInfAlt_nat_not_hitIndicator`, `alternatingSum_sumHitIndicatorLe_eq_zero_iff`, `lemma_4_9_empty_set_counterexample`, `isKAlternatingOn_iff_forall_Icc_isWeaklyKAlternatingOn`, `exists_isKAlternatingOn_not_succ` |
| `AlternatingExamples.lean` | §4.3 constant/modular/cut examples, converses, 4-hyperedge cut, loopless matroids | `isWeaklyInfAlternatingOn_graphCut`, `isInfAlternatingOn_univ_and_alternatingSum_three_eq_zero_iff`, `isWeaklyInfAlternatingOn_univ_and_alternatingSum_three_eq_zero_iff`, `finTwo_hitIndicator_zero_witness`, `finTwo_ncard_witness`, `not_isWeaklyKAlternatingOn_three_hypergraphCut_singleEdgeFour`, `loopless_matroid_rk_tfae` |
| `AlternatingDiff.lean` | §4.4 Theorem 4.18 (matrix-inverse & uniform-shift proofs) | `choquetInvMatrix_mul_hitMatrix`, `canonicalDiff_isInfAlternatingOn_and_isDiffDecompOn`, `uniformDiff_isInfAlternatingOn_and_isDiffDecompOn`, `exists_isInfAlternatingOn_diff_eq`, `rawUniformShiftConst_fin_two_neg` |
| `GeneralSubmodular.lean` | §5.1–5.3 compactness reduction & bounded submodular counterexamples | `isPropDecomposableOn_iff_exists_bound`, `exists_finite_submodular_no_cBoundedSumDecomp`, `exists_bounded_submodular_no_sumDecomp`, `exists_finite_submodular_no_cBoundedDiffDecomp`, `exists_bounded_submodular_no_diffDecomp`, `le_fst_univ_of_isSumDecompOn_symSumCounterexample`, `le_univ_of_isDiffDecompOn_symDiffCounterexample`, `symDiffCounterexample_one_counterexample` |
| `WeaklyInfAlt.lean` | §6 weakly ∞-alternating 7-bounded decompositions & §6 remark | `isWeaklyInfAlternatingOn_univ_iff_exists_infAlternating_sub_nonnegCharge`, `weaklyInfAlt_bound_claim1`, `weaklyInfAlt_bound_claim2`, `exists_cBounded_decomps_of_isWeaklyInfAlternatingOn`, `exists_cBounded_decomps_of_isWeaklyInfAlternatingOn_algebra`, `not_isWeaklyInfAlternatingOn_sumCounterexample`, `not_isWeaklyInfAlternatingOn_diffCounterexample` |
| `CutTriangleFree.lean` | §7 greedy max-cut, 2/4-bounded decompositions, Erdős 1967, §7.1 triangle-free graphs | `exists_graphCut_ge_half_totalEdgeWeight`, `isCBoundedSumDecompOn_two_graphCut`, `isCBoundedDiffDecompOn_four_graphCut`, `prop_erdos_triangleFree_bipartiteDensity_le`, `exists_cliqueWeight_hypergraphInduced_eq`, `graphCut_singleton_le_cliqueWeight_sum`, `sumDecompMin_graphCut_eq_totalEdgeWeight_of_cliqueFree_three`, `exists_graphCut_no_cBoundedSumDecomp_of_lt_two` |
| `CutUpperBound.lean` | §7.2 complete graphs, clique-cover LP upper bound, `K₇ - e`, `cor:nu*`, `K₅` | `isCBoundedSumDecompOn_one_graphCut_top`, `sumDecompMin_graphCut_le_sInf_cliqueDecomp`, `k7MinusEdge_sumDecompMin_lt_lp_min`, `sumDecompMin_graphCut_le_sub_fracTriPackingNum`, `top_fin_five_sInf_cliqueDecomp_lt_sub_fracTriPackingNum` |
| `CutPlanarWheel.lean` | §7.2 triangulated planar graphs & wheel graph `W_n` | `supNormOn_graphCut_one_planar_triangulation`, `sumDecompMin_graphCut_one_planar_triangulation`, `exists_one_bounded_sumDecomp_planar_triangulation`, `sumDecompMin_wheelGraph_sub_one_eq`, `not_mem_range_intCast_sumDecompMin_wheelGraph` |
| `OpenProblems.lean` | §8 open problems, conditional sandwich, line-1003 cut note, witnesses | `CutSumDecompMonotonicityConjecture`, `cutSumDecompMonotonicityConjecture_implies_triCover_sandwich`, `exists_planar_triangulation_cut_and_sumDecompMin`, `BoundedVariationDiffSubmodularConjecture`, `boundedVariationDiffSubmodular_of_finite`, `not_mul_card_edgeFinset_lt_supNormOn_graphCut_one`, `joint_intended_domain_witnesses` |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2406_04728'
```
