# Enumeration of Minimal Transversals of Hypergraphs of Bounded VC-Dimension

Lean 4 formalization of **Arnaud Mary**, *"Enumeration of minimal transversals of hypergraphs of bounded VC-dimension"*, `arXiv:2407.00694` (v2, 2026-01-30 revision).

All definitions, algorithms, complexity bounds, and theorems in this formalization are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or unproved external assumptions.

## Formalization Notes

Source: Arnaud Mary, *"Enumeration of minimal transversals of hypergraphs of bounded VC-dimension"*, `arXiv:2407.00694` (v2, 2026-01-30 revision, `vcdim4.tex`).

All items below concern compiled statements in `vcdim4.tex` (`arXiv:2407.00694`) and are accompanied by machine-checked counterexamples on Sperner hypergraphs under the paper's standing assumptions alongside amended theorems proved under standard Lean axioms.

### 1. Corollary 13 (`vcdim4.tex`, lines 459–464): Dependence on $|\mathcal{H}|$

- **Source statement (`vcdim4.tex`, line 460, `arXiv:2407.00694`)**: *"Algorithm 1 runs in time $O(2^k(n|\mathcal{G}|)^{k+1})$ on $k$-conformal hypergraphs."*
- **Note**: In Theorem 1, the hypothesis $\mathrm{VC\text{-}dim}(\mathcal{H}) < k$ implies $|\mathcal{H}| = O(n^k)$ by the Sauer–Shelah lemma, absorbing the cost of testing $(T, S) \notin \mathrm{traces}_k(\mathcal{H})$ in Loop 1 of Algorithm 1 (and of reading $\mathcal{H}$) into $O(n^{2k+1}|\mathcal{G}|)$. For $k$-conformal Sperner hypergraphs, however, $\mathrm{VC\text{-}dim}(\mathcal{H})$ is unbounded and $|\mathcal{H}|$ can be exponential in both $n$ and $|\mathcal{G}|$: for every $m \ge 1$, the exact pair-transversal family $\mathcal{H} = \mathcal{T}_m$ (`Finset.pairTransversals m`) and $\mathcal{G} = \mathcal{P}_m = \mathrm{Tr}(\mathcal{H})$ (`Finset.pairEdges m`) on $2m$ vertices form a valid Sperner `Trans-Hyp` instance where $\mathcal{H}$ is $2$-conformal, $|\mathcal{G}| = m$, and $|\mathcal{H}| = 2^m$. Any multi-stack Turing machine deciding `Trans-Hyp` on valid $2$-conformal instances must inspect at least $\Omega(|\mathcal{H}|) = \Omega(2^m)$ input symbols to distinguish $\mathcal{H}$ from proper subfamilies, ruling out any runtime bound of the form $O(((n + 1)(|\mathcal{G}| + 1))^d)$ independent of $|\mathcal{H}|$.
- **Counterexample & repair (`Papers/arxiv_2407_00694/Consequences.lean`)**:
  - Counterexample: `Papers.arxiv_2407_00694.not_exists_finTM2_time_bound_conformal_without_numEdges_H` proves that for all $C, d \in \mathbb{N}$, no `Turing.FinTM2` decider solves valid $2$-conformal `Trans-Hyp` instances within $C ((n + 1)(|\mathcal{G}| + 1))^d$ steps.
  - Amended results: `Papers.arxiv_2407_00694.dualizeLoop2Budgeted_eq_none_of_isConformal` confirms that Loop 2 of Algorithm 1 returns `none` whenever $k \le n$ and $\mathcal{H}$ is $k$-conformal, and `Papers.arxiv_2407_00694.solveTransHypConformalFull` together with `Papers.arxiv_2407_00694.inP_transHyp_conformal_subtype` establishes polynomial-time decidability (`Computability.InP`) in the full input encoding length (incorporating $|\mathcal{H}|$).

### 2. Section 4.2 Remark (`vcdim4.tex`, line 507): Forbidding the Complete Hypergraph as an Induced Subhypergraph

- **Source statement (`vcdim4.tex`, line 507, `arXiv:2407.00694`)**: *"For example, if $\mathcal{F}$ is the complete hypergraph on $k$ vertices (the hypergraph that contains all subsets as hyperedges), then the class $\mathscr{H}_{\mathcal{F}}^{\textsc{S}}$ is precisely the class of hypergraphs of VC-dimension strictly smaller than $k$."*
- **Note**: On `vcdim4.tex` lines 251 and 495, the induced subhypergraph of $\mathcal{H}$ on $V' \subseteq V$ is defined as $(V', \{F \cap V' \mid F \in \mathcal{H},\; F \cap V' \neq \emptyset\})$, which omits empty intersections. Consequently:
  1. If $\mathcal{F} = (V(\mathcal{F}), \mathcal{P}(V(\mathcal{F})))$ includes the empty hyperedge $\emptyset$, then no hypergraph contains $\mathcal{F}$ as an induced subhypergraph, so $\mathscr{H}_{\mathcal{F}}^{\textsc{S}}$ contains hypergraphs of arbitrary VC-dimension.
  2. If $\mathcal{F}$ is taken to be the complete nonempty-edge hypergraph $(V(\mathcal{F}), \mathcal{P}(V(\mathcal{F})) \setminus \{\emptyset\})$ (`completeNonemptyFinHypergraph k`), then $\mathcal{H} \in \mathscr{H}_{\mathcal{F}}^{\textsc{S}} \implies \mathrm{VC\text{-}dim}(\mathcal{H}) < k$ holds, but the converse fails on Sperner hypergraphs: on $4$ vertices, the $2$-uniform Sperner hypergraph $\mathcal{H} = \{\{0, 2\}, \{1, 3\}, \{0, 1\}\}$ has $\mathrm{VC\text{-}dim}(\mathcal{H}) = 1 < 2$ (no hyperedge is disjoint from $\{0, 1\}$, so $\emptyset$ is not realized on $\{0, 1\}$), yet its induced subhypergraph on $\{0, 1\}$ is $\{\{0\}, \{1\}, \{0, 1\}\}$, which is isomorphic to `completeNonemptyFinHypergraph 2`.
- **Counterexamples & repair (`Papers/arxiv_2407_00694/SubhypergraphClasses.lean`)**:
  - Counterexamples: `Papers.arxiv_2407_00694.forbidsInducedSub_complete_counterexample` and the $2$-uniform Sperner witness `Papers.arxiv_2407_00694.forbidsInducedSub_completeNonempty_counterexample_two` (plus `forbidsInducedSub_completeNonempty_counterexample_one`).
  - Amended results: `Papers.arxiv_2407_00694.vcDim_lt_of_mem_forbidsInducedSub_completeNonempty` proves the valid forward implication for induced subhypergraphs, and `Papers.arxiv_2407_00694.not_isPartialSubhypergraphCopy_complete_iff_vcDim_lt` proves the exact equivalence $\neg \mathrm{IsPartialSubhypergraphCopy}(\langle k, \mathcal{P}(\mathrm{Fin}\;k)\rangle, \mathcal{H}) \iff \mathrm{VC\text{-}dim}(\mathcal{H}) < k$ for partial subhypergraphs (`vcdim4.tex`, line 496).

### 3. Proposition 17 (`vcdim4.tex`, lines 511–515 and 531–538): Non-Strict Cardinality Bound and Definition of $\hat{\mathcal{H}}_k$

- **Source statements (`vcdim4.tex`, lines 511–515 and 531–538, `arXiv:2407.00694`)**:
  1. Proposition 17 (`vcdim4.tex`, line 533) writes $\mathrm{Tr}(\hat{\mathcal{H}}_k) = \{T \cup \{x\} \mid T \in \mathrm{Tr}(\mathcal{H}),\; |T| < n - k + 1\} \cup \mathcal{J}$ *"where $\mathcal{J}$ only contains subsets of size larger than $n - k + 1$"*, while its proof (`vcdim4.tex`, line 536) concludes the non-strict inequality $|T| \ge n - k + 1$.
  2. In `vcdim4.tex` line 511, the prose defines $\hat{\mathcal{H}}_k$ by adding *"$\binom{n}{k}$ new hyperedges of size $k+1$ corresponding to all $k$-subsets of vertices of $\mathcal{H}$ plus a new vertex $x$"* ($|X| = k$), whereas the bulleted display on line 514 writes $\{X \cup \{x\} \mid X \subseteq V(\mathcal{H}),\; |X| \le k\}$.
- **Note**:
  1. Under the $|X| = k$ construction (`hatDownEq`) used in the proof of Proposition 17, a minimal transversal $T \in \mathrm{Tr}(\hat{\mathcal{H}}_k)$ avoiding $x$ can have cardinality equal to $n - k + 1$: on the Sperner hypergraph $\mathcal{H} = \{\{0, 1\}\}$ over $n = 2$ vertices with $k = 2$ ($n - k + 1 = 1$), $\hat{\mathcal{H}}_2 = \{\{0, 1\}, \{0, 1, x\}\}$ has minimal transversal $\{0\}$ avoiding $x$ with $|\{0\}| = 1 = n - k + 1$.
  2. Under the $|X| \le k$ display formula (`hatDownLe`), taking $X = \emptyset$ adds the singleton hyperedge $\{x\}$, forcing every transversal of $\hat{\mathcal{H}}_k$ to contain $x$ so that $\mathcal{J} = \emptyset$ and $\mathrm{Tr}(\hat{\mathcal{H}}_k) = \{T \cup \{x\} \mid T \in \mathrm{Tr}(\mathcal{H})\}$ without the $|T| < n - k + 1$ restriction.
- **Counterexample & repairs (`Papers/arxiv_2407_00694/SubhypergraphClasses.lean`, `SubhypergraphFree.lean`, `SubhypergraphHardness.lean`)**:
  - Counterexample: `Papers.arxiv_2407_00694.prop_hatdown_strict_gt_counterexample` exhibits the Sperner hypergraph $I_0 = \langle 2, \{\{0, 1\}\}\rangle$ at $k = 2$ where $\{0\} \in \mathrm{Tr}(\hat{I}_0^2)$ avoids $x$ and satisfies $|\{0\}| = n - k + 1 = 1$.
  - Amended results: `Papers.arxiv_2407_00694.le_card_add_of_mem_transversalDual_hatDownEq_of_last_notMem` and `Papers.arxiv_2407_00694.transversalDual_hatDownEq_eq` prove Proposition 17 for `hatDownEq` with the sharp bound $|T| \ge n - k + 1$, while `Papers.arxiv_2407_00694.transversalDual_hatDownLe_eq` proves the exact dual description for `hatDownLe`. For Theorem 19 item 3, `SubhypergraphFree.lean` (`isAntichain_hatDownEq_hatUp`, alongside `hatDownEq_minimalMembers_counterexample`) and `SubhypergraphHardness.lean` (`reduceInducedSubForbids`) compose `hatDownEq ℓ (hatUp m H)` with $m = \max(\ell + 1, |V(\mathcal{F})|)$ so the output instance remains Sperner as well as induced-$\mathcal{F}$-free.

## Source & Attribution

- **Title**: *Enumeration of minimal transversals of hypergraphs of bounded VC-dimension*
- **Author(s)**: Arnaud Mary
- **Copyright**: Copyright © 2026 Arnaud Mary (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.00694 (`arXiv:2407.00694`, v2, 2026-01-30 revision); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all sections, algorithms, lemmas, propositions, theorems, and corollaries of `vcdim4.tex` (`arXiv:2407.00694`, v2, 2026-01-30 revision; Section 5 *Discussions* poses open FPT questions only):

1. **Preliminaries (`Section 2`)**:
   - Trace pairs $(T, S)$, $k$-traces, trace realization, $k$-compatibility, and the $k$-extension $\mathrm{ext}_k(\mathcal{H})$, together with trace invariance under $\mathrm{ext}_k(\mathcal{H})$ and preservation of $\mathrm{VC\text{-}dim}(\mathcal{H}) < k$ (`vcDim_kExtension_lt`).
   - Explicit Sauer–Shelah polynomial upper bounds and $O(|V|^k)$ asymptotic growth (Lemma 1 and Section 2 Corollary 2: `card_le_sum_choose_of_vcDim_lt`, `card_le_pow_pred_of_vcDim_lt`, `card_le_pow_add_one_of_vcDim_lt`, `isBigO_sum_choose_pow`, `card_kExtension_le_sum_choose_of_vcDim_lt`, `card_kExtension_le_pow_pred_of_vcDim_lt`, `card_kExtension_le_pow_add_one_of_vcDim_lt`), plus partial subhypergraphs and non-isolated composite factorizations.
2. **Main Algorithm, Polynomial-Time Solvers, and Consequences (`Section 3`)**:
   - Canonical finite hypergraph bit-matrix encoding (`FinHypergraph`, `encodeFinHypergraph`) and `Trans-Hyp` encoding (`TransHypInstance`, `encodeTransHyp`) over multi-stack Turing machines (`Turing.FinTM2`, `Computability.ComputableInPolyTime`, `Computability.InP`).
   - **Section 3.1**: Boros–Gurvich–Hammer budgeted and fixed-$k$ polynomial-time sub-transversal checking (Lemma 4: `isSubtransversalWitnessBudgeted`, `isSubtransversalCheck`), trace subhypergraph reduction (Lemma 5: `isMinimalTransversal_trace_iff_realizesTrace`, `exists_isMinimalTransversal_realizesTrace_iff`), and Corollary 6 (`traceCheckWitnessBudgeted`, `traceCheck`).
   - **Section 3.2**: vertex-prefix base case $\mathrm{ext}_k(\mathcal{H}_k) = \mathcal{H}_k$ (Lemma 7: `kExtensionOn_prefixVertices_eq_self`), single-vertex downward projection (Lemma 8: `erase_mem_kExtensionOn_of_mem_succ`), and Proposition 9 iterative polynomial-time computation of $\mathrm{ext}_k(\mathcal{H})$ when $\mathrm{VC\text{-}dim}(\mathcal{H}) < k$ (`computeExtKBudgeted`, `computeExtK`).
   - **Section 3 & 3.3 (Algorithm 1, Theorem 3, Theorem 1, Corollary 10)**: Algorithm 1 (`dualizeBudgeted`, `dualizeExact`, `dualize`), unconditional Theorem 3 for all $k \in \mathbb{N}$ (`dualizeExact_eq_none_iff`, `dualizeExact_eq_some_implies`) together with polynomial-budget agreement under $\mathrm{VC\text{-}dim}(\mathcal{H}) < k$ (`dualize_eq_dualizeExact_of_vcDim_lt`, `dualize_eq_none_iff`, `dualize_eq_some_implies`), Theorem 1 (`solveTransHypBudgeted`, `solveTransHyp`, `exists_poly_computableInTime_solveTransHypBudgeted`, `computableInPolyTime_solveTransHyp`), and Corollary 10 (`solveTransHypSymm`, `inP_transHyp_vcDim_lt_subtype`).
   - **Section 3.3 (Corollary 11, Proposition 12, Corollary 13)**: explicit `Turing.FinTM2` quasi-polynomial runtime bound $(n|\mathcal{G}|)^{O(\log |\mathcal{H}|)}$ (Corollary 11: `exists_tm2_solveTransHypQuasiPoly_bound`, `computableInTime_solveTransHypQuasiPoly`), Proposition 12 (`exists_mem_subset_of_mem_kExtension_of_isConformal`), and Corollary 13 polynomial-time decidability on $k$-conformal hypergraphs (`dualizeExact_eq_dualizeConformal_of_isConformal`, `solveTransHypConformalFull`, `inP_transHyp_conformal_subtype`, alongside the input-reading lower bound `not_exists_finTM2_time_bound_conformal_without_numEdges_H` documented in `## Formalization Notes`).
3. **Hypergraph Classes Closed Under Subhypergraphs (`Section 4`)**:
   - **Section 4.1 (Lemma 14, Proposition 15, Section 1 Corollary 2)**: universal partial-subhypergraph embedding below $\mathrm{VC\text{-}dim}(\mathcal{H})$ (Lemma 14: `exists_partialSub_iso_of_le_vcDim`, `exists_partialSub_iso_finHypergraph`), bounded VC-dimension of proper classes closed under partial subhypergraphs (Proposition 15: `exists_vcDim_lt_of_isClosedUnderPartialSub`), and Section 1 Corollary 2 polynomial-time solvability (`inP_transHyp_of_isClosedUnderPartialSub`, `exists_polytime_solver_of_isClosedUnderPartialSub`).
   - **Section 4.2 (Proposition 16, Proposition 17, Lemma 18, Theorem 19)**: the five subhypergraph containment relations on `TauCeti`'s `Hypergraph.Iso`, polynomial-time solvability on `forbidsRestriction ⟨k, ∅⟩` (`inP_transHyp_forbidsRestriction_empty`), reduction hypergraphs `hatUp`, `hatDownEq`, and `hatDownLe` with their exact transversal duals (Propositions 16–17: `transversalDual_hatUp_eq_of_nonempty`, `transversalDual_hatDownEq_eq`, `transversalDual_hatDownLe_eq`), Lemma 18 $\mathcal{F}$-freeness (`hatUp_mem_forbidsEdgeInduced`, `hatUp_mem_forbidsRestriction`, `hatDownEq_mem_forbidsInducedSub`, `hatDownLe_mem_forbidsInducedSub`), and Theorem 19 polynomial-time many-one (`PolyTimeManyOneReducible`) reductions and `InP` transfers from general `Trans-Hyp` into $\mathscr{H}_{\mathcal{F}}^{\textsc{Es}}$, $\mathscr{H}_{\mathcal{F}}^{\textsc{R}}$ ($\mathcal{F}$ nonempty-edged), and sparse $\mathscr{H}_{\mathcal{F}}^{\textsc{S}}$, together with the `Trans-Enum` cardinality and recovery bounds from the proof of Theorem 19.

## Module Map

| Module | Contents |
|:--- |:--- |
| `PaperLib/Combinatorics/Hypergraph/Conformal.lean` | Reusable hypergraph duality foundations: Sperner minimalization (`Finset.minimalMembers`), sub-transversals and the Boros–Gurvich–Hammer (1998) characterization (`Finset.IsSubtransversal`), trace minimal-transversal duality (`Finset.transversalDual_trace`), and Berge $k$-conformality (`Finset.IsConformal`) with VC-dimension separation (`Finset.pairTransversals`). |
| `Papers/arxiv_2407_00694/Traces.lean` | Section 2 traces, $k$-traces, $k$-compatibility, $k$-extensions `kExtension`, and VC-dimension characterizations. |
| `Papers/arxiv_2407_00694/Preliminaries.lean` | Section 2 Sauer–Shelah bounds (Lemma 1, Section 2 Corollary 2) and partial subhypergraph factorizations. |
| `Papers/arxiv_2407_00694/Encoding.lean` | Finite hypergraph carrier `FinHypergraph`, canonical edge sorting, bit-matrix encoding `encodeFinHypergraph`, and polynomial-time deduplication `finHypergraphOfRawBits`. |
| `Papers/arxiv_2407_00694/TransHypPrimitives.lean` | `Trans-Hyp` carrier `TransHypInstance`, validity and duality predicates, polynomial-time transversal shrinking, tuple indexing, and `FinTM2` input-length step lower bounds. |
| `Papers/arxiv_2407_00694/Subtransversal.lean` | Section 3.1 Boros–Gurvich–Hammer sub-transversal check (Lemma 4), trace subhypergraph reduction (Lemma 5), and Corollary 6. |
| `Papers/arxiv_2407_00694/ExtensionAlgo.lean` | Section 3.2 vertex prefixes, Lemma 7, Lemma 8, and Proposition 9. |
| `Papers/arxiv_2407_00694/MainAlgorithm.lean` | Section 3 dual-inclusion reductions, Algorithm 1 (`Dualize`), Theorem 3, Theorem 1, and Corollary 10. |
| `Papers/arxiv_2407_00694/QuasiPolyTM2.lean` | Pointwise `FinTM2` composition and pairing bounds, polynomial-time unary `Nat.log 2`, and unary exponentiation machine. |
| `Papers/arxiv_2407_00694/Consequences.lean` | Section 3.3 quasi-polynomial bound (Corollary 11), Proposition 12, and Corollary 13. |
| `Papers/arxiv_2407_00694/SubhypergraphClasses.lean` | Section 4.1 Lemma 14 and Proposition 15, plus Section 4.2 subhypergraph containment relations and Propositions 16–17. |
| `Papers/arxiv_2407_00694/SubhypergraphFree.lean` | Section 1 Corollary 2, Lemma 18, Sperner preservation of `hatDownEq ℓ (hatUp m H)`, and `Trans-Enum` reduction bounds. |
| `Papers/arxiv_2407_00694/SubhypergraphHardness.lean` | Section 4.2 positive `InP` case on `forbidsRestriction ⟨k, ∅⟩` and Theorem 19 polynomial-time many-one reductions. |
| `Papers/arxiv_2407_00694.lean` | Top-level umbrella module re-exporting all modules of `Papers.arxiv_2407_00694`. |

## Verification

Build and check axioms from the repository root:

```bash
lake build
lake exe axioms --module Papers.arxiv_2407_00694
```
