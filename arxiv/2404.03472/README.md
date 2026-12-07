# Lower Bounds for Graph Reconstruction with Maximal Independent Set Queries (`arXiv:2404.03472v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Lower bounds for graph reconstruction with maximal independent set queries* by Lukas Michel and Alex Scott (`arXiv:2404.03472v1`, `arXiv:2404.03472v1`, dated 4 April 2024; Theoretical Computer Science, 2025, DOI `10.1016/j.tcs.2025.115121`).

## Formalization Notes

The notes below record two minor boundary conditions encountered while formalizing Section 1 and Section 3 of Lukas Michel and Alex Scott, *Lower bounds for graph reconstruction with maximal independent set queries* (`arXiv:2404.03472v1`, `arXiv:2404.03472v1`, dated 4 April 2024; `main.tex`). Both items arise only from edge cases of the set-valued dual notation $\mathcal{Q}^* = \{\mathcal{Q}_x : x \in V\}$ and leave all asymptotic main theorems of the paper completely unaffected. Machine-checked counterexamples under standard Lean axioms are provided in `Papers/arxiv_2404_03472/Errata.lean`.

### 1. Injectivity of Vertex Slices in Lemma 3.2 (`\label{lem:coverfreereconstrat}`, `arXiv:2404.03472v1`, `main.tex` lines 269, 382–384)

- **Source statement**: With the notation $\mathcal{F}^* = \{\mathcal{F}_x : x \in X\}$ where $\mathcal{F}_x = \{F \in \mathcal{F} : x \in F\}$ (`main.tex` line 269), Lemma 3.2 states: *"Let $\mathcal{Q} \subseteq \mathcal{P}(V)$. If $\mathcal{Q}^*$ is $(2, 2\Delta)$-cover-free, then $\mathcal{Q}$ is a query scheme."*
- **Formalization note**: When $\mathcal{Q}^*$ is taken literally as the set (rather than a $V$-indexed family) of vertex slices $\{\mathcal{Q}_v : v \in V\}$, distinct vertices $u \neq v$ with identical slices $\mathcal{Q}_u = \mathcal{Q}_v$ collapse to a single element in $\mathcal{Q}^*$. On $V = \{0, 1, 2\}$ (`Fin 3`) with $\Delta = 1$, the query family $\mathcal{Q} = \{\{0, 1, 2\}, \{0, 1\}\}$ satisfies $\mathcal{Q}_0 = \mathcal{Q}_1 = \mathcal{Q}$ and $\mathcal{Q}_2 = \{\{0, 1, 2\}\}$, so $|\mathcal{Q}^*| = 2$ and $\mathcal{Q}^*$ is vacuously $(2, 2)$-cover-free ( witnessed by $\{0, 1, 2\} \in \mathcal{Q}_0 \cap \mathcal{Q}_2$ with empty complement), yet $\mathcal{Q}$ cannot distinguish the two single-edge graphs $G = (\{0, 1, 2\}, \{\{0, 2\}\})$ and $H = (\{0, 1, 2\}, \{\{1, 2\}\})$ of maximum degree $1$ because $\{0, 1\}$ is a maximal independent set of both $G[Q]$ and $H[Q]$ for every $Q \in \mathcal{Q}$.
- **Lean formalization and counterexample**:
  - Counterexample: `Papers.arxiv_2404_03472.counterexample_lem_coverfreereconstrat_fin_three` (`Papers/arxiv_2404_03472/Errata.lean`).
  - Amended statement: `Papers.arxiv_2404_03472.isMisQueryScheme_of_isGenCoverFree_queryDual` (requiring `Function.Injective fun v : V ↦ 𝒬.memSlice v`, equivalently `(queryDual 𝒬).card = Fintype.card V` in `isMisQueryScheme_of_card_queryDual_eq`, or indexed-slice separation in `isMisQueryScheme_of_forall_memSlice` in `Papers/arxiv_2404_03472/DeterministicSchemes.lean`). Note that when constructing $\mathcal{Q}$ from a $(2, 2\Delta)$-cover-free family $\mathcal{R}$ of size $n$ in the upper-bound half of Lemma 1.6 (`minMisQueries_le_coverFreeLength`), the indexed slice separation holds directly with no extra hypothesis on $n$ or $\Delta$.

### 2. Vertex-Count Threshold $n \ge 3$ in the Lower Bound of Lemma 1.6 (`\label{lem:detnonadboundscoverfree}`, `arXiv:2404.03472v1`, `main.tex` lines 233–235, 388–394)

- **Source statement**: Lemma 1.6 states that the minimum number of queries of a deterministic non-adaptive algorithm reconstructing any $n$-vertex graph of maximum degree $\Delta$ is at least $t(n, 2, 2\Delta - 2)$ and at most $t(n, 2, 2\Delta)$, using $|\mathcal{Q}^*| = n$ in line 391: $|\mathcal{Q}| \ge t(|\mathcal{Q}^*|, 2, 2\Delta - 2) = t(n, 2, 2\Delta - 2)$.
- **Formalization note**: For $n \ge 3$ and $\Delta \ge 1$, every query scheme $\mathcal{Q}$ indeed has injective vertex slices (`IsMisQueryScheme.memSlice_injective`), so $|\mathcal{Q}^*| = n$ holds. At the small boundary $n = 2$ (`Fin 2`) with any $\Delta \ge 1$, however, the single query $\mathcal{Q} = \{\{0, 1\}\}$ already distinguishes the only two simple graphs on two vertices (the empty graph returns $\{0, 1\}$, whereas $K_2$ returns $\{0\}$ or $\{1\}$), giving minimum query complexity $1$, while any $(2, r)$-cover-free family of $2$ distinct subsets requires ground-set size $t(2, 2, 2\Delta - 2) = 2$ (since one of the two subsets must be nonempty and distinct from the other, impossible over a $1$-element ground set without making their intersection empty). Here $\mathcal{Q}_0 = \mathcal{Q}_1 = \{\{0, 1\}\}$, so $|\mathcal{Q}^*| = 1 < 2$. (Similarly, at $\Delta = 0$ there is only the edgeless graph on $V$, requiring $0$ queries.)
- **Lean formalization and counterexample**:
  - Counterexample: `Papers.arxiv_2404_03472.counterexample_lem_detnonadboundscoverfree_fin_two` and `Papers.arxiv_2404_03472.counterexample_lem_detnonadboundscoverfree_fin_two_one` (`Papers/arxiv_2404_03472/Errata.lean`).
  - Amended statement: `Papers.arxiv_2404_03472.coverFreeLength_le_minMisQueries` and `Papers.arxiv_2404_03472.coverFreeLength_le_minMisQueries_and_le` (`3 ≤ Fintype.card V` and `1 ≤ Δ` for the lower bound; the upper bound `minMisQueries_le_coverFreeLength` holds unconditionally for all finite `V` and all `Δ : ℕ` in `Papers/arxiv_2404_03472/Deterministic.lean`).

## Source & Attribution

- **Title**: *Lower bounds for graph reconstruction with maximal independent set queries*
- **Author(s)**: Lukas Michel, Alex Scott
- **Copyright**: Copyright © 2025 Lukas Michel, Alex Scott (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.03472 (`arXiv:2404.03472v1`, `arXiv:2404.03472v1`); DOI: https://doi.org/10.1016/j.tcs.2025.115121; Theoretical Computer Science (Rank #230)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems, lemmas, and cited external upper and lower bounds in Sections 1–4 of the paper are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or megatheorems. All paper-specific declarations live inside `namespace Papers.arxiv_2404_03472` and are exported via `Papers/arxiv_2404_03472.lean`.

The three open problems posed in Section 5 (`CoverFreeOneTightUpperProblem`, `RandNonAdaptiveTightUpperProblem`, and `DetAdaptiveSubcubicProblem`) are formalized as named `Prop` definitions in `Papers/arxiv_2404_03472/OpenProblems.lean` together with equivalent characterizations, universe-polymorphic vertex-type transfers, and conditional/unconditional regime consequences proved under standard Lean axioms; none of the main theorems assume any open problem. Two small boundary conditions for set-valued duals and $n = 2$ in Section 3 are documented with finite counterexamples in `## Formalization Notes` and `Papers/arxiv_2404_03472/Errata.lean`.

## Reusable `PaperLib` Foundations

General, paper-independent theory for generalized $(w, r)$-cover-free set families is developed in:

- `PaperLib/Combinatorics/SetFamily/GeneralizedCoverFree.lean`: `Finset.IsGenCoverFree`, vertex star slices `Finset.memSlice`, minimal cover-free ground-set length `Finset.coverFreeLength` ($t(n, w, r)$), monotonicity, embedding/equivalence transport, $w = 1$ equivalence with `Finset.IsCoverFree`, and complement-pairing bounds.
- `PaperLib/Combinatorics/SetFamily/CoverFreeBounds.lean`: Füredi's 1996 peeling and binomial-prefix lower bound (`Finset.coverFreeLength_one_one_ge`, `Finset.coverFreeLength_one_ge_of_lt`, `Finset.coverFreeLength_one_ge` for `\label{thm:tn1r}`), the $K_n$ edge-incidence upper bound `Finset.coverFreeLength_two_le_choose_two` ($n \neq 2$, with `Finset.coverFreeLength_two_two` at $n = 2$), the general binary-matrix probabilistic upper bound `Finset.coverFreeLength_le_prob`, and the $O(\Delta^3 \log n)$ bound `Finset.coverFreeLength_two_le`.

## Module Map & Source Correspondence (`namespace Papers.arxiv_2404_03472`)

| Source item (`main.tex`) | Module | Main Lean declaration(s) |
|:--- |:--- |:--- |
| MIS query model, query schemes, non-adaptive & adaptive strategies (Sec. 1, 3, 4) | `QueryModel.lean` | `IsMaximalIndepOn`, `isMaximalIndepOn_iff_maximal_induce`, `IsMisOracle`, `cliqueMisOracle`, `IsMisQueryScheme`, `MisNonAdaptiveStrategy`, `minMisQueries`, `MisAdaptiveStrategy` |
| Yao averaging principle (`\label{lem:strattoalg}`, Sec. 4) | `YaoPrinciple.lean` | `reconstructProb`, `ReconstructsWithProb`, `exists_reconstructProb_le_iSup_support_pair`, `exists_reconstructProb_le_iSup_support`, `exists_reconstructProb_le_iSup_mem_pair` |
| Cover-free reduction (`\label{lem:reducetnwrtotn1r}`, Sec. 2) | `CoverFreeLower.lean` | `mul_coverFreeLength_one_le_coverFreeLength_succ` |
| Large-$r$ cover-free lower bound (`\label{lem:tnwrlowerbound}`, Sec. 2) | `CoverFreeLower.lean` | `min_le_coverFreeLength_of_add` |
| Generalized cover-free lower bound (`\label{thm:tnwr}`, Sec. 1 & 2) | `CoverFreeLower.lean` | `exists_const_le_coverFreeLength`, `exists_const_le_coverFreeLength_of_two_le` |
| Füredi $(1, r)$-cover-free lower bound (`\label{thm:tn1r}`, Sec. 1) | `PaperLib/.../CoverFreeBounds.lean` | `Finset.coverFreeLength_one_ge`, `Finset.coverFreeLength_one_ge_of_lt` |
| Query-scheme dual necessity (`\label{lem:reconstratcoverfree}`, Sec. 3) | `DeterministicSchemes.lean` | `queryDual`, `IsMisQueryScheme.isGenCoverFree_queryDual` |
| Cover-free dual sufficiency (`\label{lem:coverfreereconstrat}`, Sec. 3) | `DeterministicSchemes.lean` | `isMisQueryScheme_of_isGenCoverFree_queryDual`, `isMisQueryScheme_of_card_queryDual_eq`, `isMisQueryScheme_of_forall_memSlice` |
| Deterministic query sandwich (`\label{lem:detnonadboundscoverfree}`, Sec. 1 & 3) | `Deterministic.lean` | `coverFreeLength_le_minMisQueries`, `minMisQueries_le_coverFreeLength`, `coverFreeLength_le_minMisQueries_and_le` |
| Deterministic non-adaptive upper bound (`\label{thm:detnonadupperbound}`, Sec. 1) | `Deterministic.lean` | `detNonAdaptive_upper_bound`, `detNonAdaptive_upper_bound_strategy` |
| Deterministic non-adaptive lower bound (`\label{thm:detnonadlowerbound}`, Sec. 1 & 3) | `Deterministic.lean` | `detNonAdaptive_lower_bound`, `detNonAdaptive_lower_bound_of_two_le`, `detNonAdaptive_lower_bound_strategy`, `detNonAdaptive_lower_bound_strategy_of_two_le` |
| Clique-plus-independent-set graph families (Sec. 4.1 & 4.2) | `CliqueFamilies.lean` | `cliqueIndepFamily`, `card_cliqueIndepFamily_ge`, `cliqueUniversalFamily`, `card_cliqueUniversalFamily_ge`, `disjointPairFinset` |
| Randomized adaptive lower bound (`\label{thm:randadlowerbound}`, Sec. 1 & 4.1) | `RandomizedAdaptive.lean` | `randAdaptive_lower_bound`, `randAdaptive_lower_bound_of_two_le`, `randAdaptive_lower_bound_support` |
| Randomized non-adaptive lower bound (`\label{thm:randnonadlowerbound}`, Sec. 1 & 4.2) | `RandomizedNonAdaptive.lean` | `randNonAdaptive_lower_bound` |
| Randomized non-adaptive upper bound (`\label{thm:randnonadupperbound}`, Sec. 1) | `RandomizedUpper.lean` | `randNonAdaptive_upper_bound` |
| Boundary sharpness counterexamples (Sec. 1 & 3) | `Errata.lean` | `counterexample_lem_detnonadboundscoverfree_fin_two`, `counterexample_lem_coverfreereconstrat_fin_three` |
| Open problems (Sec. 5) | `OpenProblems.lean` | `CoverFreeOneTightUpperProblem`, `RandNonAdaptiveTightUpperProblem`, `DetAdaptiveSubcubicProblem` |
