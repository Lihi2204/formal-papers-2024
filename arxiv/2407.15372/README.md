# TU-Games with Utilities: The Prenucleolus and Its Characterization Set (`arXiv:2407.15372v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the cooperative game theory paper *"TU-games with utilities: the prenucleolus and its characterization set"* by Zsófia Dornai and Miklós Pintér (`arXiv:2407.15372v1`, original language: English).

## Formalization Notes

All five source issues in `arXiv:2407.15372v1` are repairable statement gaps (detailed below):

1. **Lemma 7 (`lemma:lin2u`) & Lemma 8 (`lemma:lexi`) (`main.tex:378-397, 446-456`)**: Stated for arbitrary `X ⊆ I*(v)` without polyhedrality; refuted on a closed convex set by `exists_counterexample_lemma_lin2u_lexi` and repaired under `TauCeti.IsConvexPolyhedron X` (`lemma_lin2u_repaired`, `lemma_lexi_repaired`).
2. **Theorem 9 (`thm:charupren`) (`main.tex:510, 516-522`)**: Claims `X_{k*} ≠ ∅` and `N^*_u(v) = X_{k*}` unconditionally (assuming `LP1`..`LPk` attain minima); fails when `𝒜*` is unbalanced (`exists_counterexample_thm_charupren`), repaired under `IsBalancedSystem (nontrivialCoalitions 𝒜)` (`lexiSet_stabilizes`, `uPrenucleolus_eq_lexiSet_of_isBalancedSystem`).
3. **Section 8 & Section 9 unbalanced `𝒜*` omission (`main.tex:904, 950, 1025, 1052, 1081, 1262`) + `W_2` notation (`main.tex:763, 783, 808`)**: Section 8 lemmas and Theorem 29 (`th:u-Huberman`) omit `IsBalancedSystem 𝒜*` (even when `uCore` is nonempty); refuted by `exists_counterexample_section8_unbalanced_nontrivialCoalitions` and repaired under `IsBalancedSystem (nontrivialCoalitions 𝒜)`. Both cumulative `W_2` and incremental `W_2 \ W_1` sets are verified in `Examples.lean`.
4. **Section 10 matching `u`-essentiality (`main.tex:1345`)**: Prose asserts all matching pairs are `u`-essential under `u_S(t) = |S| t`; refuted on the strictly positive `2 × 3` matrix `!![1, 4, 3; 5, 1, 1]` by `exists_counterexample_assignmentGame_matching_not_uEssential`, while the exclusion of non-matchings and `|S| ≥ 3`, the `|M| + |M'| + |M||M'|` bound, and Huberman invariance hold universally (`Applications.lean`).
5. **Proposition 12 (`th:Katsev1`) & Theorem 14 (`th:Katsew`) (`main.tex:545-553, 609-611`)**: Both statements omit the nonemptiness guard `(nontrivialCoalitions 𝒜).Nonempty`; when `𝒜* = ∅` (e.g., `|N| = 1` or `𝒜 = {∅, N}`), `uPrenucleolus 𝒜 v u = preimputations v` is nonempty while `IsBalancedSystem ∅` is false. Repaired by adding `(nontrivialCoalitions 𝒜).Nonempty` to `isBalancedSystem_of_uPrenucleolus_nonempty` ([Kohlberg.lean](Papers/arxiv_2407_15372/Kohlberg.lean)) and `uPrenucleolus_nonempty_iff_isBalancedSystem` ([LexiCenter.lean](Papers/arxiv_2407_15372/LexiCenter.lean)).

This document records mathematical statement discrepancies identified during the Lean 4 formalization of:

> Zsófia Dornai and Miklós Pintér, *TU-games with utilities: the prenucleolus and its characterization set*, `arXiv:2407.15372v1` (`math.OC`, 2024).

All five entries below are repairable statement issues, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2407_15372`, together with the sharp amended theorems and all downstream results.

---

### 1. Missing Polyhedrality Hypothesis in Lemma 7 (`lemma:lin2u`) and Lemma 8 (`lemma:lexi`) (`main.tex:378-397`, `main.tex:446-456`)

- **Source text (`main.tex`, `arXiv:2407.15372v1`)**:
  - `lemma:lin2u` (`main.tex:378-397`) and `lemma:lexi` (`main.tex:446-456`) assert that for an arbitrary subset $X \subseteq I^*(v)$, $\min_{x \in X} \max_{S \in \mathcal{A}^*} e(S, x)$ attains an optimum if and only if $\min_{x \in X} \max_{S \in \mathcal{A}^*} e_u(S, x)$ attains an optimum (and likewise between any two utility families $u_1$ and $u_2$).
- **Counterexample (`Papers.arxiv_2407_15372.exists_counterexample_lemma_lin2u_lexi` in [BalancedCore.lean](Papers/arxiv_2407_15372/BalancedCore.lean))**:
  - On $N = \mathrm{Fin}\;3$ with feasible balanced coalition system $\mathcal{A} = \{\emptyset, \{0\}, \{1, 2\}, N\}$, zero game $v \equiv 0$, $u_1 = \mathrm{id}$, $u_2(\{0\}, r) = r + 1$ (and $u_2(S, r) = r$ otherwise), and the nonempty, closed, convex subset
    $$X = \{x \in \mathbb{R}^3 \mid x_0 > 0,\; x_1 > 0,\; x_0 x_1 \ge 1,\; x_0 + x_1 + x_2 = 0\} \subseteq I^*(v),$$
    the $u_2$-min-max excess problem attains its minimum $1/2$ at $(1/2, 2, -5/2) \in X$, whereas the linear ($u_1$) min-max excess $\max(-x_0, x_0) = x_0$ has infimum $0$ over $X$ without attaining it.
- **Formalization**:
  - Adding `TauCeti.IsConvexPolyhedron X` restores the exact equivalences in `Papers.arxiv_2407_15372.lemma_lin2u_repaired` and `Papers.arxiv_2407_15372.lemma_lexi_repaired` ([BalancedCore.lean](Papers/arxiv_2407_15372/BalancedCore.lean)). This suffices for every sublevel/lexicographic set $X_k$ in Sections 5–8 (`isConvexPolyhedron_lexiSet` in [LexiCenter.lean](Papers/arxiv_2407_15372/LexiCenter.lean)).

---

### 2. Missing Balancedness of $\mathcal{A}^*$ in Lexicographic Stabilization and Theorem 9 (`thm:charupren`) (`main.tex:510`, `main.tex:516-522`)

- **Source text (`main.tex`, `arXiv:2407.15372v1`)**:
  - `main.tex:510` and Theorem 9 (`thm:charupren`, `main.tex:516-522`) state unconditionally that $X_{k^*} \neq \emptyset$ and $N^*_u(v) = X_{k^*}$, implicitly assuming each linear/quasi-convex program `LP1` and `LPk` admits an optimal solution.
- **Counterexample (`Papers.arxiv_2407_15372.exists_counterexample_thm_charupren` in [LexiCenter.lean](Papers/arxiv_2407_15372/LexiCenter.lean))**:
  - On $N = \mathrm{Fin}\;2$ with feasible coalition system $\mathcal{A} = \{\emptyset, \{0\}, \{0, 1\}\}$ (so $\mathcal{A}^* = \{\{0\}\}$ is unbalanced), $v \equiv 0$, and $u = \mathrm{id}$, the preimputations $(1-t, t-1) \in I^*(v)$ drive the excess $-x_0 = t - 1$ to $-\infty$. Thus `HasMinMaxUExcess 𝒜 v u (preimputations v)` fails, `lexiSet 𝒜 v u k = ∅` for every $k \ge 1$, and `uPrenucleolus 𝒜 v u = ∅`.
- **Formalization**:
  - Under `IsBalancedSystem (nontrivialCoalitions 𝒜)` (which by Theorem 14, `uPrenucleolus_nonempty_iff_isBalancedSystem`, is necessary and sufficient for $N^*_u(v) \neq \emptyset$ when $\mathcal{A}^* \neq \emptyset$ and $N \neq \emptyset$), every lexicographic step attains an optimum, the sequence stabilizes by $k^* \le |\mathcal{A}^*|$, and $N^*_u(v) = X_{k^*}$ holds (`lexiSet_stabilizes`, `uPrenucleolus_eq_lexiSet_of_isBalancedSystem` in [LexiCenter.lean](Papers/arxiv_2407_15372/LexiCenter.lean)).

---

### 3. Missing Balancedness of $\mathcal{A}^*$ in Sections 8–9 (`main.tex:904, 950, 1025, 1052, 1081, 1262`) and Incremental $W_2$ Notation (`main.tex:763, 783, 808`)

- **Source text (`main.tex`, `arXiv:2407.15372v1`)**:
  - Section 8 (`lemma:convex` at `main.tex:904`, `lemma:X1=X1'` at `main.tex:950`, `lemma:t<t_1:X1=X1'` at `main.tex:1025`, `prop:X1=Y1` at `main.tex:1052`, `th:u-Huberman` at `main.tex:1081`) and the Section 9 application of `th:u-Huberman` (`main.tex:1262`) assume only that $v$ is $\mathbf{u}$-balanced ($\mathrm{core}_u(v) \neq \emptyset$), without requiring $\mathcal{A}^*$ to be balanced, while referring to $t_1$ and $X_1, \dots, X_k$.
- **Counterexample (`Papers.arxiv_2407_15372.exists_counterexample_section8_unbalanced_nontrivialCoalitions` in [Huberman.lean](Papers/arxiv_2407_15372/Huberman.lean))**:
  - On $N = \mathrm{Fin}\;2$ with feasible $\mathcal{A} = \{\emptyset, \{0\}, \{0, 1\}\}$, $v \equiv 0$, and $u = \mathrm{id}$, the preimputation $(1, -1)$ lies in `uCore 𝒜 v u`, so $v$ is $\mathbf{u}$-balanced; yet $\mathcal{A}^* = \{\{0\}\}$ is unbalanced, so `HasMinMaxUExcess` fails, `lexiSet 𝒜 v u k = ∅` for all $k \ge 1$, and `uPrenucleolus 𝒜 v u = ∅`.
- **Formalization**:
  - Adding `IsBalancedSystem (nontrivialCoalitions 𝒜)` (which is automatic on $\mathcal{A} = \mathcal{P}(N)$ with $|N| \ge 2$ via `isBalancedSystem_univ_nontrivial`) repairs all Section 8 lemmas (`Essential.lean`), `uHuberman_eq_iterSet` / `uPrenucleolus_uEssentialCoalitions_eq` (`Huberman.lean`), and the Section 9 applications `uPrenucleolus_uEssentialCoalitions_shift_neg_lexiOptVal` / `uPrenucleolus_uEssentialCoalitions_percapita` (`Examples.lean`).
- **Incremental $W_2$ notation in the Section 8 numerical example (`main.tex:763, 783, 808`)**:
  - At `main.tex:507`, $W_k$ is defined as $\{S \in \mathcal{A}^* \mid \forall x, y \in X_k,\; e_u(S, x) = e_u(S, y)\}$ (so $W_1 \subseteq W_2$), whereas in the 4-player numerical example (`main.tex:763, 783, 808`), the symbol $W_2$ is written for the incremental set $W_2 \setminus W_1$ of newly fixed coalitions at step 2. In [Examples.lean](Papers/arxiv_2407_15372/Examples.lean), `sec8Game_lexiStep2`, `sec8Game_ess_lexiStep2`, and `sec8Game_uEss_lexiStep2` explicitly verify both the cumulative `lexiFixed ... 2` and the incremental difference `lexiFixed ... 2 \ lexiFixed ... 1`.

---

### 4. Matching Coalitions Need Not Be $\mathbf{u}$-Essential in Assignment Games (`main.tex:1345`)

- **Source text (`main.tex`, `arXiv:2407.15372v1`)**:
  - In Section 10 (`main.tex:1345`), under `reciprocalPercapitaUtility` ($u_S(t) = |S|\cdot t$), the paper states: *"The matchings are $\mathbf{u}$-essential, but the other pairs are not $\mathbf{u}$-essential."*
- **Counterexample (`Papers.arxiv_2407_15372.exists_counterexample_assignmentGame_matching_not_uEssential` in [Applications.lean](Papers/arxiv_2407_15372/Applications.lean))**:
  - Take $M = \mathrm{Fin}\;2$, $M' = \mathrm{Fin}\;3$, and the strictly positive profit matrix
    $$A = \begin{pmatrix} 1 & 4 & 3 \\ 5 & 1 & 1 \end{pmatrix}.$$
    Every entry is strictly positive (and $a_{0,0} = 1 > 0$), yet $w_A(M \cup M') = 9$ forces any core allocation $(x, y)$ to satisfy $y_2 \ge 0$, $x_0 + y_2 \ge 3$, $x_1 + y_0 \ge 5$, and $x_0 + x_1 + y_0 + y_1 + y_2 = 9$, hence $y_2 = 0$, $x_0 \ge 3$, and $x_0 + y_0 \ge 3 > 2 = 2 a_{0,0}$. Thus $e_u(\{b_0, s_0\}, (x, y)) < e_u(\{b_0\}, (x, y)) + e_u(\{s_0\}, (x, y))$ everywhere on the $\mathbf{u}$-core, so the matching pair $\{b_0, s_0\}$ is not $\mathbf{u}$-essential.
- **Surviving statements & scope**:
  - The remainder of Section 10 holds unconditionally for every $a : M \to M' \to \mathbb{R}_{\ge 0}$: same-side pairs (`not_isUEssential_pair_inl`, `not_isUEssential_pair_inr`) and coalitions of size $\ge 3$ (`not_isUEssential_of_three_le_card`) are never $\mathbf{u}$-essential, hence every $\mathbf{u}$-essential coalition is either a singleton or a matching pair (`mem_uEssentialCoalitions_assignmentGame_imp`), yielding the polynomial bound $|\mathcal{E}_v^u| \le |M| + |M'| + |M|\cdot|M'|$ (`card_uEssentialCoalitions_assignmentGame_le`) and Huberman characterization-set invariance (`uPrenucleolus_assignmentGame_uEssentialCoalitions_eq`) in [Applications.lean](Papers/arxiv_2407_15372/Applications.lean).

---

### 5. Empty $\mathcal{A}^*$ Boundary Case in Proposition 12 (`th:Katsev1`) and Theorem 14 (`th:Katsew`) (`main.tex:545-553`, `main.tex:609-611`)

- **Source text (`main.tex`, `arXiv:2407.15372v1`)**:
  - Proposition 12 (`th:Katsev1`, `main.tex:545-553`) and Theorem 14 (`th:Katsew`, `main.tex:609-611`) state that if $N^*_{\mathbf{u}}(v) \neq \emptyset$, then $\mathcal{A}^*$ is a balanced set of coalitions, without excluding $\mathcal{A}^* = \emptyset$.
- **Boundary case**:
  - When $\mathcal{A}^* = \emptyset$ (for example, when $|N| = 1$, or when $\mathcal{A} = \{\emptyset, N\}$), every preimputation vacuously minimizes the empty $\mathbf{u}$-excess vector, so `uPrenucleolus 𝒜 v u = preimputations v` is nonempty, whereas `IsBalancedSystem ∅` is false (since no empty sum of characteristic vectors can equal $\chi_N$ on a nonempty player set $N$).
- **Formalization**:
  - Adding the explicit hypothesis `(nontrivialCoalitions 𝒜).Nonempty` repairs both `isBalancedSystem_of_uPrenucleolus_nonempty` ([Kohlberg.lean](Papers/arxiv_2407_15372/Kohlberg.lean)) and `uPrenucleolus_nonempty_iff_isBalancedSystem` ([LexiCenter.lean](Papers/arxiv_2407_15372/LexiCenter.lean)).

## Source & Attribution

- **Title**: *TU-games with utilities: the prenucleolus and its characterization set*
- **Author(s)**: Zsófia Dornai, Miklós Pintér
- **Copyright**: Copyright © 2024 Zsófia Dornai, Miklós Pintér (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.15372 (`arXiv:2407.15372v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Target namespace**: All declarations reside strictly in `namespace Papers.arxiv_2407_15372`.
- **Completeness & Formalization notes**: All mathematical definitions, constructions, lemmas, propositions, theorems, corollaries, and concrete examples in `main.tex` (`arXiv:2407.15372v1`) are formalized. Five Case-1 repairable discrepancies in the source text are documented in [Formalization Notes](#formalization-notes), with formal counterexamples to the unguarded statements alongside full proofs of the sharp amended statements and all downstream results. Section 11 (concluding remarks and future-work outlook) contains no formal definitions or theorems.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv-2407.15372.lean](Papers/arxiv_2407_15372/) | Umbrella module publicly re-exporting all 10 submodules |
| [LexOrder.lean](Papers/arxiv_2407_15372/LexOrder.lean) | Descending sorted vector `sortedDescVec`, `lexLE` / `lexLT` via `Pi.Lex`, level-set cardinality characterizations, midpoint lexicographic drop |
| [Defs.lean](Papers/arxiv_2407_15372/Defs.lean) | Sections 2, 3, 4, 8 definitions (`IsFeasibleCoalitions`, `IsTUGame`, `IsBalancedSystem`, `IsUtilityFn`, `utilityRange`, `uInv`, `uExcess`, `uPrenucleolus`, `uCore`, `IsUBalanced`, `IsEssential`, `IsUEssential`, utility examples) |
| [BalancedCore.lean](Papers/arxiv_2407_15372/BalancedCore.lean) | Section 4 generalized Bondareva–Shapley theorem (`uCore_nonempty_iff_isUBalanced`) and Section 5 polyhedral `lemma:lin2u` / `lemma:lexi` repairs + counterexample |
| [Kohlberg.lean](Papers/arxiv_2407_15372/Kohlberg.lean) | Section 6 generalized & classical Kohlberg theorems (`mem_uPrenucleolus_iff_kohlberg`), `th:Katsev1`, and Section 9 utility invariance (`lemma:invariance:prenuc`, `lemma:invariance:core`) |
| [LexiCenter.lean](Papers/arxiv_2407_15372/LexiCenter.lean) | Section 5 lexicographic center recursion (`lexiSet`, `lexiFixed`, stabilized `thm:charupren` + counterexample), Section 6 `th:Katsev2` / `th:Katsew`, and Section 7 rank unicity |
| [Essential.lean](Papers/arxiv_2407_15372/Essential.lean) | Section 8 parametric `u`-essentiality (`IsUEssentialOn`), sublevel sets `sublevelSet`, restriction lemmas (`lemma_rest1`, `lemma_rest2`), first-step invariance (`prop:X1=Y1`) |
| [Huberman.lean](Papers/arxiv_2407_15372/Huberman.lean) | Section 8 generalized Huberman theorem (`uHuberman_eq_iterSet`, `uPrenucleolus_uEssentialCoalitions_eq`), classical Huberman theorem (`huberman_prenucleolus_eq`, `huberman_nucleolus_eq`), and unbalanced `𝒜*` counterexample |
| [AssignmentCore.lean](Papers/arxiv_2407_15372/AssignmentCore.lean) | Section 10 bipartite assignment games (`assignmentGame`), core characterization (`mem_uCore_assignmentGame_iff`), and Shapley–Shubik core nonemptiness via Hungarian strong duality |
| [Applications.lean](Papers/arxiv_2407_15372/Applications.lean) | Section 10 `reciprocalPercapitaUtility` assignment games: singleton `u`-essentiality, non-essentiality of non-matchings and `|S| ≥ 3`, `|M| + |M'| + |M||M'|` bound, Huberman invariance, and `main.tex:1345` counterexample |
| [Examples.lean](Papers/arxiv_2407_15372/Examples.lean) | Section 3 utility examples, Section 8 4-player `percapitaUtility` game (`sec8Game`), and Section 9 shifted & percapita characterization sets |

## Canonical Carriers & Reused Upstream API

- `GameTheory.InCore` (`PaperLib.Optimization.GameTheory.Bargaining`): bridged directly via `uCore_id_univ_eq_inCore` and `inCore_assignmentGame_iff`.
- `TauCeti.IsConvexPolyhedron` (`TauCeti.Analysis.Convex.Polyhedron.Basic`): convex polyhedrality for LP attainment (`exists_min_dotProduct_of_isConvexPolyhedron`) and `lemma_lin2u_repaired` / `lemma_lexi_repaired`.
- `Matrix.farkas_homogeneous`, `Matrix.farkas_affine` (`PaperLib.Optimization.IntegerProgramming.Basic`): generalized Bondareva–Shapley and generalized Kohlberg duality.
- `LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow` (`PaperLib.Optimization.LinearProgramming.StrongDuality`): linear-programming minimum attainment over convex polyhedra.
- `Optimization.exists_optimal_bipartite_assignment_of_nonneg` (`PaperLib.Optimization.Combinatorial.Hungarian`): Shapley–Shubik core nonemptiness of assignment games (`exists_assignmentGame_dual_potentials`, `uCore_assignmentGame_nonempty`).
- `convexProjection` (`PaperLib.Analysis.FixedPoint.BaillonBruckReich`) / Hilbert projection on `EuclideanSpace ℝ N` (`Mathlib.Analysis.InnerProductSpace.PiL2`): projection separation arguments in `Essential.lean`.
- `Pi.Lex` (`Mathlib.Order.PiLex`), `Tuple.sort` (`Mathlib.Data.Fin.Tuple.Sort`), `Finpartition` (`Mathlib.Order.Partition.Finpartition`).

## Source-to-Lean Correspondence

| Paper Section (`main.tex`) | Key Paper Items | Primary Lean Declarations |
|:--- |:--- |:--- |
| Section 2 (`sec:Pre`, L179–233) | TU-games, `I*(v)`, `I(v)`, excesses, balanced systems, `N*(v)`, `N(v)` | `IsTUGame`, `IsFeasibleCoalitions`, `nontrivialCoalitions`, `preimputations`, `imputations`, `excess`, `IsBalancedSystem`, `prenucleolus`, `nucleolus` (`Defs.lean`), `sortedDescVec`, `lexLE`, `lexLT` (`LexOrder.lean`) |
| Section 3 (`sec:u`, L235–285) | `def:uf`, `def:upren`, Examples (`id`, percapita, shift, `arctan`), `def:ucore` | `IsUtilityFn`, `utilityRange`, `uInv`, `utilityRange_trichotomy`, `uPrenucleolus`, `uCore`, `idUtility`, `percapitaUtility`, `shiftUtility`, `arctanUtility` (`Defs.lean`), `uPrenucleolus_idUtility`, `uExcess_percapitaUtility`, `uPrenucleolus_shiftUtility_eq_*`, `*_arctanUtility` (`Examples.lean`) |
| Section 4 (`sec:balanced`, L287–369) | `eq:balancedGame`, generalized Bondareva–Shapley | `IsUBalanced`, `uCore_nonempty_iff_isUBalanced`, `uCore_eq_preimputations_of_utilityRange_neg`, `uCore_eq_empty_of_utilityRange_pos` (`Defs.lean`, `BalancedCore.lean`) |
| Section 5 (`sec:lexi`, L371–523) | Lemma 7 (`lemma:lin2u`), Lemma 8 (`lemma:lexi`), `LP1`, `LPk`, Theorem 9 (`thm:charupren`) | `HasMinMaxUExcess`, `lemma_lin2u_repaired`, `lemma_lexi_repaired`, `exists_counterexample_lemma_lin2u_lexi` (`BalancedCore.lean`), `lexiSet`, `lexiFixed`, `lexiCumFixed`, `lexiOptVal`, `lexiSet_stabilizes`, `uPrenucleolus_eq_lexiSet_of_isBalancedSystem`, `exists_counterexample_thm_charupren` (`LexiCenter.lean`) |
| Section 6 (`sec:existence`, L525–611) | Theorem 11 (`th:Kohlberg`), Proposition 12 (`th:Katsev1`), Proposition 13 (`th:Katsev2`), Theorem 14 (`th:Katsew`) | `upperLevelCoalitions`, `mem_uPrenucleolus_iff_kohlberg`, `mem_prenucleolus_iff_kohlberg`, `isBalancedSystem_of_uPrenucleolus_nonempty` (`Kohlberg.lean`), `uPrenucleolus_nonempty_of_isBalancedSystem`, `uPrenucleolus_nonempty_iff_isBalancedSystem` (`LexiCenter.lean`) |
| Section 7 (`sec:unicity`, L613–680) | Rank unicity of `u`-prenucleolus | `charMatrix`, `isBalancedSystem_iff_nontrivialCoalitions`, `existsUnique_mem_uPrenucleolus_iff_rank_eq_card`, `existsUnique_mem_uPrenucleolus_iff_rank_eq_card_nontrivial` (`LexiCenter.lean`) |
| Section 8 (`sec:essential`, L682–1125) | `def:ess`, 4-player example (L747–812), `def:u-ess`, Lemma 20 (`lemma:rest1`), Lemma 21 (`lemma:X(t')<=X(t")`), Lemma 22 (`lemma:convex`), Lemma 23 (`lemma:monotone`), Lemma 24 (`lemma:X1=X1'`), Lemma 25 (`lemma:t<t_1:X1=X1'`), `rem:szukmag`, Proposition 27 (`prop:X1=Y1`), Lemma 28 (`lemma:rest2`), Theorem 29 (`th:u-Huberman`), Theorem 17 (`th:Huberman`) | `IsEssential`, `IsUEssential`, `IsUEssentialOn`, `lemma_rest1_on`, `sublevelSet`, `sublevelSet_convex_closed_nonempty`, `uExcess_strict_convexComb`, `sublevelSet_t1_eq_on`, `sublevelSet_eq_empty_of_lt_t1_on`, `first_step_uEssential_eq_on`, `lemma_rest2`, `isBalancedSystem_uEssentialCoalitionsOn` (`Essential.lean`), `uHuberman_eq_iterSet`, `uPrenucleolus_uEssentialCoalitions_eq`, `prenucleolus_eq_nucleolus_of_balanced`, `huberman_nucleolus_eq`, `exists_counterexample_section8_unbalanced_nontrivialCoalitions` (`Huberman.lean`), `sec8Game`, `sec8Game_lexiStep1`, `sec8Game_lexiStep2`, `essentialCoalitions_sec8Game_eq`, `uEssentialCoalitions_sec8Game_eq`, `uPrenucleolus_sec8Game_*` (`Examples.lean`) |
| Section 9 (`sec:invariance`, L1191–1306) | Lemma 30 (`lemma:invariance:prenuc`), shifted least-core characterization set, Lemma 32 (`lemma:invariance:core`), percapita characterization set | `uPrenucleolus_eq_of_order_equiv`, `uPrenucleolus_eq_prenucleolus_of_common_fn`, `uCore_eq_of_nonpos_iff`, `uCore_eq_classical_of_map_zero`, `isUBalanced_iff_classical_of_map_zero` (`Kohlberg.lean`), `uCore_shift_neg_lexiOptVal_eq_leastCore`, `uPrenucleolus_uEssentialCoalitions_shift_neg_lexiOptVal`, `uPrenucleolus_uEssentialCoalitions_percapita` (`Examples.lean`) |
| Section 10 (`sec:application`, L1308–1383) | Assignment game `w_A`, Shapley–Shubik core, `u_S(t) = |S| t`, essentiality of singletons/non-matchings/pairs/`|S| ≥ 3`, polynomial bound, Huberman invariance | `assignmentProfits`, `assignmentGame`, `mem_uCore_assignmentGame_iff`, `uCore_assignmentGame_nonempty` (`AssignmentCore.lean`), `reciprocalPercapitaUtility` (`Defs.lean`), `singleton_*`, `not_isUEssential_pair_*`, `not_isUEssential_of_three_le_card`, `mem_uEssentialCoalitions_assignmentGame_imp`, `card_uEssentialCoalitions_assignmentGame_le`, `uPrenucleolus_assignmentGame_uEssentialCoalitions_eq`, `exists_counterexample_assignmentGame_matching_not_uEssential` (`Applications.lean`) |
| Section 11 (`sec:conc`) | Concluding remarks and future work | Prose conclusion summarizing Sections 2–10 and open applications; no new formal definitions or theorems |

## Verification

Verified on a frozen commit using scoped `lake build`, `lake exe runLinter --no-build`, `lake exe module-system`, and `lake exe axioms --module Papers.arxiv_2407_15372`, confirming zero `sorry`s and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) across all declarations.
