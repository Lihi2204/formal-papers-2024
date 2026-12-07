# The Deletion Order and Coxeter Groups

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of **Robert Nicolaides and Peter Rowley**, *"The deletion order and Coxeter groups"* (`arXiv:2407.07881v3`, published in *Journal of Algebra*, 2025, DOI: https://doi.org/10.1016/j.jalgebra.2025.03.041).

All definitions, lemmas, propositions, theorems, corollaries, algorithms, and worked examples of `arXiv:2407.07881v3` (`main.tex`) are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) on canonical `CoxeterMatrix` and `CoxeterSystem` carriers.

## Formalization Notes

Source: Robert Nicolaides and Peter Rowley, *"The deletion order and Coxeter groups"*, `arXiv:2407.07881v3` (`main.tex`), *Journal of Algebra* (2025), DOI: https://doi.org/10.1016/j.jalgebra.2025.03.041.

All mathematical results of the paper hold after resolving three minor typographical discrepancies in displayed formulas; each item below is accompanied by a public standard-Lean-axioms counterexample/disproof theorem on genuine Coxeter systems together with its sharp amended statement.

1. **Definition 3.6 (Section 3, `main.tex:387-393`) — `λ_k` vs. letter-occurrence count in `α(w)`**:
   - In Section 2 (`main.tex:156`), $\lambda_j(w)$ is defined as the sequence length of the deletion sequence $\widehat{w}_j$, so the number of occurrences of $a_j$ in $w$ equals $\lambda_j(w) - 1$. In Definition 3.6 (`main.tex:388`), $\alpha(w)$ is written as $[\lambda_n(\delta_n(w^{-1})), \ldots, \lambda_1(\delta_1(w^{-1}))]$, whereas the accompanying explanation (`main.tex:390`) and Example 3.7 (`main.tex:392-393`, giving $\alpha(u) = [2, 1, 1]$ and $\alpha(v) = [2, 0, 2]$ on $\mathcal{A} = \{a_1, a_2, a_3\}$) count appearances $\lambda_k(\delta_k(w^{-1})) - 1$ (under literal $\lambda_k$, the vectors are $[3, 2, 2]$ and $[3, 1, 3]$).
   - **Lean verification and repair (`Papers/arxiv_2407_07881/WordLemmas.lean`)**: `Papers.arxiv_2407_07881.example_reverseDeltaVector` verifies both conventions on Example 3.7 (`alphaVec u = [2, 1, 1]`, `alphaLambdaVec u = [3, 2, 2] ≠ [2, 1, 1]`). Because shifting every entry of two equal-length lists by $+1$ preserves lexicographic order (`Papers.arxiv_2407_07881.list_lex_alphaLambdaVec_iff`), Lemma 3.8 holds under both definitions (`Papers.arxiv_2407_07881.deletionLT_split_left_tfae`).

2. **Corollary 4.4 (Section 4, `main.tex:467-475`) — Quantifier over `j = 1, ..., n` in tail comparison**:
   - Corollary 4.4 states that for all $u, v \in W$ and $j = 1, \ldots, n$, $u <_\Delta^W v$ holds if and only if either (i) $u_n <_\Delta^W v_n$, or (ii) $u_n = v_n$ and $u_{j-1}\cdots u_1 <_\Delta v_{j-1}\cdots v_1$ (derived from Lemma 3.2). For $j < n$, truncating to $u_{j-1}\cdots u_1$ drops the intermediate parabolic factors $u_{n-1}, \ldots, u_j$: for instance, in $\mathrm{Sym}(4)$ (`TauCeti.permCoxeterSystem 4`, rank $n = 3$) at $1$-based $j = 2$ with $u = 1$ and $v = s_2$, one has $u <_\Delta^W v$ and $u_3 = 1 = v_3$, while the nonempty truncated tail $u_1 = 1 = v_1$ satisfies $\neg(u_1 <_\Delta^W v_1)$.
   - **Lean disproof and adjusted formulations (`Papers/arxiv_2407_07881/CoxeterNormalForm.lean`)**: The literal universal claim across all $j$ is disproved under standard Lean axioms in `Papers.arxiv_2407_07881.corollary_headsAndTails_literal_disproof` (with concrete witnesses `Papers.arxiv_2407_07881.example_headsAndTails_counterexample_S3` and `Papers.arxiv_2407_07881.example_headsAndTails_counterexample_S4`). Both the sharp $j = n$ top-factor dichotomy (`Papers.arxiv_2407_07881.coxDeletionLT_iff_deltaPart_tauStep`) and the full iterated descending factor-lexicographic characterization (`Papers.arxiv_2407_07881.coxDeletionLT_iff_lex_deltaPart`) are proved in full generality.

3. **Corollary 6.4 (Section 6, `main.tex:687-690`) — Summation subscript `δ_n(w)` vs. `δ_i(w)`**:
   - The displayed equation in Corollary 6.4 (`main.tex:689`) writes $L_0(w) = \sum_{i=1}^n L_0(\delta_n(w))$ with fixed subscript $n$ instead of the summation index $i$, whereas the proof (`main.tex:691-693`), the paragraph following Corollary 6.4 (`main.tex:695`), and its application in Section 7 (`main.tex:780`, $L_0(w) = L_0(\delta_n(w)) + \sum_{i=1}^{n-1} L_0(\delta_i(w))$) use $\sum_{i=1}^n L_0(\delta_i(w))$. On $\mathrm{Sym}(3)$ (`TauCeti.permCoxeterSystem 3`, $n = 2$) at $w = s_1$, $L_0(s_1) = 1$ whereas $\sum_{i=1}^2 L_0(\delta_2(s_1)) = 2 \cdot L_0(1) = 0$.
   - **Lean disproof and adjusted formulation (`Papers/arxiv_2407_07881/ArtinianOrders.lean`)**: The literal fixed-index formula is disproved under standard Lean axioms in `Papers.arxiv_2407_07881.corollary_decompositionFormula_literal_disproof` (witnessed by `Papers.arxiv_2407_07881.example_decompositionFormula_counterexample_S3`), and the intended decomposition $L_0(w) = \sum_{k \in S} L_0(\delta_k(w))$ is proved in `Papers.arxiv_2407_07881.artinianRank_eq_sum_coxDeltaPart`.

## Source & Attribution

- **Title**: *The deletion order and Coxeter groups*
- **Author(s)**: Robert Nicolaides, Peter Rowley
- **Copyright**: Copyright © 2025 Robert Nicolaides, Peter Rowley (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.07881 (`arXiv:2407.07881`, `arXiv:2407.07881v3`); DOI: https://doi.org/10.1016/j.jalgebra.2025.03.041; Journal of Algebra
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Module Map

### Shared Coxeter Library Leaf

- `PaperLib/GroupTheory/Coxeter/CompactHyperbolic.lean`:
  Develops Lorentzian geometric bilinear forms (`CoxeterMatrix.IsLorentzianGeometricForm`), compact hyperbolic Coxeter matrices (`CoxeterMatrix.IsCompactHyperbolic`) and their fundamental-chamber characterization (`CoxeterSystem.isCompactHyperbolic_iff_fundamentalChamber`), mutual exclusivity among positive-definite, irreducible affine, and compact hyperbolic types, finiteness of proper standard parabolic subgroups, Humphreys' classification (`CoxeterSystem.forall_proper_parabolic_finite_iff`, Humphreys 1990, §6.8), and concrete witnesses on the `(2, 3, 7)` and `(2, 3, ∞)` triangle groups under standard Lean axioms.

### Paper Modules (`namespace Papers.arxiv_2407_07881`)

- `Papers/arxiv_2407_07881.lean`:
  Root umbrella re-exporting all seven paper modules.
- `Papers/arxiv_2407_07881/DeletionOrder.lean` (Section 2, `main.tex:153-245`):
  Defines `deletionSeq` ($\widehat{w}_j$), `lambdaCount` ($\lambda_j(w)$), the inductive deletion order `deletionLTOfSet` ($<_\Delta^i$) and `deletionLT` ($<_\Delta$) on `List α` for `[Fintype α] [LinearOrder α]`, strict total order instances, greedy $\delta$-decomposition operators `overlineDelta`, `tauStep`, `deltaRemainder`, and `deltaPart`, and worked Examples 2.1, 2.4, and 2.5 (`example_deletionSequences`, `example_deletionOrder`, `example_deltas`).
- `Papers/arxiv_2407_07881/WordLemmas.lean` (Section 3, `main.tex:246-430`):
  Proves proper-subword monotonicity (`deletionLT_of_sublist_ne`, Lemma 3.1), the $\delta_n$/$\tau_n$ dichotomy (`deletionLT_iff_deltaPart_tauStep`, Lemma 3.2), right and left cancellation (`deletionLT_append_singleton_iff`, Lemma 3.3; `deletionLT_cons_iff`, Lemma 3.4), right-split comparison (`deletionLT_split_right_iff`, Lemma 3.5), the reverse-$\delta$ vectors `alphaVec` and `alphaLambdaVec` (Definition 3.6, Example 3.7), and the left-split `TFAE` characterization (`deletionLT_split_left_tfae`, Lemma 3.8).
- `Papers/arxiv_2407_07881/CoxeterNormalForm.lean` (Section 4, `main.tex:431-492`):
  Defines the deletion normal form `deletionNormalForm` ($\mathrm{NF}_\Delta(w)$, Definition 4.1) and group deletion order `coxDeletionLT` ($<_\Delta^W$, Definition 4.2), proves Theorem 1.1 / Theorem 4.3 (`deletionNormalForm_eq_invShortLexNormalForm`: $\mathrm{NF}_\Delta(w) = \mathrm{NF}_{\mathrm{RLex}}(w)$), establishes existence and uniqueness of the descending minimal-coset-representative decomposition $w = w_n \cdots w_1$ (`existsUnique_coxDeltaDecomp`), proves both the top-factor dichotomy and full factor-lexicographic characterization for Corollary 4.4 (`coxDeletionLT_iff_deltaPart_tauStep`, `coxDeletionLT_iff_lex_deltaPart`, alongside `corollary_headsAndTails_literal_disproof`), and proves Bruhat refinement (`coxDeletionLT_of_bruhatLT_ne`, Corollary 4.5).
- `Papers/arxiv_2407_07881/SuccessorAlgorithm.lean` (Section 5, `main.tex:494-654`):
  Defines the right-multiplication Cayley graph `coxeterCayleyGraph` and generator-rank edge weights `cayleyEdgeCost`, formalizes Algorithm 5.1 (`algoStep`, `algoState`, `algoLabel`, `algoSpanningTree`, `algoLabelEquiv`), proves Prim minimum-spanning-tree optimality (`isSpanningTree_algoSpanningTree`, `algoSpanningTree_mst`), proves Theorem 5.3 (`algoLabel_eq_rank`) and Corollary 5.4 (`algoLabel_lt_iff_coxDeletionLT`), and verifies all rows and spanning-tree edges of the $\mathrm{Sym}(3)$ and $\mathrm{Sym}(4)$ examples (`example_algoLabel_sym3`, `example_algoLabel_sym4`).
- `Papers/arxiv_2407_07881/ArtinianOrders.lean` (Section 6, `main.tex:655-696`):
  Defines `IsArtinian` and `artinianRank` ($L_0$, Definition 6.1), proves `<_Δ^W` is Artinian iff $W_{\{s_1, \ldots, s_{n-1}\}}$ is finite (`isArtinian_iff_finite_parabolic_lt_max`, Lemma 6.2), proves Theorem 1.2 / Theorem 6.3 characterizing irreducible Coxeter systems that are Artinian for every total order on $S$ as finite, irreducible affine, or compact hyperbolic (`forall_linearOrder_isArtinian_iff`), and proves the rank decomposition formula $L_0(w) = \sum_{k \in S} L_0(\delta_k(w))$ (`artinianRank_eq_sum_coxDeltaPart`, Corollary 6.4, alongside `corollary_decompositionFormula_literal_disproof`).
- `Papers/arxiv_2407_07881/DualityAB.lean` (Section 7, `main.tex:700-837`):
  Formalizes `algoLabel_eq_artinianRank_add_one`, the Cayley embedding `coxeterCayleyEmbedding`, the longest-element duality property `HasDualityProperty` ($L(w) + L(\omega_0 w) = |W| + 1$), steps `(7.1.1)`–`(7.1.5)` (`duality_step1_rank` through `duality_step5_longest_mul`), the general coset-chain criterion `hasDualityProperty_of_cosetChain`, and Theorem 7.1 for all finite Coxeter systems of types $\mathrm{A}_n$ (`hasDualityProperty_typeA`) and $\mathrm{B}_n$ (`hasDualityProperty_typeB`, `hasDualityProperty_typeB_orderDual`).
- `Papers/arxiv_2407_07881/DualityDihedralTypeD.lean` (Section 7, `main.tex:839-892`, plus Sections 1 & 4 complements):
  Proves that $<_\Delta^W$ is not ranked by Coxeter length on $\mathrm{Sym}(4)$ (`not_ranked_by_length_permCoxeterSystem_four`), establishes $\mathrm{NF}_{\mathrm{RLex}}(w) = \mathrm{NF}_{\mathrm{RLex}}(w_n)\cdots\mathrm{NF}_{\mathrm{RLex}}(w_1)$ (`flatten_map_invShortLexNormalForm_coxDeltaPart`), gives the explicit label formula `algoLabel_dihedral_eq` and duality theorem `hasDualityProperty_dihedral` for all finite dihedral Coxeter systems $\mathrm{I}_2(m)$, and formalizes the $\mathrm{D}_5$ example (`d5_duality_counterexample`, `not_hasDualityProperty_typeD5`, `exists_coxeterSystem_typeD5_not_hasDualityProperty`) showing $L(s_1 s_2 s_4 s_5) + L(\omega_0 s_1 s_2 s_4 s_5) = 9|X| + 1 \neq 10|X| + 1 = |W| + 1$.

See `## Formalization Notes` for minor typographical statement notes in `arXiv:2407.07881v3`.
