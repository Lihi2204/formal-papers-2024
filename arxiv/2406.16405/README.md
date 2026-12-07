# Greedy Gray Codes for some Restricted Classes of Binary Words (`arXiv:2406.16405`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Greedy Gray Codes for some Restricted Classes of Binary Words*
- **Author(s)**: Nathanaël Hassler, Vincent Vajnovszki, Dennis Wong
- **Copyright**: Copyright © 2024 Nathanaël Hassler, Vincent Vajnovszki, Dennis Wong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.16405 (`arXiv:2406.16405v1`); DOI: https://doi.org/10.4204/EPTCS.403.23; EPTCS 403, 2024, pp. 108-112
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, lemmas, propositions, and theorems of
`arXiv:2406.16405` inside `namespace Papers.arxiv_2406_16405` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Section 3.3 (*Algorithmic considerations*) is a
one-sentence remark in the source abstract referring to CAT generation algorithms omitted from the
abstract.

In addition to the main theorems of Sections 1–3, the formalization proves the Section 1.1
enumerative formulas and explicit bijections (`Enumerations.lean`), the Equations (2)–(3) block
characterization and same-length guard analysis (`TailBlocks.lean`), the exact boundary
characterization for Theorem 3.6(1) at $(i, j) = (0, k)$ when $n = (p + 1)k$ and singleton
boundary characterizations at $k = 0$ (documented under `## Formalization Notes` below), and
concrete multi-word non-vacuity witnesses (`BoundaryCases.lean`).

## Formalization Notes

1. **Boundary index $(i, j) = (0, k)$ when $n = (p + 1)k$ in Theorem 3.6(1) (`abstract_tail_partitioned.tex:220-225`, `arXiv:2406.16405`)**:
   For $p \ge 1$, $k \ge 1$, and $n = (p + 1)k$, evaluating the formula
   $\alpha_{n,k}^{i,j} = 0^{pj-i}1^{j-1}0^i 1 (0^p 1)^{k-j} 0^{n-(p+1)k}$ at $(i, j) = (0, k)$ gives
   $\alpha_{(p+1)k,k}^{0,k} = 0^{pk} 1^k = \gamma_{n,k}$. When $k \ge 2$, $|C_{(p+1)k}(p,k)| \ge 2$,
   so the duplicate-free greedy Gray code $\mathcal{D}_p(\gamma_{n,k})$ starts at $\gamma_{n,k}$
   and terminates at the word specified by Theorem 3.6(3)(iii)–(iv), which differs from
   $\gamma_{n,k}$ (matching Lemma 3.7's explicit condition $\alpha \ne \gamma_{n,k}$).
   - **Counterexample**: `Papers.arxiv_2406_16405.counterexample_theorem_3_6_part1_boundary`
     (for $n = 4, p = 1, k = 2, i = 0, j = 2$, $\alpha_{4,2}^{0,2} = \gamma_{4,2} = 0011$ and
     $\mathcal{D}_1(\alpha_{4,2}^{0,2})$ terminates at $0101 \ne \gamma_{4,2}$).
   - **Sharp repair**: Membership $\alpha_{n,k}^{i,j} \in \textit{Gen}_p(n,k)$ and
     suffix-partitioning hold for all $0 \le i < p$, $1 \le j \le k$, $(p + 1)k \le n$, and the
     terminal word equals $\gamma_{n,k}$ if and only if $(p + 1)k < n \lor (i, j) \ne (0, k) \lor k = 1$
     (`Papers.arxiv_2406_16405.alphaC_ne_gammaC_iff`,
     `Papers.arxiv_2406_16405.getLast_greedyC_alphaC_eq_gammaC_iff`,
     `Papers.arxiv_2406_16405.theorem_3_6_part1_of_pos`).

2. **Weight $k = 0$ boundary in Theorem 3.2 (`abstract_tail_partitioned.tex:181-191`), Proposition 3.5 (`abstract_tail_partitioned.tex:208-212`), Proposition 3.9 (`abstract_tail_partitioned.tex:245-254`), and Theorem 3.11 (`abstract_tail_partitioned.tex:264-267`, `arXiv:2406.16405`)**:
   Whereas Theorem 3.6 explicitly assumes $k \ge 1$, Theorem 3.2, Proposition 3.5, Proposition 3.9,
   and Theorem 3.11 omit the $k \ge 1$ guard even though $k = 0$ is included in Section 1.1 and
   Fact 3.1 ($F_n(2,0) = \{0^n\}$). At $k = 0$, the word sets are singletons $\{0^n\}$, so
   $|\textit{GenF}(n,0)| = |\textit{Gen}_p(n,0)| = 1$, whereas the stated closed-form expressions
   evaluate to $n + 2$, $n + 1 - p$, and $n + 1 - \lceil p \rceil$, and the formula for
   $\alpha_{n,0}^i$ does not produce a word in $F_n(2,0)$.
   - **Counterexamples**: `Papers.arxiv_2406_16405.counterexample_theorem_3_2_k_zero`,
     `Papers.arxiv_2406_16405.counterexample_prop_3_5_k_zero`,
     `Papers.arxiv_2406_16405.counterexample_prop_3_9_k_zero`, and
     `Papers.arxiv_2406_16405.counterexample_thm_3_11_k_zero`.
   - **Sharp repairs & $k = 0$ characterizations**: All main generator theorems and cardinality
     formulas are proved for $k \ge 1$, complemented by exact $k = 0$ characterizations
     (`Papers.arxiv_2406_16405.genF_zero`, `Papers.arxiv_2406_16405.card_genF_zero`,
     `Papers.arxiv_2406_16405.genC_zero_weight`, `Papers.arxiv_2406_16405.card_genC_zero_weight`,
     `Papers.arxiv_2406_16405.genRealC_zero_weight`,
     `Papers.arxiv_2406_16405.card_genRealC_zero_weight`).

3. **Constant-weight hypothesis in Section 2 (`abstract_tail_partitioned.tex:125-150`, `arXiv:2406.16405`)**:
   Section 1.2 fixes constant length and constant weight across the paper, under which every
   recursive tail-partitioned list is suffix-partitioned
   (`Papers.arxiv_2406_16405.IsRecursiveTailPartitioned.isSuffixPartitioned`) and equivalent to
   Equations (2)–(3) when $k < n$
   (`Papers.arxiv_2406_16405.isRecursiveTailPartitioned_iff_tailBlockConcat_of_weight_lt`).
   `TailBlocks.lean` also records `counterexample_tailBlocks_all_ones`,
   `counterexample_tailPartitioned_not_suffixPartitioned`, and
   `counterexample_tailPartitioned_all_have_tail_not_suffixPartitioned` showing why the constant
   weight and $k < n$ hypotheses are necessary.

## Section-to-Module Mapping

| Paper Section / Result | Lean 4 Module | Main Declarations |
| :--- | :--- | :--- |
| **Section 1.1**: Constrained binary words $F_n(p)$, $F_n(p,k)$, $C_n(p,k)$, special cases ($p = 0$, $F_n(2)$ Fibonacci numbers, $C_{2n}(1,n)$ Dyck words / Catalan numbers), and Equation (1) | `Papers/arxiv-2406.16405/Defs.lean` | `binaryWords`, `weight`, `weightWords`, `fibWords`, `card_fibWords_two`, `fibWeightWords`, `IsPrefixConstrained`, `prefixConstrainedWords`, `card_prefixConstrainedWords`, `card_prefixConstrainedWords_dyck_eq_catalan`, `IsRealPrefixConstrained`, `realPrefixConstrainedWords` |
| **Section 1.1 (Enumerations & Bijections)**: $p$-order Fibonacci enumeration of $F_n(p)$, univariate $p$-nomial coefficient for $F_n(p,k)$, explicit Dyck word bijection for $C_{2n}(1,n)$, $(p+1)$-ary / ternary tree bijection for $C_{(p+1)n}(p,n)$ and $C_{3n}(2,n)$, and Pfaff–Fuss–Catalan enumeration | `Papers/arxiv-2406.16405/Enumerations.lean` | `card_fibWords_of_two_le`, `card_fibWords_eq_kBonacci`, `equivBoundedWeakComposition`, `card_fibWeightWords_eq_powerSeries_coeff`, `card_fibWeightWords_eq_coeff`, `card_fibWeightWords_two`, `equivDyckWord`, `equivTAryTree`, `equivTernaryTree`, `card_prefixConstrainedWords_fussCatalan`, `mul_card_prefixConstrainedWords_eq_choose` |
| **Section 1.2**: Homogeneous transpositions, homogeneous Gray codes, suffix-partitioned lists, and **Definition 1.1** (the greedy Gray code algorithm) | `Papers/arxiv-2406.16405/Greedy.lean`, `Papers/arxiv-2406.16405/GreedyDecomposition.lean` | `swapBits`, `IsHomogeneousMove`, `HomogeneousTransposition`, `IsHomogeneousGrayCode`, `IsSuffixPartitioned`, `PairLex`, `greedyNext`, `greedyAux`, `greedyList`, `strictPairLex_of_isHomogeneousMove_append`, `greedyList_append_eq_map`, `greedyList_append_eq_map_append_map` |
| **Section 2**: Tail-partitioned lists, **Definition 2.1** (recursive tail-partitioned lists and same-length guard), Equations (2)–(3) equivalence, and **Theorem 2.2** | `Papers/arxiv-2406.16405/TailPartitioned.lean`, `Papers/arxiv-2406.16405/TailBlocks.lean` | `tailWord`, `HasTail`, `IsIncreasingTailPartitioned`, `IsDecreasingTailPartitioned`, `eraseTailSublist`, `IsRecursiveTailPartitioned`, `isRecursiveTailPartitioned_iff`, `increasingTailBlockConcat`, `decreasingTailBlockConcat`, `IsRecursiveTailPartitioned.isSuffixPartitioned`, `isRecursiveTailPartitioned_of_isHomogeneousGrayCode`, `IsSameLengthRecursiveTailPartitioned`, `isRecursiveTailPartitioned_iff_tailBlockConcat_of_weight_lt`, `isSameLengthRecursiveTailPartitioned_of_isHomogeneousGrayCode` |
| **Section 3.1**: Generalized Fibonacci words $F_n(2,k)$ — **Fact 3.1**, **Theorem 3.2**, **Lemma 3.3**, **Lemma 3.4**, and **Proposition 3.5** | `Papers/arxiv-2406.16405/FibonacciWords.lean` | `altZeroOne`, `fibWeightWords_two_eq_empty_of_lt`, `fibWeightWords_two_zero`, `fibWeightWords_two_odd_singleton`, `greedyFib`, `alphaFib`, `gammaFib`, `genF`, `theorem_3_2_part1`, `theorem_3_2_part2`, `getLast_greedyFib_eq_gammaFib`, `isSuffixPartitioned_greedyFib`, `genF_eq_image_alphaFib`, `card_genF` |
| **Section 3.2**: Prefix-constrained binary words $C_n(p,k)$ — **Theorem 3.6**, **Lemma 3.7**, **Lemma 3.8**, **Proposition 3.9**, **Theorem 3.11** ($p \in \mathbb{R}_+$), boundary characterizations, and non-vacuity witnesses | `Papers/arxiv-2406.16405/RealPrefixConstrainedWords.lean`, `Papers/arxiv-2406.16405/PrefixConstrainedWords.lean`, `Papers/arxiv-2406.16405/BoundaryCases.lean` | `greedyC`, `genC`, `alphaC`, `alphaCZero`, `betaC`, `gammaC`, `alphaC_mem_genC`, `getLast_greedyC_alphaC`, `alphaCZero_mem_genC`, `getLast_greedyC_alphaCZero`, `betaC_mem_genC`, `getLast_greedyC_betaC`, `gammaC_mem_genC`, `getLast_greedyC_gammaC_one_of_eq`, `getLast_greedyC_gammaC_odd_of_lt`, `getLast_greedyC_gammaC_odd_of_eq_of_pos`, `getLast_greedyC_zero_gammaC_of_eq`, `getLast_greedyC_gammaC_even_of_pos`, `getLast_greedyC_zero_gammaC_even`, `getLast_greedyC_eq_gammaC`, `isSuffixPartitioned_greedyC`, `genC_eq_of_pos`, `genC_zero_eq`, `card_genC`, `greedyRealC`, `genRealC`, `card_genRealC`, `alphaC_ne_gammaC_iff`, `getLast_greedyC_alphaC_eq_gammaC_iff`, `theorem_3_6_part1_of_pos`, `genF_zero`, `genC_zero_weight`, `genRealC_zero_weight`, `witness_theorem_3_2_and_prop_3_5`, `witness_theorem_3_6_and_prop_3_9`, `witness_theorem_3_11_noninteger` |
