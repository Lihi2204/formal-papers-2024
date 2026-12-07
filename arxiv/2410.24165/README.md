# Egyptian Fractions on Groups

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David A. Ross, *"Egyptian fractions on groups"* (`arXiv:2410.24165`).

## Formalization Notes

The notes below record statement discrepancies observed while formalizing `main.tex` (`arXiv:2410.24165`, David A. Ross, *Egyptian fractions on groups*).

### 1. Example 2 (`main.tex`, lines 122–124)

**Source statement**: Let $A_i \subset \mathbb{R}^+$ be finite, $B_i \subset \mathbb{R}^+$ be discrete, and $T_i = \{a / b : a \in A_i,\, b \in B_i\}$. The text states that for $\varepsilon > 0$,
$$T_i \setminus (0, \varepsilon) = \bigcup_{a \in A_i} \left\{\frac{a}{b} : b \in B_i,\, b < \frac{a}{\varepsilon}\right\},$$
which is finite, verifying that $T_i$ is locally cofinite at $0$ (LCF0).

**Discrepancy**:
1. Under the standard topological meaning of discreteness (`DiscreteTopology B_i` as a subspace of $\mathbb{R}$ or $\mathbb{R}^+$), $B_i$ can accumulate at a finite point outside $B_i$ (for instance $B_i = \{1 + 1/(k+1) : k \in \mathbb{N}\} \subset (0, \infty)$, which is discrete in both $(0, \infty)$ and $\mathbb{R}$, while accumulating at $1 \in (0, \infty) \setminus B_i$). Then for $A_i = \{1\}$, $T_i = \{ (1 + 1/(k+1))^{-1} : k \in \mathbb{N}\} \subset [1/2, 1)$ is infinite and disjoint from $(-1/2, 1/2)$, so $T_i$ is not LCF0.
2. When $a/b = \varepsilon$, one has $a/b \notin (0, \varepsilon)$ even though $b = a/\varepsilon$ does not satisfy the strict inequality $b < a/\varepsilon$.

**Compiling counterexamples**: `example2_not_lcf0_counterexample` and `example2_strict_lt_counterexample` in `Papers/arxiv_2410_24165/ErrataCounterexamples.lean`.

**Repair**: Assume additionally that each $B_i$ is closed and discrete in $\mathbb{R}$ (equivalently, $B_i \cap (0, M]$ is finite for every $M > 0$) and use the non-strict condition $b \le a/\varepsilon$ in the complement identity. Formalized in `weightedEgyptianSet_sdiff_Ioo_eq` and `isLocallyCofiniteAtZero_weightedEgyptianSet` (`Papers/arxiv_2410_24165/RealApplications.lean`).

### 2. Corollary 2 (`main.tex`, lines 142–143 and 146–147)

**Source statement**: Under the hypotheses of Example 2 ($A_i \subset \mathbb{R}^+$ finite, $B_i \subset \mathbb{R}^+$ discrete), the set $E_n$ of $n$-term weighted Egyptian real numbers is nowhere dense in $\mathbb{R}$ (with proof invoking closedness of $E'_n$ via Theorem `ThmCPCT`).

**Discrepancy**: Because $T_i$ need not be LCF0 under mere discreteness of $B_i \subset (0, \infty)$, $E'_n$ need not be closed, and for $n \ge 2$ the sumset $E_n$ itself need not be nowhere dense in $\mathbb{R}$. Specifically, enumerating $\mathbb{Q} \cap (2, 3)$ and inductively choosing separated points $x_k \in (1/2, 3/2)$ and $y_k = q_k - x_k \in (1/2, 5/2)$ yields discrete sets $B_0 = \{x_k^{-1}\}$, $B_1 = \{y_k^{-1}\} \subset (0, \infty)$ with $A_0 = A_1 = \{1\}$ for which $E_2 = T_0 + T_1$ contains $\mathbb{Q} \cap (2, 3)$, so $\overline{E_2} \supseteq [2, 3]$ has nonempty interior. (For $n = 1$, a single weighted set remains nowhere dense under mere discreteness of $B$; see `isNowhereDense_weightedEgyptianSet_of_discrete`.)

**Compiling counterexample**: `corollary2_not_nowhereDense_counterexample` in `Papers/arxiv_2410_24165/ErrataCounterexamples.lean`.

**Repair**: Require each $B_k \subseteq (0, \infty)$ to be closed and discrete in $\mathbb{R}$ (matching the repair to Example 2), under which each $T_k$ is LCF0, `thmCPCT` applies to make $E'_n$ compact and closed, and countability yields nowhere density in `isNowhereDense_weightedEgyptianFractions` (`Papers/arxiv_2410_24165/RealApplications.lean`).

## Source & Attribution

- **Title**: *Egyptian fractions on groups*
- **Author(s)**: David A. Ross
- **Copyright**: Copyright © 2024 David A. Ross (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.24165 (`arXiv:2410.24165v2`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All results in this formalization are proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using the saturated ultrapower, monad, and standard-part infrastructure from `PaperLib.ModelTheory.Saturation` and topological/order libraries from `Mathlib`.

Every definition, proposition, lemma, theorem, corollary, and example in the compiled source `main.tex` (`arXiv:2410.24165`) is formalized in `namespace Papers.arxiv_2410_24165` on potentially non-abelian Hausdorff topological groups and partially ordered Hausdorff topological groups. Two statement discrepancies in the real-line weighted Egyptian application (Example 2 and Corollary 2) are repaired and accompanied by compiling counterexamples in `## Formalization Notes` and `ErrataCounterexamples.lean`.

## Module Map

- `Papers/arxiv_2410_24165.lean`: Root export module importing all paper submodules.
- `Papers/arxiv_2410_24165/Defs.lean`: Locally cofinite at `0` (`IsLocallyCofiniteAtZero`), `zeroInsert` (`A' = A ∪ {0}`), `egyptianSum` (`E_n`), `egyptianPrimeSum` (`E'_n`), `egyptianReps`, `positiveCone`, and order-topology compatibility (`OrderRespectsTopology`, `OrderWeaklyRespectsTopology`, plus their equivalence on `T1` linearly ordered spaces).
- `Papers/arxiv_2410_24165/UltrapowerProperties.lean`: Section 3 (`reviewofultrapowers`) Hausdorff separation of monads (`monadSet_disjoint_of_t2`), syntactic group equation/inequality transfer `(A1)` (`GroupTerm`, `GroupAtom`, `starTupleSet_groupAtom`), and Theorem `thm:properties` (`(S1)`–`(S3)`, `(G1)`–`(G3)`, `(A1)`, `(T1)`–`(T4)`).
- `Papers/arxiv_2410_24165/TopologicalResults.lean`: Proposition `STD0` (`propSTD0`), compactness of `E'_n` (`thmCPCT`), nowhere density (`lemmaNWD0`, `thmNWD`), integer sharpness remark (`not_isNowhereDense_egyptianSum_int_singleton`), and `3`-term representation finiteness (`thmE3finite`).
- `Papers/arxiv_2410_24165/OrderedResults.lean`: Proposition `STDless` (`propSTDless`), finiteness of representations in ordered groups (`thmFinite`), strictly decreasing sequences in infinite subsets of `E_n` (`thmDecrease`), and nonexistence of strictly increasing sequences (`corNoStrictlyIncreasing`).
- `Papers/arxiv_2410_24165/RealApplications.lean`: Real-line applications — Example 1 (`isLocallyCofiniteAtZero_classicalUnitFractions`), Corollary 1 (`isNowhereDense_classicalEgyptianFractions`), ordered-group specialization on `ℝ` (`classicalEgyptianFractions_finite_reps_and_no_strictMono`), and repaired Example 2 (`weightedEgyptianSet_sdiff_Ioo_eq`, `isLocallyCofiniteAtZero_weightedEgyptianSet`) and Corollary 2 (`isNowhereDense_weightedEgyptianFractions`).
- `Papers/arxiv_2410_24165/ErrataCounterexamples.lean`: Genuine-carrier counterexamples (`example2_not_lcf0_counterexample`, `example2_strict_lt_counterexample`, `corollary2_not_nowhereDense_counterexample`) verifying why closedness in `ℝ` is needed for weighted real Egyptian sets.
