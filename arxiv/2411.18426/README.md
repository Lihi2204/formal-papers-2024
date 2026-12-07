# Non-uniform Cross-intersecting Families (`arXiv:2411.18426`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhen Jia, Qing Xiang, Jimeng Xiao, and Huajun Zhang,
*"Non-uniform Cross-intersecting Families"* (`arXiv:2411.18426`).

## Formalization Notes

The notes below record three statement clarifications encountered while formalizing Zhen Jia, Qing
Xiang, Jimeng Xiao, and Huajun Zhang, *"Non-uniform Cross-intersecting Families"*,
`arXiv:2411.18426` (<https://arxiv.org/abs/2411.18426>). Each item is accompanied by a
machine-checked counterexample on concrete `Fin n` carriers in
`Papers/arxiv_2411_18426/ErrataCounterexamples.lean` satisfying all standing hypotheses of the
source (`m ≥ 2`, `n ≥ 1`, non-empty `R_i ⊆ [n]`, `n ≥ k_1 + k_2`, and non-empty cross-intersecting
families `\mathcal{F}_i \subseteq \binom{[n]}{R_i}`).

---

### 1. Definition of the threshold parameter $k_{\min}^\gamma$ (`otherMaxMin` vs `paperKMin`)

- **Source location (`arXiv:2411.18426`, `main.tex`)**:
  - Theorem 1.6 (lines 216–223) and Lemma 3.4 (lines 456–460), where $k_{\min}^\gamma$ is written
    as $k_{\min}^\gamma = \min\{x \in R_j : j \in [m] \setminus \{\gamma\}\}$.
  - Section 4, second `problem` (lines 515–520), which uses the same definition of $k_{\min}^\gamma$.
- **Mathematical note**:
  In the proof of Case 2 in Section 3 (`main.tex`, lines 437–454), the generating-family reduction
  shows that for every $\alpha \in [m] \setminus \{\gamma\}$, the generating set $\{[l]\}$ lies in
  $\binom{[n]}{l}$ with $l \leq \max R_\alpha$ so that the upset
  $\langle \{[l]\} \rangle_{R_\alpha} = \mathcal{M}_2(n, R_\alpha, [l])$ is non-empty; taking the
  largest admissible $l$ across all $\alpha \neq \gamma$ yields
  $$\tilde{k}^\gamma = \min_{j \in [m] \setminus \{\gamma\}} \max R_j$$
  (`otherMaxMin m R γ`) rather than the minimum over all elements of $\bigcup_{j \neq \gamma} R_j$
  (`paperKMin m R γ`). When every $R_j = \{k_j\}$ is a singleton (as in Theorem 1.4 and
  Problem 1.5), the two quantities coincide
  (`paperKMin_eq_otherMaxMin_of_singleton`). When some $R_j$ contains multiple sizes, `paperKMin`
  can be strictly smaller than `otherMaxMin`, and the un-adjusted expression `paperMainBound` can
  fall strictly below the actual maximum cross-intersecting sum:
  - For $m = 2$, $n = 6$, $R_1 = \{3\}$, $R_2 = \{1, 2\}$ ($k_1 + k_2 = 3 + 2 = 5 < 6$), the
    non-empty cross-intersecting pair $(\mathcal{M}_1(6, \{3\}, [2]), \mathcal{M}_2(6, \{1, 2\}, [2]))$
    has total size $16 + 1 = 17$, whereas `paperKMin` gives $k_{\min}^1 = 1$, $k_{\min}^2 = 3$, and
    an upper-bound value of $16 < 17$. The same example at $t = 1$ shows that the literal `paperKMin`
    bound in Section 4's second open problem evaluates to $16 < 17$.
  - For $m = 3$, $n = 6$, $R_1 = \{2\}$, $R_2 = \{1, 2\}$, $R_3 = \{2, 3\}$ ($k_1 + k_2 = 5 < 6$),
    $(\mathcal{M}_2(6, \{2\}, [2]), \mathcal{M}_2(6, \{1, 2\}, [2]), \mathcal{M}_1(6, \{2, 3\}, [2]))$
    is non-empty and cross-intersecting of total size $1 + 1 + 25 = 27 > 26$.
- **Formalization resolution**:
  `MainParameters.lean` defines both `otherMaxMin` ($\tilde{k}^\gamma$) and `paperKMin`, proves they
  agree on singleton size sets (`paperKMin_eq_otherMaxMin_of_singleton`), defines `mainBound` using
  `otherMaxMin` and `paperMainBound` using `paperKMin`, and proves `maintheorem` for `mainBound`.
  `Corollaries.lean` records both `GeneralizedNonUniformCrossTProblem` (`otherMaxMin`) and
  `GeneralizedNonUniformCrossTProblemPaper` (`paperKMin`), proving `GeneralizedNonUniformCrossTProblem 1`
  from `maintheorem`. Both counterexamples are machine-checked in `erratum1_counterexample_m2` and
  `erratum1_counterexample_m3` (`ErrataCounterexamples.lean`).

---

### 2. Attainment of the global maximum across $\gamma \in [m]$ in clause `(ii)`

- **Source location (`arXiv:2411.18426`, `main.tex`)**:
  - Theorem 1.6 (line 227, item `(ii)`): *"Equality holds if and only if, up
    to permutations of the elements in $[n]$, one of the following holds: ... (ii) if
    $\sum_{j=1}^m |\mathcal{S}(n, R_j)| \leq |\mathcal{M}_1(n, R_\gamma, [k_{\min}^\gamma])| +
    \sum_{\alpha \in [m] \setminus \{\gamma\}} |\mathcal{M}_2(n, R_\alpha, [k_{\min}^\gamma])|$ for
    some $\gamma \in [m]$, then $\mathcal{F}_\gamma = \mathcal{M}_1(n, R_\gamma, [k_{\min}^\gamma])$
    and $\mathcal{F}_\alpha = \mathcal{M}_2(n, R_\alpha, [k_{\min}^\gamma])$ for all
    $\alpha \in [m] \setminus \{\gamma\}$."*
- **Mathematical note**:
  For sufficiency ("if" direction of equality), the chosen index $\gamma \in [m]$ in clause `(ii)`
  must also achieve the maximum over all $\delta \in [m]$ (equivalently, its `mConfigSum` must equal
  `mainBound`), not merely exceed the star sum $\sum_{j=1}^m |\mathcal{S}(n, R_j)|$. For example, on
  $m = 2$, $n = 8$, $R_1 = \{3\}$, $R_2 = \{1, 3\}$ ($k_1 + k_2 = 3 + 3 = 6 < 8$), the star sum is
  $\binom{7}{2} + (\binom{7}{0} + \binom{7}{2}) = 43$, while the global maximum is $50$ (attained at
  $\gamma = 2$). At $\gamma = 1$, both $\tilde{k}^1 = 3$ (sum $46 + 1 = 47 \geq 43$) and
  $k_{\min}^1 = 1$ (sum $21 + 22 = 43 \geq 43$) exceed the star sum yet have total size strictly
  less than $50$.
- **Formalization resolution**:
  Clause `(ii)` of `IsExtremalMainConfig` (`ExtremalRigidity.lean`) includes
  `mConfigSum m n (otherMaxMin m R γ) R γ = mainBound m n R` alongside
  `starSumBound m n R ≤ mConfigSum m n (otherMaxMin m R γ) R γ`, yielding an exact bidirectional
  characterization in `maintheorem`. The `n = 8` witness for both thresholds is machine-checked in
  `erratum2_counterexample` (`ErrataCounterexamples.lean`).

---

### 3. Symmetric index ordering in boundary clause `(iii)` ($m = 2, n = k_1 + k_2$)

- **Source location (`arXiv:2411.18426`, `main.tex`)**:
  - Theorem 1.6 (line 228, item `(iii)`): *"if $n = k_1 + k_2$, $m = 2$,
    $R_1 = \{k_1\}$ and $R_2 = \{k_2\}$, then
    $\mathcal{F}_1 = \binom{[n]}{k_1} \setminus \overline{\mathcal{F}_2}$ and
    $\mathcal{F}_2 \subseteq \binom{[n]}{k_2}$ with $0 < |\mathcal{F}_2| < \binom{n}{k_2}$."*
- **Mathematical note**:
  In Theorem 1.6, $k_1 \geq k_2$ are defined as the largest and second-largest maxima of
  $R_1, \ldots, R_m$ without assuming $\max R_1 \geq \max R_2$. When $m = 2$, $n = 5$, $R_1 = \{2\}$,
  and $R_2 = \{3\}$, one has $(k_1, k_2) = (3, 2)$ with $R_1 = \{k_2\}$ and $R_2 = \{k_1\}$. Taking
  the non-star family $\mathcal{F}_1 = \{\{1, 2\}, \{3, 4\}\} \subseteq \binom{[5]}{2}$ of size $2$
  and $\mathcal{F}_2 = \binom{[5]}{3} \setminus \overline{\mathcal{F}_1}$ of size $8$ yields a
  non-empty cross-intersecting pair of total size $10 = \text{mainBound}$ that is not of star or
  $\mathcal{M}_1/\mathcal{M}_2$ form and satisfies the complement-avoiding description with indices
  $(i_1, i_2) = (2, 1)$ swapped.
- **Formalization resolution**:
  Clause `(iii)` of `IsExtremalMainConfig` (`ExtremalRigidity.lean`) quantifies symmetrically over
  distinct indices `i₁ ≠ i₂` in `Fin m` with `R i₁ = {k₁}` and `R i₂ = {k₂}`. The $n = 5$ witness is
  machine-checked in `erratum3_counterexample` (`ErrataCounterexamples.lean`).

## Source & Attribution

- **Title**: *Non-uniform Cross-intersecting Families*
- **Author(s)**: Zhen Jia, Qing Xiang, Jimeng Xiao, Huajun Zhang
- **Copyright**: Copyright © 2024 Zhen Jia, Qing Xiang, Jimeng Xiao, Huajun Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.18426 (`arXiv:2411.18426v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

Every compiled definition, lemma, theorem, corollary, and open-problem statement in
`main.tex` (`arXiv:2411.18426`) is formalized inside
`namespace Papers.arxiv_2411_18426` (exported via `Papers/arxiv_2411_18426.lean`) on canonical
`Fin n` and `Finset (Finset (Fin n))` set-family carriers from `Mathlib` and `PaperLib`.

- **Axiom footprint**: Proved strictly under **standard Lean axioms** (`propext`,
  `Classical.choice`, `Quot.sound`) with zero external megatheorems, zero custom axioms, and zero
  unproved hypotheses.
- **Section 4 open problems**: The two cross-$t$-intersecting open problems posed in Section 4 are
  formalized as `Prop` definitions (`ShiFranklQianCrossTProblem`,
  `GeneralizedNonUniformCrossTProblem`, and `GeneralizedNonUniformCrossTProblemPaper`), together
  with unconditional proofs of their $t = 1$ specializations (`shiFranklQianCrossTProblem_one` and
  `generalizedNonUniformCrossTProblem_one`).
- **Statement clarifications (`## Formalization Notes`)**: Three minor statement clarifications (replacing
  $k_{\min}^\gamma = \min_{j \neq \gamma} \min R_j$ by
  $\tilde{k}^\gamma = \min_{j \neq \gamma} \max R_j$ when size sets have multiple elements,
  requiring global optimality across $\gamma \in [m]$ in equality clause `(ii)`, and symmetrizing
  the index pair in boundary clause `(iii)`) are documented in `## Formalization Notes` with machine-checked
  counterexamples in `ErrataCounterexamples.lean`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `BackgroundTheorems.lean` | Section 1 background theorems: Erdős–Ko–Rado (`erdosKoRado_bound`, `erdosKoRado_eq_iff`), two-family Hilton–Milner (`hiltonMilner_crossIntersecting_sum`, `hiltonMilner_crossIntersecting_attainment`), and Borg–Feghali (`borgFeghali_crossIntersecting_sum`, `borgFeghali_crossIntersecting_attainment`). |
| `CoreDefinitions.lean` | Guarded binomial coefficients `guardedChoose`, multi-uniform families `uniformFamily`, $r$-slices `sliceFamily`, and cross-intersecting sequence predicates `IsCrossIntersectingSeq`, `IsNonemptyCrossIntersecting`. |
| `ExtremalFamilies.lean` | Extremal set families $\mathcal{S}(n, R)$ (`starFamily`), $\mathcal{M}_1(n, R, [k])$ (`M1Init`), $\mathcal{M}_2(n, R, [k])$ (`M2Init`), cardinality formulas, and ground-set permutation action `permFamily`. |
| `GeneratingFamilies.lean` | Monotone families `IsMonotoneFamily`, upsets `upSet`, generating families `generatingFamily`, boundary generating families `boundaryGeneratingFamily`, extent `familyExtent`, and $d$-slices `dSlice`/`dSliceFamily`. |
| `MainParameters.lean` | Extremal parameters `twoLargestMax` ($k_1, k_2$), `otherMaxMin` ($\tilde{k}^\gamma$), `paperKMin` ($k_{\min}^\gamma$), upper bounds `starSumBound`, `mConfigSum`, `mainBound`, `paperMainBound`, and concrete `Fin 6`/`Fin 8` benchmarks. |
| `Preliminaries.lean` | Section 2 generating-set lemmas (`two_lemma_i`, `two_lemma_ii`, `basic_lemma`), cross-intersecting generating-set characterization (`keyleftlemma`), L-initial transformation (`lexInitTransform`), and existence of L-initial left-compressed monotone sum-maximizers. |
| `BoundaryKeyLemma.lean` | Boundary lifts (`tildeSeq`, `hatSeq`), Section 3 `L319` properties, and the boundary union-cardinality inequality (`keylemma`). |
| `BoundarySwap.lean` | Boundary swap families (`new_cross_inter1`, `new_cross_inter2`) and elimination of Case 1 under minimal non-$\gamma$ sum (`case1_impossible_of_lt`, `case1_impossible_of_min_other_sum`). |
| `CaseTwoAndMaximalF.lean` | Case 2 generating-family reduction (`case2_structure`), endpoint dominance of `mConfigSum` (`maximal_f`), and the general upper bound (`maintheorem_upper_bound`). |
| `ExtremalRigidity.lean` | `IsExtremalMainConfig`, sufficiency of clauses `(i)`–`(iv)` (`maintheorem_sufficiency`), strict endpoint characterization (`maximal_f_iff`), and rigidity for clauses `(ii)`–`(iv)`. |
| `MainTheorem.lean` | Star slice-rigidity (`rigidity_star_of_slice_card_eq`), L-initial maximizer dichotomy (`lex_maximizer_dichotomy`), and the complete main theorem (`maintheorem`). |
| `Corollaries.lean` | Uniform specialization (`qianthm`), affirmative resolution of Shi–Frankl–Qian's singleton-size problem (`qian_problem`), and Section 4 cross-$t$-intersecting open problems (`ShiFranklQianCrossTProblem`, `GeneralizedNonUniformCrossTProblem`, `GeneralizedNonUniformCrossTProblemPaper`). |
| `ErrataCounterexamples.lean` | Concrete machine-checked counterexamples (`erratum1_counterexample_m2`, `erratum1_counterexample_m3`, `erratum2_counterexample`, `erratum3_counterexample`) accompanying `## Formalization Notes`. |
