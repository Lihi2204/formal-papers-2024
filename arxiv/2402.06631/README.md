# Formalization of `arXiv:2402.06631v1` — *Zabreiko's Lemma with Bicomplex and hyperbolic scalars and its applications*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Akshay S. Rane and Mandar Thatte, *Zabreiko's Lemma with Bicomplex and hyperbolic scalars and its applications* ([arXiv:2402.06631v1](https://arxiv.org/abs/2402.06631))
- **Root module**: `Papers/arxiv_2402_06631.lean` (`Papers.arxiv_2402_06631`)
- **Supporting foundations**:
  - `PaperLib/Analysis/SplitComplex/Order.lean` (`SplitComplex` idempotent order, Dedekind completeness, hyperbolic modulus, and series)
  - `PaperLib/Analysis/Normed/Bicomplex/Modulus.lean` (`Bicomplex.peircePlus`/`peirceMinus`, `coeHyperbolic`, `hmod`)
  - `PaperLib/Analysis/Normed/Bicomplex/Seminorm.lean` (`IsHyperbolicSeminorm`, `HyperbolicSeminorm`, `HyperbolicNormedModule`, hyperbolic balls, completeness)
  - `PaperLib/Analysis/Normed/Bicomplex/Module.lean` (`IdempotentFactor`, `TwistedDirectSum`, `splittingCLE`, `IsDBoundedLinearMap`, `BoundedBicomplexLinearMap`)
- **Axioms**: Formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry` or custom axioms.
- **Scope**: Complete formalization of all definitions, lemmas, and theorems in the compiled LaTeX body (`main.tex`, lines 1–421, ending at `\end{document}` on line 421). Uncompiled text located after `\end{document}` (lines 425–609) is outside the compiled preprint and is excluded.

## Formalization Notes

See `## Formalization Notes` for compiled-source statement discrepancies, machine-checked counterexamples, and exact repairs.

This document records mathematical statement and proof discrepancies observed in the compiled text of Akshay S. Rane and Mandar Thatte, *Zabreiko's Lemma with Bicomplex and hyperbolic scalars and its applications* (`arXiv:2402.06631v1`, `main.tex` lines 1–421, ending at `\end{document}` on line 421). Uncompiled text located after `\end{document}` (lines 425–609) is outside the compiled article and is excluded.

1. **Idempotent sum identity printed as zero (Section 1, line 170 of `arXiv:2402.06631v1`)**:
   - **Source statement**: Line 170 writes $e_1^2 = e_1$, $e_2^2 = e_2$, $e_1 + e_2 = 0$, $e_1 e_2 = 0$.
   - **Note**: With $e_1 = \frac{1 + k}{2}$ and $e_2 = \frac{1 - k}{2}$ defined on line 169, the sum is the multiplicative identity $e_1 + e_2 = 1 \neq 0$, not $0$. The paper immediately uses $e_1 + e_2 = 1$ implicitly in the decomposition $Z = e_1 z_1 + e_2 z_2$ on line 172.
   - **Counterexample**: `Papers.arxiv_2402_06631.erratum_ePlus_add_eMinus_ne_zero` in `Papers/arxiv_2402_06631/Zabreiko.lean` proves `(SplitComplex.ePlus : SplitComplex ℝ) + SplitComplex.eMinus ≠ 0 ∧ (Bicomplex.ePlus : Bicomplex ℝ) + Bicomplex.eMinus ≠ 0`.
   - **Formalization**: Replace $e_1 + e_2 = 0$ with $e_1 + e_2 = 1$ (`Papers.arxiv_2402_06631.bicomplex_idempotent_props`).

2. **Strict `<` in the triangle inequality for hyperbolic norms and seminorms (Section 1, line 188 and Section 2, line 195 of `arXiv:2402.06631v1`)**:
   - **Source statement**: Condition (c) of the definition of a hyperbolic norm (line 188) requires $\|x + y\|_{\mathbb{D}} < \|x\|_{\mathbb{D}} + \|y\|_{\mathbb{D}}$ for all $x, y \in X$, and condition (c) of the definition of a hyperbolic seminorm (line 195) similarly requires $p_{\mathbb{D}}(x + y) < p_{\mathbb{D}}(x) + p_{\mathbb{D}}(y)$ for all $x, y \in X$.
   - **Note**: Even on the canonical bicomplex module $X = \mathbb{BC}$ itself, equality holds whenever $x$ and $y$ are positively aligned (for example $x = y = 1$, or $x = y = 0$), so no hyperbolic norm or seminorm satisfies strict `<`.
   - **Counterexample**: `Papers.arxiv_2402_06631.erratum_hnorm_strict_triangle_fails` in `Papers/arxiv_2402_06631/Zabreiko.lean` proves `¬ (hnorm ((1 : Bicomplex ℝ) + 1) < hnorm (1 : Bicomplex ℝ) + hnorm (1 : Bicomplex ℝ))`.
   - **Formalization**: Use non-strict hyperbolic subadditivity $\|x + y\|_{\mathbb{D}} \le \|x\|_{\mathbb{D}} + \|y\|_{\mathbb{D}}$ and $p_{\mathbb{D}}(x + y) \le p_{\mathbb{D}}(x) + p_{\mathbb{D}}(y)$ (`HyperbolicNormedModule.hnorm_add_le`, `IsHyperbolicSeminorm`).

3. **Inversion of zero-divisor hyperbolic norms and non-total order negation (Section 3, line 235 in the proof of Lemma 3.1 and line 267 in the proof of Theorem 3.3; Section 4, line 345 in the proof of Lemma 4.5 of `arXiv:2402.06631v1`)**:
   - **Source statement**: In proving the forward direction of Lemma 3.1 (line 235), negating $\exists \alpha \in \mathbb{D}^+,\, \forall x \in X,\, p_{\mathbb{D}}(x) \le \alpha \|x\|_{\mathbb{D}}$ is written as $p_{\mathbb{D}}(x_n) > \alpha \|x_n\|_{\mathbb{D}}$ followed by forming $x_n / (n \|x_n\|_{\mathbb{D}})$. In proving Theorem 3.3 (line 267), the proof assumes $\delta > 0$ and forms $y = x / \delta$ with $1 / |\delta|_k = 1 / \delta$, and in proving Lemma 4.5 (line 345), the proof forms $\frac{\delta y}{\|y\|_{\mathbb{D}}}$ for $y \neq 0$.
   - **Note**: First, the partial order $\le$ on $\mathbb{D}$ is not total, so the negation of $p_{\mathbb{D}}(x) \le \alpha \|x\|_{\mathbb{D}}$ is $p_{\mathbb{D}}(x) \not\le \alpha \|x\|_{\mathbb{D}}$ (an inequality failure in at least one idempotent coordinate) rather than strict dominance $p_{\mathbb{D}}(x) \succ \alpha \|x\|_{\mathbb{D}}$. Second, a nonzero element $x \in X$ can have a nonzero zero-divisor norm $\|x\|_{\mathbb{D}} \in \mathbb{R}_{\ge 0} e_1 \cup \mathbb{R}_{\ge 0} e_2$, which is not invertible in $\mathbb{D}$ (for instance $x = e_1 \in \mathbb{BC}$), and hyperbolic scaling parameters $\delta \in \mathbb{D}^+$ can likewise lie on a null line.
   - **Counterexample**: `Papers.arxiv_2402_06631.erratum_zero_divisor_norm_not_unit` in `Papers/arxiv_2402_06631/Zabreiko.lean` proves `(Bicomplex.ePlus : Bicomplex ℝ) ≠ 0 ∧ ¬ IsUnit (hnorm (Bicomplex.ePlus : Bicomplex ℝ)) ∧ ¬ ((SplitComplex.ePlus : SplitComplex ℝ) ≤ SplitComplex.eMinus) ∧ ¬ ((SplitComplex.eMinus : SplitComplex ℝ) ≤ SplitComplex.ePlus)`.
   - **Formalization**: Formalize Lemma 3.1 (`Papers.arxiv_2402_06631.hyperbolicSeminorm_continuous_iff_exists_bound`, proved via `HyperbolicSeminorm.continuous_iff_exists_bound`) directly from continuity at $0$ using the componentwise pseudoinverse `SplitComplex.pseudoInv`, and state/prove Theorem 3.3 (`Papers.arxiv_2402_06631.hyperbolicClosedBall_subset_closure_sublevel`) and Lemma 4.5 (`Papers.arxiv_2402_06631.isOpenMap_iff_exists_bound`) for all $\delta \in \mathbb{D}^+$ and all $y \in Y$ using `SplitComplex.pseudoInv` without requiring invertibility.

4. **Half-open ball notation $B[0, \delta r)$ in Theorem 3.3 (Section 3, line 252 of `arXiv:2402.06631v1`)**:
   - **Source statement**: Line 252 states $B[0, \delta r) \subset \overline{V_{\delta \alpha}}$, whereas the proof (lines 255–272) assumes $\|x\|_{\mathbb{D}} \le \delta r$ and Zabreiko's Lemma (line 288) applies the inclusion to the closed ball $B[0, \epsilon_0 r]$.
   - **Note**: $B[0, \delta r)$ is a mixed closed/open delimiter; furthermore, if interpreted as the open ball $B_{\mathbb{D}}(0, \delta r)$, the open ball is strictly smaller than the closed ball proved in the argument, and at $\delta = 0$ the closed ball $B_{\mathbb{D}}[0, 0]$ contains $0$ whereas $B_{\mathbb{D}}(0, 0) = \emptyset$.
   - **Counterexample**: `Papers.arxiv_2402_06631.erratum_open_ball_zero_empty` in `Papers/arxiv_2402_06631/Zabreiko.lean` proves `(0 : Bicomplex ℝ) ∈ hyperbolicClosedBall (0 : Bicomplex ℝ) 0 ∧ hyperbolicOpenBall (0 : Bicomplex ℝ) 0 = ∅`.
   - **Formalization**: Formalize the sharp closed-ball conclusion $B_{\mathbb{D}}[0, \delta r] \subseteq \overline{V_{\delta \alpha}}$ in `Papers.arxiv_2402_06631.hyperbolicClosedBall_subset_closure_sublevel` and also derive the open-ball inclusion $B_{\mathbb{D}}(0, \delta r) \subseteq \overline{V_{\delta \alpha}}$ as `Papers.arxiv_2402_06631.hyperbolicOpenBall_subset_closure_sublevel`.

5. **Strict `<` in the Open Mapping preimage bound (Section 4, line 363 in the proof of Theorem 4.6 of `arXiv:2402.06631v1`)**:
   - **Source statement**: At the conclusion of the proof of Theorem 4.6 (line 363), from $q(y) \le \alpha \|y\|_{\mathbb{D}}$ where $q(y) = \inf \{\|x\|_{\mathbb{D}} \mid T x = y\}$, the text concludes that for all $y \in Y$ there exists $x \in X$ with $T x = y$ and $\|x\|_{\mathbb{D}} < \alpha \|y\|_{\mathbb{D}}$.
   - **Note**: Even for the identity map $T = \mathrm{id}_{\mathbb{BC}} : \mathbb{BC} \to \mathbb{BC}$, at $y = 0$ every $x$ with $T x = 0$ has $\|x\|_{\mathbb{D}} = 0$, whereas $\alpha \|0\|_{\mathbb{D}} = 0$ and $0 < 0$ is impossible. More generally, strict inequality fails whenever $\|y\|_{\mathbb{D}}$ has a vanishing idempotent coordinate (for example $y = e_1$) or when $q(y) = \alpha \|y\|_{\mathbb{D}}$ is attained.
   - **Counterexample**: `Papers.arxiv_2402_06631.erratum_open_mapping_strict_lt_fails` in `Papers/arxiv_2402_06631/Applications.lean` proves `∀ α : SplitComplex ℝ, ¬ (∀ y : Bicomplex ℝ, ∃ x : Bicomplex ℝ, LinearMap.id (R := Bicomplex ℝ) x = y ∧ hnorm x < α * hnorm y)`.
   - **Formalization**: Relax the bound to the non-strict estimate $\|x\|_{\mathbb{D}} \le (\alpha + 1) \|y\|_{\mathbb{D}}$ (which matches Lemma 4.5, `Papers.arxiv_2402_06631.isOpenMap_iff_exists_bound`, and accounts for zero idempotent coordinates of $\|y\|_{\mathbb{D}}$ via $e_1$/$e_2$ projection), completing the proof of `Papers.arxiv_2402_06631.open_mapping_theorem`.

## Source & Attribution

- **Title**: *Zabreiko's Lemma with Bicomplex and hyperbolic scalars and its applications*
- **Author(s)**: Akshay S. Rane, Mandar Thatte
- **Source**: [https://arxiv.org/abs/2402.06631](https://arxiv.org/abs/2402.06631) (version formalized: [`arXiv:2402.06631v1`](https://arxiv.org/abs/2402.06631v1), 2024-01-16)
- **Copyright**: Copyright © 2024 Akshay S. Rane and Mandar Thatte (retained by the original authors under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2402_06631.lean` and `Papers/arxiv_2402_06631/**/*.lean`) and accompanying [Formalization Notes](#formalization-notes) files are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, theorems, and proofs were translated and formalized in Lean 4 (with statement discrepancies documented in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Overview

1. **Hyperbolic and bicomplex scalar foundations (`PaperLib.Analysis.SplitComplex.Order`, `PaperLib.Analysis.Normed.Bicomplex.*`)**:
   - Real split-complex (hyperbolic) algebra `SplitComplex ℝ` ($\mathbb{D} = \mathbb{R}[\omega]/(\omega^2 - 1)$) with idempotent coordinates `SplitComplex.idempPlus` / `idempMinus`, scoped partial order and lattice operations (`SplitComplexOrder`), strict componentwise dominance `≺`, hyperbolic modulus `SplitComplex.habs`, componentwise Dedekind suprema/infima (`SplitComplex.hSup`, `SplitComplex.hInf`), dyadic geometric summation (`SplitComplex.hasSum_dyadic`), and zero-divisor-safe idempotent pseudoinverse (`SplitComplex.pseudoInv`).
   - Real bicomplex algebra `Bicomplex ℝ` ($\mathbb{BC} = \mathbb{C}[j]/(j^2 + 1)$) with $\mathbb{C}$-Peirce coordinates `Bicomplex.peircePlus` / `peirceMinus`, isometric hyperbolic embedding `Bicomplex.coeHyperbolic`, multiplicative $\mathbb{D}^+$-valued modulus `Bicomplex.hmod`, and commutative $C^*$-algebra completeness.
   - Hyperbolic seminorms `HyperbolicSeminorm`, hyperbolic normed $\mathbb{BC}$-modules `HyperbolicNormedModule`, hyperbolic balls, idempotent splitting `IdempotentFactor` / `TwistedDirectSum`, and $\mathbb{D}$-bounded operators `BoundedBicomplexLinearMap`.
2. **Baire Category and Zabreiko's Lemma (`Papers/arxiv_2402_06631/Zabreiko.lean`)**:
   - Proves the Baire Category Theorem for complete hyperbolic normed $\mathbb{BC}$-modules ($\mathrm{F}$-$\mathbb{BC}$ modules), continuity characterization via $\alpha \in \mathbb{D}^+$ (`hyperbolicSeminorm_continuous_iff_exists_bound`), countable subadditivity of continuous hyperbolic seminorms (`hyperbolicSeminorm_countable_subadditive_of_continuous`), closed/open hyperbolic ball centering and $\mathbb{D}^+$-scaling (`hyperbolicClosedBall_subset_closure_sublevel`), and Zabreiko's Lemma (`zabreiko_lemma`, `zabreiko_lemma_exists_bound`).
3. **Fundamental Theorems of Functional Analysis (`Papers/arxiv_2402_06631/Applications.lean`)**:
   - Derives the Closed Graph Theorem (`closed_graph_theorem`), the Uniform Boundedness Principles for continuous hyperbolic seminorms (`uniform_boundedness_seminorms`) and continuous $\mathbb{BC}$-linear operators (`uniform_boundedness_operators`), the open-mapping preimage characterization (`isOpenMap_iff_exists_bound`), and the Open Mapping Theorem (`open_mapping_theorem`) via the quotient hyperbolic seminorm `quotientHyperbolicSeminorm` directly from `zabreiko_lemma`.
4. **Sharpness and Infinite-Dimensional Witnesses (`Papers/arxiv_2402_06631/Witnesses.lean`)**:
   - Proves completeness sharpness (`exists_incomplete_discontinuous_countably_subadditive`) on finitely supported sequences inside $\ell^1(\mathbb{N}, \mathbb{C}) \oplus_{e_+, e_-} \ell^2(\mathbb{N}, \mathbb{C})$.
   - Verifies joint non-vacuity of all main hypotheses and conclusions on the infinite-dimensional $\mathrm{F}$-$\mathbb{BC}$ module `TwistedLp1Lp2` via the surjective unilateral left shift `twistedLeftShift` and the infinite coordinate-evaluation family `twistedCoordMap` (`joint_witness_twistedLp1Lp2`).

## Paper-to-Lean Correspondence

| Compiled Source (`main.tex` `arXiv:2402.06631v1`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Section 1, ll. 162–189 ($\mathbb{BC}$, $\mathbb{D}$, $e_1, e_2$, $\lvert\cdot\rvert_k$, $\Vert\cdot\Vert_{\mathbb{D}}$) | `Papers.arxiv_2402_06631.bicomplex_units`, `bicomplex_idempotent_props`, `bicomplex_idempotent_decomp`, `hyperbolic_habs_eq_self_of_nonneg`, `hyperbolic_strictPos_inv` | `Zabreiko.lean` |
| Section 2, ll. 192–217 (hyperbolic seminorm, $\mathbb{D}$-boundedness, $p(x) = \Vert T x\Vert_{\mathbb{D}}$, absolute summability) | `HyperbolicSeminorm`, `IsDBoundedLinearMap`, `Papers.arxiv_2402_06631.hyperbolicSeminorm_compLinearMap`, `hyperbolicNormedModule_completeSpace_iff`, `summable_of_summable_hnorm` | `Bicomplex.Seminorm`, `Bicomplex.Module`, `Zabreiko.lean` |
| Theorem 2.1, ll. 220–225 (Baire Category Theorem) | `Papers.arxiv_2402_06631.baire_category_theorem` | `Zabreiko.lean` |
| Lemma 3.1, ll. 228–236 (continuity $\iff$ $\alpha$-bound) | `Papers.arxiv_2402_06631.hyperbolicSeminorm_continuous_iff_exists_bound` | `Zabreiko.lean` |
| Lemma 3.2, ll. 239–245 (countable subadditivity of continuous seminorms) | `Papers.arxiv_2402_06631.hyperbolicSeminorm_countable_subadditive_of_continuous`, `hyperbolicSeminorm_countable_subadditive_of_tendsto_sum` | `Zabreiko.lean` |
| Theorem 3.3, ll. 247–273 (closed-ball centering & scaling) | `Papers.arxiv_2402_06631.hyperbolicClosedBall_subset_closure_sublevel`, `hyperbolicOpenBall_subset_closure_sublevel`, `hyperbolicClosedBall_real_subset_closure_sublevel` | `Zabreiko.lean` |
| Theorem 3.4, ll. 274–309 (Zabreiko's Lemma) | `Papers.arxiv_2402_06631.zabreiko_lemma`, `Papers.arxiv_2402_06631.zabreiko_lemma_exists_bound` | `Zabreiko.lean` |
| Definition 4.1, ll. 312–314 (closed $\mathbb{BC}$-linear operator) | `Papers.arxiv_2402_06631.IsClosedBicomplexLinearMap`, `isClosedBicomplexLinearMap_iff_sequential` | `Applications.lean` |
| Theorem 4.2, ll. 315–321 (Closed Graph Theorem) | `Papers.arxiv_2402_06631.closed_graph_theorem`, `continuous_of_isClosedBicomplexLinearMap`, `isDBoundedLinearMap_of_isClosedBicomplexLinearMap` | `Applications.lean` |
| Theorem 4.3, ll. 324–329 (UBP for hyperbolic seminorms) | `Papers.arxiv_2402_06631.uniform_boundedness_seminorms` | `Applications.lean` |
| Theorem 4.4, ll. 330–336 (UBP for operators) | `Papers.arxiv_2402_06631.uniform_boundedness_operators` | `Applications.lean` |
| Lemma 4.5, ll. 339–352 (open map preimage bound) | `Papers.arxiv_2402_06631.isOpenMap_iff_exists_bound` | `Applications.lean` |
| Theorem 4.6, ll. 354–364 (Open Mapping Theorem) | `Papers.arxiv_2402_06631.quotientHyperbolicSeminorm`, `Papers.arxiv_2402_06631.open_mapping_theorem` | `Applications.lean` |
