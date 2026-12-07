# Matroid Variant of the Matiyasevich Formula and Its Application (`arXiv:2404.09347`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of E. Yu. Lerner, *Matroid variant of Matiyasevich formula and its application* (`arXiv:2404.09347`, `main.tex`). All statements and proofs are verified with zero `sorry`s and zero additional axioms.

## Formalization Notes

All items below refer to the compiled LaTeX source `main.tex` (`arXiv:2404.09347`). Each discrepancy is witnessed by a compiling Lean counterexample on canonical carriers and repaired in the corresponding formal theorem.

1. **Section 1.2, line 94 (iterated restriction order)**:
   - *Printed statement*: For $B \subseteq A \subseteq E$, the paper writes $(M \mid B) \mid A = M \mid A$.
   - *Discrepancy & repair*: Restricting first to the smaller subset $B$ produces a matroid on ground set $B$, so subsequent restriction to $A$ yields $(M \mid B) \mid A = M \mid B \neq M \mid A$ whenever $B \subsetneq A$. On the uniform matroid $U_{2,2}$ with $B = \{0\} \subsetneq \{0, 1\} = A$, this fails (`Papers.arxiv_2404_09347.not_forall_restrict_restrict_superset` in `MatroidMain.lean`). The intended associative restriction law $(M \mid A) \mid B = M \mid B$ is proved in `Papers.arxiv_2404_09347.restrict_restrict_of_subset`.

2. **Section 2.1, line 199 (sign factor in the inverse graphic Matiyasevich formula)**:
   - *Printed statement*: Specializing formula `\label{one}` to $M = M_G$ is printed as
     $$F_G(q)\,\zeta_q(-1)^{|E|} = \sum_{A \subseteq E} (q - 1)^{|E| - |A|} \frac{P_{H(A)}(q)}{q^{|V(A)|}} \zeta_q(1)^{|A|}.$$
   - *Discrepancy & repair*: Formula `\label{one}` carries $(-1)^{|E| - |A|}$ rather than $(q - 1)^{|E| - |A|}$. On $G = K_3$ at $q = 3$, the left-hand side equals $-1/4$ while the printed right-hand side evaluates to $107/4$ (`Papers.arxiv_2404_09347.completeGraph_three_inverse_matiyasevich_ne_printed` in `CompleteGraphFlows.lean`). The amended identity with $(-1)^{|E| - |A|}$ is proved in `Papers.arxiv_2404_09347.inverse_matiyasevich_flow_eq_finsum_chromatic` (`GraphicMatiyasevich.lean`).

3. **Section 2.1, line 227 and equation `\label{f1}` on line 244 (Faà di Bruno coefficient normalization)**:
   - *Printed statement*: The Faà di Bruno coefficient of a partition $\lambda \vdash n$ is written $f(\lambda) = \lambda! \times |\lambda|!$ (omitting the numerator $n!$) and used in Lemma 1 (`\label{flambda}`, line 235) and Theorem 3 (`\label{f1}`, line 244).
   - *Discrepancy & repair*: As in G. E. Andrews, *The Theory of Partitions*, Theorem 13.2 (cited on line 231), the number of partitions of an $n$-element set into blocks of sizes given by $\lambda$ is $f(\lambda) = n! / (\lambda! \cdot |\lambda|!)$. At $n = 3$ and $\lambda = (3)$, there is $1$ one-block set partition whereas $\lambda! \times |\lambda|! = 6$ (`Papers.arxiv_2404_09347.exists_partition_card_finpartition_ne_printedFaaCoeff` in `GraphicFoundations.lean`), and substituting $\lambda! \times |\lambda|!$ into `\label{f1}` for $K_3$ at $x = 2$ gives $2$ instead of $F_{K_3}(2) = 1$ (`Papers.arxiv_2404_09347.completeGraph_three_flowPoly_ne_printedFaaCoeff` in `CompleteGraphFlows.lean`). Both Lemma 1 and Theorem 3 are proved with `faaDiBrunoCoeff` in `card_finpartition_with_shape` and `completeGraph_flowPoly_mul_X_pow` / `completeGraph_flowPoly_eval`.

4. **Section 2.1, Corollary 2 (`\label{concl2}`, line 259, final binomial index)**:
   - *Printed statement*: The $n - 2$ major powers of $F_{K_n}(x)$ are written ending with $(-1)^{n - 3} \binom{N}{n - 2} x^{N' - n + 3}$, where $N = n(n - 1)/2$ and $N' = (n - 1)(n - 2)/2$.
   - *Discrepancy & repair*: The $n - 2$ leading terms correspond to $j = 0, 1, \ldots, n - 3$, so the $j = n - 3$ term has binomial coefficient $\binom{N}{n - 3}$ rather than $\binom{N}{n - 2}$. On $K_5$ ($n = 5$, $N = 10$, $N' = 6$), the coefficient of $x^4$ is $45 = \binom{10}{2}$ (matching line 277 of the paper) rather than $\binom{10}{3} = 120$ (`Papers.arxiv_2404_09347.completeGraph_five_flowPoly_coeff_four_ne_choose_three` in `CompleteGraphFlows.lean`). The amended formula for all $0 \le j < n - 2$ is proved in `Papers.arxiv_2404_09347.completeGraph_flowPoly_major_coeff`.

5. **Section 2.2, line 317 (contraction of $PG(n - 1, q)$ by a flat requires simplification)**:
   - *Printed statement*: For a rank-$k$ flat $A$ of $PG(n - 1, q)$ with $k < n$, the text states that $PG(n - 1, q) / A$ is isomorphic to $PG(n - k - 1, q)$.
   - *Discrepancy & repair*: When $1 \le k < n$, $PG(n - 1, q) / A$ has $\frac{q^n - q^k}{q - 1} = q^k \frac{q^{n - k} - 1}{q - 1}$ elements partitioned into parallel classes of size $q^k$, whereas $PG(n - k - 1, q)$ is simple of size $\frac{q^{n - k} - 1}{q - 1}$. On the Fano matroid $F_7 = PG(2, 2)$ contracted by a singleton flat ($n = 3, k = 1$), $F_7 / \{p\}$ has $6$ elements while $PG(1, 2)$ has $3$ (`Papers.arxiv_2404_09347.not_isIso_projGeomMatroid_fano_contract_singleton` in `ProjectiveGeometry.lean`). The simplification $(PG(n - 1, q) / A).\mathrm{simplification}$ is isomorphic to $PG(n - k - 1, q)$ (`Papers.arxiv_2404_09347.projGeomMatroid_contract_simplification_isIso`), and the characteristic polynomial identity $\chi_{PG(n - 1, q) / A}(x) = \chi_{PG(n - k - 1, q)}(x)$ holds directly (`Papers.arxiv_2404_09347.projGeomMatroid_contract_charPoly_of_isFlat`).

6. **Section 2.2, Corollary 3 (`\label{concl5}`, line 335, final binomial index)**:
   - *Printed statement*: With $N = \frac{q^n - 1}{q - 1}$, $N' = N - n$, and $k = q^{n - 1} - 1$, the $k$ major powers of $\chi_{PG(n - 1, q)^*}(x)$ are written ending with $(-1)^{k - 1} \binom{N}{k} x^{N' - k + 1}$.
   - *Discrepancy & repair*: The $k$ leading terms correspond to indices $j = 0, 1, \ldots, k - 1$, so the $j = k - 1$ term has binomial coefficient $\binom{N}{k - 1}$ rather than $\binom{N}{k}$. On the Fano matroid $F_7 = PG(2, 2)$ ($N = 7$, $N' = 4$, $k = 3$), the coefficient of $x^2$ is $21 = \binom{7}{2}$ (matching line 341 of the paper) rather than $\binom{7}{3} = 35$ (`Papers.arxiv_2404_09347.fano_dual_charPoly_coeff_two_ne_choose_three` in `ProjectiveGeometry.lean`). The amended formula for all $0 \le j < q^{n - 1} - 1$ is proved in `Papers.arxiv_2404_09347.projGeomMatroid_dual_charPoly_major_coeff`.

7. **Section 3.1, line 357 (nullity exponent in the Tutte polynomial)**:
   - *Printed statement*: The Tutte polynomial is written $T_M(x, y) = \sum_{A \subseteq E} (x - 1)^{r(E) - r(A)} (y - 1)^{|E| - r(A)}$.
   - *Discrepancy & repair*: The second exponent is the nullity $|A| - r(A)$ rather than $|E| - r(A)$. On $U_{1, 1}$, the printed formula gives $(x - 1)(y - 1) + 1$ instead of $T_{U_{1, 1}}(x, y) = x$ (`Papers.arxiv_2404_09347.not_forall_tuttePoly_eq_ground_sub_rk` in `TutteConvolution.lean`). The standard subset-sum expansion with $(y - 1)^{|A| - r(A)}$ is proved in `Papers.arxiv_2404_09347.tuttePoly_eq_finsum_powerset`.

8. **Section 3.1, lines 378 & 382 (`\label{chi_Mcolink}` base case for colinks and loop exclusion in $T_M$ deletion–contraction)**:
   - *Printed statements*: On line 378, when $E$ consists of $i$ links and $j$ colinks ($i + j = n$), $\chi_M(z)$ is written $z^n$ if $j = n$ and $0$ otherwise. On line 382, any $e \in E$ different from a colink is stated to satisfy $T_M(x, y) = T_{M \setminus e}(x, y) + T_{M / e}(x, y)$.
   - *Discrepancies & repairs*:
     - When $E$ consists entirely of $j = n$ colinks, $\chi_M(z) = (z - 1)^n$ rather than $z^n$ for $n \ge 1$; on $U_{1, 1}$, $\chi_{U_{1, 1}}(z) = z - 1 \neq z$ (`Papers.arxiv_2404_09347.not_forall_charPoly_all_coloops_eq_X_pow` in `TutteConvolution.lean`), repaired in `Papers.arxiv_2404_09347.charPoly_of_forall_isLoop_or_isColoop`.
     - The Tutte-polynomial deletion–contraction identity $T_M(x, y) = T_{M \setminus e}(x, y) + T_{M / e}(x, y)$ requires $e$ to be neither a colink nor a link (when $e$ is a link, $T_M(x, y) = y \, T_{M \setminus e}(x, y)$); on $U_{0, 1}$ at $(x, y) = (0, 0)$, $T_{U_{0, 1}}(0, 0) = 0$ whereas $T_{U_{0, 1} \setminus e}(0, 0) + T_{U_{0, 1} / e}(0, 0) = 1 + 1 = 2$ (`Papers.arxiv_2404_09347.not_forall_tuttePoly_eq_add_of_not_isColoop` in `TutteConvolution.lean`). By contrast, the characteristic-polynomial recurrence `\label{chi_Mrec}` on line 388 holds for every non-colink including links (`Papers.arxiv_2404_09347.charPoly_eq_sub_of_not_isColoop`).

9. **Section 3.3, line 467 (`\label{TPG}`, prefactor in Mphako's Tutte polynomial formula for $PG(n - 1, q)$)**:
   - *Printed statement*: Equation `\label{TPG}` writes
     $$T_{PG(n-1, q)}(u, v) = \frac{1}{(u - 1)^n} \sum_{k=0}^n \binom{n}{k}_q v^{\frac{q^k - 1}{q - 1}} \prod_{i=0}^{n - k - 1} ((u - 1)(v - 1) - q^i).$$
   - *Discrepancy & repair*: Because the $k = n$ summand contributes $v^{\frac{q^n - 1}{q - 1}}$ with coefficient $1$ in $T_{PG(n - 1, q)}(u, v)$, the prefactor is $\frac{1}{(v - 1)^n}$ rather than $\frac{1}{(u - 1)^n}$. On $PG(1, 2)$ at $(u, v) = (3, 2)$, $T_{PG(1, 2)}(3, 2) = 14$ whereas the printed formula with $\frac{1}{(u - 1)^2}$ evaluates to $\frac{7}{2}$ (`Papers.arxiv_2404_09347.projGeomMatroid_tuttePoly_ne_printed_u_denom` in `ProjectiveGeometry.lean`). The amended formula with $(v - 1)^n$ is proved in `Papers.arxiv_2404_09347.sub_one_pow_mul_projGeomMatroid_tuttePoly` and `Papers.arxiv_2404_09347.aeval_projGeomMatroid_tuttePoly`.

## Source & Attribution

- **Title**: *Matroid variant of Matiyasevich formula and its application*
- **Author(s)**: E. Yu. Lerner
- **Copyright**: Copyright © 2024 E. Yu. Lerner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.09347 (`arXiv:2404.09347v2`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The formalization covers all definitions, theorems, propositions, lemmas, corollaries, remarks, and worked examples in `arXiv:2404.09347`:

1. **Matroid Matiyasevich Identities & Uniform Matroids (Sections 1.2 & 2.2)**:
   - Elementary $\zeta$-function $\zeta_q(z) = 1 / (1 - q^{-z})$ over $\mathbb{C}$ and arbitrary fields (`zetaC`, `zetaZ`) with its two functional equations.
   - Whitney's dual rank formula, contraction onto a subset $M.A \equiv M / (E \setminus A)$, minor duality $(M.A)^* = M^* \mid A$ and $(M \mid A)^* = M^*.A$, characteristic polynomial subset expansion, and loop vanishing.
   - **Theorem 1** (`charPoly_dual_mul_zetaZ_neg_one`, `charPoly_dual_div_pow_mul_zetaZ_one`, `charPoly_div_pow_mul_zetaZ_one`, and complex variants) expressing $\chi_{M^*}(q)$ as a linear combination of $\chi_{M \mid A}(q)$ and $\chi_{M / A}(q)$, together with **Corollary 1** (`charPoly_dual_mul_X_pow`, `charPoly_dual_eval_eq_finsum_contract`).
   - Uniform matroid duality $U_{m,n}^* = U_{n-m,n}$, restriction/contraction minor isomorphisms, and closed-form characteristic polynomial $\chi_{U_{m,n}}(x)$.
2. **Graphic Matiyasevich Formula, Factor-Graph Expansion & Complete-Graph Flows (Section 2.1)**:
   - Multigraph chromatic and flow polynomials (`graphChromaticPoly`, `graphFlowPoly`), graphic and bond matroid bridges, Tutte's cographic flow-counting theorem (`eval_graphFlowPoly_card`, `eval_graphFlowPoly_zmod`), and edge-induced subgraphs $H(A)$.
   - Graphic Matiyasevich formula (`matiyasevich_chromatic_eq_finsum_flow`) and its Möbius inverse (`inverse_matiyasevich_flow_eq_finsum_chromatic`).
   - Bijection between connected vertex partitions of a multigraph $G$ and flats of its cycle matroid (`internalEdges_bijOn_isFlat`), yielding **Theorem 2** (`graphFlowPoly_mul_X_pow_eq_finsum_connectedPartition`, `graphFlowPoly_eval_eq_finsum_connectedPartition`).
   - **Lemma 1** (`card_finpartition_with_shape`) counting set partitions of prescribed block-size partition $\lambda$ via the Faà di Bruno coefficient $f(\lambda)$, **Theorem 3** (`completeGraph_flowPoly_mul_X_pow`, `completeGraph_flowPoly_eval`) expressing $F_{K_n}(x)$ as a sum over integer partitions $\lambda \vdash n$, **Corollary 2** (`completeGraph_flowPoly_major_coeff`, `completeGraph_flowPoly_natDegree`) establishing the leading $n - 2$ alternating binomial coefficients of $F_{K_n}$, and the worked example $F_{K_5}(X)$ (`completeGraph_five_flowPoly`).
3. **Finite Projective Geometries $PG(n - 1, q)$ (Sections 2.2, 3.3 & 3.4)**:
   - Order isomorphism between the flat lattice of `Matroid.projGeomMatroid K V` and `Submodule K V` (`projGeomMatroidFlatOrderIso`), Gaussian $q$-binomial enumeration of rank-$k$ flats (`ncard_isFlat_rk_projGeomMatroid`), and $\chi_{PG(n - 1, q)}(x) = \prod_{i=0}^{n-1} (x - q^i)$.
   - Loop vanishing for non-flat contractions and simplification isomorphism `(PG(n - 1, q) ／ A).simplification ≃ PG(n - k - 1, q)` for rank-$k$ flats (`projGeomMatroid_contract_simplification_isIso`).
   - **Theorem 4** (`projGeomMatroid_dual_charPoly_mul_X_pow`, `projGeomMatroid_dual_charPoly_eval`), **Corollary 3** (`projGeomMatroid_dual_charPoly_major_coeff`) showing the leading $q^{n - 1} - 1$ alternating binomial coefficients of $\chi_{PG(n - 1, q)^*}$, the worked dual Fano polynomial $\chi_{F_7^*}(X) = X^4 - 7X^3 + 21X^2 - 28X + 13$ (`fano_dual_charPoly`), Mphako's Tutte polynomial formula (`aeval_projGeomMatroid_tuttePoly`), and hyperplane-complement cocircuits of size $q^{n - 1}$ (`projGeomMatroid_isCocircuit_ncard`).
4. **Tutte Polynomial Convolutions, Dichromatic EGF & Broken Circuits (Section 3)**:
   - Tutte polynomial subset-sum expansion, duality $T_{M^*}(x, y) = T_M(y, x)$, characteristic polynomial specializations, critical hyperbola $(x - 1)(y - 1) = 1$, link/colink base cases, and deletion-contraction recurrences.
   - Kook–Reiner–Stanton convolution (**Proposition 1**, `tuttePoly_eq_finsum_convolution`), uniform matroid slice identity (**Remark 1**, `unif_tuttePoly_eq_add_slices`), Whitney rank generating function $R_M(u, v)$, Kung's four-parameter convolution-multiplication identity (`aeval_whitneyRankPoly_kung`), and the direct specialization proof of Theorem 1 (`charPoly_dual_mul_zetaZ_neg_one_via_kung`, `charPoly_dual_div_pow_mul_zetaZ_one_via_kung`).
   - Tutte's dichromatic polynomial $Q_G(u, v) = u^{c(G)} R_{M_G}(u, v)$, complete-graph partition sum $Q_{K_n}(u, v)$, Tutte's exponential generating function (`tutte_dichromatic_egf`), flow exponential generating function (`completeGraph_flowPoly_egf`), and **Corollary 4** (`completeGraph_flowPoly_eval_eq_iteratedDeriv`) expressing $F_{K_n}(x)$ via the $n$-th real derivative at $z = 0$.
   - Maximum-element broken circuits and Rota's broken-circuit formula (**Proposition 2**, `charPoly_coeff_eq_ncard_indep_isMaxNBC`), together with the thick-cocycle Pascal-triangle theorem (`charPoly_dual_coeff_eq_choose_of_cocircuit_card_ge`) explaining the binomial leading coefficients of $F_{K_n}$, $\chi_{U_{m, n}}$, and $\chi_{PG(n - 1, q)^*}$.

## Module Structure

| Module | Paper Section(s) | Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2404_09347.lean`](Papers/arxiv_2404_09347/) | All | Top-level entry point exporting all seven modules |
| [`MatroidMain.lean`](Papers/arxiv_2404_09347/MatroidMain.lean) | §1.2, §2.2 | Elementary $\zeta$-function, minor duality, Theorem 1, Corollary 1, uniform matroids $U_{m,n}$ |
| [`GraphicFoundations.lean`](Papers/arxiv_2404_09347/GraphicFoundations.lean) | §2.1 | Multigraph chromatic/flow polynomials, cographic flow counting, $H(A)$, Lemma 1 |
| [`GraphicMatiyasevich.lean`](Papers/arxiv_2404_09347/GraphicMatiyasevich.lean) | §2.1 | Graphic Matiyasevich & inverse formulas, flat/partition bijection, Theorem 2 |
| [`CompleteGraphFlows.lean`](Papers/arxiv_2404_09347/CompleteGraphFlows.lean) | §2.1, §3.4 | Theorem 3 ($F_{K_n}$ partition sum), $K_n$ cocircuits, Corollary 2, $F_{K_5}$ |
| [`ProjectiveGeometry.lean`](Papers/arxiv_2404_09347/ProjectiveGeometry.lean) | §2.2, §3.3, §3.4 | $PG(n - 1, q)$ flats, contractions, Theorem 4, Corollary 3, $\chi_{F_7^*}$, Mphako's $T_{PG}$ |
| [`TutteConvolution.lean`](Papers/arxiv_2404_09347/TutteConvolution.lean) | §3.1, §3.2, §3.4 | Tutte polynomial, Proposition 1, Remark 1, Kung's identity, Proposition 2 (Rota NBC) |
| [`DichromaticGenerating.lean`](Papers/arxiv_2404_09347/DichromaticGenerating.lean) | §3.2, §3.3 | Kung specialization proof of Theorem 1, $Q_G$, Tutte's EGF, Corollary 4 |

See `## Formalization Notes` for statement discrepancies identified during formalization and their verified repairs.
