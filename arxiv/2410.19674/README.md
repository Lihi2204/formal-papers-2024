# Some Results on Local Distance Antimagic Chromatic Number of Graphs (`arXiv:2410.19674`)

Lean 4 (`v4.36.0`) formalization of Maurice Genevieva Almeida and Tarkeshwar Singh, *"Some
Results on Local Distance Antimagic Chromatic Number of Graphs"* (`arXiv:2410.19674`, submitted
2024-10-25, compiled source `work1.tex`).

## Verification Scope

- **Axioms**: Every theorem, repair, and refutation is verified under **standard Lean axioms**
  (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.
- **Coverage**: All formalizable mathematical definitions, cited background theorems,
  constructions, and sound main results in `work1.tex` (Sections 2–3) are formally proved in
  `Papers/arxiv_2410_19674/`. Two join statements in Section 3.2 (Theorem 3.2 `\label{jointhm1}`
  and Corollary 3.3 `\label{joincor}`) do not hold as stated on non-regular graphs and are
  formally refuted under all standing and local hypotheses in `ErrataCounterexamples.lean`; two
  downstream non-regular inequalities whose proofs rely directly on Theorem 3.2
  (Corollary 3.5 `\label{joinwithempty2}` and Theorem 3.29 `\label{lexijointhm}`) are omitted
  in unrestricted non-regular form and replaced by regular, reversed-labeling, and order-`2`
  bounds (`Join.lean`, `CompleteAndJoinLex.lean`), while all other Section 3.2 and Section 3.3
  corollaries are proved directly and unconditionally. Where other literal statements omit
  regularity, parity, or threshold hypotheses or carry an algebraic slip (see `## Formalization Notes`), both
  sharp amended theorems and explicit counterexamples are proved. The open problems in
  Section 4 (`\section{Conclusion}`, `work1.tex:828-841`) are prose-only conclusion remarks.

## Refuted Key Results

- **Theorem 3.2 (work1.tex:149)**: `\label{jointhm1}` (`arXiv:2410.19674`), refuted by
  `Papers.arxiv_2410_19674.jointhm1_refuted` under all standing and local hypotheses
  (including both the stated `2nm` bound and the algebraically corrected `1nm` bound; joint
  non-vacuity verified by `Papers.arxiv_2410_19674.join_refuted_hypotheses_nonvacuous`,
  witnessed by `G = H = joinCEGraph = K_{1,2} ⊔ K_{2,2}`). See `## Formalization Notes` (§1); the regular
  counterpart `Papers.arxiv_2410_19674.jointhm1_of_isRegular` is proved in `Join.lean`.
- **Corollary 3.3 (work1.tex:181)**: `\label{joincor}` (`arXiv:2410.19674`), refuted by
  `Papers.arxiv_2410_19674.joincor_refuted` under all standing and local hypotheses
  (including `Δ_H ≤ n` and `2 Δ_H < n`). See `## Formalization Notes` (§1); the regular counterpart
  `Papers.arxiv_2410_19674.joincor_of_isRegular` is proved in `Join.lean`.

Downstream results not formalized (depend on refuted Theorem 3.2 `\label{jointhm1}`):
Corollary 3.5 (work1.tex:188, unrestricted non-regular statement; see
`## Formalization Notes` §1; regular and reversed-labeling bounds are proved in
`Papers.arxiv_2410_19674.joinwithempty2_of_isRegular` and
`Papers.arxiv_2410_19674.joinwithempty2_of_reversed_ineq`) and Theorem 3.29
(work1.tex:782, unrestricted non-regular statement; see `## Formalization Notes` §6;
regular, reversed-labeling, and order-`2` bounds are proved in
`Papers.arxiv_2410_19674.lexijointhm_of_isRegular`,
`Papers.arxiv_2410_19674.lexijointhm_of_reversed_ineq`, and
`Papers.arxiv_2410_19674.lexijointhm_of_card_eq_two`).

## Formalization Notes

All items below refer to the compiled LaTeX source
`work1.tex` (`arXiv:2410.19674`, submitted 2024-10-25). Every
counterexample and discrepancy witness is formally proved in
`Papers/arxiv_2410_19674/ErrataCounterexamples.lean` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), alongside the sharp amended theorems in
`Papers/arxiv_2410_19674/{Join,MatricesAndBipartiteLex,PathLex,RegularAndCycleLex,CompleteAndJoinLex}.lean`.

---

### 1. Join Upper Bound (`\label{jointhm1}`; `work1.tex:149-192`)

- **Algebraic coefficient in Eq. `(0)` (`work1.tex:152, 174-175, 189`)**: Subtracting
  `\label{equation1}` from `\label{equation2}` gives
  $$\frac{m(m+1)}{2} + nm - \frac{n(n+1)}{2} = nm + \frac{(m-n)(m+n+1)}{2},$$
  with coefficient $1 \cdot nm$ rather than $2nm$. The $2nm$ coefficient also carries over into
  `\label{joinwithempty2}` (`work1.tex:189`) and `\label{lexijoineq}` (`work1.tex:785`).
- **Non-regularity of $H$ (`work1.tex:157-163`)**: Under the proof's labeling $h(v_i) = f(v_i)$
  and $h(x_j) = g(x_j) + n$, vertices $x_j \in V(H)$ receive weights
  $w_{G+H}(x_j) = w_H(x_j) + \frac{n(n+1)}{2} + n \deg_H(x_j)$. When $H$ is not regular, two
  vertices in $H$ with equal $w_H$-weight and different degrees split into distinct weights in
  $G + H$, so $h$ can induce strictly more than $\chi_{ld}(G) + \chi_{ld}(H)$ weights even when
  the corrected $1nm$ inequality holds.
- **Literal refutations of `\label{jointhm1}` (`work1.tex:149-154`) and `\label{joincor}`
  (`work1.tex:181-183`)**: The unrestricted non-regular statements of `\label{jointhm1}` and
  `\label{joincor}` are false under all standing hypotheses (finite, simple, no isolated
  vertices, local distance antimagic) and all local hypotheses (`n \le m`, exact `\delta_G`,
  exact `\Delta_H`, `\Delta_H \le n`, `2\Delta_H < n`, and both the `2nm` and `1nm` forms of
  Eq. `(0)`). Taking $G = H = \mathrm{joinCEGraph} = K_{1,2} \sqcup K_{2,2}$ on $n = m = 7$
  vertices ($\delta_G = 1$, $\Delta_H = 2$, no isolated vertices, $\chi_{ld}(G) = \chi_{ld}(H) = 2$
  via $(6,1,7,3,5,2,4)$), both $G + H$ is local distance antimagic and every 4-coloring of
  $G + H$ forces the vertex-label sums of both copies to be even (`2(a_0 + a_1 + a_2)`),
  contradicting $\sum_{k=1}^{14} k = 105$; thus $\chi_{ld}(G + H) = 5 > 4 = \chi_{ld}(G) + \chi_{ld}(H)$.
- **Hypothesis $\Delta_H \le n$ in `\label{joincor}` (`work1.tex:181-183`)**: Even when $H$ is
  $r$-regular, $r \le n$ does not imply the corrected $1nm$ Eq. `(0)` bound (for instance
  $n = m = 4, r = 3$ and $n = m = 5, r = 3, \delta_G = 1$ fail Eq. `(0)`). For $G = C_4$
  ($n = 4, \delta_G = 2$) and $H = K_4$ ($m = 4, \Delta_H = 3 \le 4$), the $2nm$ Eq. `(0)` holds
  while the $1nm$ bound fails, and the proof's labeling $h = \mathrm{Sum.elim}\ f\ (g + 4)$
  built from $f = (1,3,2,4)$ and $g = (1,2,3,4)$ assigns equal weight $29$ to the adjacent
  vertices `inl 1` and `inr 2`. By contrast, $2r < n \vee r = 0$ always suffices to imply the
  corrected $1nm$ Eq. `(0)` inequality for all $n \le m$ and $\delta_G \ge 0$.
- **Dependence of `\label{joinwithempty2}` (`work1.tex:188-190`) on refuted `\label{jointhm1}`**:
  In `work1.tex:188-190`, `\label{joinwithempty2}` is stated without an independent proof as a
  corollary of `\label{jointhm1}` (taking $\overline{K_m}$ of order $m < n$ with $\delta = 0$
  joined with $G$ of order $n$). Because `\label{jointhm1}` is refuted (`jointhm1_refuted`),
  the forward proof labeling `Sum.elim f (g + m)` splits non-regular vertices of unequal degree,
  and the reversed labeling `Sum.elim f (n + ·)` can collide with $S_G - S_K$, the unrestricted
  non-regular statement of `\label{joinwithempty2}` is omitted. Instead, `Join.lean` proves both
  the regular counterpart (`joinwithempty2_of_isRegular`) and a non-regular reversed-labeling
  bound (`joinwithempty2_of_reversed_ineq`).
- **Same proof collision in `\label{joinwithempty2}` (`work1.tex:188-190`)**: For $G = K_4$
  ($n = 4, \Delta = 3$) and $m = 3 < 4$, the stated $2nm$ inequality holds ($18 < 28$) while
  the corrected $1nm$ bound fails ($18 \not< 16$), and the join labeling
  $\mathrm{Sum.elim}\ (1,2,3)\ (g + 3)$ collides at weight $22$ across the edge `inl 0 ~ inr 2`.
- **Minor prose and proof-citation notes (`work1.tex:192, 204, 213`)**:
  - `work1.tex:192` describes `\label{jointhm1}` as a "necessary condition" where "sufficient
    condition" is meant.
  - `work1.tex:204` and `work1.tex:213` invoke `\label{joinwithempty2}` and `\label{joincor}`
    on the non-regular graphs $F_n$ and $B_{n,n}$; both exact identities
    $\chi_{ld}(F_n + \overline{K_m}) = 2n + 2$ and $\chi_{ld}(F_n + B_{n,n}) = 2n + 5$ hold
    unconditionally for all $n, m \ge 1$ and are proved directly in `Join.lean`.
- **Formal witnesses (`ErrataCounterexamples.lean`)**:
  - `Papers.arxiv_2410_19674.joinCEGraph_chi_ld`,
    `Papers.arxiv_2410_19674.five_le_joinCEGraph_join_self`,
    `Papers.arxiv_2410_19674.joinCEGraph_join_self_chi_ld`
  - `Papers.arxiv_2410_19674.join_refuted_hypotheses_nonvacuous`
  - `Papers.arxiv_2410_19674.jointhm1_refuted`
  - `Papers.arxiv_2410_19674.joincor_refuted`
  - `Papers.arxiv_2410_19674.join_eq0_algebraic_discrepancy`
  - `Papers.arxiv_2410_19674.join_proof_labeling_collision_of_C4_K4`
  - `Papers.arxiv_2410_19674.joinwithempty2_proof_labeling_collision`
  - `Papers.arxiv_2410_19674.join_proof_nonregular_weight_split` (`G = K_2`, `H = P_5`, showing
    the $1nm$ inequality holds while $h$ splits $3$ weights on $P_5$ into $5$ weights)
- **Regular and reversed-labeling bounds (`Join.lean`)**:
  `Papers.arxiv_2410_19674.jointhm1_of_isRegular` (assuming $r$-regular $H$ and the corrected
  $1nm$ bound), `Papers.arxiv_2410_19674.joincor_of_isRegular` (assuming $r$-regular $H$ with
  $2r < n \vee r = 0$), `Papers.arxiv_2410_19674.joinwithempty2_of_isRegular` (assuming
  $r$-regular $G$ and the corrected $1nm$ bound), and
  `Papers.arxiv_2410_19674.joinwithempty2_of_reversed_ineq` (for general non-regular $G$ under
  the reversed-labeling weight-separation inequality).

---

### 2. Lexicographic-Product Upper Bound (`Eq. \ref{G[O_n] eq 1}`; `work1.tex:222-238`)

- **Note**: The stated hypothesis checks only that the transformed weights
  $\frac{n(n+1)}{2}\deg(v) + (w_f(v) - \deg(v))n^2$ are distinct on adjacent vertices of $G$.
  Because $\deg(v)$ enters this expression directly, vertices with equal weight under $f$ and
  unequal degrees split into distinct weights in $G[\overline{K_n}]$. Consequently,
  $\chi_{ld}(G[\overline{K_n}])$ can strictly exceed $\chi_{ld}(G)$ even when all hypotheses of
  `work1.tex:222-228` are satisfied.
- **Literal counterexample (`Papers.arxiv_2410_19674.eq1_counterexample`,
  `Papers.arxiv_2410_19674.four_le_eq1CEGraph_lexProd_bot`)**: Take $n = 2$ and the
  connected 7-vertex graph $G = \mathrm{eq1CEGraph}$ with edges
  $\{0,1\}, \{0,3\}, \{0,4\}, \{1,2\}, \{1,3\}, \{1,4\}, \{2,5\}, \{2,6\}$ (no isolated
  vertices). The optimal labeling $f = (2, 5, 7, 1, 6, 3, 4)$ induces $\chi_{ld}(G) = 3$
  distinct weights $\{7, 12, 16\}$ and satisfies Eq. `(1)` on every adjacent pair of $G$, yet a
  parity obstruction on total fiber sums ($\sum_{k=1}^{14} k = 105$ is odd) forces
  $4 \le \chi_{ld}(G[\overline{K_2}])$.
- **Adjusted formulations (`MatricesAndBipartiteLex.lean`)**:
  `Papers.arxiv_2410_19674.lexProd_bot_le_of_eq_degree` (requiring equal-weight vertices to
  have equal degree) and `Papers.arxiv_2410_19674.lexProd_bot_le_of_isRegular` (for
  $r$-regular $G$).

---

### 3. Path Lower Bound at $m = 3$ (`work1.tex:396-398`)

- **Note**: `work1.tex:396-398` states $\chi_{ld}(P_m[\overline{K_n}]) \ge 3$ for
  $n > 1$ and $m \ge 3$. However, $P_3 \cong K_{1,2}$ is a star graph, so
  $\chi_{ld}(P_3[\overline{K_n}]) = 2 < 3$ for every $n \ge 2$.
- **Literal counterexamples (`ErrataCounterexamples.lean`)**:
  `Papers.arxiv_2410_19674.path_three_lexProd_bot_eq_two` and
  `Papers.arxiv_2410_19674.path_three_lexProd_bot_counterexample`.
- **Adjusted formulation (`PathLex.lean`)**:
  `Papers.arxiv_2410_19674.three_le_localDistanceAntimagicChromaticNumber_pathGraph_lexProd_bot`
  for $m \ge 4$ and $n \ge 1$.

---

### 4. Index Typo in `\label{pathcomposition2}` Case 1 (`work1.tex:467`)

- **Note**: In the $m \equiv 1 \pmod 4$ labeling ($m = 4k + 1$), `work1.tex:467` writes
  $b_{i,(j+2)/2}$ for $j \equiv 2 \pmod 4$ instead of $b_{i,(j+2)/4}$, which matches the
  column dimension $k = (m-1)/4$ specified at `work1.tex:461`.
- **Resolution**: Formalized with the intended column index in
  `Papers.arxiv_2410_19674.pathcomposition2` (`PathLex.lean`).

---

### 5. Cycles Divisible by 3 and Odd-$n$ Regular 3-Colorable Graphs (`work1.tex:559-602, 730`)

- **Even-$n$ cycle corollary `\label{cyclewithemptyeven}` (`work1.tex:559-561`)**: Stated for
  even $n$ and $m \equiv 0 \pmod 3$ without requiring $m$ odd. When $m \ge 6$ is even and
  divisible by $3$ (e.g. $m = 6, n = 2$), $C_m$ is bipartite and
  $\chi_{ld}(C_m[\overline{K_n}]) = 2 \neq 3$ (`Papers.arxiv_2410_19674.cyclewithemptyeven_counterexample`).
- **Odd-$n$ regular 3-colorable theorem (`work1.tex:563-595`)**: Stated for all odd $n$ without
  requiring $n \ge 3$ (the proof relies on odd-by-odd column-magic rectangles, which exist for
  odd row count $n \ge 3$ and fail at $n = 1$ for columns $\ge 2$). At $n = 1$, $G = C_9$
  satisfies every stated hypothesis ($2$-regular, $\chi(C_9) = 3$, three odd color classes of
  size $3$, each vertex having $1$ neighbor in each other class), yet
  $\chi_{ld}(C_9[\overline{K_1}]) = \chi_{ld}(C_9) = 5 \neq 3$
  (`Papers.arxiv_2410_19674.regular_threeColorable_odd_n_one_counterexample`).
- **Odd-$n$ cycle corollary `\label{cyclewithemptyodd}` (`work1.tex:600-602`)**: Fails both for
  even $m \ge 6$ with $3 \mid m$ (e.g. $m = 6, n = 3$, giving $\chi_{ld} = 2$) and for odd
  $m \equiv 0 \pmod 3$ at $n = 1$ (e.g. $m = 9, n = 1$, giving $\chi_{ld} = 5$), both proved in
  `Papers.arxiv_2410_19674.cyclewithemptyodd_counterexample`.
- **Adjusted formulations (`RegularAndCycleLex.lean`)**:
  - `Papers.arxiv_2410_19674.cyclewithemptyeven` (odd $m \ge 3$, $3 \mid m$, even $n \ge 2$).
  - `Papers.arxiv_2410_19674.regular_threeColorable_lexProd_bot_odd` (odd $n \ge 3$).
  - `Papers.arxiv_2410_19674.cyclewithemptyodd` (odd $m \ge 3$, $3 \mid m$, odd $n \ge 3$).
- **Weight-display typo (`work1.tex:730`)**: In Case 2.3.1 of the general odd-cycle theorem, the
  displayed weight writes $n^2(\frac{3m+1}{2})$ instead of $n^2(\frac{3m+1}{4})$ (from the
  offset $\frac{n(3m+1)}{4}$ at `work1.tex:720`). The theorem statement (`work1.tex:604-606`,
  for odd $m \ge 5$ and $n \ge 3$) is unaffected and is proved in
  `Papers.arxiv_2410_19674.cycle_odd_lexProd_bot_eq_three`; note also that the preview
  sentence at `work1.tex:603` informally says "any integer $n$" while the theorem statement at
  `work1.tex:605` states $n \ge 3$.

---

### 6. Lexicographic Join with $K_1$ (`\label{lexijointhm}`; `work1.tex:782-791`)

- **Discrepancy and dependence on refuted `\label{jointhm1}`**: `\label{lexijoineq}`
  (`work1.tex:785`) inherits the $2nm$ coefficient error ($2mn^2$ instead of $mn^2$) from
  `\label{equation0}`, and the proof at `work1.tex:789` relies solely on applying the refuted
  `\label{jointhm1}` (`jointhm1_refuted`) to $G[\overline{K_n}] + \overline{K_n}$, where
  $G[\overline{K_n}]$ need not be regular. Because that proof fails for non-regular $G$ (and the
  reversed labeling can collide with $S_G - S_K$ on general graphs), the unrestricted non-regular
  statement of `\label{lexijointhm}` is omitted from the formalization.
- **Formalized counterparts (`CompleteAndJoinLex.lean`)**:
  - `Papers.arxiv_2410_19674.lexijointhm_of_isRegular` establishes the bound for $r$-regular
    nonempty graphs $G$ and $n \ge 1$ under the corrected $1mn^2$ inequality.
  - `Papers.arxiv_2410_19674.lexijointhm_of_reversed_ineq` establishes the bound for general
    non-regular $G$ under degree bounds $\delta \le \deg(v) \le \Delta$ and either
    reversed-labeling weight-separation inequality.
  - `Papers.arxiv_2410_19674.lexijointhm_of_card_eq_two` establishes the bound unconditionally
    for all graphs $G$ of order $2$ and $n \ge 2$.
  Every downstream Section 3.3 corollary—regular bipartite $G + K_1$ (`lexijoinK1`), wheels
  $W_m[\overline{K_n}]$ (`wheel_lexProd_bot_eq_three`), friendship graphs $F_m[\overline{K_n}]$
  (`friendship_lexProd_bot_eq_three`), and fan graphs $T_m[\overline{K_n}]$
  (`localDistanceAntimagicChromaticNumber_fanGraph_lexProd_bot_le_five`)—holds unconditionally as
  stated and is proved directly without relying on the omitted general claim.

## Source & Attribution

- **Title**: *Some Results on Local Distance Antimagic Chromatic Number of Graphs*
- **Author(s)**: Maurice Genevieva Almeida, Tarkeshwar Singh
- **Copyright**: Copyright © 2024 Maurice Genevieva Almeida, Tarkeshwar Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.19674 (`arXiv:2410.19674`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Shared Reusable Foundations (`PaperLib/`)

- `PaperLib/Combinatorics/SimpleGraph/LocalDistanceAntimagic.lean`: universe-polymorphic API
  for `SimpleGraph.localDistanceWeightSet`, `SimpleGraph.IsLocalDistanceAntimagicLabeling`,
  `SimpleGraph.IsLocalDistanceAntimagic`, `SimpleGraph.localDistanceAntimagicChromaticNumber`,
  symmetric-difference separation, join/lexicographic-product neighbor-sum identities, and
  foundational bounds for trees (`nalliahleaf`), complete multipartite graphs, complete graphs,
  friendship graphs, bistar graphs, $P_3$, and $K_n^c$.
- `PaperLib/Combinatorics/BlockDesign/MagicRectangle.lean`: `Matrix.IsColumnMagicRectangle`,
  `Matrix.IsMagicRectangle`, parity obstructions, and an explicit odd-by-odd construction
  (`Matrix.exists_isColumnMagicRectangle_of_odd`) for all odd $n \ge 3$ and odd $m \ge 1$.

## Paper Module Map (`Papers/arxiv_2410_19674/`)

Umbrella entry point: `Papers/arxiv_2410_19674.lean` (`Papers.arxiv_2410_19674`).

| Module | `work1.tex` scope | Key public declarations (`Papers.arxiv_2410_19674.*`) |
|:--- |:--- |:--- |
| `KnownAndSec31.lean` | Sec. 2 (`L62-64`, `L100-121`) & Sec. 3.1 (`L128-140`) | `nalliahleaf`, `multipartite`, `complete`, `friendship`, `bistar_thm`, `sec31_problem`, `sec31_solution1`, `sec31_solution2` |
| `KnownCyclesPaths.lean` | Sec. 2 (`L58-60`, `L68-99`, `L105-107`) | `handaprop`, `theorem_cycle`, `theorem_path`, `theorem_wheel` |
| `Join.lean` | Sec. 3.2 (`L149-216`) | `jointhm1_of_isRegular`, `joincor_of_isRegular`, `joinwithempty1`, `joinwithempty2_of_isRegular`, `joinwithempty2_of_reversed_ineq`, `friendship_join_empty`, `friendship_join_bistar` |
| `MatricesAndBipartiteLex.lean` | Sec. 3.3 (`L222-394`) | `matrixA`, `matrixB`, `matrixC`, `lexProd_bot_le_of_eq_degree`, `lexProd_bot_le_of_isRegular`, `bipartitelexi1`, `cycleemptycomposition1`, `complete_bipartite_eq_lex`, `nonreglemma1`, `nonreglemma2`, `nonregcomplete`, `nonregbipartite`, `tree_lex_bot_eq_two_iff_star` |
| `PathLex.lean` | Sec. 3.3 (`L396-525`) | `three_le_localDistanceAntimagicChromaticNumber_pathGraph_lexProd_bot`, `pathcomposition1`, `pathcomposition2`, `pathGraph_lexProd_bot_labeling_weights` |
| `RegularAndCycleLex.lean` | Sec. 3.3 (`L529-762`) | `regular_threeColorable_lexProd_bot_even`, `regular_threeColorable_lexProd_bot_odd`, `completeTripartite_eq_lex_even`, `completeTripartite_eq_lex_odd`, `cyclewithemptyeven`, `cyclewithemptyodd`, `cycle_odd_lexProd_bot_eq_three` |
| `CompleteAndJoinLex.lean` | Sec. 3.3 (`L765-827`) | `fanGraph`, `top_lexProd_le_mul_of_isRegular`, `top_lexProd_bot_eq`, `lexijointhm_of_isRegular`, `lexijointhm_of_reversed_ineq`, `lexijointhm_of_card_eq_two`, `lexijoinK1`, `wheel_lexProd_bot_eq_three`, `friendship_lexProd_bot_eq_three`, `join_K1_lexProd_bot_ge_four`, `four_le_localDistanceAntimagicChromaticNumber_fanGraph_lexProd_bot`, `localDistanceAntimagicChromaticNumber_fanGraph_lexProd_bot_le_five` |
| `ErrataCounterexamples.lean` | Literal refutations, counterexamples & proof witnesses | `joinCEGraph`, `joinCEGraph_chi_ld`, `five_le_joinCEGraph_join_self`, `joinCEGraph_join_self_chi_ld`, `join_refuted_hypotheses_nonvacuous`, `jointhm1_refuted`, `joincor_refuted`, `eq1CEGraph`, `eq1_counterexample`, `path_three_lexProd_bot_eq_two`, `path_three_lexProd_bot_counterexample`, `cyclewithemptyeven_counterexample`, `regular_threeColorable_odd_n_one_counterexample`, `cyclewithemptyodd_counterexample`, `join_eq0_algebraic_discrepancy`, `join_proof_labeling_collision_of_C4_K4`, `joinwithempty2_proof_labeling_collision`, `join_proof_nonregular_weight_split` |

## Verification

```bash
lake build \
  PaperLib.Combinatorics.BlockDesign.MagicRectangle \
  PaperLib.Combinatorics.SimpleGraph.LocalDistanceAntimagic
lake exe runLinter --no-build \
  Papers.arxiv_2410_19674.KnownAndSec31 \
  Papers.arxiv_2410_19674.KnownCyclesPaths \
  Papers.arxiv_2410_19674.Join \
  Papers.arxiv_2410_19674.MatricesAndBipartiteLex \
  Papers.arxiv_2410_19674.PathLex \
  Papers.arxiv_2410_19674.RegularAndCycleLex \
  Papers.arxiv_2410_19674.CompleteAndJoinLex \
  Papers.arxiv_2410_19674.ErrataCounterexamples \
  PaperLib.Combinatorics.BlockDesign.MagicRectangle \
  PaperLib.Combinatorics.SimpleGraph.LocalDistanceAntimagic
lake exe axioms --module 'Papers.arxiv_2410_19674'
```
