# Strong Zero-Divisor Graph of p.q.-Baer $*$-Rings (`arXiv:2408.05949`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, theorems, propositions, lemmas, corollaries, and examples
of `arXiv:2408.05949`, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) and zero external axiomatic assumptions.

## Formalization Notes

The notes below record statement and example discrepancies encountered while formalizing
Anil Khairnar, Nana Kumbhar, and B. N. Waphare, *"Strong zero-divisor graph of p.q.-Baer
$*$-rings"*, `arXiv:2408.05949` (`main.tex`, submitted 2024-08-12).
Every item below refers to compiled TeX before `\end{document}` and is accompanied by a compiling
Lean 4 counterexample on canonical carriers satisfying the paper's standing assumptions alongside
the sharp amended theorem.

---

### 1. Section 2, Theorem 2.8 (`main.tex`, lines 157–162)

- **Compiled statement**: For a $*$-ring $R$ (with standing assumption $V(\Gamma_s^*(R)) \neq
  \emptyset$, line 82), if $\Gamma_s^*(R)$ splits into two subgraphs $X$ and $Y$ via $a$ such that
  $X \setminus \{a\}$ is a complete subgraph, then $V(X) \cup \{0\}$ is an ideal of $R$.
- **Note**: In the proof (`main.tex`, line 161), after choosing $b \in V(X) \setminus \{a\}$
  adjacent to $a$, completeness of the simple graph $X \setminus \{a\}$ yields $b R x^* = \{0\}$
  for all $x \in V(X) \setminus \{a, b\}$, and $a \sim b$ yields $b R a^* = \{0\}$, but simple
  graph completeness does not give self-orthogonality $b R b^* = \{0\}$ at $x = b$.
- **Counterexample**: Let $R = \mathbb{Z}_2 \times \mathbb{Z}_3$ with the identity involution. Then
  $V(\Gamma_s^*(R)) = \{(1, 0), (0, 1), (0, 2)\} \neq \emptyset$, and $\Gamma_s^*(R)$ is the path
  $(0, 1) - (1, 0) - (0, 2)$, which splits via cut vertex $a = (1, 0)$ into $V(X) = \{(1, 0),
  (0, 1)\}$ and $V(Y) = \{(1, 0), (0, 2)\}$. Here $X \setminus \{a\} = \{(0, 1)\}$ (and indeed $X$
  itself) is complete, yet $V(X) \cup \{0\} = \{(0, 0), (1, 0), (0, 1)\}$ is not closed under
  addition ($(0, 1) + (0, 1) = (0, 2) \notin V(X) \cup \{0\}$) or multiplication ($(0, 2)(0, 1) =
  (0, 2) \notin V(X) \cup \{0\}$). Formalized as
  `Papers.arxiv_2408_05949.counterexample_thm2_8_not_twoSidedIdeal` in
  `Papers/arxiv-2408.05949/CutVertices.lean`.
- **Formalized statement**: Adding the self-orthogonality condition that $X \setminus \{a\}$ contains
  a neighbor $b$ of $a$ satisfying $b R b^* = \{0\}$ yields $V(X) \cup \{0\} = \{z \in R \mid
  b R z^* = \{0\}\}$, which is a two-sided ideal of $R$. Formalized as
  `Papers.arxiv_2408_05949.twoSidedIdeal_verts_union_zero_of_isGraphSplit` (with a joint
  non-vacuity witness having $|V(X)| = 3$ on $\mathbb{Z}_2[x, y]/(x^2, y^2)$ in
  `Papers.arxiv_2408_05949.exists_witness_twoSidedIdeal_verts_union_zero_of_isGraphSplit`).

---

### 2. Section 2, Example 2.12 (`main.tex`, lines 216–218)

- **Compiled statement**: In $R = \mathbb{Z}_6$ with the identity involution, $r_R(4R) = \{0, 3\}$
  is properly maximal (`Definition 2.10`, line 205: for all $b \in R \setminus \{0, a\}$,
  $r_R(aR) \not\subseteq r_R(bR)$), while $4$ is not a cut vertex of $\Gamma_s^*(R)$.
- **Note**: Taking $b = 2 \in \mathbb{Z}_6 \setminus \{0, 4\}$ gives
  $r_{\mathbb{Z}_6}(2\mathbb{Z}_6) = \{0, 3\} = r_{\mathbb{Z}_6}(4\mathbb{Z}_6)$, so
  $r_{\mathbb{Z}_6}(4\mathbb{Z}_6)$ is not properly maximal (`not_isProperlyMaximalAnnihilator_four_zmod_six`).
- **Amended converse counterexamples**: The intended non-implication (the converse of Proposition
  2.11 fails) holds on $R = \mathbb{Z}_4$ at $a = 2$ and on the Baer $*$-ring
  $R = \mathbb{Z}_2 \times \mathbb{Z}_2$ at $a = (1, 0)$, where $r_R(aR)$ is properly maximal while
  $a$ is not a cut vertex of $\Gamma_s^*(R)$. Formalized as
  `Papers.arxiv_2408_05949.converse_prop2_11_counterexample_zmod_four` and
  `Papers.arxiv_2408_05949.converse_prop2_11_counterexample_zmod_two_prod` in
  `Papers/arxiv-2408.05949/CutVertices.lean`.

---

### 3. Section 3, Example 3.5 (`main.tex`, lines 264–273)

- **Compiled statement**: $R = M_2(\mathbb{Z}_6)$ with the identity mapping as an involution is a
  p.q.-Baer $*$-ring with $CP(R) = \{0, 1, 3I_2, 4I_2\}$ and $\Gamma_s^*(R) \cong K_{80, 15}$.
- **Note**: Because $M_2(\mathbb{Z}_6)$ is non-commutative ($E_{12} E_{21} \neq E_{21} E_{12}$),
  the identity map does not reverse multiplication and therefore is not a $*$-ring involution on
  $M_2(\mathbb{Z}_6)$ (`Papers.arxiv_2408_05949.not_starRing_id_matrix_fin_two_zmod_six`).
- **Amended example**: Equipping $M_2(\mathbb{Z}_6)$ with the matrix transpose involution (as in
  Examples 2.2 and 2.3 of the same paper) makes $M_2(\mathbb{Z}_6)$ a p.q.-Baer $*$-ring satisfying
  every stated conclusion: $CP(R) = \{0, 1, 3I_2, 4I_2\}$, $e = 3I_2$ is an atom of $L(CP(R))$,
  $\Gamma_s^*(R) \cong K_{80, 15}$, and $e$ is not a cut vertex of $\Gamma_s^*(R)$. Formalized in
  `Papers.arxiv_2408_05949.centralProjections_matrix_fin_two_zmod_six`,
  `Papers.arxiv_2408_05949.isAtom_ex3_5_e`,
  `Papers.arxiv_2408_05949.strongZeroDivisorGraphMatrixFinTwoZModSixIso`, and
  `Papers.arxiv_2408_05949.not_isCutVertex_ex3_5_e` in
  `Papers/arxiv-2408.05949/PQBaerCutVertices.lean`.

---

### 4. Section 3, Theorem 3.6 (`main.tex`, lines 292–297) and Corollary 3.7 (`main.tex`, lines 301–306)

- **Compiled statements**: For a p.q.-Baer $*$-ring $R$ (under standing assumptions
  $V(\Gamma_s^*(R)) \neq \emptyset$ and $|CP(R)| \ge 4$, line 223), $\Gamma_s^*(R)$ contains a cut
  vertex if and only if it contains a pendant vertex (Theorem 3.6), and if and only if there
  exists $a \in R$ with $|r_R(a)| = 2$ (Corollary 3.7).
- **Note**: The forward implications hold unconditionally for every p.q.-Baer $*$-ring
  (`exists_isPendantVertex_of_exists_isCutVertex` and
  `exists_card_rightAnnihilator_eq_two_of_exists_isCutVertex`). For the reverse implications, the
  2-vertex boundary ring $R = \mathbb{Z}_2 \times \mathbb{Z}_2$ with the identity involution is a
  p.q.-Baer $*$-ring with $|CP(R)| = 4$ and $V(\Gamma_s^*(R)) = \{(1, 0), (0, 1)\} \neq \emptyset$.
  Its graph $\Gamma_s^*(R) \cong K_2$ has two pendant vertices of degree $1$ and satisfies
  $|r_R((1, 0))| = |\{(0, 0), (0, 1)\}| = 2$, yet removing either vertex from $K_2$ leaves $K_1$
  (still one connected component), so $\Gamma_s^*(R)$ has no cut vertex. Formalized as
  `Papers.arxiv_2408_05949.counterexample_thm3_6_zmod_two_prod` and
  `Papers.arxiv_2408_05949.counterexample_cor3_7_zmod_two_prod` in
  `Papers/arxiv-2408.05949/PQBaerCutVertices.lean`.
- **Amended statements**: Excluding the 2-vertex $K_2$ case via $|V(\Gamma_s^*(R))| \ge 3$
  (`3 ≤ ENat.card (strongZeroDivisorSet R)`), both biconditionals hold in full generality for
  arbitrary (finite or infinite, commutative or non-commutative) p.q.-Baer $*$-rings. Formalized as
  `Papers.arxiv_2408_05949.exists_isCutVertex_iff_exists_isPendantVertex` and
  `Papers.arxiv_2408_05949.exists_isCutVertex_iff_exists_card_rightAnnihilator_eq_two`.

---

### 5. Section 4, Lemma 4.1(1) (`main.tex`, lines 318–321)

- **Compiled statement**: For a simple graph $G$, $G^c$ is connected if and only if
  $\mathrm{diam}(G) \ge 3$.
- **Note**: Sufficiency ($\mathrm{ediam}(G) \ge 3 \implies G^c$ connected) holds for every
  simple graph (`Papers.arxiv_2408_05949.compl_connected_of_three_le_ediam`), and this is the
  direction used in the proof of Theorem 4.7 (line 452). Necessity fails for general
  simple graphs: for the 5-cycle $G = C_5$, $G^c \cong C_5$ is connected while
  $\mathrm{diam}(C_5) = 2 < 3$ (`Papers.arxiv_2408_05949.counterexample_lem4_1_cycleGraph_five`
  in `Papers/arxiv-2408.05949/ComplementConnected.lean`).
- **Amended statements**: In addition to unconditional sufficiency for general simple graphs and
  the exact non-join criterion `Papers.arxiv_2408_05949.compl_connected_iff_not_join`, the full
  biconditional $\Gamma_s^*(R)^c\text{ connected} \leftrightarrow \mathrm{ediam}(\Gamma_s^*(R))
  \ge 3$ holds for the strong zero-divisor graph of every p.q.-Baer $*$-ring $R$
  (`Papers.arxiv_2408_05949.compl_strongZeroDivisorGraph_connected_iff_ediam`).

---

### 6. Section 4, Lemma 4.4 (`main.tex`, lines 417–422)

- **Compiled statement**: For a p.q.-Baer $*$-ring $R$ and $a, b \in V(\Gamma_s^*(R))$,
  $d(a, b) = n$ if and only if $d(C(a), C(b)) = n$.
- **Note**: When $a \neq b$ share the same central cover $C(a) = C(b)$, one has
  $d(C(a), C(b)) = 0$ whereas $a$ and $b$ are distinct non-adjacent vertices at distance $2$ via
  $1 - C(a)$. Specifically, in $R = \mathbb{Z}_6$ with the identity involution ($|CP(R)| = 4$,
  $V(\Gamma_s^*(R)) = \{2, 3, 4\}$), $a = 2$ and $b = 4$ satisfy $C(2) = C(4) = 4$, giving
  $d(2, 4) = 2 \neq 0 = d(C(2), C(4))$. Formalized as
  `Papers.arxiv_2408_05949.counterexample_lem4_4_zmod_six` in
  `Papers/arxiv-2408.05949/ComplementConnected.lean`.
- **Formalized statement**: Whenever $C(a) \neq C(b)$ (or $a = b$), the distances coincide:
  $d(a, b) = d(C(a), C(b))$ (`Papers.arxiv_2408_05949.edist_eq_edist_centralCover` and
  `Papers.arxiv_2408_05949.dist_eq_dist_centralCover`); whenever $a \neq b$ and $C(a) = C(b)$,
  $d(a, b) = 2$ (`Papers.arxiv_2408_05949.edist_eq_two_of_ne_of_centralCover_eq`).

---

### 7. Section 3, Theorem 3.2 and Corollary 3.3(b) (`main.tex`, lines 233–250)

- **Compiled statements**: If $R$ is a p.q.-Baer $*$-ring and $\Gamma_s^*(R)$ splits into $X$ and
  $Y$ via $a$ with $|V(X)| > 2$ and $X$ complete, then $b^2 \in \{0, b\}$ for all
  $b \in V(X) \setminus \{a\}$ (Theorem 3.2) and $V(X) \cup \{0\}$ is an ideal of $R$
  (Corollary 3.3(b)).
- **Note**: In any p.q.-Baer $*$-ring $R$, the hypotheses (`IsGraphSplit`,
  `2 < ENat.card X.verts`, `IsClique X.verts`) are jointly inconsistent, as proved in
  `Papers.arxiv_2408_05949.not_isClique_of_isGraphSplit_two_lt_card_pqBaer`. Consequently,
  Theorem 3.2 (`sq_mem_zero_or_self_of_isGraphSplit_isClique`, proved directly following the
  paper) and Corollary 3.3(b) (`twoSidedIdeal_verts_union_zero_of_isGraphSplit_isClique_pqBaer`,
  proved via `.elim` from `not_isClique_of_isGraphSplit_two_lt_card_pqBaer`) are vacuously true.

## Source & Attribution

- **Title**: *Strong zero-divisor graph of p.q.-Baer $*$-rings*
- **Author(s)**: Anil Khairnar, Nana Kumbhar, B. N. Waphare
- **Copyright**: Copyright © 2024 Anil Khairnar, Nana Kumbhar, B. N. Waphare (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.05949 (`arXiv:2408.05949v1`, submitted 2024-08-12); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all four sections of `arXiv:2408.05949` under standard Lean axioms,
including the cited structural results stated in the text (Kumbhar–Khairnar–Waphare's product and
girth theorems, Axtell's commutative clique-splitting theorem, and Visweswaran's maximal
$N$-prime / $B$-prime theorem for complements of zero-divisor graphs). All paper-specific
declarations reside in `namespace Papers.arxiv_2408_05949` on Mathlib's `[Ring R] [StarRing R]`,
`IsStarProjection`, `TwoSidedIdeal`, and `SimpleGraph` carriers and TauCeti's
`SimpleGraph.IsCutVertex` predicate, without imposing commutativity or finiteness assumptions on
general $*$-ring or p.q.-Baer $*$-ring theorems. Extended `ℕ∞`-valued invariants
(`ENat.card`, `SimpleGraph.edist`, `SimpleGraph.ediam`, `SimpleGraph.egirth`) are used alongside
`ℕ`-valued specializations so that infinite central-projection lattices, disconnected graphs, and
acyclic graphs behave faithfully without truncation artifacts.

Where a statement or example in the preprint requires a boundary hypothesis (such as excluding the
2-vertex graph $\Gamma_s^*(\mathbb{Z}_2 \times \mathbb{Z}_2) \cong K_2$ in the reverse direction of
Theorem 3.6 and Corollary 3.7, or requiring $C(a) \neq C(b)$ when $a \neq b$ in Lemma 4.4), both a
compiling counterexample under the paper's standing assumptions and the sharp amended theorem are
proved; see `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Module | Main Formalized Content |
|:--- |:--- |:--- |
| Section 1 & Preliminaries (`main.tex`, lines 44–77) | `Papers/arxiv-2408.05949/Defs.lean` | Right/left annihilators $r_R(B)$ and $l_R(B)$, principal right ideals $aR$, Baer / Rickart / quasi-Baer / p.q.-Baer $*$-rings, semiproper involutions, automatic centrality and uniqueness of generating projections of $r_R(aR)$, Boolean algebra of central projections $CP(R)$, central covers $C(a)$ and adjacency equivalence $a R b^* = \{0\} \leftrightarrow C(a) C(b) = 0$, strong zero-divisor graph $\Gamma_s^*(R)$, comparison graphs $\Gamma^*(R)$ and $\bar{\Gamma}(R)$, graph splittings, pendant vertices, and complemented graphs. |
| Section 2 (`main.tex`, lines 81–219) | `Papers/arxiv-2408.05949/CutVertices.lean` | Definition 2.1 (`strongZeroDivisorGraph`), Examples 2.2–2.3 on $M_2(\mathbb{Z}_6)$, Theorem 2.4 (`strongZeroDivisorGraph_prod_connected`, `strongZeroDivisorGraph_prod_ediam_le_four`), Corollaries 2.5–2.6 (`strongZeroDivisorGraph_pi_connected`, `strongZeroDivisorGraph_connected_of_exists_centralProjection`), Theorem 2.7 (`twoSidedIdeal_pair_of_isGraphSplit`), Theorem 2.8 counterexample, adjusted formulation, and Figure 1 converse counterexample, Proposition 2.9 (`add_mem_strongZeroDivisorSet_union_zero_of_isCutVertex`) and $\mathbb{Z}_4$ counterexample, Definition 2.10 and Proposition 2.11 (`isProperlyMaximalAnnihilator_of_isCutVertex`), and Example 2.12 analysis. |
| Section 3 (`main.tex`, lines 221–315) | `Papers/arxiv-2408.05949/PQBaerCutVertices.lean` | Theorem 3.1 (`sq_eq_zero_of_isGraphSplit_isClique_zeroDivisorGraph`), Theorem 3.2 and Corollary 3.3 (`sq_mem_zero_or_self_of_isGraphSplit_isClique`, `not_isClique_of_isGraphSplit_exists_sq_notMem`, `twoSidedIdeal_verts_union_zero_of_isGraphSplit_isClique_pqBaer`, `not_isClique_of_isGraphSplit_two_lt_card_pqBaer`), Theorem 3.4 (`isCentralProjection_of_isCutVertex`, `isAtom_centralProjections_of_isCutVertex`), Example 3.5 and Figure 2 ($\Gamma_s^*(M_2(\mathbb{Z}_6)) \cong K_{80, 15}$), Theorem 3.6 and Corollary 3.7 (`exists_isCutVertex_iff_exists_isPendantVertex`, `exists_isCutVertex_iff_exists_card_rightAnnihilator_eq_two`), and Theorem 3.8 (`isClique_setOf_isCutVertex`). |
| Section 4, Part 1 (`main.tex`, lines 316–463) | `Papers/arxiv-2408.05949/ComplementConnected.lean` | Lemma 4.1 (`compl_connected_of_three_le_ediam`, `connected_or_compl_connected`, `compl_top_eq_bot`, `not_connected_compl_completeBipartiteGraph`, and $C_5$ counterexample), Example 4.2 and Figure 3 ($\mathbb{Z}_6$ and $\mathbb{Z}_2^3$), Theorem 4.3 (`zeroDivisorGraph_compl_connected_iff`), Lemma 4.4 (`edist_eq_edist_centralCover` and $\mathbb{Z}_6$ counterexample), Proposition 4.5 (`completeBipartiteIsoOfCardCentralProjectionsEqFour`, `not_connected_compl_strongZeroDivisorGraph_of_card_eq_four`), Lemma 4.6 (`edist_one_sub_eq_three_of_mul_eq_zero`), Theorem 4.7 (`compl_strongZeroDivisorGraph_connected_iff`), and Corollary 4.8 (`card_centralProjections_eq_four_of_exists_universal_vert`). |
| Section 4, Part 2 (`main.tex`, lines 464–536) | `Papers/arxiv-2408.05949/ComplementInvariants.lean` | Proposition 4.9 (`egirth_compl_mem_three_or_top_of_not_connected`), Lemma 4.10 (`adj_iff_centralCover_eq_one_sub_of_cliqueFree_three`), Theorem 4.11 (`egirth_eq_three_tfae`, `egirth_eq_four_iff`), Theorem 4.12 (`ediam_eq_two_and_egirth_eq_three_of_compl_connected`), Lemma 4.13 (`not_isComplementedGraph_compl_of_connected`), Theorem 4.14 (`isComplementedGraph_compl_iff_starRingEquiv_zmod_three_prod`), and joint non-vacuity witnesses (`nonvacuity_noncomm_pqBaer_complement_connected`, `nonvacuity_thm4_14_zmod_three_prod`). |
| Umbrella | `Papers/arxiv-2408.05949.lean` | Re-exports all modules of `Papers.arxiv_2408_05949`. |
