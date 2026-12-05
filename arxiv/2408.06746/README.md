# Formalization of `arXiv:2408.06746`: On the Locating-Chromatic Number of Corona Product of Graphs

## Formalization Notes

All theorem, lemma, and corollary statements in `locating_corona.tex` (`arXiv:2408.06746`, dated 2024-08-13) hold as stated. Three intermediate proof steps in Sections 2–3 do not hold as written under the paper's definitions and standing assumptions; each has a compiling Lean counterexample on the source's exact graph families and a repaired formal proof.

### 1. Case 2 of Lemma `\label{teo1atas}` (`locating_corona.tex` L147–149)

- **Source location**: `locating_corona.tex`, lines 147–149 (`arXiv:2408.06746`).
- **Note**: In the proof of $\chi_L(G \odot H) \le \chi_L(G) + \sum_{t=1}^k (\chi_L(H_t + K_1) - 1)$, Case 2 considers two distinct monochromatic vertices $x = (u, a)$ and $y = (v, b)$ and asserts that *"the only possibility is $u = v$ and $a, b \in V(H_t)$"*. Because the coloring $c$ defined in L133–138 assigns $c((u, a)) = c((v, a))$ identically across all base vertices $u, v \in V(G)$ (independent of the base vertex), distinct copies $u \neq v$ necessarily share all leaf colors.
- **Counterexample**: `Papers.arxiv_2408_06746.erratum1_teo1atas_l149_counterexample` (`GeneralCorona.lean`) exhibits $G = P_2$ and $H = K_1$, showing that the coloring of L131–138 (from locating colorings of $P_2$ and $K_1 + K_1$) assigns $(0, ())$ and $(1, ())$ the same color while $0 \neq 1$.
- **Formalization**: In `Papers.arxiv_2408_06746.corona_locatingChromaticNumber_le_add_finsum` (`GeneralCorona.lean`), when $u \neq v$ and $c((u, a)) = c((v, b))$, $(u, a)$ and $(v, b)$ are distinguished using the color $\beta = f(u)$ on the base graph $G$: $(u, a)$ is adjacent to $(u)$ (at distance $1$ from $C_\beta$), whereas every vertex in $C_\beta$ lies in $V(G)$ at distance at least $1$ in $G$ from $v$, placing $(v, b)$ at distance at least $2$ from $C_\beta$.

### 2. Case 1 of Theorem `\label{teo2}` (`locating_corona.tex` L242–244)

- **Source location**: `locating_corona.tex`, lines 242–244 (`arXiv:2408.06746`).
- **Note**: In the proof that the $(k+1)$-coloring $c$ of $G \odot \overline{K}_k$ ($n \le k+1$, $k \ge 2$) defined in L229–236 is locating, Case 1 considers monochromatic vertices $x = (u_i)$ and $y = (u_p, v_j)$ with $p \neq i$ (so $j = i$) and asserts that $c((u_m)) \neq k+1$ for all $1 \le m \le n$, concluding that $d(x, C_{k+1}) \neq d(y, C_{k+1})$. When $n = k + 1$ and $p = k + 1$, L229 sets $c((u_{k+1})) = k + 1$; thus both $x = (u_i)$ (adjacent to $(u_i, v_i)$ of color $k+1$) and $y = (u_{k+1}, v_i)$ (adjacent to $(u_{k+1})$ of color $k+1$) satisfy $d(x, C_{k+1}) = 1 = d(y, C_{k+1})$.
- **Counterexample**: `Papers.arxiv_2408_06746.erratum2_teo2_l244_counterexample` (`CoronaFamilies.lean`) exhibits $P_3 \odot \overline{K}_2$ ($k = 2$, $n = 3 = k+1$) with $x = (u_1)$ and $y = (u_3, v_1)$, proving both have color $0$ (1-indexed $1$) and extended distance $1$ to color class $2$ (1-indexed $k+1 = 3$).
- **Formalization**: In `Papers.arxiv_2408_06746.locatingChromaticNumber_corona_compl_top_eq_add_one` (`CoronaFamilies.lean`), when $n = k+1$ and $p = k+1$, $x = (u_i)$ and $y = (u_{k+1}, v_i)$ are separated using a color $m \notin \{i, k+1\}$ (which exists since $k \ge 2$): $x$ is adjacent to $(u_i, v_m)$ of color $m$, whereas $y$'s unique neighbor $(u_{k+1})$ has color $k+1 \neq m$, placing $y$ at distance at least $2$ from $C_m$.

### 3. Lower-Bound Reduction Step for $S_n \odot \overline{K}_1$ (`locating_corona.tex` L321)

- **Source location**: `locating_corona.tex`, line 321 (`arXiv:2408.06746`).
- **Note**: In the lower-bound proof that $\chi_L(S_n \odot \overline{K}_1) \ge \lceil \sqrt{n} \rceil + 1$ for $n \ge 4$, the text lets $k = \lceil \sqrt{n} \rceil$, assumes a locating $k$-coloring with $c(x) = 1$, notes that the $n$ neighbors $A = \{y, x_1, \dots, x_{n-1}\}$ of the star center $x$ receive $k-1$ colors, deduces that at least $k$ vertices of $A$ share a color, and then states *"Without loss of generality, let $A_1 = \{x_1, x_2, \dots, x_k\}$ be the vertices of $A$ having same color."* Because $A$ includes the center's corona pendant $y$ in addition to the $n-1$ star leaves $x_i$, a monochromatic $k$-subset of $A$ need not avoid $y$, and no $k$ star leaves need share a color.
- **Counterexample**: `Papers.arxiv_2408_06746.erratum3_star_corona_l321_counterexample` (`TreeCorona.lean`) exhibits $S_5 \odot \overline{K}_1$ ($n = 5$, $k = \lceil \sqrt{5} \rceil = 3$) with a proper $3$-coloring satisfying $c(x) = 0$, $c(y) = 1$, $c(x_1) = c(x_2) = 1$, and $c(x_3) = c(x_4) = 2$: every color appears on at most $2 < 3$ star leaves $x_i$, and every monochromatic $3$-subset of $N(x)$ necessarily contains $y$ (which lacks a pendant $y_0$).
- **Formalization**: In `Papers.arxiv_2408_06746.star_corona_card_le_sq_sub_one` (`TreeCorona.lean`), rather than extracting $k$ monochromatic star leaves from $N(x)$, we inject the $n-1$ star leaves $\{x_1, \dots, x_{n-1}\}$ directly via $x_i \mapsto (c(x_i), c(y_i))$ into pairs $(a, b) \in \{1, \dots, l\}^2$ with $a \neq c(x)$, $b \neq a$, and $(a, b) \neq (c(y), c(x))$ (since $(c(x_i), c(y_i)) = (c(y), c(x))$ would give $x_i$ and $y$ identical color codes). This yields $n - 1 \le (l - 1)^2 - 1$, i.e., $n \le (l - 1)^2$, which contradicts $n > (\lceil \sqrt{n} \rceil - 1)^2$ for $l \le \lceil \sqrt{n} \rceil$.

## Source & Attribution

- **Title**: *On the locating-chromatic number of corona product of graphs*
- **Author(s)**: Dian Kastika Syofyan, Suhadi Wido Saputro, Edy Tri Baskoro, and Ira Apni Purwasih
- **Copyright**: Copyright © 2024 Dian Kastika Syofyan, Suhadi Wido Saputro, Edy Tri Baskoro, Ira Apni Purwasih (retained under CC BY 4.0).
- **Source**: [arXiv:2408.06746](https://arxiv.org/abs/2408.06746) (`arXiv:2408.06746`, dated 2024-08-13; source file `locating_corona.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [summary](https://creativecommons.org/licenses/by/4.0/), [legal code](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work and this formalization are provided as-is without warranties of any kind (see Section 5 of the CC BY 4.0 legal code).
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are an AI-generated formalization adapted from the source preprint, translating and formalizing the mathematical definitions, theorems, and proofs into Lean 4 (including repaired proofs for three proof-step discrepancies documented in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **every** lemma, corollary, and theorem in `locating_corona.tex` (Sections 1–3, L1–L409 up to `\end{document}`). All results are proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s, using canonical `SimpleGraph` locating-chromatic number, join, and corona product definitions.

In Section 3 (`locating_corona.tex` L277–310), the external characterization of 3-locating-chromatic trees (`\cite{Baskoro2013}`) and the graph $G_3$ (`Figure \ref{gbr03}`, `S(1,2,2)`, the 6-vertex tree formed by attaching a single pendant vertex to the central vertex of $P_5$) are treated directly: `Papers.arxiv_2408_06746.tree_classified_iso` classifies every finite tree on $3 \le n \le 6$ vertices with $\chi_L(T) = 3$, and `Papers.arxiv_2408_06746.tree_corona_compl_top_fin_one_of_locatingChromaticNumber_eq_three` establishes the dichotomy for $T_n \odot \overline{K}_1$ without relying on unproved external citations.

## Module Structure & Source Mapping

| Source item (`locating_corona.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| §1, Lemma `\label{lema}` (L88–90) | `Basic.lean` | `Papers.arxiv_2408_06746.ne_of_dist_eq` |
| §1, Corollary `\label{ColA}` (L92–94) | `Basic.lean` | `Papers.arxiv_2408_06746.add_one_le_locatingChromaticNumber_of_le_ncard_leafNeighbors` |
| §2, Lemma `\label{join}` (L100–106) | `GeneralCorona.lean` | `Papers.arxiv_2408_06746.join_locatingChromaticNumber_sub_one_le` |
| §2, Lemma `\label{teo1bawah}` (L110–121) | `GeneralCorona.lean` | `Papers.arxiv_2408_06746.iSup_join_locatingChromaticNumber_le_corona` |
| §2, Lemma `\label{teo1atas}` (L123–152) | `GeneralCorona.lean` | `Papers.arxiv_2408_06746.corona_locatingChromaticNumber_le_add_finsum` |
| §2, Theorem `\label{teo1}` (L156–158) | `GeneralCorona.lean` | `Papers.arxiv_2408_06746.corona_locatingChromaticNumber_bounds` |
| §2, Theorem (L162–203) | `CoronaFamilies.lean` | `Papers.arxiv_2408_06746.exists_corona_locatingChromaticNumber_eq_iSup_join`, `locatingChromaticNumber_pathGraph_three_corona_sum` |
| §2, Theorem (L205–214) | `CoronaFamilies.lean` | `Papers.arxiv_2408_06746.exists_corona_locatingChromaticNumber_eq_add_finsum`, `locatingChromaticNumber_pathGraph_two_corona_pathGraph_two` |
| §2, Theorem `\label{teo2}` (L217–251) | `CoronaFamilies.lean` | `Papers.arxiv_2408_06746.exists_corona_locatingChromaticNumber_between`, `exists_corona_locatingChromaticNumber_strict_between`, `locatingChromaticNumber_corona_compl_top_eq_add_one` |
| §3, Theorem `\label{teo3}` (L257–259) | `TreeDichotomy.lean` | `Papers.arxiv_2408_06746.tree_corona_compl_top_bounds` |
| §3, Theorem (L263–265) | `TreeDichotomy.lean` | `Papers.arxiv_2408_06746.tree_corona_compl_top_eq_add_one` |
| §3, Theorem (L277–310) | `TreeClassification.lean`, `TreeCorona.lean` | `Papers.arxiv_2408_06746.tree_classified_iso`, `Papers.arxiv_2408_06746.tree_corona_compl_top_fin_one_of_locatingChromaticNumber_eq_three` |
| §3, Theorem (L313–358) | `TreeCorona.lean` | `Papers.arxiv_2408_06746.star_corona_compl_top_fin_one_eq` |
| Proof-step formalization notes counterexamples | `GeneralCorona.lean`, `CoronaFamilies.lean`, `TreeCorona.lean` | `erratum1_teo1atas_l149_counterexample`, `erratum2_teo2_l244_counterexample`, `erratum3_star_corona_l321_counterexample` |
