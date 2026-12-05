# Lean 4 Formalization of `arXiv:2404.14820`

Lean 4 formalization of Atsushi Hori and Kazuyuki Sekitani, *"Variants of the slacks-based measure with assurance region and zeros in input--output data"* (`arXiv:2404.14820v1`), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using `PaperLib.Optimization.LinearProgramming.UnrestrictedDual` for finite-dimensional LP strong duality.

**Truthful Scope Notice**: This formalization does **not** prove the preprint's refuted literal `(WM)` claims for `F_S` / `F_S^♮` (`m ≥ 2`) and `F_B` / `F_B^♮` (`s < m`) (Theorems 5, 6, and 10), nor the refuted literal unrestricted $\mathcal{E}(x, y)$ limit claim in Theorem 11 when output zeros lie on `∂^s(T)`; instead, those literal claims are formally disproved under standard Lean axioms in `## Refuted Key Results` below (and `## Formalization Notes`), while all sound claims, the Eq. (32) nonemptiness repair (`SatisfiesVconNonempty P`), and repaired `(WM)` and Theorem 11 statements are proved in full.

## Formalization Notes

Formalization target: Atsushi Hori and Kazuyuki Sekitani, *"Variants of the slacks-based measure with assurance region and zeros in input--output data"*, `arXiv:2404.14820v1` (`2024-04-23`), compiled source `manuscript_0419.tex`.

Throughout this README, result numbers follow the compiled PDF numbering (Lemma 3, Lemma 4, Theorem 5, Theorem 6, Corollary 7, Lemma 8, Lemma 9, Theorem 10, Theorem 11); note that several Lean declaration identifiers (`lemma3`, `theorem4_*`, `theorem5_*`, `corollary6`) follow the preprint's internal `.tex` label names and correspond respectively to compiled Lemma 4, Theorem 5, Theorem 6, and Corollary 7.

Every counterexample and disproof cited below is proved in Lean 4 strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) while retaining all standing positive-data and assurance-region assumptions (`Papers.arxiv_2404_14820.standing_hypotheses_nonempty`).

---

### 1. Missing Nonemptiness Hypothesis in Eq. (32) (Repaired)

- **Compiled source**: Lemma 3, Eq. (32) (`manuscript_0419.tex:427-440`, esp. line 431), affecting Lemma 4, Theorem 5, Theorem 6, Corollary 7, Lemma 8, Lemma 9, Theorem 10, Theorem 11, and Section 6 (`manuscript_0419.tex:888-900`).
- **Note**: Equation (32) requires only
  $$\{ \mathbf{v}^\top \in \mathbb{R}^m_+ \mid \mathbf{v} P \le \mathbf{0} \} \subseteq \mathbb{R}^m_{++} \cup \{\mathbf{0}\},$$
  without excluding the degenerate case where the feasible weight cone is $\{\mathbf{0}\}$ (contrast Eq. (33) at line 434, which explicitly writes $\emptyset \neq \{ \mathbf{u}^\top \in \mathbb{R}^s_+ \mid \mathbf{u} Q \le \mathbf{0}, \mathbf{u} \neq \mathbf{0} \} \subseteq \mathbb{R}^s_{++}$). Whenever $\{\mathbf{v}^\top \in \mathbb{R}^m_+ \mid \mathbf{v} P \le \mathbf{0}\} = \{\mathbf{0}\}$ — for example, on $1 \times 1$ positive data $X = [1], Y = [1]$ with $P = [1]$ and $Q = [-1]$ — Eqs. (32) and (33) hold vacuously, yet the production possibility set is $T = \mathbb{R} \times \mathbb{R}$, both frontiers $\partial^s(T) = \partial^w(T) = \emptyset$ are empty, input ray contractions are unbounded above, and $F_S = F_B = 0$.
- **Lean counterexamples**:
  - `Papers.arxiv_2404_14820.not_lemma3_without_VconNonempty` (Lemma 4)
  - `Papers.arxiv_2404_14820.not_theorem4_without_VconNonempty` (Theorem 5)
  - `Papers.arxiv_2404_14820.not_theorem5_without_VconNonempty` (Theorem 6)
- **Formalization**: Add `SatisfiesVconNonempty P` ($\emptyset \neq \{\mathbf{v}^\top \in \mathbb{R}^m_+ \mid \mathbf{v} P \le \mathbf{0}, \mathbf{v} \neq \mathbf{0}\}$), which is also the exact condition verified by the Section 5 normalization LP Eq. (63) (`Papers.arxiv_2404_14820.satisfiesVcon_and_nonempty_iff_exists_pos_isLeast`). Both the Thompson et al. assurance-region matrices in Eqs. (12)–(13) (`thompsonARMat_satisfiesVconNonempty`) and Table 1's `table1PQ` (`table1PQ_satisfiesVconNonempty`) satisfy this condition, and all sound downstream results in Sections 3, 4, and 6 are proved under `SatisfiesVcon P ∧ SatisfiesVconNonempty P ∧ SatisfiesUcon Q`.

---

### 2. Weak Monotonicity `(WM)` of `F_S`, `F_S^♮`, and `F_B`, `F_B^♮` (`s < m`) (Refuted)

- **Compiled source**:
  - Theorem 5 (`manuscript_0419.tex:480`): asserts that $F_S$ satisfies `(WM)` for all $m, s \ge 1$.
  - Theorem 6 (`manuscript_0419.tex:500`): asserts that $F_B$ satisfies `(WM)` without requiring $m \le s$.
  - Theorem 10 (`manuscript_0419.tex:635-637`): asserts that $F_S^\natural$ and $F_B^\natural$ satisfy `(WM)` on $T \cap ((\mathbb{R}^m_+ \setminus \{\mathbf{0}\}) \times (\mathbb{R}^s_+ \setminus \{\mathbf{0}\}))$ for all $m, s \ge 1$.
- **Mathematical cause**: When production trade-offs enlarge $T$, closest targets on $\partial^s(T)$ may have negative input coordinates, so $D^-(\mathbf{x}, \mathbf{y}) > 1$ is possible. When $D^-(\mathbf{x}', \mathbf{y}') > 1$ at an input-dominated point $(\mathbf{x}', \mathbf{y}')$ with $\mathbf{x} \le \mathbf{x}'$, an increase in an input coordinate $x_i$ reduces the relative contraction ratio $d^-_i / x_i$, which can decrease $D^-$ and increase $1 - \frac{1}{m} D^-$ (when $m \ge 2$ for $F_S$, or when $m > s$ for $F_B$ where the input branch can dominate $1 - \frac{1}{s}\frac{D^+}{1+D^+}$).
- **Lean disproofs (under all standing hypotheses)**:
  - `Papers.arxiv_2404_14820.not_weakMonotone_FS` (single-DMU positive instance $X = Y = [[1, 1]]$, $P = Q = \text{table1PQ}$, $m = s = 2$, $(10, 8; 1/10, 1/10) \le_{\text{dom}} (10, 10; 1/10, 1/10)$ with $F_S \le 63/320 < 103/400 \le F_S$).
  - `Papers.arxiv_2404_14820.not_weakMonotone_FSNat` (same counterexample on `nonnegNzDomain`).
  - `Papers.arxiv_2404_14820.not_weakMonotone_FB_of_gt` (single-DMU positive instance with $m = 2 > 1 = s$, $X = [[1, 1]]$, $Y = [[1]]$, $P = \text{table1PQ}$, $Q = [-1]$).
  - `Papers.arxiv_2404_14820.not_weakMonotone_FBNat_of_gt` (same counterexample on `nonnegNzDomain`).
- **Sound parts and repaired `(WM)` cases proved**:
  - Formula, range in $(0, 1]$, and indication `(I)` in Theorems 5, 6, and 10 (`theorem4_formula_and_indication`, `theorem5_formula_and_indication`, `theorem10_indication`).
  - Unconditional strong and weak monotonicity `(SM)` / `(WM)` of $F_B$ and $F_B^\natural$ whenever $m \le s$ (`theorem5_sm`, `theorem10_sm`).
  - Repaired `(WM)` holds unconditionally when $m = 1$ (`F_S_wm_of_m_eq_one`, `F_SNat_wm_of_m_eq_one`), and pointwise whenever $D^- \le 1$ / $D^{\natural-} \le 1$ at the dominated point (`F_S_le_of_DMinus_le_one`, `F_SNat_le_of_DNatMinus_le_one`, `F_B_le_of_DMinus_le_one`, `F_BNat_le_of_DNatMinus_le_one`).
  - Corollary 7, Section 5, and Section 6 (`m ≤ s`) are independent of the refuted `(WM)` claims and are formalized in full.

---

### 3. Unrestricted Perturbation Limit in Theorem 11 (Refuted)

- **Compiled source**: Theorem 11, Eqs. (61)–(62) (`manuscript_0419.tex:646-680` and proof at `manuscript_0419.tex:1471-1552`).
- **Mathematical cause**: For $(\mathbf{x}, \mathbf{y}) \in T \cap ((\mathbb{R}^m_+ \setminus \{\mathbf{0}\}) \times (\mathbb{R}^s_+ \setminus \{\mathbf{0}\}))$ having zero output components ($I(\mathbf{y}) \subsetneq \{1, \dots, s\}$), adding positive perturbations $\epsilon^+_r > 0$ for $r \notin I(\mathbf{y})$ moves $(\mathbf{x} + \boldsymbol{\epsilon}^-, \mathbf{y} + \boldsymbol{\epsilon}^+)$ out of the PPS $T$ whenever $(\mathbf{x}, \mathbf{y}) \in \partial^s(T)$ (since increasing outputs tightens the upper output frontier constraints of $T$). Note the proof in `manuscript_0419.tex:1506` invokes $D^-(\mathbf{x}(\boldsymbol{\epsilon}^-), \mathbf{y}(\boldsymbol{\epsilon}^+)) = D^{\natural-}(\mathbf{x}(\boldsymbol{\epsilon}^-), \mathbf{y}(\boldsymbol{\epsilon}^+))$, which requires $(\mathbf{x}(\boldsymbol{\epsilon}^-), \mathbf{y}(\boldsymbol{\epsilon}^+)) \in T$.
- **Lean disproof (under all standing hypotheses)**:
  - `Papers.arxiv_2404_14820.not_tendsto_theorem11_unrestricted`: on the Table 1 dataset and `table1PQ`, the boundary point $(\mathbf{x}, \mathbf{y}) = ((0, 9/8), (1, 0)) \in \text{nonnegNzDomain} \cap \partial^s(T)$ satisfies $F_S^\natural(\mathbf{x}, \mathbf{y}) = F_B^\natural(\mathbf{x}, \mathbf{y}) = 1$, yet for every $t > 0$ the perturbation $((t^2, 0), (0, t)) \in \mathcal{E}(\mathbf{x}, \mathbf{y})$ lies outside $T$, giving $F_S = F_B = 0$ and giving a counterexample to the unrestricted $\mathcal{E}(\mathbf{x}, \mathbf{y}) \ni (\boldsymbol{\epsilon}^-, \boldsymbol{\epsilon}^+) \to (\mathbf{0}, \mathbf{0})$ limits in Theorem 11.
- **Sound parts and repaired limits proved**:
  - Continuity of $D^{\natural-}, D^{\natural+}, F_S^\natural, F_B^\natural$ on $\text{nonnegNzDomain}$ (`continuousOn_DNatMinus`, `continuousOn_DNatPlus`, `continuousOn_F_SNat`, `continuousOn_F_BNat`) and of $D^-, D^+, F_S, F_B$ on $\text{posDomain}$ (`continuousOn_posDomain_measures`).
  - Convergence along strictly positive PPS points (`theorem11_tendsto_posDomain`), along $\mathcal{E}(\mathbf{x}, \mathbf{y})$ intersected with $T$ (`theorem11_repaired_pps_mathscrE`), unconditionally along $\mathcal{E}(\mathbf{x}, \mathbf{y})$ when $(\mathbf{x}, \mathbf{y}) \notin \partial^s(T)$ (`theorem11_of_notMem_strongFrontier`), and unconditionally along $\mathcal{E}(\mathbf{x}, \mathbf{y})$ when $\mathbf{y} > \mathbf{0}$ (`theorem11_of_isPosVec_output`).

---

### 4. Minor Source Typographical Notes

- **Thompson output AR matrix dimension** (`manuscript_0419.tex:220`): The text prints $s \times 2(s - 2)$ for Eq. (13), where $s \times 2(s - 1)$ matches the $2(s - 1)$ ratio constraints $u_r / u_1 \in [\underline{b}_r, \bar{b}_r]$ ($r = 2, \dots, s$) and Eq. (12). Formalized with `2 * (s - 1)` columns in `thompsonARMat`.
- **Index typo in Section 5 `DMU_{\bar G}` derivation** (`manuscript_0419.tex:758, 766`): The two set-comprehension displays write $y' \ge \bar{y}_2$ instead of $y' \ge \bar{y}_1$ for $\mathbf{y}_{\bar{G}} = (\bar{y}_1, 0)$; the subsequent steps and closed forms Eqs. (65)–(66) use $\bar{y}_1$ consistently (`dmuBarG_scores_and_projections`).
- **Table 2 floating-point rounding** (`manuscript_0419.tex:796-835`): Table 2 rounds scores and projections to three decimal places (e.g., `DMU_G` score `89/160 = 0.55625` is printed as `0.556` and rate `71/80 = 0.8875` as `0.887`). All Table 2 entries are verified in Lean using their exact rational values (`table2_dmuA_scores` through `table2_dmuG_scores_and_multiple_projections`).

## Source & Attribution

- **Title**: *Variants of the slacks-based measure with assurance region and zeros in input--output data*
- **Author(s)**: Atsushi Hori, Kazuyuki Sekitani
- **Copyright**: Copyright © 2024 Atsushi Hori, Kazuyuki Sekitani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.14820v1 (`arXiv:2404.14820v1`, submitted 2024-04-23); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

All standing positive-data, Eq. (32), `VconNonempty`, Eq. (33), and `posDomain` hypotheses are jointly inhabited on Table 1 (`Papers.arxiv_2404_14820.standing_hypotheses_nonempty`). Retaining all standing hypotheses, the following compiled claims are refuted under standard Lean axioms (see `## Formalization Notes` for mathematical explanations and amended versions):

- **Literal Weak Monotonicity `(WM)` for `F_S` and `F_S^♮`** (Theorem 5 and Theorem 10 at `manuscript_0419.tex:480, 635-637`, `arXiv:2404.14820v1`): refuted by `Papers.arxiv_2404_14820.not_weakMonotone_FS` (`posDomain`, `m = s = 2`, single-DMU positive instance `X = Y = [[1, 1]]`, `P = Q = table1PQ`) and `Papers.arxiv_2404_14820.not_weakMonotone_FSNat` (`nonnegNzDomain`); see `## Formalization Notes` §2. Repaired `(WM)` theorems (`m = 1` and `D^- ≤ 1` cases) are proved in `MonotonicityAndInvariance.lean`. No downstream results depend on this refuted claim; all sound parts of Theorems 5 and 10, Corollary 7, Section 5, and Section 6 are independent and formalized in full.
- **Literal Weak Monotonicity `(WM)` for `F_B` and `F_B^♮` when `s < m`** (Theorem 6 and Theorem 10 at `manuscript_0419.tex:500, 635-637`, `arXiv:2404.14820v1`): refuted by `Papers.arxiv_2404_14820.not_weakMonotone_FB_of_gt` (`posDomain`, `m = 2 > 1 = s`, `X = [[1, 1]]`, `Y = [[1]]`, `P = table1PQ`, `Q = [-1]`) and `Papers.arxiv_2404_14820.not_weakMonotone_FBNat_of_gt` (`nonnegNzDomain`); see `## Formalization Notes` §2. When `m ≤ s`, `(SM)` and `(WM)` hold (`theorem5_sm`, `theorem10_sm`). No downstream results depend on this refuted claim; all sound parts of Theorems 6 and 10, Corollary 7, Section 5, and Section 6 with `m ≤ s` are independent and formalized in full.
- **Literal Unrestricted $\mathcal{E}(x, y)$ Perturbation Limit in Theorem 11** (Theorem 11, Eqs. (61)–(62) at `manuscript_0419.tex:646-680`, `arXiv:2404.14820v1`): refuted by `Papers.arxiv_2404_14820.not_tendsto_theorem11_unrestricted` on Table 1 with `table1PQ`, where `(x, y) = ((0, 9/8), (1, 0)) ∈ nonnegNzDomain ∩ ∂^s(T)` satisfies `F_S^♮(x, y) = F_B^♮(x, y) = 1` while `((t^2, 0), (0, t)) ∈ ℰ(x, y)` leaves `pps` so `F_S = F_B = 0`; see `## Formalization Notes` §3. Repaired continuity and convergence theorems (`continuousOn_F_SNat`, `continuousOn_F_BNat`, `theorem11_tendsto_posDomain`, `theorem11_repaired_pps_mathscrE`, `theorem11_of_notMem_strongFrontier`, `theorem11_of_isPosVec_output`) and non-vacuity `NeBot` witnesses (`nhdsWithin_posDomain_neBot`, `table1_frontier_pt_repaired_mathscrE_neBot`) are proved in `Continuity.lean` and `Theorem11.lean`. No downstream results depend on this refuted claim; Section 5 and Section 6 are independent and formalized in full.

## Module Inventory

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2404_14820.lean` | Umbrella re-exporting all eleven submodules (`Papers.arxiv_2404_14820`) |
| `Papers/arxiv_2404_14820/Defs.lean` | Core carriers (`pps`, `strongFrontier`, `weakFrontier`), Thompson AR matrices, `F_S`, `F_B`, `D^-`, `D^+`, natural zero-handling extensions, `(I)`/`(SM)`/`(WM)` predicates |
| `Papers/arxiv_2404_14820/Preliminary.lean` | Theorems 1 and 2 (`theorem1`, `theorem2`), Thompson AR verification (`thompsonARMat_satisfiesVcon`, `thompsonARMat_satisfiesVconNonempty`, `thompsonARMat_satisfiesUcon`), `sbmAR_weak_duality`, Section 2 Table 1 negative-score counterexample (`-257/264`) |
| `Papers/arxiv_2404_14820/FrontiersAndRays.lean` | Dual cone separation, Lemma 3 (`lemma3_ineff`), Eq. (32) nonemptiness counterexamples (`not_lemma3_without_VconNonempty`, `not_theorem4_without_VconNonempty`), ray LP duality and attainment |
| `Papers/arxiv_2404_14820/LeastDistance.lean` | Lemma 8 (`lemma8`), Lemma 4 (`lemma3_of_nonneg`, `lemma3`), positive-data coincidence (`F_S_eq_F_SNat_of_pos`, `F_B_eq_F_BNat_of_pos`), inefficiency characterizations |
| `Papers/arxiv_2404_14820/MeasuresAndProperties.lean` | Factor coincidence lemmas, simplex quasiconvexity bounds, Lemma 9 (`lemma9`) |
| `Papers/arxiv_2404_14820/EfficiencyTheorems.lean` | Closed formulas and `(I)` for `F_S`, `F_B`, `F_S^♮`, `F_B^♮` (Theorems 5, 6, and 10), `not_theorem5_without_VconNonempty`, Corollary 7 (`corollary6`, `corollary6_nat`) |
| `Papers/arxiv_2404_14820/MonotonicityAndInvariance.lean` | Distance monotonicity, `theorem5_sm` (Theorem 6), `theorem10_sm` (Theorem 10, `m ≤ s`), repaired `(WM)` theorems, Section 6 `strongFrontier_pps_inter_nonneg` and `F_B`/`F_B^♮` invariance |
| `Papers/arxiv_2404_14820/Continuity.lean` | Continuity of `D^{♮-}`, `D^{♮+}`, `F_S^♮`, `F_B^♮` on `nonnegNzDomain` and `D^-`, `D^+`, `F_S`, `F_B` on `posDomain` |
| `Papers/arxiv_2404_14820/Theorem11.lean` | Theorem 11 perturbation set $\mathcal{E}(x, y)$, `posDomain` convergence (`theorem11_tendsto_posDomain`), `NeBot` non-vacuity (`nhdsWithin_posDomain_neBot`, `table1_frontier_pt_repaired_mathscrE_neBot`), repaired $\mathcal{E}(x, y)$ limits, disproof `not_tendsto_theorem11_unrestricted` |
| `Papers/arxiv_2404_14820/RefutationsAndAR.lean` | `standing_hypotheses_nonempty`, `(WM)` disproofs, Section 5 LP characterizations of Eqs. (63)–(64) and verification of `table1PQ` |
| `Papers/arxiv_2404_14820/Section5Examples.lean` | Section 5 `DMU_{\bar G}` parametric closed forms (Eqs. (65)–(66)), Table 2 PPS invariance (`pps_table2_eq_table1`), exact rational Table 2 scores (`A`–`H`), `(SM)` counterexample for `F_S`, and multiple optimal projections for `DMU_G` |
