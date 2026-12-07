# Young Diagrams, Deformed Calogero–Moser Systems and Cayley Graphs (`arXiv:2412.16259v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ian M. Musson, *"Young diagrams, deformed Calogero-Moser systems and Cayley graphs"* (`arXiv:2412.16259v1`).

## Formalization Notes

All items below refer to compiled statements in `main.tex` (`arXiv:2412.16259v1`).

---

### 1. Boundary root exclusion in Lemma 2.8 (`main.tex` lines 865–875)

- **Source statement (`arXiv:2412.16259v1`)**:
  - Part (a): If $\lambda \in X(\mathrm{r.empty}) \cap X_{\nu\beta}$, then $\lambda^{+_\mathtt{r}} \in X_\beta$, $t_{\nu\beta}(\lambda) \in X(\mathrm{r.empty})$, and $t_\beta(\lambda^{+_\mathtt{r}}) = t_{\nu\beta}(\lambda)^{+_\mathtt{r}}$.
  - Part (b): If $\lambda \in X(\mathrm{c.empty}) \cap X_{\eta\beta}$, then $\lambda^{+_\mathtt{c}} \in X_\beta$, $t_{\eta\beta}(\lambda) \in X(\mathrm{c.empty})$, and $t_\beta(\lambda^{+_\mathtt{c}}) = t_{\eta\beta}(\lambda)^{+_\mathtt{c}}$.
- **Note**: In Part (a), when $\beta = \varepsilon_n - \delta_1$, we have $\nu\beta = \varepsilon_1 - \delta_1$. For any $\lambda \in X(\mathrm{r.empty}) \cap X_{\varepsilon_1 - \delta_1}$ (for instance $\lambda = (m^{n-1}, 0)$), inserting a full row of length $m$ produces a diagram $\lambda^{+_\mathtt{r}}$ with first row $(\lambda^{+_\mathtt{r}})_1 = m > 0$, whereas membership in $X_{\varepsilon_n - \delta_1}$ requires $(\lambda^{+_\mathtt{r}})_1 = 0$; hence $\lambda^{+_\mathtt{r}} \notin X_{\varepsilon_n - \delta_1}$ (and for $\lambda = (m^{n-1}, 0)$, $\lambda^{+_\mathtt{r}} = (m^n) = \mathbf{R}$ has no outer corners at all). Symmetrically, in Part (b), when $\beta = \varepsilon_n - \delta_1$ ($\eta\beta = \varepsilon_n - \delta_m$), for any $\lambda \in X(\mathrm{c.empty}) \cap X_{\varepsilon_n - \delta_m}$ (for instance $\lambda = ((m-1)^n)$), inserting a full column of height $n$ sets $(\lambda^{+_\mathtt{c}})'_1 = n > 0$, whereas membership in $X_{\varepsilon_n - \delta_1}$ requires $(\lambda^{+_\mathtt{c}})'_1 = 0$; hence $\lambda^{+_\mathtt{c}} \notin X_{\varepsilon_n - \delta_1}$.
- **Counterexample witnesses**:
  - Part (a): `Papers.arxiv_2412_16259.erratum_rhy_counterexample` (`ExamplesAndConjectures.lean`) for $(n, m) = (2, 3)$, $\lambda = (3, 0)$, and $\beta = \varepsilon_2 - \delta_1$, where $\lambda \in X(\mathrm{r.empty}) \cap X_{\varepsilon_1 - \delta_1}$ while $\lambda^{+_\mathtt{r}} = (3, 3) = \mathbf{R} \notin X_{\varepsilon_2 - \delta_1}$.
  - Part (b): `Papers.arxiv_2412_16259.erratum_rhy_b_counterexample` (`ExamplesAndConjectures.lean`) for $(n, m) = (2, 3)$, $\lambda = (2, 2)$, and $\beta = \varepsilon_2 - \delta_1$, where $\lambda \in X(\mathrm{c.empty}) \cap X_{\varepsilon_2 - \delta_3}$ while $\lambda^{+_\mathtt{c}} = (3, 3) = \mathbf{R} \notin X_{\varepsilon_2 - \delta_1}$.
- **Formalization**: Assuming $\beta \neq \varepsilon_n - \delta_1$ (equivalently $\nu\beta \neq \varepsilon_1 - \delta_1$ in (a) and $\eta\beta \neq \varepsilon_n - \delta_m$ in (b); under the remaining hypotheses $\lambda \in X(\mathrm{r.empty}) \cap X_{\nu\beta}$ and $\lambda \in X(\mathrm{c.empty}) \cap X_{\eta\beta}$, this holds automatically whenever $\beta = \varepsilon_r - \delta_s$ satisfies $r < n$ in (a) and $s > 1$ in (b)), both conclusions hold unconditionally (`rowIns_outerCorner` and `colIns_outerCorner` in `EquivClasses.lean`, `rowIns_outerCorner_of_ne_bottomLeft` and `colIns_outerCorner_of_ne_bottomLeft` in `ExamplesAndConjectures.lean`, and the resulting quotient compatibility theorems `equivClassStep_rowIns_eq` and `equivClassStep_colIns_eq` in `EquivClassesPoset.lean`).

---

### 2. Coprimality hypothesis in Corollary 3.3 (`main.tex` line 1044)

- **Source statement (`arXiv:2412.16259v1`)**:
  If $\Lambda \in \mathbf{O}$, then $\mathbb{A}(\Lambda)$ has at most one zero entry in each row and at most one zero entry in each column.
- **Note**: Subsection 3.1 delays assuming that $n$ and $m$ are coprime until Subsection 3.4. However, Corollary 3.3 fails when $\gcd(n, m) > 1$: for example, at $(n, m) = (2, 2)$, $\Lambda_0 = (2, 0 \mid 0, 2)$ has $(\Lambda_0, \varepsilon_2 - \delta_1) = 0$, so $\tau_{\varepsilon_2 - \delta_1}(\Lambda_0) = (2, 2 \mid 2, 2) \in \mathbf{O}$ has $\mathbb{A}(2, 2 \mid 2, 2) = 0$, with two zero entries in every row and every column.
- **Formalization**: `Papers.arxiv_2412_16259.svMat_at_most_one_zero` (`SergeevVeselovAction.lean`) adds the explicit hypothesis `Nat.Coprime n m` (along with `0 < n` and `0 < m`).

---

### 3. Proper-subpartition hypothesis in Lemmas 3.10 and 3.12, and Corollary 3.13 (`main.tex` lines 1205–1210, 1290–1292, and 1301–1306)

- **Source statements (`arXiv:2412.16259v1`)**:
  - Lemma 3.10 (`main.tex` lines 1205–1210, assuming (3.15)): $Z(\Lambda)^\alpha \subseteq Z(\Lambda^*) \subseteq Z(\Lambda)^\alpha \cup \{\alpha^\uparrow, \alpha^\rightarrow\}$ with the membership criteria for $\alpha^\rightarrow, \alpha^\uparrow \in Z(\Lambda^*)$.
  - Lemma 3.12 (`main.tex` lines 1290–1292, assuming (3.15)): If $a(\Lambda) = \lambda$, then $\lambda^* = a(\Lambda^*)$.
  - Corollary 3.13 (`main.tex` lines 1301–1306): If $\lambda \subseteq \mathbf{R}$ and $\Lambda = x(\lambda)$, then $a(\Lambda) = \lambda$. Thus $ax$ is the identity map on $X$.
- **Note**: The map $a(\Lambda)$ selects the partition in $X$ whose outer corners support the maximum number of zero entries $Y(\Lambda)$ of $A(\Lambda)$ (with $a(\Lambda) = \emptyset$ when $Y(\Lambda) = \{\varepsilon_n - \delta_1\}$). When $\lambda = (m^n) = \mathbf{R}$ is the full rectangle, $x(m^n) = \Lambda_0 + mn\mathbf{1}$ has $Y(x(m^n)) = Y(\Lambda_0) = \{\varepsilon_n - \delta_1\}$, so $a(x(m^n)) = \emptyset \neq (m^n)$ and $Z(x(m^n)) = \{\varepsilon_n - \delta_1\}$. Consequently, whenever $\lambda \in X_\alpha$ satisfies $\lambda^* = t_\alpha(\lambda) = \mathbf{R}$, $\alpha^\uparrow$ and $\alpha^\rightarrow$ are both undefined (so $Z(\Lambda)^\alpha \cup \{\alpha^\uparrow, \alpha^\rightarrow\} = \emptyset$) and $a(\Lambda) = \lambda$, yet $a(\Lambda^*) = \emptyset \neq \lambda^*$ and $\varepsilon_n - \delta_1 \in Z(\Lambda^*) = \{\varepsilon_n - \delta_1\} \not\subseteq \emptyset$. (In the equivalence classes $[X \times \mathbb{Z}]$, $[(m^n), 0] = [\emptyset, mn]$ and $x(m^n) = \hat{x}(\emptyset, mn)$.)
- **Counterexample witnesses**:
  - Corollary 3.13: `Papers.arxiv_2412_16259.erratum_ch1_counterexample` (`ExamplesAndConjectures.lean`) for $(n, m) = (2, 3)$ and $\lambda = (3^2) = \mathbf{R}$, proving `leftInvPart (partToSuperVec (RectPartition.full 2 3)) = RectPartition.empty 2 3 ≠ RectPartition.full 2 3`.
  - Lemma 3.10: `Papers.arxiv_2412_16259.erratum_le1_counterexample` (`ExamplesAndConjectures.lean`) for $(n, m) = (2, 3)$, $\lambda = (3, 2)$, and $\alpha = \varepsilon_1 - \delta_3$, proving $\lambda \in X_\alpha$, neither $\alpha^\uparrow$ nor $\alpha^\rightarrow$ exists, $Z(\Lambda)^\alpha = \emptyset$, and $\varepsilon_2 - \delta_1 \in Z(\Lambda^*) \not\subseteq \emptyset$.
  - Lemma 3.12: `Papers.arxiv_2412_16259.erratum_Th1_counterexample` (`ExamplesAndConjectures.lean`) for $(n, m) = (2, 3)$, $\lambda = (3, 2)$, and $\alpha = \varepsilon_1 - \delta_3$, proving $\lambda \in X_\alpha$ and $a(\Lambda) = \lambda$, yet $a(\Lambda^*) = \emptyset \neq \lambda^*$.
- **Formalization**: Requiring $\lambda^* \neq \mathbf{R}$ in Lemmas 3.10 and 3.12 (`zeroSupportSet_svStep` and `leftInvPart_svStep` in `CoprimeInverse.lean`) and $\lambda \subsetneq \mathbf{R}$ (`lam ≠ RectPartition.full n m`) in Corollary 3.13 (`leftInvPart_partToSuperVec` in `CoprimeInverse.lean`) gives unconditional results for all $\gcd(n, m) = 1$.

---

### 4. Singleton characterization in Lemma 3.16 (`main.tex` lines 1421–1428)

- **Source statement (`arXiv:2412.16259v1`)**:
  For $\lambda \in X$, $k \in \mathbb{Z}$, and $\Lambda = \hat{x}(\lambda, kmn)$, the lemma asserts:
  - (a) If $\lambda = (m^r, 0^{n-r})$ with $0 \le r < n$, then $Y(\lambda) = Y(\Lambda) = \{\varepsilon_{n-r} - \delta_1\}$.
  - (b) If $\lambda = (s^n)$ with $0 < s < m$, then $Y(\lambda) = Y(\Lambda) = \{\varepsilon_n - \delta_{s+1}\}$.
  - (c) If $\lambda = (m^n)$, then $Y(\lambda) = \emptyset$ and $Y(\Lambda) = \{\varepsilon_n - \delta_1\}$.
  - (d) In all other cases $|Y(\lambda)| > 1$ and $|Y(\Lambda)| > 1$.
  - (e) If $|Y(\lambda)| = 1$ then $m$ divides $|\lambda|$ or $n$ divides $|\lambda|$.
- **Note**: For a hook-complement partition $\lambda = (m, s^{n-1})$ with $n \ge 2$ and $0 < s < m$, $\lambda$ has only **one** outer corner, namely $Y(\lambda) = \{\varepsilon_1 - \delta_{s+1}\}$ (since row $1$ has length $m$ and rows $2, \dots, n$ have length $s$, while columns $1, \dots, s$ have length $n$ and columns $s+1, \dots, m$ have length $1$). By Lemma 3.6, $x(\lambda)$ has a second zero entry at $\varepsilon_n - \delta_1$, so $|Y(\Lambda)| = 2 > 1$ while $|Y(\lambda)| = 1$; moreover, $|\lambda| = m + (n - 1)s$ need not be divisible by $m$ or $n$. Thus items (d) and (e) hold for $Y(\Lambda)$ (`|Y(\Lambda)| = 1`) rather than $Y(\lambda)$.
- **Counterexample witness**: `Papers.arxiv_2412_16259.erratum_dbc_counterexample` (`ExamplesAndConjectures.lean`) for $(n, m) = (3, 4)$ and $\lambda = (4, 3, 3)$, verifying `(outerCornerSet lam).card = 1`, `¬ (4 ∣ lam.card ∨ 3 ∣ lam.card)` (since $|\lambda| = 10$), and `(zeroEntrySet (partToSuperVec lam)).card = 2`.
- **Formalization**: Replacing $|Y(\lambda)| = 1$ with $|Y(\Lambda)| = 1$ in (d)–(e) yields the exact equivalence $|Y(\Lambda)| = 1 \iff \lambda \in \{(m^r, 0^{n-r}) \mid 0 \le r < n\} \cup \{(s^n) \mid 0 < s < m\} \cup \{(m^n)\}$, which implies $m \mid |\lambda|$ or $n \mid |\lambda|$ (`zeroEntrySet_singleton_iff` in `MainTheorem.lean`) and preserves the proof of Lemma 3.17 (`quotToSuperVec_unique_of_baseLambda0_shift`) intact.

## Source & Attribution

- **Title**: Young diagrams, deformed Calogero-Moser systems and Cayley graphs
- **Author**: Ian M. Musson
- **Copyright**: Copyright © 2024 Ian M. Musson (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2412.16259> (`arXiv:2412.16259v1`, submitted 2024-12-20)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legalcode: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided without warranties of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License.
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2412.16259.lean`, `Papers/arxiv_2412_16259/*.lean`, and `README.md`) is an AI-generated adaptation translating and formalizing the mathematical definitions, lemmas, propositions, theorems, and corollaries of the preprint in Lean 4; no endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Scope

All paper-specific declarations are isolated inside `namespace Papers.arxiv_2412_16259` and built on canonical shared `Mathlib` and `PaperLib` carriers (`PaperLib.Combinatorics.Digraph.Basic`, `PaperLib.CategoryTheory.Groupoid.SymmetricActionCayley`, `PaperLib.Algebra.LieSuperalgebra.WeylGroupoid`, and `PaperLib.Algebra.LieSuperalgebra.SergeevVeselovFiniteness`).

- **Sections 1–3 (Main Theorem, standard Lean axioms only)**: Verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Formalizes symmetric groupoids, groupoid actions, Cayley digraphs (`Digraph`), equivariant bijections (`IsEquivariantBijection` and `Digraph.Iso`), the Weyl groupoid $\mathfrak{T}_{\mathrm{iso}}$ of $\mathfrak{gl}(n \mid m)$, Young diagrams inside the $n \times m$ rectangle (`RectPartition`, bridged to `YoungDiagram`), upper border words (`BorderWord`), equivalence classes $[X \times \mathbb{Z}]$ and their groupoid action $\mathbb{F}$, the Sergeev–Veselov groupoid action $SV$ at parameter $\kappa = -m/n$ on $\mathbb{Z}^{n|m}$, the coprime hyperplane characterization and left inverse $a : \mathbf{O} \to X$, and the $\mathfrak{T}_{\mathrm{iso}}$-equivariant bijection $\hat{x} : [X \times \mathbb{Z}] \simeq \mathbf{O}$ inducing an isomorphism between the Cayley digraph of $\mathbb{F}$ on $[X \times \mathbb{Z}]$ and the Cayley digraph of $SV$ on the orbit $\mathbf{O}$ (Theorem 1.1).
- **Section 4 (Examples, Open Conjecture & Subgroupoid Finiteness)**:
  - Verifies the Subsection 2.4 commutative square (`example_rowIns_addCorner`) and the full $(n, m) = (2, 3)$ computation of Example 3.20 under standard Lean axioms.
  - Formalizes open Conjecture 4.1 explicitly via the `Prop` hypothesis `LieSuperalgebra.InfiniteOrbitConjecture` (`infiniteOrbit_int_of_conjecture`, `infiniteOrbit_tIso_of_conjecture`).
  - Recalls Theorem 4.2 (`sergeevVeselov_finiteness`) and proves finite-orbit restriction to proper subgroupoids $\mathfrak{T}_{\mathrm{iso}}^{n', m'}$ (Lemma 4.3, `subGroupoid_all_orbits_finite`) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via `LieSuperalgebra.sergeevVeselov_all_orbits_finite_iff` (Theorem 1.1 of A. N. Sergeev and A. P. Veselov, *Orbits and invariants of super Weyl groupoid*, Int. Math. Res. Not. IMRN (2017), no. 20, 6149–6167; via `LieSuperalgebra.svScaledAction_nat_all_orbits_finite_iff`).
- **Formalization notes**: Boundary-case discrepancies in `arXiv:2412.16259v1` (Lemma 2.8, Corollary 3.3, Lemmas 3.10 and 3.12, Corollary 3.13, and Lemma 3.16) are documented with standard-Lean-axiom Lean counterexample witnesses and sharp amended theorems in `## Formalization Notes`.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `LieSuperalgebra.InfiniteOrbitConjecture` (`PaperLib.Algebra.LieSuperalgebra.SergeevVeselovFiniteness`) for Conjecture 4.1 (`Papers.arxiv_2412_16259.infiniteOrbit_int_of_conjecture`, `Papers.arxiv_2412_16259.infiniteOrbit_tIso_of_conjecture`).

## Module Structure

| Module | Paper Section | Key Declarations (`Papers.arxiv_2412_16259.*`) |
| :--- | :--- | :--- |
| `PartitionsAndWords.lean` | Subsection 1.3, §2.2 | `RectPartition`, `RectPartition.toYoungDiagram`, `RectPartition.conjPart`, `RectPartition.IsInnerCorner`, `RectPartition.IsOuterCorner`, `RectPartition.removeCorner`, `RectPartition.addCorner`, `youngAction`, `RectPartition.rowDel`, `RectPartition.rowIns`, `RectPartition.colDel`, `RectPartition.colIns`, `hookPartition`, `RectPartition.IsReduced`, `RectPartition.outerPseudoCorner_rot` & `RectPartition.innerPseudoCorner_rot` (Lemma 2.4) |
| `BorderWords.lean` | Subsection 2.3 | `BorderWord`, `partToWord`, `wordToPart`, `borderWordEquiv`, `stepWord`, `rotNum`, `stepWord_partToWord_of_r` & `stepWord_partToWord_of_d` (Lemma 2.5), `WordIntRel`, `wordIntRel_iff` (Lemma 2.6 (a)) |
| `EquivClasses.lean` | Subsections 1.4, 2.3.2, 2.4 | `PartIntRel`, `PartIntQuot`, `mkPartIntClass`, `partIntRel_iff` (Lemma 2.6 (b)), `nuRootPerm`, `etaRootPerm`, `rotRoot`, `rowIns_outerCorner` & `colIns_outerCorner` (Lemma 2.8), `partToWord_addCorner`, `rotNum_swapWord_eq` |
| `EquivClassesCompat.lean` | Subsection 2.4 | `partIntRel_of_mk_eq`, `outerCorner_cycle_compat` |
| `EquivClassesPoset.lean` | Subsections 2.4–2.5 | `equivClassDomain`, `equivClassStep`, `equivClassStep_rowIns_eq`, `equivClassStep_colIns_eq`, `equivClassAction` (Theorem 2.9), `EquivClassLe`, `equivClassPartialOrder`, `equivClassLe_add_m`, `equivClassLe_add_n` (Lemma 2.11), `equivClassLe_archimedean` (Corollary 2.12) |
| `SergeevVeselovAction.lean` | Subsections 1.5, 2.1, 3.1–3.3 | `svHyperplane`, `svStep`, `svAction` (Eq. (1.12)), `svWeylActionℤ`, `svStep_rotVec_neg` (Eq. (2.4)), `baseLambda0`, `svOrbit`, `svMat`, `svMat_eq_iff` (Lemma 3.1), `completeResidues_svOrbit` & `completeResidues_svWeylOrbit` (Lemma 3.2), `svMat_at_most_one_zero` (Corollary 3.3), `partToSuperVec`, `partToSuperVec_cornerStep` (Lemma 3.4), `partToSuperVec_mem_svOrbit` & `baseLambda0_add_mul_mn_mem_svOrbit` (Corollary 3.5) |
| `CoprimeInverse.lean` | Subsections 3.4–3.5 | `partToSuperVec_mem_svHyperplane_pos_iff` (Lemma 3.6), `partToSuperVec_mem_svHyperplane_neg_iff` (Lemma 3.7), `svStep_row_zero_cases` (Lemma 3.8), `svStep_col_zero_cases` (Lemma 3.9), `outerCornerSet_addCorner` (Lemma 3.11), `leftInvPart`, `zeroSupportSet_svStep` (Lemma 3.10), `leftInvPart_svStep` (Lemma 3.12), `leftInvPart_partToSuperVec` (Corollary 3.13), `partToSuperVec_rowDel` (Eq. (3.22)), `partToSuperVec_colDel` (Eq. (3.23)) |
| `MainTheorem.lean` | Subsection 3.6 | `partIntToSuperVec` (Eq. (3.24)), `quotToSuperVec`, `quotToSuperVec_mem_equivClassDomain_iff` (Lemma 3.14), `quotToSuperVec_equivClassStep` (Lemma 3.15), `zeroEntrySet_singleton_iff` (Lemma 3.16), `quotToSuperVec_unique_of_baseLambda0_shift` (Lemma 3.17), `quotToSuperVec_injective_step` (Lemma 3.18), `quotToSuperVec_injective` & `quotToSuperVec_range_eq_svOrbit` (Theorem 3.19), `hatXEquiv`, `hatXEquiv_empty_zero`, `mainTheorem_equivariantBijection`, `mainTheorem_cayleyDigraphIso`, `isTransitiveAction_svOrbit`, & `isTransitiveAction_equivClassAction` (Theorem 1.1) |
| `ExamplesAndConjectures.lean` | §2.4, §3.6 Ex. 3.20, §4 | `example_rowIns_addCorner`, `example_E2_lambda0`, `example_E2_lambda1`, `example_E2_x31`, `example_E2_row_identity`, `example_E2_row_shift_lambda1`, `example_E2_col_identity` (Example 3.20), `infiniteOrbit_int_of_conjecture` & `infiniteOrbit_tIso_of_conjecture` (Conjecture 4.1), `sergeevVeselov_finiteness` (Theorem 4.2), `svParamAction` (`SV^{p, q}`), `svSubAction`, `subGroupoid_all_orbits_finite` (Lemma 4.3), plus formalization notes counterexamples and adjusted formulations |
