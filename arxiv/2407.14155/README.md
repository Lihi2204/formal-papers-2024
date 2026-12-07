# Disconnected Cliques in Derangement Graphs (`arXiv:2407.14155`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Sara Anderson, W. Riley Casper, Sam Fleyshman, and Matt Rathbun, *Disconnected Cliques in Derangement Graphs* (`arXiv:2407.14155`), based on the compiled source `s6proof.tex` (`1007` lines up to `\end{document}`).

## Source & Attribution

- **Title**: *Disconnected Cliques in Derangement Graphs*
- **Author(s)**: Sara Anderson, W. Riley Casper, Sam Fleyshman, Matt Rathbun
- **Copyright**: Copyright © 2024 Sara Anderson, W. Riley Casper, Sam Fleyshman, Matt Rathbun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.14155v1 (`arXiv:2407.14155v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizations in `Papers/arxiv-2407.14155/` are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no extra axioms or `sorry`s. All declarations live inside `namespace Papers.arxiv_2407_14155`.

Every compiled mathematical definition, proposition, lemma, theorem, corollary, and remark in `s6proof.tex` is formalized. Uncompiled TeX blocks (`\begin{comment}...\end{comment}` at `s6proof.tex:317-351` on maximal clique graphs and `%`-commented draft passages) are excluded. Three local statement discrepancies in the preprint are documented with formal counterexamples and sharp repairs in [Formalization Notes](#formalization-notes), allowing the entire downstream argument—including the nonexistence of disconnected maximal cliques in $X_6$ (`Papers.arxiv_2407_14155.not_exists_areDisconnected_fin6`) and the solution of Euler's 36 Officer Problem (`Papers.arxiv_2407_14155.not_exists_orthogonal_latinSquare_fin6`)—to be proved in full.

## Module Map

- [Papers/arxiv-2407.14155.lean](Papers/arxiv_2407_14155/): root module re-exporting all six components.
- [DerangementGraph.lean](Papers/arxiv_2407_14155/DerangementGraph.lean) (Section 2, `s6proof.tex:231-315`):
  - Derangement graph `derangementGraph N` on `Equiv.Perm (Fin N)` via `SimpleGraph.rightCayley`, `IsMaximalClique`, `AreDisconnected`, `OrderedMaximalClique`, `nearDerangements`, and `fixedPointCount`.
  - `card_eq_of_isMaximalClique` (`s6proof.tex:241-243`): every maximal clique in $X_N$ ($N \ge 1$) has $N$ elements (via Hall's Latin-rectangle completion theorem).
  - `rowClique` and `exists_orthogonal_not_areDisconnected_rowClique` (`s6proof.tex:283-285`): row-wise cliques fail to map orthogonal Latin squares to disconnected cliques.
  - `mul_inv_mem_nearDerangements_of_areDisconnected` (Lemma 2.3, `s6proof.tex:289-291`) and `gammaEquiv` (Theorem 2.4, `s6proof.tex:302-304`): bijection between orthogonal $N \times N$ Latin square pairs and disconnected ordered maximal cliques.
- [SpectralModular.lean](Papers/arxiv_2407_14155/SpectralModular.lean) (Sections 2.2–2.3, `s6proof.tex:353-518`):
  - `isEigenvector_lapMatrix_of_isIrreducible_algClosure` (Theorem 2.5, `s6proof.tex:371-375`) and `standardRepresentation_lapMatrix_eigenvalue` (`s6proof.tex:395-396`): Laplacian eigenvectors and standard-representation eigenvalue formula.
  - `projNat`, `projNatMap`, `doublyBalancedSubmodule`, `traceTransForm`, and exact dimensions `finrank_range_projNatMap_of_not_dvd`, `finrank_range_projNatMap_of_dvd_of_ne_two`, `finrank_range_projNatMap_of_char_two` (with disproof `not_paper_dim_projNat_formula` for Theorem 2.9 at `ZMod 2`, `N = 4`; see [Formalization Notes](#formalization-notes)).
  - `modular_obstruction` (Theorem 2.7, `s6proof.tex:435-440`) and `exists_nonClique_deps_of_areDisconnected`: modular dimension bound and non-clique dependency extraction.
- [SmallOrder34.lean](Papers/arxiv_2407_14155/SmallOrder34.lean) (Sections 3.1–3.2, `s6proof.tex:558-628`):
  - `cor_X3` (Corollary 3.1), `sum_mod3_eq_zero_of_one_mem_fin3`, and `exists_cor_X3_witness` for $X_3$.
  - `cor_X4` (Corollary 3.2), `card_inter_even_of_mod2_dep_fin4` (Equations (2)–(3)), `not_isFin4FourCycle_of_mod2_quad_fin4`, `eq_kleinFour_of_areDisconnected_fin4`, `eq_image_mul_right_of_areDisconnected_fin4`, `exists_three_mutually_disconnected_fin4`, `exists_three_mols_fin4`, and `card_le_three_mols_fin4` for $X_4$ and order-$4$ MOLS.
- [SmallOrder5.lean](Papers/arxiv_2407_14155/SmallOrder5.lean) (Section 3.3, `s6proof.tex:629-711`):
  - `cor_X5` (Corollary 3.3), `not_four_odd_derangements_fin5` (Lemma 3.4, `s6proof.tex:643-646`), and `not_odd_derangement_of_areDisconnected_fin5` (Lemma 3.5, `s6proof.tex:660-663`).
  - `not_forall_isMaximalClique_powers_fin5` (disproof for Lemma 3.6 at `s6proof.tex:673-678`; see [Formalization Notes](#formalization-notes)) and sharp repair `eq_powers_fiveCycle_of_areDisconnected_fin5`, plus `finrank_restrict_fixedPointCount_fin5` (`s6proof.tex:699-710`) and `exists_areDisconnected_fin5`.
- [Euler36Setup.lean](Papers/arxiv_2407_14155/Euler36Setup.lean) (Sections 4.1–4.2a, `s6proof.tex:712-844`):
  - `cor_X6` (Corollary 4.1, `s6proof.tex:718-724`), `IsModularQuad`, and `exists_isModularQuad_of_areDisconnected_fin6`.
  - `lem_allsix` (Lemma 4.2, `s6proof.tex:745-755`), `IsModularQuad.cycleType_ne_two_two_two` (Corollary 4.3, `s6proof.tex:801-804`), `IsModularQuad.{b1_mem,b2_mem,c1_mem,c2_mem}` (Lemma 4.4), `IsModularQuad.sigma_action` (Lemma 4.5), `IsModularQuad.exists_wlog_delta_a1_eq_b2` (Remark 4.6), and `IsModularQuad.cycleType_ne_two_four` (Corollary 4.7, `s6proof.tex:835-838`).
- [Euler36.lean](Papers/arxiv_2407_14155/Euler36.lean) (Section 4.2b, `s6proof.tex:847-921`):
  - `not_forall_cycleType_ne_three_three_of_isModularQuad` (disproof via `R₀` at `s6proof.tex:847-850`; see [Formalization Notes](#formalization-notes)), conjugacy/sign repair `IsModularQuad.eta_sign_eq_one_of_cycleType_three_three`, and clique-extension obstruction `IsModularQuad.not_cliques_of_cycleType_three_three`.
  - `IsModularQuad.cycleType_ne_six` (`s6proof.tex:876-879`), `not_exists_areDisconnected_fin6` (`s6proof.tex:916-918`), `not_exists_areDisconnected_orderedMaximalClique_fin6`, and `not_exists_orthogonal_latinSquare_fin6` (`s6proof.tex:919-921`).
- [Formalization Notes](#formalization-notes): formal counterexamples and repairs for the three statement discrepancies in the source preprint.

## Formalization Notes

All statements are checked against `s6proof.tex` (`arXiv:2407.14155`). Each counterexample and repair theorem below is formalized in `namespace Papers.arxiv_2407_14155` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Theorem 2.9: Characteristic-$2$ Correction to $\dim P_{\mathrm{nat}}(L^2(S_N))$ (`s6proof.tex:478-481`)

- **Compiled statement (`s6proof.tex:478-481`, proof at `s6proof.tex:493`)**: States that whenever $\mathrm{char}(\mathbb{F}) \mid N$, $\dim P_{\mathrm{nat}}(L^2(S_N)) = (N - 1)^2 - 2N + 4$, reasoning that the difference $R_1 - C_1$ of a row-ones matrix and a column-ones matrix does not lie in the doubly balanced subspace $V \subseteq M_N(\mathbb{F})$ so $\dim(V \cap V^\perp) = 2N - 3$.
- **Discrepancy**: When $\mathrm{char}(\mathbb{F}) = 2$ and $2 \mid N$, we have $-1 = 1$ and $N - 1 \equiv 1 \pmod 2$ in $\mathbb{F}$, so every row sum and column sum of $R_1 - C_1$ (denoted `rowConstMat F N 0 - colConstMat F N 0`, or $R_0 - C_0$, in $0$-indexed `Fin N` coordinates) equals $1 \in \mathbb{F}$. Thus $R_1 - C_1 \in V$, forcing $V \cap V^\perp = V^\perp$ of dimension $2N - 2$ instead of $2N - 3$, and lowering the image dimension by $1$ to $(N - 1)^2 + 3 - 2N$. In particular, over $\mathbb{F}_2$ (`ZMod 2`) at $N = 4$, the dimension is $4$ rather than $(4 - 1)^2 - 2 \cdot 4 + 4 = 5$ (and at $N = 2$ it is $0$).
- **Counterexample & repairs (`SpectralModular.lean`)**:
  - `Papers.arxiv_2407_14155.not_paper_dim_projNat_formula` disproves the universal formula at `F = ZMod 2`, `N = 4`, backed by `finrank_range_projNatMap_zmod2_fin4` (`= 4`) and `finrank_range_projNatMap_zmod2_fin2` (`= 0`).
  - `Papers.arxiv_2407_14155.finrank_range_projNatMap_of_dvd_of_ne_two` proves the exact formula $(N - 1)^2 + 4 - 2N$ under the sharp additional hypothesis `ringChar F ≠ 2`.
  - `Papers.arxiv_2407_14155.finrank_range_projNatMap_of_char_two` proves the exact formula $(N - 1)^2 + 3 - 2N$ when `ringChar F = 2` and `2 ∣ N`.
  - `Papers.arxiv_2407_14155.finrank_range_projNatMap_le_of_dvd` establishes the unified upper bound $\dim \mathrm{range}(P_{\mathrm{nat}}) \le (N - 1)^2 + 4 - 2N$ whenever `ringChar F ∣ N`, which suffices unchanged for `Papers.arxiv_2407_14155.modular_obstruction`.

### 2. Lemma 3.6: Omitted Disconnected-Partner Hypothesis in $X_5$ (`s6proof.tex:673-678`)

- **Compiled statement (`s6proof.tex:673-678`)**: States that if $C$ is a maximal clique in $X_5$ containing the identity, then $C = \{e, \sigma, \sigma^2, \sigma^3, \sigma^4\}$ for some $5$-cycle $\sigma$.
- **Discrepancy**: The statement omits the hypothesis that $C$ has a disconnected partner maximal clique $\tilde C$ (stated in the prose at `s6proof.tex:670-671` and used in line `680` of the proof). Without a disconnected partner, a maximal clique in $X_5$ containing $e$ can include odd derangements of cycle type $(2,3)$; in particular, the row-wise clique `(rowClique (LatinSquare.order5Rep 1)).toFinset` contains both $1$ and the odd permutation $(0\ 1)(2\ 3\ 4)$, so it cannot consist of powers of a $5$-cycle.
- **Counterexample & repairs (`SmallOrder5.lean`)**:
  - `Papers.arxiv_2407_14155.not_forall_isMaximalClique_powers_fin5` disproves the literal unguarded statement using `(rowClique (LatinSquare.order5Rep 1)).toFinset`.
  - `Papers.arxiv_2407_14155.eq_powers_fiveCycle_of_areDisconnected_fin5` proves the sharp statement under the disconnected-partner assumption `AreDisconnected (derangementGraph 5) C C'`.
  - `Papers.arxiv_2407_14155.exists_fiveCycle_translation_of_areDisconnected_fin5` deduces the simultaneous powers/translation characterization used for `finrank_restrict_fixedPointCount_fin5`.

### 3. Existence of $(3,3)$-Cycle Modular Quads in $S_6$ (Corollary 4.8, `s6proof.tex:847-863`)

- **Compiled statement (`s6proof.tex:847-850`, proof at `s6proof.tex:861-862`)**: Claims that no modular quad $R = \{e, \delta, \eta_1, \eta_2\}$ in $S_6$ can have $\delta$ of cycle type $(3,3)$, arguing that under $b_2 = \delta(a_1)$ the points $a_1, b_2 = \delta(a_1), c_2 = \delta^2(a_1), \delta(c_2) = \delta^3(a_1)$ are all distinct in $G$.
- **Discrepancy**: By definition, $G = \{c_1, c_2, b_2, \delta(c_2), \eta_1(b_2), \delta(\eta_1^{-1}(c_2))\}$, which need not contain $a_1$. Consequently, $\delta^3(a_1) = a_1$ is not excluded by $|G| = 6$. In fact, genuine $(3,3)$-cycle modular quads exist in $S_6$, witnessed explicitly (in `Fin 6`) by
  $$R_0 = \{1,\ \delta_0 = (0\ 1\ 2)(3\ 4\ 5),\ \eta_{1,0} = (1\ 4\ 5\ 2\ 3),\ \eta_{2,0} = (0\ 4\ 1\ 2\ 5)\}.$$
- **Counterexample & repairs (`Euler36.lean`)**:
  - `Papers.arxiv_2407_14155.isModularQuad_threeThreeCounterexample` and `threeThreeCounterexampleDelta_cycleType` verify that $R_0$ satisfies `IsModularQuad` with $\delta_0.\mathrm{cycleType} = \{3, 3\}$, and `Papers.arxiv_2407_14155.not_forall_cycleType_ne_three_three_of_isModularQuad` disproves the literal claim.
  - **Repair 1 (conjugacy classification & equal-sign lemma for $(6)$-cycle exclusion)**: `Papers.arxiv_2407_14155.IsModularQuad.exists_conj_threeThreeCounterexample_of_cycleType_three_three` shows that every $(3,3)$-cycle modular quad (or its inverse) is conjugate in $S_6$ to $R_0$, which implies `IsModularQuad.eta_sign_eq_one_of_cycleType_three_three` ($\mathrm{sign}(\eta_1) = \mathrm{sign}(\eta_2) = 1$). This restores the step at `s6proof.tex:883-884`: when $\delta$ is a $6$-cycle, $\eta_1 \eta_2^{-1}$ still cannot be a $(3,3)$-cycle, forcing $\mathrm{sign}(\eta_1) \ne \mathrm{sign}(\eta_2)$.
  - **Repair 2 (clique-extension obstruction)**: `Papers.arxiv_2407_14155.not_cliques_containing_threeThreeCounterexample` and `Papers.arxiv_2407_14155.IsModularQuad.not_cliques_of_cycleType_three_three` prove that no $(3,3)$-cycle modular quad can embed into disconnected maximal cliques $C, C'$ in $X_6$ with $1, \delta \in C$ and $\eta_1, \eta_2 \in C'$. Together with the $(2,2,2)$-, $(2,4)$-, and $(6)$-cycle exclusions, this yields `not_exists_areDisconnected_fin6` and `not_exists_orthogonal_latinSquare_fin6` in full.
