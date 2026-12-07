# Invariant Subspaces for Finite Index Shifts in Hardy Spaces (`arXiv:2411.01933`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Filippo Bracci and Eva A. Gallardo-Gutiérrez, *Invariant subspaces for finite index shifts in Hardy spaces*, `arXiv:2411.01933` (Annali della Scuola Normale Superiore di Pisa, final January 2026).

All compiled definitions, lemmas, propositions, theorems, corollaries, remarks, and examples in the paper are formally proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, with no external megatheorems.

## Overview of Formalized Results

For $d \ge 1$, let $\mathbb{H} = \bigoplus_{j=1}^d H^2(\mathbb{D})$ (`HardySum d`, realized as `PiLp 2 (fun _ : Fin d ↦ TauCeti.HardySpace)`) equipped with the forward shift $S$ (`shiftOp d`) acting coordinatewise by `TauCeti.hardyShift`, and let $H^\infty(\mathbb{D})$ be the canonical bounded holomorphic Banach algebra `Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)`.

- **Section 1 (Introduction)** — `Papers/arxiv_2411_01933/MainTheorems.lean`:
  - **Theorem 1.1** (`shiftInvariant_iff_detSpace`): characterization of every nonzero closed $S$-invariant subspace $N \subseteq \mathbb{H}$ as $\phi(\mathcal{Q}_\varphi \cap \mathcal{Q}_0)$ or $\phi \mathcal{Q}_\varphi$ for inner functions $\varphi, \phi \in H^\infty(\mathbb{D})$ and determinantal subspaces $\mathcal{Q}_\varphi$, $\mathcal{Q}_0$.
  - **Theorem 1.2** (`exists_strictly_between_of_isShiftInvariant`): every proper closed $S$-invariant subspace $N \subsetneq \mathbb{H}$ with $\dim N^\perp \ge 2$ is properly contained in a proper closed $S$-invariant subspace $M \subsetneq \mathbb{H}$.
  - **Corollary 1.3** (`exists_nontrivial_invariant_subspace_of_finite_defect`): every contraction $T : H \to H$ with finite defect index $\delta(T) = \dim \overline{(I - T^* T)H} < \infty$ on a complex Hilbert space $H$ of dimension at least $2$ (in particular, any separable Hilbert space of dimension $\ge 2$) admits a nontrivial closed $T$-invariant subspace.
  - **Joint non-vacuity witness** (`nonvacuity_main_theorems`) and **Proposition 4.2 Case-1 proof counterexample** (`prop_4_2_case1_unshifted_counterexample`; see `## Formalization Notes`).

- **Section 2 (Preliminaries)** — `Papers/arxiv_2411_01933/Preliminaries.lean`:
  - Shift and $H^\infty(\mathbb{D})$ multiplication operators (`shiftOp`, `mulOp`), inner divisibility (`InnerDivides`), inner greatest common divisors (`IsInnerGcd`, `innerGcd`, `AreCoprimeInner`), inner–outer factorization (`IsInnerOuterFactorization`, `innerPart`, `outerPart`, `outerPartHInfty`), **Lemma 2.1** (`exists_proper_inner_divisor`), and **Lemma 2.3** (`exists_seq_sum_mul_tendsto_gcd`).

- **Section 3 (Determinantal Operators, Rank, and Examples)**:
  - `Papers/arxiv_2411_01933/DeterminantalOps.lean`: matrix spaces `MatrixHInfty`, determinantal operators $L_{B,j,J}$ (`detOp`, `detOpFull`), **Lemma 3.3** (`detOp_comp_shiftOp`), **Corollary 3.4** (`isShiftInvariant_of_isDetSpace`, `isShiftInvariant_of_isDetSpaceZero`), inner gcd $\phi_A$ (`matrixInnerGcd`), reduced matrix $\hat A$ (`reducedMatrix`), and $\mathcal{N}_A$ (`subspaceNA`).
  - `Papers/arxiv_2411_01933/SingularRank.lean`: matrix rank over $H^\infty(\mathbb{D})$ (`HasMatrixRank`), Kronecker characterization (`hasMatrixRank_iff_kronecker`), **Remarks 3.9–3.10** (`hasMatrixRank_eq_full_iff_det_ne_zero`, `hasMatrixRank_zero_iff`, `hasMatrixRank_reducedMatrix_iff`), rank subspace $\mathcal{R}(A)$ (`rankSubspace`), **Lemma 3.12** (`isDetSpaceZero_rankSubspace`, `isShiftInvariant_rankSubspace`), good multi-indices (`goodRowSet`, `IsGoodMultiIndex`), and $\mathcal{N}_{A, J}$ (`subspaceNAJ`).
  - `Papers/arxiv_2411_01933/Examples.lean`: **Example 3.14** (`example_3_14`), **Example 3.18** (`example_3_18`), and **Example 3.19** (`example_3_19`).

- **Section 4 (Non-Maximality)** — `Papers/arxiv_2411_01933/NotMaximal.lean`:
  - **Proposition 4.1** (`exists_strictly_between_subspaceNAJ`): for singular $A$ of rank $1 \le k < d$ and good multi-index $J$, $\dim(\mathcal{N}_{A, J})^\perp = \infty$ and $\mathcal{N}_{A, J}$ is not maximal.
  - **Proposition 4.2** (`exists_strictly_between_subspaceNA`): for $\det A \not\equiv 0$ and $\dim(\mathcal{N}_A)^\perp \ge 2$, $\mathcal{N}_A$ is not maximal (with Case 1 proved via $M = L_{\hat A, d}^{-1}(\tilde\theta_j \varphi_1 H^2(\mathbb{D}))$; see `## Formalization Notes`).

- **Section 5 (Beurling–Lax Matrix)** — `Papers/arxiv_2411_01933/BeurlingLax.lean`:
  - $S$-inner operators (`IsSInnerOp`, `exists_isSInnerOp`), **Proposition 5.1** (`exists_isBeurlingLaxMatrix`, `exists_beurlingLax_matrix`), **Corollary 5.2** (`le_iff_inf_hInftySubmodule_le`), **Proposition 5.3** (`topologicalClosure_map_mulOp_outer`), and **Definition 5.4** (`IsBeurlingLaxMatrix`).

- **Section 6 (Structure Theorem)** — `Papers/arxiv_2411_01933/StructureTheorem.lean`:
  - **Theorem 6.1** (`structure_theorem_det_ne_zero`, `structure_theorem_det_eq_zero`) and **Remark 3.17** (`subspaceNAJ_eq_of_isGoodMultiIndex`).

- **Finite-Defect Contractions & Universality** — `Papers/arxiv_2411_01933/FiniteDefectISP.lean`:
  - Defect subspaces (`defectSubspace`, `defectIndex`), backward-shift universality for $C_{0\cdot}$ contractions of finite defect (`exists_isometry_intertwine_backwardShift`), and the full reduction (`exists_nontrivial_invariant_subspace_of_no_maximal`) across non-bijective, $C_{0\cdot}$, $C_{\cdot 0}$, and $C_{11}$ (via continuous functional calculus intertwining) cases.

## Module Structure

- `Papers/arxiv_2411_01933.lean` — Top-level export module.
- `Papers/arxiv_2411_01933/Preliminaries.lean` — Section 2 setup and inner/outer theory.
- `Papers/arxiv_2411_01933/DeterminantalOps.lean` — Section 3.0–3.1 determinantal operators and $\mathcal{N}_A$.
- `Papers/arxiv_2411_01933/SingularRank.lean` — Section 3.2 rank theory, $\mathcal{R}(A)$, and $\mathcal{N}_{A, J}$.
- `Papers/arxiv_2411_01933/Examples.lean` — Examples 3.14, 3.18, and 3.19.
- `Papers/arxiv_2411_01933/NotMaximal.lean` — Section 4 Propositions 4.1 and 4.2.
- `Papers/arxiv_2411_01933/BeurlingLax.lean` — Section 5 Beurling–Lax theorem and matrix representation.
- `Papers/arxiv_2411_01933/StructureTheorem.lean` — Section 6 Theorem 6.1 and Remark 3.17.
- `Papers/arxiv_2411_01933/FiniteDefectISP.lean` — Backward-shift universality and finite-defect ISP reduction.
- `Papers/arxiv_2411_01933/MainTheorems.lean` — Section 1 headline theorems, counterexample, and non-vacuity witnesses.

## Formalization Notes

All numbered statements (theorems, propositions, lemmas, corollaries, remarks, and examples) of Bracci and Gallardo-Gutiérrez, *Invariant subspaces for finite index shifts in Hardy spaces* (`arXiv:2411.01933`, `Bracci-Gallardo-Annali_della_Scuola_Normale_Superiore_di_Pisa-final__January_2026_.tex`) hold as stated (with the standard tacit hypothesis $\dim H \ge 2$ in Corollary 1.3). One intermediate step in the proof of Proposition 4.2 requires a minor adjustment:

### 1. Case 1 candidate in the proof of Proposition 4.2 (`Prop:NA-no-maximal2`)

- **Location**: `Bracci-Gallardo-Annali_della_Scuola_Normale_Superiore_di_Pisa-final__January_2026_.tex:692-698` (`arXiv:2411.01933`).
- **Note**: In Case 1 of the proof of Proposition 4.2, after decomposing $\varphi_A = \tilde\theta_j \theta_j$ where $\tilde\theta_j = \gcd(\varphi_A, I(\det \hat A^{J, S_j}))$ and choosing a non-invertible proper inner divisor $\varphi_1$ of $\theta_1$, the proof sets
  $$M := L_{\hat A, d}^{-1}(\varphi_1 H^2(\mathbb{D}))$$
  and asserts that $\varphi_1$ and $I(\det \hat A^{J, S_1})$ are coprime and that $e_1 \notin M$. However, coprimality holds between $\theta_1$ (hence $\varphi_1$) and the reduced cofactor inner part $I(\det \hat A^{J, S_1}) / \tilde\theta_1$, not necessarily with $I(\det \hat A^{J, S_1})$ itself, because $\tilde\theta_1$ and $\varphi_1$ may share a non-trivial inner factor.
- **Formalized counterexample**: `Papers.arxiv_2411_01933.prop_4_2_case1_unshifted_counterexample` (`Papers/arxiv_2411_01933/MainTheorems.lean`, proved under standard Lean axioms) exhibits $d = 2$ and $A = \begin{pmatrix} b & 1 \\ 0 & b^3 \end{pmatrix}$ (where $b$ is the single Blaschke factor vanishing at $0$), satisfying $\det A = b^4 \not\equiv 0$, $\mathcal{N}_A = L_{\hat A, 2}^{-1}(\varphi_A H^2(\mathbb{D}))$, and $\dim(\mathcal{N}_A)^\perp \ge 2$, together with $\varphi_1 = b$ dividing $\theta_2 \sim b^3$, for which $\varphi_1$ and $I(\det \hat A^{J, S_2}) \sim b$ are not coprime and $e_2 \in L_{\hat A, 2}^{-1}(\varphi_1 H^2(\mathbb{D}))$.
- **Formalization**: Setting $M := L_{\hat A, d}^{-1}(\tilde\theta_j \varphi_1 H^2(\mathbb{D}))$ restores every property needed in Case 1: $\tilde\theta_j \varphi_1$ divides $\tilde\theta_j \theta_j = \varphi_A$ (so $L_{\hat A, d}^{-1}(\varphi_A H^2(\mathbb{D})) \subseteq M$), $\varphi_1 e_j \in M \setminus L_{\hat A, d}^{-1}(\varphi_A H^2(\mathbb{D}))$, and $e_j \notin M$ by cancellation of $\tilde\theta_j$ and coprimality of $\theta_j$ with $I(\det \hat A^{J, S_j}) / \tilde\theta_j$. Proposition 4.2 itself is proved unmodified in `Papers.arxiv_2411_01933.exists_strictly_between_subspaceNA` (`Papers/arxiv_2411_01933/NotMaximal.lean`).

## Source & Attribution

- **Title**: *Invariant subspaces for finite index shifts in Hardy spaces*
- **Author(s)**: Filippo Bracci, Eva A. Gallardo-Gutiérrez
- **Copyright**: Copyright © 2026 Filippo Bracci, Eva A. Gallardo-Gutiérrez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.01933 (`arXiv:2411.01933v3`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
