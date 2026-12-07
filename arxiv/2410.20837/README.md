# Hybrid Logic of Strict Betweenness (`arXiv:2410.20837v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rafał Gruszczyński and Zhiguang Zhao, *Hybrid logic of strict betweenness* (`arXiv:2410.20837v1`).

## Source & Attribution

- **Title**: *Hybrid logic for strict betweenness* (LaTeX title: *Hybrid logic of strict betweenness*)
- **Author(s)**: Rafał Gruszczyński, Zhiguang Zhao
- **Copyright**: Copyright © 2024 Rafał Gruszczyński, Zhiguang Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.20837 (`arXiv:2410.20837v1`); arXiv math.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, theorems, and corollaries in Sections 2–7 and Appendix A of `arXiv:2410.20837v1`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or `sorry`s. Four minor statement discrepancies found in the source preprint are documented with counterexamples and repaired statements under [Formalization Notes](#formalization-notes) below.

## Section-to-Module Map

| Paper Section | Module | Summary |
| :--- | :--- | :--- |
| Section 2 & Appendix A | [`Betweenness.lean`](Papers/arxiv_2410_20837/Betweenness.lean) | Strict betweenness axioms `(B1)`–`(B9)`, frame classes `LBWE`, `DLBWE`, `CDLBWE`, `SCDLBWE`, Borsuk–Szmielew order correspondence, uniqueness up to duality, categoricity of `ℚ` and `ℝ`, and lexicographic product `ℝ ×_lex [0, 1]` |
| Section 3 | [`HybridSyntax.lean`](Papers/arxiv_2410_20837/HybridSyntax.lean) | Polyadic modal similarity types, Kripke frames, hybrid languages $\mathcal{L}_\tau$, $\mathcal{H}_\tau$, $\mathcal{H}_\tau(@)$, $\mathcal{H}_\tau(\mathsf{E})$, $\mathcal{H}_\tau(@, \mathsf{E})$, Tarskian semantics, and definability predicates |
| Section 4.1 (Constructions) | [`FrameConstructions.lean`](Papers/arxiv_2410_20837/FrameConstructions.lean) | Bounded morphisms, disjoint unions, generated subframes and submodels, ultrafilter extensions, and preservation/reflection of hybrid validity |
| Section 4.1 & Section 7.3 | [`GoldblattThomason.lean`](Papers/arxiv_2410_20837/GoldblattThomason.lean) | Polyadic hybrid and modal Goldblatt–Thomason theorems (Theorems 4.1, 4.8, 4.9; Lemmas 4.13, 4.14) and pure $\mathcal{H}_\beta(@, \mathsf{E})$ non-definability of `CDLBWE` (Theorem 7.12) |
| Section 4.2 | [`NonDefinability.lean`](Papers/arxiv_2410_20837/NonDefinability.lean) | Modal non-definability of `(B1)`, `(B3)`–`(B6)`, `LBWE`, and `DLBWE`, and $\mathcal{H}_\beta(@)$ non-definability of `(B8)` (Theorem 4.15, Corollary 4.16) |
| Section 5 | [`Definability.lean`](Papers/arxiv_2410_20837/Definability.lean) | Pure hybrid and modal correspondences `(HB1)`–`(HB8)` and `(HB2_m)`, pure `@`-definability of `LBWE` and `DLBWE`, and abstract relative-density equivalence (Theorem 5.1) |
| Section 6 | [`RelativeDensity.lean`](Papers/arxiv_2410_20837/RelativeDensity.lean) | Elimination of $\mathsf{E}$ and $@_i$ on `LBWE` (Theorem 6.1), modal relative-density characterization $\mathsf{C} p \to \mathsf{C}\mathsf{C} p$ (Theorem 6.2), and Sahlqvist–van Benthem correspondence with `(HB8')` |
| Section 7.1 & Section 7.2 (Calculus) | [`BhCalculus.lean`](Papers/arxiv_2410_20837/BhCalculus.lean) | Hilbert-style calculi `Bh` and `Bh+`, axioms `(HB1)`–`(HB7)`, `(HB8')`, `(D)`, derivation rules, soundness, and maximally consistent set theory (Lemmas 7.3, 7.4) |
| Section 7.2 (Completeness) | [`BhCompleteness.lean`](Papers/arxiv_2410_20837/BhCompleteness.lean) | Extended Lindenbaum Lemma, canonical named model, Existence and Truth Lemmas, and completeness of `Bh` for `DLBWE` and `ℚ` (Theorem 7.10, Corollary 7.11) |
| Section 7.3 & Section 7.4 (Soundness & Locality) | [`BhpSoundness.lean`](Papers/arxiv_2410_20837/BhpSoundness.lean) | Validity of `(D)` on `CDLBWE` (Lemma 7.13), iterated convexity `C C p → C p` (Lemma 7.17), rational locality sets `Λ_x`, `Σ_x`, `Π_x` (Lemma 7.16), finite disjunction splitting (Lemma 7.18), and consistency of `Λ_x ∪ Π_x` (Corollary 7.19) |
| Section 7.4 (Completeness) | [`BhpCompleteness.lean`](Papers/arxiv_2410_20837/BhpCompleteness.lean) | Dedekind-completed canonical model over `ℝ`, Truth Lemma (Lemma 7.21), completeness of `Bh+` for `CDLBWE` and `ℝ` (Theorem 7.22, Corollary 7.23), `L(CDLBWE) = L(ℝ)`, and non-definability of `SCDLBWE` |
| Umbrella | [`../arxiv-2410.20837.lean`](Papers/arxiv_2410_20837/) | Re-exports all 11 modules under `namespace Papers.arxiv_2410_20837` |

## Formalization Notes

The notes below document four minor statement discrepancies between the printed formulas in `main.tex` (`arXiv:2410.20837v1`, submitted 2024-10-28) and the intended mathematical statements used throughout the paper's proofs. Each entry is accompanied by a formalized counterexample on genuine frames or models satisfying the paper's standing assumptions, together with the repaired statement.

### 1. Missing boundary guards in the second-order continuity axiom `(B9)`

- **Source location**: Section 7.3, equation `(B9)` (`main.tex:1065–1070`).
- **Discrepancy**: The displayed axiom reads
  $$(\forall X, Y \in 2^W)\,[(\exists w \in W)(\forall x \in X)(\forall y \in Y)\, B(w, x, y) \to (\exists u \in W)(\forall x \in X)(\forall y \in Y)\, B(x, u, y)].$$
  Because strict betweenness satisfies `(B1)` ($B(x, u, y) \to \#(x, u, y)$), taking $X = \{x_0\}$ and $Y = \{y \mid B(w, x_0, y)\}$ forces any witness $u$ to satisfy $B(w, x_0, u)$ and hence $u \in Y$, yielding $B(x_0, u, u)$, contradicting `(B1)`. Consequently, no nonempty `LBWE` frame—in particular neither `DLBWE` nor $(\mathbb{R}, B_<)$—satisfies the literal formula.
- **Counterexamples**: `IsB9Literal`, `not_isB9Literal_of_isLBWE`, `not_isB9Literal_of_isDLBWE`, and `not_isB9Literal_real` in [`Betweenness.lean`](Papers/arxiv_2410_20837/Betweenness.lean).
- **Repaired statement**: Adding the standard Borsuk–Szmielew boundary guards $x \neq u \land y \neq u \to B(x, u, y)$ (`IsB9`) yields the intended Dedekind completeness axiom, satisfied by $(\mathbb{R}, B_<)$ (`isCDLBWE_betweenOfLt`, `isSCDLBWE_real`) and characterizing Dedekind-complete linear orders without endpoints (`exists_linearOrder_of_isCDLBWE`).

### 2. Standalone frame correspondence of `(HB4)` and `(HB5)` without `(B2)` / `(B4)`

- **Source location**: Section 5, equations `(HB4)` and `(HB5)` (`main.tex:749–750`).
- **Discrepancy**:
  - `(HB4)` ($@_j\langle B\rangle(i, k) \land @_k\langle B\rangle(j, l) \to @_j\langle B\rangle(i, l) \land @_k\langle B\rangle(i, l)$) enforces both outer transitivity `(B4)` and its secondary conjunct $B(x, y, z) \land B(y, z, u) \to B(x, z, u)$. On general 3-frames without outer symmetry `(B2)`, `(B4)` alone does not imply `(HB4)`.
  - `(HB5)` ($@_j\langle B\rangle(i, k) \land @_l\langle B\rangle(i, j) \to @_l\langle B\rangle(i, k) \land @_j\langle B\rangle(l, k)$) shares the left endpoint $i$ rather than the right endpoint $z$ of `(B5)` ($B(x, y, z) \land B(y, u, z) \to B(x, y, u)$). On general 3-frames without `(B2)` and `(B4)`, `(HB5)` neither follows from `(B5)` (even assuming `(B1)`–`(B3)`) nor implies `(B5)` (even assuming `(B1)`, `(B3)`, `(B4)`).
  - In the presence of `(B2)` (and `(B4)` for `(HB5)`), the equivalences hold, so the combined pure axiom set `(HB1)`–`(HB7)` still defines `LBWE` faithfully (`validOnFrameSet_lbweHybridAtAxioms_iff`).
- **Counterexamples**: `errata_isB4_not_validOnFrame_axHB4`, `errata_isB2_isB5_not_validOnFrame_axHB5`, and `errata_validOnFrame_axHB5_not_isB5` on `Fin 4` in [`Definability.lean`](Papers/arxiv_2410_20837/Definability.lean).
- **Repaired statements**: `validOnFrame_axHB4_iff_isB4_of_isB2` and `validOnFrame_axHB5_iff_isB5_of_isB2_isB4` state the conditional correspondences used to define `LBWE`, while the single-consequent formulas `BhFormula.axHB4Direct` and `BhFormula.axHB5Direct` characterize `(B4)` and `(B5)` unconditionally on all 3-frames (`validOnFrame_axHB4Direct_iff_isB4`, `validOnFrame_axHB5Direct_iff_isB5`).

### 3. Ordered interval condition in the definition of $\Sigma_x$

- **Source location**: Section 7.4, definition of $\Sigma_x$ (`main.tex:1152`), and downstream Lemma 7.18 (`\label{lem:for-completeness-of-R}`, `main.tex:1197–1203`) and Corollary 7.19 (`main.tex:1235–1237`).
- **Discrepancy**: The definition prints $\Sigma_x \coloneqq \{\langle B\rangle(\phi, \psi) \mid \text{there are } a, a' \text{ such that } a \Vdash \phi,\, a' \Vdash \psi \text{ and } x \lessdot (a, a')\}$, where $(a, a')$ denotes an ordered interval $a < x < a'$. Because $\langle B\rangle(\phi, \psi)$ is symmetric in $\phi$ and $\psi$ on $(\mathbb{Q}, B_<)$, a formula $\langle B\rangle(j, i)$ with $V(i) = \{1\}$ and $V(j) = \{2\}$ is local at $x = \sqrt{2}$ (since $1 < \sqrt{2} < 2$), yet admits no rational witnesses $a < \sqrt{2} < a'$ with $a \Vdash j$ and $a' \Vdash i$. On this rational model—with respect to which $\mathbf{B}_h^+$ is sound—the literal ordered definition `sigmaSetLiteral` refutes Lemma 7.18 at $n = 1$ and makes $\Lambda_{\sqrt{2}} \cup \Pi^{\mathrm{lit}}_{\sqrt{2}}$ inconsistent in Corollary 7.19.
- **Counterexamples**: `isSoundWrtModel_errata`, `bmod_nom_mem_lambdaSet_sqrt_two`, `bmod_nom_notMem_sigmaSetLiteral_sqrt_two`, `errata_not_lemma_7_18_literal`, `errata_bhpProvable_imp_disjBmod_piSetLiteral`, and `errata_not_consistent_lambdaSet_union_piSetLiteral` in [`BhpCompleteness.lean`](Papers/arxiv_2410_20837/BhpCompleteness.lean).
- **Repaired statement**: Replacing $a < x < a'$ with symmetric strict betweenness $B_<(a, x, a')$ (i.e., $a < x < a' \lor a' < x < a$, as used implicitly in the paper's proofs of Lemma 7.18 and Truth Lemma 7.21) gives `sigmaSet` in [`BhpSoundness.lean`](Papers/arxiv_2410_20837/BhpSoundness.lean), under which Lemma 7.18 (`exists_mem_sigmaSet_of_disjBmod_local`), Corollary 7.19 (`consistent_lambdaSet_union_piSet`), Truth Lemma 7.21 (`realMCS_truth_iff`), and Completeness Theorem 7.22 (`bhp_completeness`) hold.

### 4. Typographical slip in the definition of $B^\Gamma_+$

- **Source location**: Section 7.4, item (ii) defining $\mathfrak{F}^\Gamma_+$ (`main.tex:1252`).
- **Discrepancy**: The definition prints $B^\Gamma_+(\Gamma_x, \Gamma_y, \Gamma_z) \iff x < y < z \text{ or } z < x < y$, where the second disjunct swaps $x$ and $y$ compared with the standard order-betweenness relation $x < y < z \lor z < y < x$ from Section 2 (`main.tex:322`). As printed (`betweenOfLtTypo`), the relation fails outer symmetry `(B2)` (e.g., $(0, 1, 2)$) and outer transitivity `(B4)` (e.g., $(0, 1, 2, 1/2)$), so the resulting frame is not in `LBWE` or `CDLBWE`.
- **Counterexamples**: `betweenOfLtTypo`, `not_isB2_betweenOfLtTypo`, `not_isB4_betweenOfLtTypo`, `not_isLBWE_betweenOfLtTypo`, and `not_isCDLBWE_betweenOfLtTypo` in [`BhpCompleteness.lean`](Papers/arxiv_2410_20837/BhpCompleteness.lean).
- **Repaired statement**: Using the standard strict order betweenness `betweenOfLt` ($x < y < z \lor z < y < x$) yields the real frame $(\mathbb{R}, B_<) \in \mathrm{CDLBWE}$ (`isSCDLBWE_real`) and validates Truth Lemma 7.21 (`realMCS_truth_iff`) and Completeness Theorem 7.22 (`bhp_completeness`).
