# Lean 4 Formalization of *$m$-homotopic Distances in Digital Images* (`arXiv:2408.15596`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A Lean 4 formalization of Melih İs and İsmet Karaca, *"$m$-homotopic Distances in Digital Images"* (`arXiv:2408.15596`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` of Melih İs and İsmet Karaca, *"$m$-homotopic Distances in Digital Images"* (`arXiv:2408.15596`). Every item below is accompanied by a compiling Lean 4 counterexample on genuine `SimpleGraph` digital images and a sharp amended theorem in `Papers/arxiv-2408.15596/`.

### 1. Codomain Preconnectedness in Finiteness and Category Bounds (Corollary 3.3, Corollary 3.8, Corollary 3.11, Theorem 3.14)

- **Source statements (`main.tex` lines 192–194, 267–269, 290–292, 323–328)**:
  1. Corollary 3.3 states $\mathrm{D}_m(h, k) < \infty$ whenever $(A, \kappa_1)$ is finite and $\kappa_1$-connected, without assuming $(A', \lambda_1)$ is $\lambda_1$-connected.
  2. Corollary 3.8 states $\mathrm{D}_m(h, k) \le \mathrm{cat}_m(A, \kappa_1)$ without assuming the codomain $(B, \lambda_1)$ is connected (and without explicitly stating digital continuity of $h, k$).
  3. Corollary 3.11 states $\mathrm{D}_m(h, k) \le \mathrm{TC}^m(A, \kappa_1)$ without explicitly stating codomain preconnectedness and digital continuity of $h, k$.
  4. Theorem 3.14 states $\mathrm{cat}_m(h; \kappa_1, \lambda_1) = \mathrm{D}_m(h, c)$ for any digitally $(\kappa_1, \lambda_1)$-continuous map $h : A \to A'$, without assuming $(A', \lambda_1)$ is connected.
- **Note**: When the codomain has multiple connected components, constant maps into distinct components are not digitally homotopic even on a single-point domain $A = \{0\} \subseteq \mathbb{Z}^1$, so $\mathrm{D}_m(h, k) = \infty$ while $\mathrm{cat}_m(A, c_1) = 0$, $\mathrm{TC}^m(A, c_1) = 0$, and $\mathrm{cat}_m(\mathrm{id}_B) \le 1 < \infty = \mathrm{D}_m(\mathrm{id}_B, c_{b_0})$ on $B = \{0, 2\} \subseteq \mathbb{Z}^1$.
- **Lean counterexamples & amended theorems**:
  - Counterexamples: `exists_finite_connected_domain_digitalMDist_eq_top`, `not_digitalMDist_le_digitalMCat_of_disconnected_codomain`, and `exists_disconnected_digitalMapMCat_ne_digitalMDist_const` in `Papers/arxiv-2408.15596/MHomotopicDistance.lean`.
  - Amended theorems: `digitalMDist_lt_top_of_finite`, `digitalMDist_le_digitalMCat`, `digitalMDist_le_digitalMTC` (Corollary 3.11), and `digitalMapMCat_eq_digitalMDist_const` in `Papers/arxiv-2408.15596/MHomotopicDistance.lean` (and `digitalHigherMDist_le_digitalMCat` in `Papers/arxiv-2408.15596/HigherMHomotopicDistance.lean`, generalizing Proposition 4.8 from connected to preconnected codomains), adding `hconn : μ.Preconnected` (and `DigitalContinuous` hypotheses on $h, k$ in `digitalMDist_le_digitalMCat` and `digitalMDist_le_digitalMTC`).

### 2. Zero-Distance Characterization (`main.tex` line 182)

- **Source statement**: Section 3.1 states $\mathrm{D}_m(h, k) = 0 \iff h \simeq_{\kappa_1, \lambda_1} k$.
- **Note**: By definition, $\mathrm{D}_m(h, k) = 0$ is equivalent to $h$ and $k$ being digitally $m$-homotopic (`DigitalMHomotopic m κ μ h k`). On the $8$-point digital circle $(C_8, c_1) \subseteq \mathbb{Z}^2$ with $m = 1$, every map out of a finite $1$-dimensional complex into $C_8$ is nullhomotopic, so $\mathrm{D}_1(\mathrm{id}_{C_8}, c_{p_0}) = 0$, whereas $\mathrm{id}_{C_8}$ is not digitally $(c_1, c_1)$-homotopic to $c_{p_0}$ because $(C_8, c_1)$ has discrete winding number $1 \ne 0$.
- **Lean counterexample & amended theorems**:
  - Counterexample: `digitalMDist_one_id_const_digitalCircleEight_counterexample` in `Papers/arxiv-2408.15596/MHomotopicDistance.lean`.
  - Amended theorems: `digitalMDist_eq_zero_iff` (equivalence with `DigitalMHomotopic`) and `digitalMDist_eq_zero_iff_digitalHomotopic_of_iso_complex` (equivalence with full `DigitalHomotopic` when $(A, \kappa)$ is isomorphic to a finite $m$-dimensional Kong complex).

### 3. Existential vs. Universal Quantification over Local Motion-Planning Maps (Definition 3.9, Definition 3.17)

- **Source statements (`main.tex` lines 271–273 and 365–367)**: Definition 3.9 and Definition 3.17 write *"for each digitally continuous map $s_j : X_j \subseteq A \times A \to A^{[0, z]_{\mathbb{Z}}}$"*.
- **Note**: Quantifying universally over all digitally continuous maps $s_j$ fails even on the diagonal $U = \{(x, x) : x \in C_8\} \subseteq C_8 \times C_8$ at $m = 2$, $z = 0$ by taking $s_j$ to be the constant path at $p_0$, whereas the proof of Theorem 3.18 (line 396) constructs a *single* lift $K'$ (hence a single local section $s_j$).
- **Lean counterexample & amended definition**:
  - Counterexample: `not_hasLiteralUnivMTCSectionOn_diagonal_digitalCircleEight` in `Papers/arxiv-2408.15596/MHomotopicDistance.lean`.
  - Amended definition: `HasDigitalMapMTCSectionOn` in `Papers/arxiv-2408.15596/Defs.lean` uses existential quantification `∃ z s, ...`.

### 4. Map $m$-Category Upper Bound for Binary Distance (Corollary 3.15)

- **Source statement**: Corollary 3.15 states $\mathrm{D}_m(h, k) \le \mathrm{cat}_m(h; \kappa_1, \lambda_1)$ for arbitrary digitally continuous maps $h, k : A \to A'$.
- **Note**: Taking $h = c_{p_0}$ and $k = \mathrm{id}_{C_8}$ on $(C_8, c_1)$ at $m = 2$ yields $\mathrm{cat}_2(c_{p_0}) = 0$, whereas $\mathrm{D}_2(c_{p_0}, \mathrm{id}_{C_8}) \ge 1$ because $C_8$ is not $c_1$-contractible.
- **Lean counterexample & amended theorems**:
  - Counterexample: `not_digitalMDist_le_digitalMapMCat_digitalCircleEight` in `Papers/arxiv-2408.15596/MHomotopicDistance.lean`.
  - Amended theorems: `digitalMDist_le_digitalMapMCat_of_digitalMNullhomotopic` (when $k$ is digitally $m$-nullhomotopic into a preconnected target) and `digitalMDist_add_one_le_mul_digitalMapMCat` ($\mathrm{D}_m(h, k) + 1 \le (\mathrm{cat}_m(h) + 1)(\mathrm{cat}_m(k) + 1)$).

### 5. Sectional vs. Domain-Product Fibration $m$-Complexity (Theorem 3.18, Corollary 3.19, Corollary 4.9, Corollary 4.10)

- **Source statements (`main.tex` lines 371–403, 540–552)**: Theorem 3.18 proves $\mathrm{TC}^m(h; \kappa_1, \lambda_1) = \mathrm{D}_m(h \circ \pi_1, \pi_2)$ on $A \times A'$ (written $h \circ \mathrm{pr}_1, h \circ \mathrm{pr}_2$ in the display equation, while the proof lines 380–397 operate on $X_j \subseteq A \times A'$ with projections $\pi_1 : A \times A' \to A$ and $\pi_2 : A \times A' \to A'$), and Corollary 3.19 deduces $\mathrm{D}_m(h, k) \le \mathrm{TC}^m(h; \kappa_1, \lambda_1)$. Similarly, Corollary 4.9 states $n\text{-}\mathrm{TC}^m(h; \kappa_1, \lambda_1) = \mathrm{D}_m(h \circ \mathrm{pr}_1, \dots, h \circ \mathrm{pr}_n)$ with domain $A \times A$ in the display text, and Corollary 4.10 states $n\text{-}\mathrm{TC}^m(h; \kappa_1, \lambda_1) \le n\text{-}\mathrm{TC}(h; \kappa_1, \lambda_1)$ (cf. Definition 2.6).
- **Note**: Theorem 3.18 and Corollary 3.19 hold for Pavešić's sectional complexity `digitalMapMTC` on $E \times B$, whereas the domain-product invariant `digitalDomMapMTC` $= \mathrm{D}_m(h \circ \mathrm{pr}_1, h \circ \mathrm{pr}_2)$ on $E \times E$ vanishes for the periodic covering fibration $w \colon (\mathbb{Z}, c_1) \to (C_8, c_1)$ at $m = 2$ (because $\mathbb{Z}$ is $1$-dimensional) and therefore does not bound $\mathrm{D}_m(h, k)$ in general. In the higher case, Corollary 4.9 is formalized for $2 \le n$ using the sectional invariant `digitalHigherMapMTC m n κ μ h` on $E \times B^{n-1}$ (`E × (Fin (n - 1) → B)`), while Corollary 4.10 is formalized both for the domain-product invariant `digitalDomHigherMapMTC` matching Definition 2.6 (`digitalDomHigherMapMTC_le_digitalDomHigherMapTC`) and for `digitalHigherMTC` (`digitalHigherMTC_le_digitalHigherTC`).
- **Lean counterexamples & amended theorems**:
  - Counterexamples: `digitalDomMapMTC_ne_digitalMapMTC_digitalCircleEightCover` and `not_digitalMDist_le_digitalDomMapMTC_digitalCircleEightCover` in `Papers/arxiv-2408.15596/MHomotopicDistance.lean`.
  - Amended theorems: `digitalMapMTC_eq_digitalMDist_of_isDigitalFibration`, `digitalMDist_le_digitalMapMTC_of_isDigitalFibration`, `digitalDomMapMTC_le_digitalMapMTC_of_isDigitalFibration`, and `digitalDomMapMTC_eq_digitalMapMTC_of_section` in `Papers/arxiv-2408.15596/MHomotopicDistance.lean`; `digitalHigherMapMTC_eq_digitalHigherMDist_of_isDigitalFibration`, `digitalDomHigherMapMTC_le_digitalDomHigherMapTC`, and `digitalHigherMTC_le_digitalHigherTC` in `Papers/arxiv-2408.15596/HigherMHomotopicDistance.lean`.

### 6. Codomain Adjacency-Dominance Index (`main.tex` lines 459–465)

- **Source statement**: Section 4.1 states that if $h_i, k_i : (A, \kappa) \to (A', \lambda_i)$ satisfy $\lambda_n \ge_d \lambda_{n-1} \ge_d \dots \ge_d \lambda_1$ and $h_i \simeq_{\kappa, \lambda_i} k_i$ for each $i \in \{1, \dots, n\}$, then $\mathrm{D}_m(h_1, \dots, h_n; \kappa, \lambda_i) \le \mathrm{D}_m(k_1, \dots, k_n; \kappa, \lambda_n)$.
- **Note**: For $l < i$, $\lambda_i \ge_d \lambda_l$ dominates in the opposite direction to codomain weakening, so $h_l \simeq_{\kappa, \lambda_l} k_l$ does not imply $h_l \simeq_{\kappa, \lambda_i} k_l$ when $i > 1$. On $Q_4 = [0, 1]_{\mathbb{Z}}^2$ at $m = 2, n = 2$ with $\lambda_2 = c_1 \ge_d c_2 = \lambda_1$, $h = (\mathrm{id}_{Q_4}, c_{(0,0)})$, and $k = (c_{(0,0)}, c_{(0,0)})$, we have $h_l \simeq_{c_1, \lambda_l} k_l$ for $l = 1, 2$ and $\mathrm{D}_2(k_1, k_2; c_1, \lambda_2) = 0$, whereas $\mathrm{D}_2(h_1, h_2; c_1, \lambda_2) \ge 1$ by $c_1$-rigidity of $Q_4$. At $i = 1$ (and for any codomain adjacency $\lambda_*$ dominated by every $\lambda_l$), $\lambda_l \ge_d \lambda_1$ holds for all $l$ and the inequality holds unconditionally.
- **Lean counterexample & amended theorem**:
  - Counterexample: `not_digitalHigherMDist_le_of_digitalDominates_right_top` in `Papers/arxiv-2408.15596/HigherMHomotopicDistance.lean`.
  - Amended theorem: `digitalHigherMDist_le_of_digitalDominates_right`.

### 7. Arity Monotonicity of $n\text{-}\mathrm{TC}^m$ (`main.tex` line 515)

- **Source statement**: Section 4.2 sets $1\text{-}\mathrm{TC}^m(A, \kappa_1) = 1$ and writes $(n + 1)\text{-}\mathrm{TC}^m(A, \kappa_1) \ge n\text{-}\mathrm{TC}^m(A, \kappa_1)$.
- **Note**: For every $n \ge 2$, $(n + 1)\text{-}\mathrm{TC}^m(A, \kappa) \ge n\text{-}\mathrm{TC}^m(A, \kappa)$ holds unconditionally, whereas for $n = 1$ and any nonempty digitally contractible $(A, \kappa)$ we have $1\text{-}\mathrm{TC}^m(A, \kappa) = 1 > 0 = 2\text{-}\mathrm{TC}^m(A, \kappa)$.
- **Lean counterexamples & amended theorems**:
  - Counterexamples: `not_digitalHigherMTC_one_le_two_of_digitalContractible` and `not_digitalHigherMTC_one_le_two_digitalIntervalGraph` (on $[0, 1]_{\mathbb{Z}}$) in `Papers/arxiv-2408.15596/HigherMHomotopicDistance.lean`.
  - Amended theorems: `digitalHigherMTC_mono` and `digitalHigherMTC_le_succ` in `Papers/arxiv-2408.15596/HigherMHomotopicDistance.lean` (for $2 \le n_1 \le n_2$).

## Source & Attribution

- **Title**: *$m-$homotopic Distances in Digital Images*
- **Author(s)**: Melih İs, İsmet Karaca
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2408.15596 (`arXiv:2408.15596v1`); arXiv math.AT (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all formalizable definitions, propositions, theorems, and corollaries across Sections 2–4 of `arXiv:2408.15596` (Section 1 is introductory background and Section 5 outlines open directions), stated on Mathlib's `SimpleGraph` carrier and reusable `PaperLib.Topology.Digital` foundations, and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Reusable digital topology foundations (`PaperLib.Topology.Digital`)**:
  - `PaperLib.Topology.Digital.Basic`: Kong grid adjacencies $c_p$ on $\mathbb{Z}^r$, digital intervals $[a, b]_{\mathbb{Z}}$, Boxer's adjacency dominance $\ge_d$, generalized normal products $\mathrm{NP}_u$ and indexed strong products, the Boxer–Karaca maximal Kong product isomorphism $c_{r_1} \boxtimes c_{r_2} \cong c_{r_1 + r_2}$ with strictness counterexample on $[0, 1]_{\mathbb{Z}}^2 \times [0, 1]_{\mathbb{Z}}$, digital continuity, digital isomorphisms, Lupton–Oprea–Scoville function spaces $B^A$, and the exponential isomorphism $B^{A \times C} \cong (B^C)^A$.
  - `PaperLib.Topology.Digital.Homotopy`: $z$-step digital homotopies over $[0, z]_{\mathbb{Z}}$, nullhomotopy, contractibility, digital homotopy and fiber homotopy equivalences, path-space currying, and Ege–Karaca digital fibrations.
  - `PaperLib.Topology.Digital.DigitalCircle`: nullhomotopy of maps out of finite $1$-dimensional Kong complexes, discrete winding number and non-contractibility of $(C_8, c_1)$, $c_1$-rigidity vs. $c_2$-contractibility of $[0, 1]_{\mathbb{Z}}^2$, and the periodic wrapping digital fibration $(\mathbb{Z}, c_1) \to (C_8, c_1)$.
  - `PaperLib.Topology.Digital.HomotopicDistance`: $\mathbb{N} \cup \{\infty\}$-valued (`ℕ∞`) classical digital homotopic distance, digital Lusternik–Schnirelmann category, Farber/higher digital topological complexity, and Pavešić sectional map complexity.
- **Paper-specific formalization (`Papers.arxiv_2408_15596`)**:
  - `Papers/arxiv-2408.15596/Defs.lean`: digital $m$-homotopy (`DigitalMHomotopic`), digital $m$-nullhomotopy (`DigitalMNullhomotopic`), dimension antitonicity (`DigitalMHomotopic.anti_dim`), higher and binary digital $m$-homotopic distance (`digitalHigherMDist`, `digitalMDist`), digital $m$-LS category (`digitalMapMCat`, `digitalMCat`), digital $m$-topological complexity (`digitalMapMTC`, `digitalMTC`, `digitalHigherMTC`, `digitalDomHigherMapMTC`, `digitalDomMapMTC`), and digital ($m$- / fiber $m$-)homotopy equivalences (`DigitalMHomotopyEquiv`, `DigitalFiberMHomotopyEquiv`).
  - `Papers/arxiv-2408.15596/MHomotopicDistance.lean`: Section 3 results on binary digital $m$-homotopic distance, $\mathrm{D}_m \le \mathrm{D}$, finiteness on finite domains into preconnected targets, homotopy invariance, composition inequalities, $\mathrm{cat}_m \le \mathrm{cat}$, $\mathrm{TC}^m \le \mathrm{TC}$, $\mathrm{TC}^m(A, \kappa) = \mathrm{D}_m(\mathrm{pr}_1, \mathrm{pr}_2)$, the sandwich chain $\mathrm{D}_m(h, k) \le \mathrm{cat}_m(A, \kappa) \le \mathrm{TC}^m(A, \kappa) \le \mathrm{cat}_m(A \times A, \kappa \boxtimes \kappa)$, $\mathrm{cat}_m(\Delta) = \mathrm{cat}_m(A, \kappa)$, fibration complexity $\mathrm{TC}^m(h; \kappa, \mu) = \mathrm{D}_m(h \circ \mathrm{pr}_1, \mathrm{pr}_2)$, and sharpness counterexamples.
  - `Papers/arxiv-2408.15596/HigherMHomotopicDistance.lean`: Section 4 results on higher digital $m$-homotopic distance, permutation/swap symmetry, zero-distance and tuple-length monotonicity, left/right composition bounds, $\mathrm{D}_m \le \mathrm{D}$, codomain and domain adjacency-dominance monotonicity, arity monotonicity of $n\text{-}\mathrm{TC}^m$ for $n \ge 2$, $\mathrm{D}_m \le n\text{-}\mathrm{TC}^m$ and $\mathrm{D}_m \le \mathrm{cat}_m$, higher sectional map $m$-complexity for fibrations, homotopy-commutative square invariance, homotopy invariance of $\mathrm{cat}_m$, $\mathrm{TC}^m$, and $n\text{-}\mathrm{TC}^m$, and digital fiber $m$-homotopy invariance of $n\text{-}\mathrm{TC}^m$.
  - `Papers/arxiv-2408.15596.lean`: root umbrella module exporting the complete formalization.

## Source Mapping (`arXiv:2408.15596`)

| Source Section / Label | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Definitions 2.1, 2.4, 2.6; Propositions 2.2, 2.5; Theorem 2.3) | `PaperLib.Topology.Digital.Basic`, `Homotopy`, `HomotopicDistance`; `Defs.lean` | `kongAdj`, `DigitalDominates`, `npProd`, `strongPi`, `kongAdjStrongProdIso`, `DigitalContinuous`, `digitalFnGraph`, `digitalFnCurryIso`, `DigitalHomotopic`, `IsDigitalFibration`, `DigitalMHomotopic`, `digitalHigherTC` |
| Section 3.1 (Definition 3.1; Theorem 3.2; Corollary 3.3; Propositions 3.4, 3.5) | `Defs.lean`, `MHomotopicDistance.lean` | `digitalMDist`, `digitalMDist_comm`, `digitalMDist_eq_zero_iff`, `digitalMDist_le_digitalDist`, `digitalMDist_lt_top_of_finite`, `digitalMDist_congr`, `digitalMDist_comp_left_le`, `digitalMDist_comp_right_le` |
| Section 3.2 (Definitions 3.6, 3.9, 3.13, 3.17; Theorems 3.7, 3.10, 3.14, 3.18; Corollaries 3.8, 3.11, 3.12, 3.15, 3.19; Proposition 3.16) | `Defs.lean`, `MHomotopicDistance.lean` | `digitalMCat`, `digitalMapMCat`, `digitalMTC`, `digitalMapMTC`, `digitalMCat_eq_digitalMDist_id_const`, `digitalMDist_le_digitalMCat`, `digitalMTC_eq_digitalMDist_fst_snd`, `digitalMDist_le_digitalMCat_le_digitalMTC_le_prod`, `digitalMapMCat_diag`, `digitalMapMTC_eq_digitalMDist_of_isDigitalFibration`, `digitalMDist_le_digitalMapMTC_of_isDigitalFibration` |
| Section 4.1 (Definition 4.1; Propositions 4.2, 4.4, 4.5; Theorem 4.3) | `Defs.lean`, `HigherMHomotopicDistance.lean` | `digitalHigherMDist`, `digitalHigherMDist_perm`, `digitalHigherMDist_eq_zero_iff_chain`, `digitalHigherMDist_init_le`, `digitalHigherMDist_congr`, `digitalHigherMDist_comp_left_le`, `digitalHigherMDist_comp_right_le`, `digitalHigherMDist_le_digitalHigherDist`, `digitalHigherMDist_le_of_digitalDominates_right`, `digitalHigherMDist_le_of_digitalDominates_left` |
| Section 4.2 (Definition 4.6; Propositions 4.7, 4.8, 4.13; Corollaries 4.9, 4.10, 4.12; Theorem 4.11) | `Defs.lean`, `HigherMHomotopicDistance.lean` | `digitalHigherMTC`, `digitalHigherMTC_mono`, `digitalHigherMDist_le_digitalHigherMTC`, `digitalHigherMDist_le_digitalMCat`, `digitalHigherMapMTC`, `digitalHigherMapMTC_eq_digitalHigherMDist_of_isDigitalFibration`, `digitalHigherMTC_le_digitalHigherTC`, `digitalHigherMDist_eq_of_digitalHomotopyEquiv`, `DigitalHomotopyEquiv.digitalMCat_eq`, `DigitalHomotopyEquiv.digitalMTC_eq`, `DigitalHomotopyEquiv.digitalHigherMTC_eq`, `DigitalFiberMHomotopyEquiv.digitalHigherMTC_eq` |

## Source Notes & Formalization Notes

Seven subtle hypothesis or quantifier discrepancies in `arXiv:2408.15596` are documented in `## Formalization Notes` with compiling Lean counterexamples and sharp amended theorems.
