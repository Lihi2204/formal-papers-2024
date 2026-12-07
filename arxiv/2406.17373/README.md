# Covering $B_X$ by finitely many convex sets (`arXiv:2406.17373`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Matias Raja, *Covering $B_X$ by finitely many convex sets* (`arXiv:2406.17373`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor statement discrepancies identified while formalizing Matias Raja, *Covering $B_X$ by finitely many convex sets* (`arXiv:2406.17373`, compiled source `main.tex`, dated February 2025, staged 2025-03-04). All four items are localized boundary or hypothesis omissions that do not affect the main theorems of the paper; each is accompanied by a machine-checked counterexample in Lean 4 on the paper's intended Banach-space carriers.

### 1. Lemma 2.4 (`\label{tech_2}`, `main.tex`, lines 131–142): Regular-Closedness / Convexity Hypothesis

- **Source statement**: "Let $A \subset X$ be a closed set with nonempty interior. If $A$ is covered by finitely many convex closed sets $(A_j)_{j=1}^k$, then $A$ is covered by those among $(A_j)_{j=1}^k$ with nonempty interior."
- **Note**: The proof applies Baire's theorem to conclude that $\bigcup_{j=1}^k A_j^{\circ}$ is dense in $A$, which holds on $A^{\circ}$ and therefore on $\overline{A^{\circ}}$, but fails at points of $A \setminus \overline{A^{\circ}}$ (for example, an isolated point of $A$). Thus the literal statement requires $A \subseteq \overline{A^{\circ}}$ (regular closedness), which is automatically satisfied whenever $A$ is convex with nonempty interior (such as $A = B_X$ in every application in the paper).
- **Counterexample**: In the infinite-dimensional Hilbert space $\ell_2(\mathbb{N})$, let $A = B_{\ell_2} \cup \{2 e_0\}$, $A_0 = B_{\ell_2}$, and $A_1 = \{2 e_0\}$. Then $A$ is closed with nonempty interior, $A_0$ and $A_1$ are closed convex sets covering $A$, yet $A_1$ has empty interior and $2 e_0 \notin A_0$. Machine-checked in `Papers.arxiv_2406_17373.erratumTech2_counterexample` (`Defs.lean`).
- **Formalized statement**: We prove both the general topological regular-closed criterion `subset_biUnion_interior_nonempty_of_subset_closure_interior` (under $A \subseteq \overline{A^{\circ}}$) and the convex specialization `convex_subset_biUnion_interior_nonempty` / `convex_subset_iUnion_interior_nonempty_fin` (`Defs.lean`).

### 2. Lemma 3.1 (`\label{lema_BL}`, `main.tex`, lines 149–154): Dimension Condition $N \ge 2$

- **Source statement**: For a $\tau$-Lipschitz function $f$ on $\mathbb{S}^{N-1} \subset \mathbb{R}^N$ and $0 < \varepsilon < \tau / 2$, there exist an $n$-dimensional subspace $F \subset \mathbb{R}^N$ with $n \ge C N \varepsilon^2 / (|\log(\varepsilon/\tau)| \tau^2)$ (for a universal constant $C > 0$) and $\lambda_0 \in \mathbb{R}$ such that $\lambda_0 - \varepsilon \le f(x) \le \lambda_0 + \varepsilon$ on $F \cap \mathbb{S}^{N-1}$.
- **Note**: The statement omits the ambient-dimension condition $N \ge 2$ (as does the quoted formulation when read literally for $N = 1$). When $N = 1$, the lower bound $C \cdot 1 \cdot \varepsilon^2 / (|\log(\varepsilon/\tau)| \tau^2)$ is strictly positive for any $C > 0$, forcing $n = 1$ and $F = \mathbb{R}^1$, where $\mathbb{S}^0 = \{-1, 1\}$ is disconnected.
- **Counterexample**: For $N = 1$, any $C > 0$, any $\tau > 0$, and any $0 < \varepsilon < \tau / 2$, the $\tau$-Lipschitz function $f(x) = \tau x_0$ satisfies $|f(1) - f(-1)| = 2\tau > 2\varepsilon$, so no $1$-dimensional subspace $F \le \mathbb{R}^1$ and $\lambda_0 \in \mathbb{R}$ can achieve $|f(x) - \lambda_0| \le \varepsilon$ on $F \cap \mathbb{S}^0$. Machine-checked in `EuclideanSpace.exists_lipschitzOn_sphere_fin_one_not_concentrated` (`SphericalConcentration.lean`) and `Papers.arxiv_2406_17373.erratumLemma31_fin_one_counterexample` (`HighDimBalls.lean`).
- **Formalized statement**: Formalized for all $N \ge 2$ in `EuclideanSpace.exists_subspace_abs_sub_le_of_lipschitzOn_sphere`, `milman_spherical_concentration`, and `exists_subspace_dim_ge_milman_spherical_concentration` (which also handles the case where $C N \varepsilon^2 / (|\log(\varepsilon/\tau)| \tau^2) < 1$ via the connected $n = 1$ antipodal level-set base case `EuclideanSpace.exists_subspace_finrank_one_eq_of_continuousOn_sphere`).

### 3. Example 3.8 (`main.tex`, lines 243–247): Inclusion vs. Equality for $A + (-A)$ in $\ell_1$

- **Source statement**: For $A = \{(x_n) \in B_{\ell_1} : x_n \ge 0\}$, "Then $\rho(A) = \rho(-A) = 0$, but $A + (-A) = B_{\ell_1}$."
- **Note**: Every $x \in B_{\ell_1}$ decomposes into its positive and negative parts $x = x^+ - x^- \in A + (-A)$, so $B_{\ell_1} \subseteq A + (-A)$ (which already gives $\rho(A + (-A)) \ge \rho(B_{\ell_1}) = 1 > 0 = \rho(A) + \rho(-A)$, establishing the intended failure of subadditivity). However, equality fails because $A + (-A)$ strictly contains $B_{\ell_1}$ (in fact $A + (-A) = 2 B_{\ell_1}$ on disjointly supported pairs and in general lies inside $2 B_{\ell_1}$).
- **Counterexample**: The standard basis vectors $e_0, e_1 \in A$ yield $e_0 - e_1 \in A + (-A)$ with $\|e_0 - e_1\|_{\ell_1} = 2 > 1$, so $A + (-A) \not\subseteq B_{\ell_1}$. Machine-checked in `Papers.arxiv_2406_17373.erratumExample38_not_subset_closedBall` (`HighDimBalls.lean`).
- **Formalized statement**: We prove $\rho(A) = 0$, $\rho(-A) = 0$, $B_{\ell_1} \subseteq A + (-A)$, and $1 \le \rho(A + (-A))$ in `asymptoticInradius_lpOnePosBall`, `asymptoticInradius_neg_lpOnePosBall`, `closedBall_subset_lpOnePosBall_add_neg`, and `one_le_asymptoticInradius_lpOnePosBall_add_neg` (`HighDimBalls.lean`).

### 4. Proposition 4.5 (`main.tex`, lines 314–330): Infinite-Dimensionality Hypothesis on the Hilbert Space $X$

- **Source statement**: "Let $X$ be a Hilbert space, $A \subset B_X$ a convex subset and assume that there is $K \subset X$ compact such that $B_X \subset A + K$. Then, for every $\varepsilon > 0$ there is a finite codimensional subspace $Y \subset X$ such that $B_Y \subset A + \varepsilon B_X$."
- **Note**: The proof chooses $Y$ as the orthogonal complement of a finite-dimensional subspace approximating $K$ within $\delta$, obtains $S_Y \subset A + \varepsilon B_X$, and deduces $B_Y \subset A + \varepsilon B_X$ by convexity of $A + \varepsilon B_X$. That final step requires $S_Y \ne \emptyset$ (i.e. $Y \ne \{0\}$), which holds whenever $\dim X = \infty$, because every finite-codimensional subspace of an infinite-dimensional space is nontrivial. When $\dim X < \infty$, $Y = \{0\}$ has $S_Y = \emptyset$ while $B_Y = \{0\}$, and the statement fails.
- **Counterexample**: In the $1$-dimensional Hilbert space $X = \mathbb{R}^1$, take $A = \{e_0\} \subseteq B_X$ and the compact interval $K = [-2 e_0, 0]$. Then $A$ is convex, $K$ is compact, and $B_X \subseteq A + K$, yet for $\varepsilon = 1 / 2$ every subspace $Y \le \mathbb{R}^1$ has $0 \in B_Y$ while $\mathrm{dist}(0, A) = 1 > 1 / 2$, so $B_Y \not\subseteq A + (1/2) B_X$. Machine-checked in `Papers.arxiv_2406_17373.erratumProp45_finDim_counterexample` (`TranslateCovers.lean`).
- **Formalized statement**: Formalized for every infinite-dimensional real inner product space `¬ FiniteDimensional ℝ X` in `exists_finCodim_subspace_ball_subset_add_ball_of_hilbert` (`TranslateCovers.lean`).

## Source & Attribution

- **Title**: *Covering $B_X$ by finitely many convex sets*
- **Author(s)**: Matias Raja
- **Copyright**: Copyright © 2025 Matias Raja (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.17373 (`arXiv:2406.17373v2`, dated February 2025, staged 2025-03-04); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, example, lemma, proposition, theorem, and corollary of the compiled LaTeX source (`main.tex`, lines 1–417) is formalized in `namespace Papers.arxiv_2406_17373` and exported via `Papers.arxiv_2406_17373`, using standard canonical carriers (`lp`, `ZeroAtInftyContinuousMap` / $C_0(\mathbb{N}, \mathbb{R})$, `EuclideanSpace`, `Submodule`, `gauge`, `WeakDual`) and proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Milman's spherical Lipschitz concentration theorem (cited as Benyamini–Lindenstrauss Proposition 12.3 / Lemma 3.1) is also proved from first principles under standard Lean axioms in `PaperLib.Analysis.BanachLocalTheory.SphericalConcentration`. Four minor statement discrepancies in the preprint are documented with machine-checked counterexamples in `## Formalization Notes`.

## Module Layout

| File | Contents |
|:--- |:--- |
| [`Papers/arxiv_2406_17373.lean`](Papers/arxiv_2406_17373/) | Top-level module re-exporting all four paper modules. |
| [`Defs.lean`](Papers/arxiv_2406_17373/Defs.lean) | Section 1 ball-containment predicates (`subspaceUnitBall`, `ContainsDimBall`, `ContainsInfDimBall`, `ContainsFinCodimBall`), Lemma 2.3, Lemma 2.4, and $\ell_2$ counterexample `erratumTech2_counterexample`. |
| [`Decompositions.lean`](Papers/arxiv_2406_17373/Decompositions.lean) | Section 2 Example 2.1 ($2k$ congruent closed convex pieces covering $B_{\ell_2}$ with $r_1 < 1$ and $r_k \to 0$) and Example 2.2 (`\label{cecero}`, every finite closed convex cover of $B_{c_0}$ contains a radius-$1$ finite-codimensional ball). |
| [`HighDimBalls.lean`](Papers/arxiv_2406_17373/HighDimBalls.lean) | Section 3 Lemmas 3.1–3.3, $N = 1$ obstruction `erratumLemma31_fin_one_counterexample`, Theorem 3.4, Corollary 3.5, `asymptoticInradius` ($\rho$), Proposition 3.6, Corollary 3.7, and Example 3.8 in $\ell_1(\mathbb{N})$ with `erratumExample38_not_subset_closedBall`. |
| [`TranslateCovers.lean`](Papers/arxiv_2406_17373/TranslateCovers.lean) | Section 4 Proposition 4.1 (asymmetric Mazur projection for `gauge`), Theorem 4.2, planar regular-hexagon sharpness witness, Corollaries 4.3–4.4, Proposition 4.5 (Hilbert-space compact perturbation) with finite-dimensional counterexample `erratumProp45_finDim_counterexample`, and the $\ell_2(\mathbb{N})$ ellipsoid-and-box sharpness witness. |
| [`PaperLib/Analysis/BanachLocalTheory/SphericalConcentration.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/BanachLocalTheory/SphericalConcentration.lean) | Reusable proof of Milman's spherical Lipschitz concentration (spectrum) theorem on `EuclideanSpace ℝ (Fin N)` ($N \ge 2$) via Gaussian Lipschitz concentration, chi-squared small-ball bounds, and sphere-net propagation. |

## Paper-to-Lean Declaration Map

All paper declarations live in `namespace Papers.arxiv_2406_17373`.

| Paper item (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| Section 1 ball definitions (lines 62–64) | `subspaceUnitBall`, `ContainsDimBall`, `ContainsInfDimBall`, `ContainsFinCodimBall` |
| Example 2.1 ($\ell_2$ decomposition, lines 79–100) | `hilbertCoverSet`, `convex_hilbertCoverSet`, `isClosed_hilbertCoverSet`, `hilbertCoverSet_congruent`, `iUnion_hilbertCoverSet_eq_closedBall`, `hilbertCoverRadiusBound`, `hilbertCoverSupRadius`, `radius_le_hilbertCoverRadiusBound_of_containsFinCodimBall`, `hilbertCoverSupRadius_one_lt_one`, `tendsto_hilbertCoverSupRadius_atTop` |
| Example 2.2 (`\label{cecero}`, $c_0$ cover, lines 106–121) | `exists_containsFinCodimBall_one_of_c0_closedBall_eq_iUnion` |
| Lemma 2.3 (`\label{tech_1}`, lines 125–129) | `exists_add_ball_subset_smul_and_smul_subset_add_ball` |
| Lemma 2.4 (`\label{tech_2}`, lines 131–142) | `subset_biUnion_interior_nonempty_of_subset_closure_interior`, `convex_subset_biUnion_interior_nonempty`, `convex_subset_iUnion_interior_nonempty_fin` (see `## Formalization Notes` #1) |
| Lemma 3.1 (`\label{lema_BL}`, lines 149–154) | `EuclideanSpace.exists_subspace_abs_sub_le_of_lipschitzOn_sphere`, `milman_spherical_concentration`, `exists_subspace_dim_ge_milman_spherical_concentration` (see `## Formalization Notes` #2) |
| Lemma 3.2 (`\label{lema_1}`, lines 161–175) | `exists_dim_euclidean_sphere_two_cover` |
| Lemma 3.3 (`\label{lema_2}`, lines 179–193) | `exists_dim_euclidean_sphere_fin_cover` |
| Theorem 3.4 (`\label{main_teo}`, lines 196–205) | `exists_dim_normed_sphere_fin_cover` |
| Corollary 3.5 (`\label{main_coro}`, lines 209–211) | `exists_dim_containsDimBall_of_closedBall_subset_iUnion` |
| Asymptotic inradius $\rho(A)$ (lines 215–216) | `asymptoticInradius` |
| Proposition 3.6 (`\label{rules}`, lines 220–233) | `asymptoticInradius_closedBall_one`, `asymptoticInradius_mono`, `asymptoticInradius_smul`, `exists_asymptoticInradius_le_of_subset_iUnion`, `asymptoticInradius_le_sup'_of_subset_iUnion`, `asymptoticInradius_le_ciSup_of_subset_iUnion` |
| Corollary 3.7 (lines 237–239) | `exists_asymptoticInradius_eq_of_eq_iUnion` |
| Example 3.8 ($\ell_1^+$, lines 243–247) | `lpOnePosBall`, `convex_lpOnePosBall`, `isClosed_lpOnePosBall`, `isBounded_lpOnePosBall`, `asymptoticInradius_lpOnePosBall`, `asymptoticInradius_neg_lpOnePosBall`, `closedBall_subset_lpOnePosBall_add_neg`, `one_le_asymptoticInradius_lpOnePosBall_add_neg` (see `## Formalization Notes` #3) |
| Proposition 4.1 (lines 253–264) | `exists_finCodim_proj_gauge_le` |
| Theorem 4.2 (`\label{teo_H}`, lines 268–289) | `exists_finCodim_subspace_ball_subset_sub_finset_add_ball` |
| Hexagon remark (line 291) | `hexagonSet`, `hexagonVertices`, `convex_hexagonSet`, `hexagonVertices_subset_hexagonSet`, `hexagonSet_subset_closedBall`, `closedBall_subset_hexagonSet_sub_vertices` |
| Corollary 4.3 (`\label{coro_half}`, lines 293–299) | `containsFinCodimBall_of_closedBall_subset_add_finset` |
| Corollary 4.4 (lines 302–308) | `containsFinCodimBall_of_closedBall_subset_add_compact` |
| Proposition 4.5 (lines 314–330) | `exists_finCodim_subspace_ball_subset_add_ball_of_hilbert` (see `## Formalization Notes` #4) |
| $\ell_2$ ellipsoid sharpness example (lines 332–335) | `hilbertEllipsoidSet`, `hilbertCompactBox`, `hilbertEllipsoidSet_subset_closedBall`, `convex_hilbertEllipsoidSet`, `isCompact_hilbertCompactBox`, `closedBall_subset_hilbertEllipsoidSet_add_hilbertCompactBox`, `not_exists_finCodim_subspaceUnitBall_subset_hilbertEllipsoidSet` |
