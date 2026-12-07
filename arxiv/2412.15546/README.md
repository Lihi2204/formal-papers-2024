# De-singularity Subgradient for the $q$-th-Powered $\ell_p$-Norm Weber Location Problem

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in `arXiv:2412.15546v2` (all declarations inside
`namespace Papers.arxiv_2412_15546`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom axioms.

## Formalization Notes

The items below record mathematical statement discrepancies encountered while formalizing compiled
`AAAI_qppnwaws.tex` (`arXiv:2412.15546v2`, 3 February 2025; originally submitted 19 December 2024).
All declarations live inside `namespace Papers.arxiv_2412_15546`. Every counterexample is proved in
Lean on `EuclideanSpace ℝ (Fin d)` using distinct, non-collinear data points and strictly positive
weights satisfying all standing assumptions of the paper.

---

### 1. Singular Descent Direction at $p = q = 1$ (Theorem 7, Eq. (16))

- **Source location**: `AAAI_qppnwaws.tex`, Section 3.2, Theorem 7 (Eq. (16), lines 551–566) and
  Supplementary Section B.4 (lines 1359–1364) in `arXiv:2412.15546v2`.
- **Note**: For $p = q = 1$, Eq. (16) defines the singular search direction as
  $\mathscr{D}_{1,1}(\mathbf{y}) = \nabla D_{1,1}(\mathbf{y})$. In Case (a) of the proof of
  Theorem 7 (line 1364), non-minimality of $\mathbf{y} \in \mathcal{S}_1$ is negated from
  Eq. (39) ($|(\nabla D_{1,1}(\mathbf{y}))^{(t)}| \le a^{(t)}$ for all $t$)
  into $|(\nabla D_{1,1}(\mathbf{y}))^{(t)}| > a^{(t)}$ *for all* $t$, rather than *for some* $t$.
  When one coordinate satisfies $0 < |(\nabla D_{1,1}(\mathbf{y}))^{(t_1)}| < a^{(t_1)}$ with a
  large singular weight $a^{(t_1)}$ while another coordinate satisfies
  $|(\nabla D_{1,1}(\mathbf{y}))^{(t_2)}| > a^{(t_2)}$ by a smaller margin, the right directional
  derivative along $-\nabla D_{1,1}(\mathbf{y})$,
  $$\sum_{t=1}^d |(\nabla D_{1,1}(\mathbf{y}))^{(t)}| \bigl(a^{(t)} - |(\nabla D_{1,1}(\mathbf{y}))^{(t)}|\bigr),$$
  is strictly positive, so $C_{1,1}(\mathbf{y} - \lambda \mathscr{D}_{1,1}(\mathbf{y})) > C_{1,1}(\mathbf{y})$
  for every $\lambda > 0$.
- **Lean counterexamples**:
  - `Papers.arxiv_2412_15546.exists_counterexample_desingDir_one_one`
    (`Papers/arxiv_2412_15546/SingularDescent.lean`): three distinct non-collinear points
    $x_0 = (0, 1)$, $x_1 = (-1, -1)$, $x_2 = (1, -1)$ in $\mathbb{R}^2$ with positive weights
    $\xi = (5, 4, 2)$ at the non-minimal singular point $y = (0, 0)$.
  - `Papers.arxiv_2412_15546.exists_unitWeight_counterexample_desingDir_one_one`
    (`Papers/arxiv_2412_15546/Errata.lean`): five distinct non-collinear points
    $(-2, 0), (-1, 0), (1, 0), (2, 0), (3, -1)$ in $\mathbb{R}^2$ with unit weights $\xi_i = 1$ at
    $y = (0, 0)$.
- **Amended statements** (`Papers/arxiv_2412_15546/SingularDescent.lean`,
  `Papers/arxiv_2412_15546/WeberModel.lean`, and
  `Papers/arxiv_2412_15546/AlgorithmBacktracking.lean`):
  - `Papers.arxiv_2412_15546.exists_step_weberCost_desingDir_lt_of_one_lt_p` proves Theorem 7
    verbatim for `desingDir` across the entire strictly convex range $1 < p < 2$, $1 \le q \le p$.
  - `Papers.arxiv_2412_15546.exists_step_weberCost_desingDir_lt_one_one` and
    `Papers.arxiv_2412_15546.exists_step_weberCost_desingDir_lt_one_one_of_forall_lt` prove
    descent for `desingDir 1 1` under the sharp directional condition
    $\sum_t |g_t|(|g_t| - a_t) > 0$ (and under $|g_t| > a_t$ for all $t$).
  - `Papers.arxiv_2412_15546.exists_step_weberCost_repairedDesingDir_lt` proves unconditional
    strict descent across all $1 \le p < 2$, $1 \le q \le p$ using coordinate-wise soft-thresholding
    `Papers.arxiv_2412_15546.repairedDesingDir` (`Real.softThreshold`) at $p = q = 1$, with
    corresponding backtracking step and iterate sequence
    `Papers.arxiv_2412_15546.repairedQPpNWAWSStep` / `Papers.arxiv_2412_15546.repairedQPpNWAWSSeq`.

---

### 2. Boundary Limit of $\mathbf{T}_{p,q}$ at Partially Singular Points (Lemma 8, Eq. (19))

- **Source location**: `AAAI_qppnwaws.tex`, Section 3.3, Lemma 8 (Eq. (19), lines 902–911) and
  Supplementary Section B.5 (lines 1405–1433) in `arXiv:2412.15546v2`.
- **Note**: Lemma 8 asserts that $\lim_{\mathbf{y} \to \mathbf{x},\, \mathbf{y} \notin \mathcal{S}_p} \mathbf{T}_{p,q}(\mathbf{y}) = \mathbf{x}$ for every $\mathbf{x} \in \mathcal{S}_p$. In Supplementary Section B.5 (lines 1422–1424), the proof claims $\sum_{i \in V_t(\mathbf{x})} w_{t,i}(\mathbf{y}) \to +\infty$ for *all* $1 \le t \le d$. However, membership $\mathbf{x} \in \mathcal{S}_p$ only guarantees $V_t(\mathbf{x}) \ne \emptyset$ for *at least one* coordinate $t$. Whenever $V_t(\mathbf{x}) = \emptyset$ on some coordinate $t$, the empty sum over $V_t(\mathbf{x})$ is identically $0$, the remaining denominator $\sum_{i=1}^m w_{t,i}(\mathbf{x})$ is finite and strictly positive, and $(\mathbf{T}_{p,q}(\mathbf{y}))^{(t)}$ converges to $(\mathbf{T}_{p,q}(\mathbf{x}))^{(t)}$ rather than $x^{(t)}$.
- **Lean counterexample**: `Papers.arxiv_2412_15546.exists_counterexample_lemma6_limit`
  (`Papers/arxiv_2412_15546/Errata.lean`) constructs three distinct non-collinear points
  $(0, 0), (0, 2), (1, 1)$ in $\mathbb{R}^2$ with unit weights, $p = 3 / 2$, $q = 1$, and
  $z = (0, 10) \in \mathcal{S}_p \setminus \{x_i\}$, showing that `weiszfeldOp` fails to converge
  to $z$ because its second coordinate stays bounded by $2$ near $z$.
- **Amended statements** (`Papers/arxiv_2412_15546/NonsingularWeiszfeld.lean`):
  - `Papers.arxiv_2412_15546.tendsto_weiszfeldOp_weiszfeldPartialExt` proves that at every
    $z \in \mathbb{R}^d$, `weiszfeldOp p q x ξ` converges along $\mathcal{N}_{\mathcal{S}_p^c}(z)$
    to `Papers.arxiv_2412_15546.weiszfeldPartialExt p q x ξ z` (which equals $z_t$ where
    $V_t(z) \ne \emptyset$ and $(\mathbf{T}_{p,q}(z))^{(t)}$ where $V_t(z) = \emptyset$).
  - `Papers.arxiv_2412_15546.tendsto_weiszfeldOp_self_iff`,
    `Papers.arxiv_2412_15546.tendsto_weiszfeldOp_self_of_forall_nonempty`, and
    `Papers.arxiv_2412_15546.tendsto_weiszfeldOp_self_dataPoint` characterize when the limit
    equals $z$ (in particular whenever $V_t(z) \ne \emptyset$ for all $t$, such as at every data
    point $x_l$).

---

### 3. Level-Set vs. Cluster-Point Finiteness in Lemma 10 and Proof of Theorem 11

- **Source location**: `AAAI_qppnwaws.tex`, Section 3.3, Lemma 10 (lines 926–928), Theorem 11
  (line 932), and Supplementary Sections B.7–B.8 (lines 1476–1499) in `arXiv:2412.15546v2`.
- **Note**: Supplementary Section B.7 argues that for $1 < p < 2$ every level set
  $\mathcal{C}_a = \{\mathbf{y} \in \mathbb{R}^d \mid C_{p,q}(\mathbf{y}) = a\}$ has at most
  $d + 1$ points by normalizing linear-dependence scalars $\zeta_j = \zeta_j' / \sum_o \zeta_o'$
  and applying strict-convexity Jensen's inequality without ensuring $\zeta_j \ge 0$. For any level
  $a$ strictly above the minimum, $\mathcal{C}_a$ is homeomorphic to $S^{d-1}$ (infinite for
  $d \ge 2$), and in dimensions $d \ge 3$ its intersection $\mathcal{S}_p \cap \mathcal{C}_a$ with
  the singular hyperplanes is a union of $(d - 2)$-spheres (also infinite). In Theorem 11, Lemma 10
  is invoked under the assumption that the iterate sequence hits $\mathcal{S}_p$ only finitely many
  times. Additionally, Supplementary Section B.8 infers from the existence of a second cluster
  point that a single Weiszfeld step $\mathbf{T}_{p,q}(\mathbf{y}_{(k_v)})$ exits a small ball
  $B(\mathbf{y}_{1*}, \delta)$; in the formalization, this step is repaired by extracting last-exit
  indices from $B(\mathbf{y}_{1*}, \delta)$ and applying fixed-point stability of
  `weiszfeldPartialExt`.
- **Lean counterexamples**:
  - `Papers.arxiv_2412_15546.exists_infinite_levelSet_counterexample_dim2`
    (`Papers/arxiv_2412_15546/Errata.lean`): three distinct non-collinear points in $\mathbb{R}^2$
    with unit weights and $p = q = 3 / 2$ for which $\mathcal{C}_{100}$ is infinite.
  - `Papers.arxiv_2412_15546.exists_infinite_singular_levelSet_counterexample_dim3`
    (`Papers/arxiv_2412_15546/Errata.lean`): four distinct non-collinear points in $\mathbb{R}^3$
    with unit weights and $p = q = 3 / 2$ for which $\mathcal{S}_p \cap \mathcal{C}_{100}$ is
    infinite.
- **Amended statements** (`Papers/arxiv_2412_15546/Convergence.lean`):
  - `Papers.arxiv_2412_15546.finite_clusterPts_dim_two` proves unconditional finiteness of the
    cluster-point set in dimension $d = 2$ (since a strictly convex function meets each singular
    line in at most $2$ points at level $a$).
  - `Papers.arxiv_2412_15546.finite_clusterPts_of_finite_singularHits` proves finiteness of the
    cluster-point set in arbitrary dimension $d$ whenever the sequence visits $\mathcal{S}_p$
    finitely many times: every cluster point $z$ is then a fixed point of `weiszfeldPartialExt`
    (`Papers.arxiv_2412_15546.mapClusterPt_weiszfeldPartialExt_eq_self`) and hence the unique global
    minimizer of $C_{p,q}$ on its singular coordinate affine slice, bounding the number of cluster
    points by $(m + 1)^d$. This suffices unconditionally for all parts of Theorem 11
    (`Papers.arxiv_2412_15546.tendsto_of_isQPpNWAWSSeq_of_finite_singularHits` and
    `Papers.arxiv_2412_15546.tendsto_uniqueMin_of_nonsingular_clusterPt`).

---

### 4. Diagonal Difference Quotient at the $q = 1$ Boundary (Eq. (21))

- **Source location**: `AAAI_qppnwaws.tex`, Section 3.3, Eq. (21) (lines 939–946) in
  `arXiv:2412.15546v2`.
- **Note**: For $C_{p,q}(\mathbf{y}) = \|\mathbf{y}\|_p^q$, $\mathbf{y}_1 = \varepsilon \mathbf{1}_d$, and $\mathbf{y}_2 = \frac{\varepsilon}{2}\mathbf{1}_d$, Eq. (21) correctly computes
  $$\frac{\|\nabla C_{p,q}(\mathbf{y}_1) - \nabla C_{p,q}(\mathbf{y}_2)\|_2}{\|\mathbf{y}_1 - \mathbf{y}_2\|_2} = (2 - 2^{2-q}) q d^{\frac{q-p}{p}} \varepsilon^{q-2},$$
  and line 946 concludes that because $q < 2$, this quotient diverges to $+\infty$ as
  $\varepsilon \to 0^+$. At the boundary value $q = 1$ (included in $1 \le q \le p < 2$),
  $\nabla C_{p,1}$ is $0$-homogeneous along open rays, so the prefactor $2 - 2^{2-1} = 0$ vanishes
  and the quotient is identically $0$ for all $\varepsilon > 0$. Nevertheless, the paper's
  qualitative conclusion that $\nabla C_{p,q}$ is not Lipschitz on $\mathbb{R}^d \setminus \mathcal{S}_p$
  remains true at $q = 1$ as well (by comparing points across a coordinate hyperplane).
- **Lean counterexample**: `Papers.arxiv_2412_15546.weberGrad_single_origin_diag_diff_tendsto_zero_of_q_one`
  (`Papers/arxiv_2412_15546/Errata.lean`) proves that for $d = 2, p = 3 / 2, q = 1$, the diagonal
  quotient vanishes identically for $\varepsilon > 0$ and tends to $0$ rather than $+\infty$.
- **Amended statements** (`Papers/arxiv_2412_15546/NonLipschitzGradient.lean`):
  - `Papers.arxiv_2412_15546.weberGrad_single_origin_diag_diff_norm_div` proves the exact
    algebraic identity Eq. (21) for all $1 \le q$ and $\varepsilon > 0$.
  - `Papers.arxiv_2412_15546.tendsto_weberGrad_single_origin_diag_diff_atTop` proves divergence to
    $+\infty$ for $1 < q \le p < 2$.
  - `Papers.arxiv_2412_15546.not_lipschitzWith_weberGrad_single_origin` proves non-Lipschitzness
    of $\nabla C_{p,q}$ on $\mathbb{R}^d \setminus \mathcal{S}_p$ across the full parameter range
    $1 \le q \le p < 2$, $1 \le d$.

## Source & Attribution

- **Title**: De-singularity Subgradient for the $q$-th-Powered $\ell_p$-Norm Weber Location Problem
- **Authors**: Zhao-Rong Lai, Xiaotian Wu, Liangda Fang, Ziliang Chen, and Cheng Li
- **Copyright**: Copyright © 2024 Zhao-Rong Lai, Xiaotian Wu, Liangda Fang, Ziliang Chen, and Cheng Li (retained under the source license)
- **Source**: [https://arxiv.org/abs/2412.15546](https://arxiv.org/abs/2412.15546) (`arXiv:2412.15546v2`, 3 February 2025; originally submitted 19 December 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original paper is provided under Section 5 ("Disclaimer of Warranties and Limitation of Liability") of `CC BY 4.0` without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2412_15546.lean` and `Papers/arxiv_2412_15546/*.lean`, together with `README.md`, constitute an AI-generated formalization adapted from the preprint `arXiv:2412.15546v2`, translating mathematical definitions, statements, and proofs into Lean 4 and documenting four statement discrepancies with formal counterexamples and repaired theorems. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

Given $m$ distinct data points $x_1, \dots, x_m \in \mathbb{R}^d$ with positive weights
$\xi_1, \dots, \xi_m > 0$ and exponents $1 \le q \le p$ with $1 \le p < 2$, the $q$-th-powered
$\ell_p$-norm Weber location problem minimizes

$$C_{p,q}(y) = \sum_{i=1}^m \xi_i \|y - x_i\|_p^q \quad (y \in \mathbb{R}^d).$$

Because $1 \le p < 2$, the gradient of $C_{p,q}$ develops coordinate-wise singularities along the
continuum union of axis-aligned hyperplanes

$$\mathcal{S}_p = \{y \in \mathbb{R}^d \mid \exists i, t,\; y^{(t)} = x_i^{(t)}\}.$$

All mathematical definitions, lemmas, corollaries, and theorems in Sections 1–4 and
Supplementary Sections A–B of `arXiv:2412.15546v2` are formalized on `EuclideanSpace ℝ (Fin d)` and
`TauCeti.subdifferential` (reusing `Real.softThreshold` from
`PaperLib.Statistics.HighDimensional.SoftThresholding`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Empirical benchmark tables on the six financial portfolio
datasets in Section 4 and Supplementary Section C are numerical experiments rather than mathematical
theorems; the unweighted online portfolio selection (OPS) median optimization problem (Eq. (22)) in
Section 4 is formalized together with its unique minimizer and algorithmic convergence guarantees.
Four statement discrepancies identified during formalization (concerning the $p = q = 1$ singular
direction, the boundary limit of $\mathbf{T}_{p,q}$ on partially singular coordinates, level-set vs.
cluster-point finiteness in dimensions $d \ge 3$, and the $q = 1$ boundary of the diagonal gradient
quotient) are documented in `## Formalization Notes` with compiling counterexamples and sharp
amended theorems.

## Module Overview

| Source section | Lean module | Main mathematical content |
|:--- |:--- |:--- |
| Foundational $\ell_p$ & strict convexity (Eq. (8), Theorem 7) | `Papers/arxiv_2412_15546/LpCalculus.lean` | `lpNorm`, `signedRpow`, `signedRpowVec`, continuity, coercivity, convexity, and strict convexity of $\|\cdot\|_p^q$ |
| $\ell_p$ gradients, Hölder duality & Young (Theorem 6, Lemma 12) | `Papers/arxiv_2412_15546/LpSubdifferential.lean` | Analytic gradients away from singularities and at $a$ for $q > 1$, Hölder duality, exact subdifferentials of $\|\cdot - a\|_p$, and `rpow_mul_rpow_ge_add_div` |
| Sections 1, 3, 3.1, 3.2 (Eq. (1), Eq. (3), Eq. (9), Definition 5, Eq. (16)) | `Papers/arxiv_2412_15546/WeberModel.lean` | `weberCost`, `weightRoot`, `singularSet`, `singularDims`, `singularPoints`, `desingCost`, `weberGrad`, `desingSubgrad`, `desingDir`, `repairedDesingDir` (via `Real.softThreshold`), and `weiszfeldOp` |
| Sections 1, 3, 3.2 (Eq. (8), Eq. (2)) | `Papers/arxiv_2412_15546/WeberProperties.lean` | Continuity, convexity, strict convexity, coercivity, compact sublevels, existence and uniqueness of global minimizers, gradients, and Fermat's rule |
| Sections 3.1, 3.3 & Supp. B.1, B.2, B.5 (Theorem 1, Corollary 2, Lemma 8) | `Papers/arxiv_2412_15546/NonsingularWeiszfeld.lean` | Partial-coordinate extension `weiszfeldPartialExt`, strict descent and fixed-point optimality of `weiszfeldOp`, and repaired boundary limits approaching `singularSet` |
| Section 3.3 (Eq. (21)) | `Papers/arxiv_2412_15546/NonLipschitzGradient.lean` | Diagonal gradient difference quotient and proof that `weberGrad` is not Lipschitz on `(singularSet _)ᶜ` |
| Section 3.2 & Supp. B.3 (Theorem 6, Eq. (39)) | `Papers/arxiv_2412_15546/DeSingularitySubgradient.lean` | One-sided directional derivatives on `Set.Ici 0`, exact convex subdifferentials across all four $(p, q, y)$ regimes, and Fermat optimality characterizations |
| Section 3.2 & Supp. B.4 (Theorem 7, Eq. (16)) | `Papers/arxiv_2412_15546/SingularDescent.lean` | Singular descent theorems for `desingDir` and unconditional soft-thresholded descent for `repairedDesingDir`, plus three-point $p = q = 1$ counterexample |
| Sections 3.2, 3.3 & Supp. A, B.6 (Algorithm 1, Lemma 9) | `Papers/arxiv_2412_15546/AlgorithmBacktracking.lean` | `IsQPpNWAWSSeq`, `IsRepairedQPpNWAWSSeq`, backtracking iterates `qPpNWAWSSeq` and `repairedQPpNWAWSSeq`, monotonicity, boundedness, and cluster-point existence |
| Sections 3.3, 4 & Supp. B.7, B.8 (Lemma 10, Theorem 11, Eq. (22)) | `Papers/arxiv_2412_15546/Convergence.lean` | Cluster-point finiteness ($d = 2$ unconditionally and general $d$ under finitely many singular hits), four-part global convergence theorem, and `opsMedianCost` |
| Statement discrepancies & intended-domain witnesses | `Papers/arxiv_2412_15546/Errata.lean` | Standing-assumption-compliant counterexamples for all four notes in `## Formalization Notes` and joint non-vacuity witnesses in both $1 < q \le p < 2$ and $q = 1 < p < 2$ |
| Paper umbrella | `Papers/arxiv_2412_15546.lean` | Public re-export of all 11 modules |
