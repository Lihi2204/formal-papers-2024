# Weighted Essentially Non-Oscillatory Shepard Method

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2412.02286v1` (*Weighted Essentially Non-Oscillatory Shepard method*
by David Levin, José M. Ramón, Juan Ruiz-Alvarez, and Dionisio F. Yáñez).

## Formalization Notes

The notes below record six statement discrepancies identified while formalizing **David Levin,
José M. Ramón, Juan Ruiz-Alvarez, and Dionisio F. Yáñez**, *"Weighted Essentially Non-Oscillatory
Shepard method"* (`arXiv:2412.02286v1`, submitted 2024-12-03, `nonlinearshepard_v3.tex`). Each item
cites the exact compiled-source location in `arXiv:2412.02286v1`, explains the mathematical
discrepancy, points to machine-checked counterexamples satisfying all standing assumptions of the
paper, and summarizes the amended statement proved in Lean.

---

### 1. Partition-of-Unity Domain and Interior Denominator Vanishing When $c \le 1$

- **Source location (`arXiv:2412.02286v1`)**:
  - Section 2 (`nonlinearshepard_v3.tex`, lines 133–135);
  - Section 3 (`nonlinearshepard_v3.tex`, line 195).
- **Note**:
  Section 2 states $\sum_{j=1}^N W_j(\mathbf{x}) = 1$ for all $\mathbf{x} \in \mathbb{R}^n$, and
  Section 3 states $\sum_{i=1}^N \mathcal{W}_i(\mathbf{x}) = 1$ for all
  $\mathbf{x} \in \mathbb{R}^n$. Whenever $\omega$ is compactly supported, all shifted weights
  $\omega_j(\mathbf{x}) = \omega(\|\mathbf{x}_j - \mathbf{x}\| / h)$ vanish outside a sufficiently
  large ball enclosing the finite node set $\chi_N$: at any point where
  $\sum_{j=1}^N \omega_j(\mathbf{x}) = 0$, the ratios $W_j(\mathbf{x}) = \omega_j(\mathbf{x}) /
  \sum_k \omega_k(\mathbf{x})$ and $\mathcal{W}_j(\mathbf{x}) = \alpha_j(\mathbf{x}) / \sum_k
  \alpha_k(\mathbf{x})$ have a vanishing denominator ($0/0$, undefined in real arithmetic and
  evaluating to $0$ under Lean's totalized division, so
  $\sum_j W_j(\mathbf{x}) = \sum_j \mathcal{W}_j(\mathbf{x}) = 0 \ne 1$). Even inside a bounded
  open convex domain $\Omega \subset \mathbb{R}^n$ with quasi-uniform nodes of fill distance $h$,
  a support radius $c \le 1$ does not guarantee that $\bigcup_{j=1}^N B(\mathbf{x}_j, c h)$ covers
  $\Omega$.
- **Lean counterexamples**:
  - `Papers.arxiv_2412_02286.exists_sum_linearShepardWeight_ne_one_of_compactSupport`
    (`Papers/arxiv_2412_02286/RegularityCounterexamples.lean`) shows that for any nonempty finite
    node set $\chi_N \subset \mathbb{R}^n$, any $h > 0$, and any compactly supported weight
    $\omega$, there exists $\mathbf{x} \in \mathbb{R}^n$ where every shifted weight vanishes
    ($\sum_j \omega_j(\mathbf{x}) = 0$) and $\sum_j W_j(\mathbf{x}) = \sum_j \mathcal{W}_j(\mathbf{x})
    = 0$.
  - `Papers.arxiv_2412_02286.counterexample_support_le_one_on_domain`
    (`Papers/arxiv_2412_02286/RegularityCounterexamples.lean`) constructs $\Omega = (0, 1) \subset
    \mathbb{R}$ with quasi-uniform nodes $\{1/4, 3/4\}$ ($h = q_X = 1/4$) and Wendland's $W_2$
    weight of support size $c = 1$, where every shifted weight vanishes at $\mathbf{x} = 1/2 \in
    \Omega$, yielding zero weight sums and error $1$ on $f \equiv 1$.
- **Formalized statement**:
  `Papers.arxiv_2412_02286.sum_linearShepardWeight_eq_one` and
  `Papers.arxiv_2412_02286.sum_wenoWeight_eq_one` (`Weights.lean`) prove partition of unity under
  explicit denominator positivity $\sum_{j=1}^N \omega_j(\mathbf{x}) > 0$ (and
  $\varepsilon + I_j > 0$), while `Papers.arxiv_2412_02286.sum_shiftedWeight_pos_of_fillDistance`
  proves $\sum_{j=1}^N \omega_j(\mathbf{x}) > 0$ throughout $\Omega$ whenever the fill distance
  satisfies $h > 0$ and $\omega(r) > 0$ for all $r \in [0, 1]$ (in particular, $c > 1$ for
  Wendland weights).

---

### 2. Nodal $C^\nu(\Omega)$ Smoothness Requires $C^\nu(\Omega)$ Radial Kernels ($\omega'(0) = 0$)

- **Source location (`arXiv:2412.02286v1`)**:
  - Section 3, Theorem 3.1 (`\label{teo1}`, `nonlinearshepard_v3.tex`, lines 188–192).
- **Note**:
  Theorem 3.1 states that if $\omega \in C^\nu(\Omega)$ (viewing $\omega$ as a univariate function),
  then $\mathcal{I}_{\mathrm{WENO-S}} \in C^\nu(\Omega)$. However, the shifted radial kernel
  $\mathbf{x} \mapsto \omega(\|\mathbf{x}_i - \mathbf{x}\| / h)$ composes $\omega$ with the
  Euclidean norm, which is not differentiable at the node $\mathbf{x}_i \in \Omega$ unless the
  odd-order derivatives of $\omega$ at $0$ vanish (in particular, $\omega'(0) = 0$ for $\nu \ge 1$).
- **Lean counterexample**:
  `Papers.arxiv_2412_02286.counterexample_teo1_not_differentiableAt_node`
  (`Papers/arxiv_2412_02286/RegularityCounterexamples.lean`) exhibits $\Omega = (-1, 2) \subset
  \mathbb{R}$ with nodes $\{0, 1\}$, $h = 1$, $f(x) = x$, and a nonnegative smooth radial weight
  $\omega(r) = b(r)(4 - r) \in C^\infty_c(\mathbb{R})$ (with $\omega'(0) = -1 \ne 0$) whose
  shifted weight sum is strictly positive throughout $\Omega$, yet $\mathcal{I}_{\mathrm{WENO-S}}$
  has one-sided derivatives $1/7$ and $1/49$ at $\mathbf{x}_1 = 1$, so it fails to be
  differentiable at $\mathbf{x}_1$ and is not $C^1(\Omega)$.
- **Formalized statement**:
  `Papers.arxiv_2412_02286.contDiffOn_wenoShepardInterp` and
  `Papers.arxiv_2412_02286.contDiffOn_wenoShepardInterp_of_radial` (`SmoothnessAndAccuracy.lean`)
  establish $\mathcal{I}_{\mathrm{WENO-S}} \in C^\nu(\Omega)$ under the hypothesis that each
  shifted radial map $\mathbf{x} \mapsto \omega(\|\mathbf{x}_i - \mathbf{x}\| / h)$ belongs to
  $C^\nu(\Omega)$ and the weight sum is strictly positive on $\Omega$. In addition,
  `Papers.arxiv_2412_02286.contDiff_wendlandW2_norm` and
  `Papers.arxiv_2412_02286.contDiff_wendlandW4_norm` (`Weights.lean`) prove global $C^2(\mathbb{R}^n)$
  and $C^4(\mathbb{R}^n)$ regularity for Wendland's $W_2$ and $W_4$ radial kernels, yielding
  `contDiffOn_wenoShepardInterp_wendlandW2` and `contDiffOn_wenoShepardInterp_wendlandW4`.

---

### 3. Smooth-Region First-Order Accuracy Requires Domain Convexity and $c > 1$

- **Source location (`arXiv:2412.02286v1`)**:
  - Section 3, Theorem 3.2 (`\label{teo2}`, `nonlinearshepard_v3.tex`, lines 198–202).
- **Note**:
  Theorem 3.2 states $\|f - \mathcal{I}_{\mathrm{WENO-S}}\|_\infty \le C h \max_{\boldsymbol{\xi} \in
  \overline{\Omega}, |\boldsymbol{\alpha}| = 1} |D^{\boldsymbol{\alpha}} f(\boldsymbol{\xi})|$ for
  general bounded domains $\Omega \subset \mathbb{R}^n$, $f \in C^1(\overline{\Omega})$, and any
  compactly supported weight $\omega$ of support size $c$. First, as noted in Item 1, if $c \le 1$,
  the weight denominator can vanish inside $\Omega$. Second, when $\Omega$ is not convex (or
  quasi-convex), Euclidean balls $B(\mathbf{x}, c h)$ can bridge across exterior gaps or cusps
  between distinct components or lobes of $\Omega$ where $f \in C^1(\overline{\Omega})$ has
  uniformly bounded first derivatives while varying at a sub-linear rate across the narrow exterior
  neck.
- **Lean counterexamples**:
  - `Papers.arxiv_2412_02286.counterexample_teo2_disconnected_domain`
    (`Papers/arxiv_2412_02286/RegularityCounterexamples.lean`) constructs the bounded open
    disconnected domain $\Omega = (-3, -1) \cup (1, 3) \subset \mathbb{R}$ and $f \in
    C^\infty(\overline{\Omega})$ locally constant with identically zero derivatives on $\Omega$,
    where quasi-uniform nodes $\{-3/2, 3/2\}$ ($h = 3/2$) and support $c = 4$ yield error $3/19$ at
    $\mathbf{x}_0 = -3/2$.
  - `Papers.arxiv_2412_02286.counterexample_teo2_connected_nonconvex_domain`
    (`Papers/arxiv_2412_02286/NonconvexDomainCounterexample.lean`) constructs a fixed **connected**
    bounded open non-convex 2D cubic-cusp domain $\Omega \subset \mathbb{R}^2$ (two lobes separated
    for $y \in (0, 1/2)$ by $|x| > y^3$ and joined by a top bridge $y \in (1/2, 1)$) and a function
    $f \in C^1(\overline{\Omega}) \cap C^\infty(\Omega)$ (`ContDiffOn ℝ 1 f (closure Ω)`) with
    uniformly bounded derivatives ($|\partial_k f| \le M$ on $\Omega$ and
    $\|Df|_{\overline{\Omega}}\| \le M$ on $\overline{\Omega}$, $M > 0$), showing that refining
    quasi-uniform lattices ($h \to 0^+$, $h \le 8 q_X$) incurs error $\Omega(h^{2/3}) \gg C h M$
    because balls of radius $4h$ bridge across the cubic cusp at height $y \sim h^{1/3}$.
- **Formalized statement**:
  `Papers.arxiv_2412_02286.wenoShepardInterp_sub_le_of_fillDistance_closure` and
  `Papers.arxiv_2412_02286.wenoShepardInterp_sub_le_of_coordinateDeriv`
  (`SmoothnessAndAccuracy.lean`) prove $|f(\mathbf{x}) - \mathcal{I}_{\mathrm{WENO-S}}(\mathbf{x})|
  \le \sqrt{n}\,c\,h\,\sup_{\boldsymbol{\xi} \in \Omega, k} |\partial_k f(\boldsymbol{\xi})|$ across
  $\overline{\Omega}$ for convex bounded open domains $\Omega$ when $\omega$ is nonnegative,
  supported in $[0, c]$, and strictly positive on $[0, 1]$ (with $h > 0$).

---

### 4. Near-Interface Smooth-Node Selection Requires Distance $> 2h$ and a $C^2$ Curvature Bound

- **Source location (`arXiv:2412.02286v1`)**:
  - Section 3, Theorem 3.3 and its proof (`\label{teo3new}`, `nonlinearshepard_v3.tex`,
    lines 226–234).
- **Note**:
  Theorem 3.3 assumes $\mathbf{x}_0 \in \Omega^+$ lies at distance $h(1 + \varepsilon_0)$ from
  $\Gamma = \gamma^{-1}(0)$ and argues that for sufficiently small $h$, $D^+ \cap B(\mathbf{x}_0, c h)$
  (where $D^+ = \{\mathbf{z} \in \Omega^+ : \mathrm{dist}(\mathbf{z}, \Gamma) \ge c h\}$) contains
  a ball of **diameter** $h(1 + \varepsilon_0)$ (radius $h(1 + \varepsilon_0) / 2$), concluding
  that this ball contains a node $\mathbf{x}_i \in \chi_N$. Because fill distance $h$ guarantees
  a node inside open balls of **radius** $> h$ (diameter $> 2h$), a ball of diameter
  $h(1 + \varepsilon_0) < 2h$ need not contain any node; additionally, a quantitative $C^2$ bound
  $\|D^2 \gamma\| \le M_\gamma$ relative to $|\nabla \gamma|$ is needed so curvature of $\Gamma$
  does not intrude into the normal ball.
- **Lean counterexample**:
  `Papers.arxiv_2412_02286.counterexample_teo3new_diameter_vs_radius`
  (`Papers/arxiv_2412_02286/DiscontinuityCaptureCounterexamples.lean`) constructs a sequence of
  shifted uniform 1D grids on $\Omega = (-2, 2)$ with $\gamma(x) = x$, $\Gamma \cap \chi_N = \emptyset$,
  exact fill distance equal to separation radius $h = 4 / (4m + 1) \to 0^+$, $c = 5/2 \ge 2$,
  $\varepsilon_0 = 1/10$, and $\mathbf{x}_0 = h(1 + \varepsilon_0)$: $D^+ \cap B(\mathbf{x}_0, c h)$
  contains an open interval of diameter $h(1 + \varepsilon_0)$, yet
  $(D^+ \cap B(\mathbf{x}_0, c h)) \cap \chi_N = \emptyset$, and the two active stencils around
  $\mathbf{x}_0$ have equal jump-crossing indicators by reflection symmetry, so the WENO-Shepard
  error exceeds $1/7 > C h$ simultaneously for **every** $\varepsilon > 0$ (including
  $\varepsilon = h^2$) and **every** exponent $t \in \mathbb{R}$ (including $t = 4$).
- **Formalized statement**:
  `Papers.arxiv_2412_02286.exists_normal_ball_of_c2_levelSet_of_dist_gt_two_h`
  (`LevelSetGeometry.lean`),
  `Papers.arxiv_2412_02286.wenoShepardInterp_piecewise_error_c1_linear_of_dist_gt_two_h`
  (`DiscontinuityCaptureC1.lean`), and
  `Papers.arxiv_2412_02286.wenoShepardInterp_piecewise_error_of_dist_gt_two_h`
  (`DiscontinuityCapture.lean`) prove existence of a smooth-region node $\mathbf{x}_{i_0} \in
  B(\mathbf{x}_0, c h)$ with $B(\mathbf{x}_{i_0}, c h) \subset \Omega^+$ and the resulting $O(h)$
  error estimate when $\mathrm{dist}(\mathbf{x}_0, \Gamma) \ge (2 + 2\varepsilon_0)h$ (corresponding
  to normal-ball diameter $2h(1 + \varepsilon_0)$) under an explicit $C^2$ bound
  $\|D^2\gamma\| \le M_\gamma$.

---

### 5. Asymptotic $O(h)$ Discontinuity Capture Requires $\varepsilon = O(h^2)$ Scaling

- **Source location (`arXiv:2412.02286v1`)**:
  - Section 2 (`nonlinearshepard_v3.tex`, line 146);
  - Section 3, Theorem 3.3 and its proof (`\label{teo3new}`, `nonlinearshepard_v3.tex`,
    lines 226–252).
- **Note**:
  Section 2 sets $\varepsilon = 10^{-14}$ as a fixed constant. In the proof of Theorem 3.3
  (`nonlinearshepard_v3.tex`, lines 239–246), the displayed estimate for $\alpha_i(\mathbf{x})$
  prints the $i \in \mathcal{K}$ and $i \notin \mathcal{K}$ branches transposed ($O(1)$ for
  $i \in \mathcal{K}$ and $O(h^{-2t})$ for $i \notin \mathcal{K}$) before concluding
  $\sum_{i=1}^N \alpha_i(\mathbf{x}_0) = O(h^{-2t})$ and $\mathcal{W}_i(\mathbf{x}_0) = O(h^{2t})$
  for $i \notin \mathcal{K}$ on line 246. Obtaining cross-interface weight suppression
  $\mathcal{W}_i(\mathbf{x}_0) = O(h^{2t})$ (or $O(h^t)$ under pure $C^1$ branch regularity where
  $I_{i_0} = O(h)$) requires an active smooth stencil $i_0 \in \mathcal{K}$ with
  $\alpha_{i_0}(\mathbf{x}_0) = \Omega(h^{-2t})$ (resp. $\Omega(h^{-t})$). When $\varepsilon > 0$
  is held constant as $h \to 0^+$, $(\varepsilon + I_i)^{-t} \le \varepsilon^{-t} = O(1)$ even when
  $I_i = 0$, preventing smooth-stencil weights from dominating jump-crossing weights as $h \to 0^+$.
- **Lean counterexample**:
  `Papers.arxiv_2412_02286.counterexample_teo3new_fixed_eps`
  (`Papers/arxiv_2412_02286/DiscontinuityCaptureCounterexamples.lean`) shows that for any fixed
  $\varepsilon > 0$ on uniform 1D grids in $\Omega = (-2, 2)$ with $h \to 0^+$, $c = 4$, and
  $\mathbf{x}_0 = \frac{3}{2}h$, there exists an active smooth 3-node stencil $\mathbf{x}_{k_s}
  \in D^+ \cap B(\mathbf{x}_0, c h)$ with $I_{k_s} = 0$, yet the WENO-Shepard error at
  $\mathbf{x}_0$ stays bounded away from $0$ ($O(1)$) as $h \to 0^+$.
- **Formalized statement**:
  - Under the paper's $C^1$ branch hypothesis ($f_1 \in C^1(\overline{\Omega^+})$,
    $f_2 \in C^1(\overline{\Omega^-})$, `nonlinearshepard_v3.tex` line 216),
    `Papers.arxiv_2412_02286.wenoShepardInterp_piecewise_error_c1_of_dist_gt_two_h` and
    `Papers.arxiv_2412_02286.wenoShepardInterp_piecewise_error_c1_linear_of_dist_gt_two_h`
    (`DiscontinuityCaptureC1.lean`) prove the $O(h) + O(h^t)$ bound under $\varepsilon \le
    C_\varepsilon h$, which gives linear $O(h)$ accuracy for all $t \ge 1$ (including $t = 4$),
    $h \le 1$, and $\varepsilon \le C_\varepsilon h^2$ without any $C^2$ assumption on $f_1$ or
    $f_2$ (witnessed on genuinely $C^1 \setminus C^2$ branches by `intendedDomainWitness2D_c1`; for
    $0 < t < 1$, higher smoothness than $C^1$ is needed to reach $O(h)$).
  - Under $C^2$ branch regularity,
    `Papers.arxiv_2412_02286.wenoShepardInterp_piecewise_error_of_dist_gt_two_h` and
    `Papers.arxiv_2412_02286.wenoShepardInterp_piecewise_error_neg_of_dist_gt_two_h`
    (`DiscontinuityCapture.lean`) establish the sharper $O(h) + O(h^{2t})$ rate under
    $\varepsilon \le C_\varepsilon h^2$ (giving $O(h)$ for $t \ge 1/2$ and $h \le 1$).

---

### 6. Smoothness-Indicator Jump Lower Bound Requires $> n + 1$ Nodes / Unisolvency

- **Source location (`arXiv:2412.02286v1`)**:
  - Section 2.1, Property P2 and Eq. (3) (`\label{P2sm1d}`,
    `nonlinearshepard_v3.tex`, lines 169–179).
- **Note**:
  Property P2 asserts that whenever a discontinuity crosses the stencil $\mathcal{S}_i =
  \chi_N \cap B(\mathbf{x}_i, c h)$, $I_i \not\to 0$ as $h \to 0$. Because $I_i$ measures the
  $\ell^1$ residual against an affine polynomial $p_i \in \Pi_1(\mathbb{R}^n)$ (a vector space of
  dimension $n + 1$), any stencil containing at most $n + 1$ affinely independent nodes admits an
  exact affine interpolant $p_i \in \Pi_1(\mathbb{R}^n)$ matching $\tilde{f}$ on $\mathcal{S}_i$,
  yielding $I_i = 0$ even when nodes lie on opposite sides of $\Gamma$. (In 1D with $c \ge 2$, a
  quasi-uniform grid with $h = q_X$ forces $|\mathcal{S}_i| \ge 3 > n + 1$, whereas in dimension
  $n \ge 2$ even $c = 2$ and quasi-uniformity allow $(n + 1)$-node corner stencils.)
- **Lean counterexample**:
  `Papers.arxiv_2412_02286.counterexample_P2_low_card_stencil`
  (`Papers/arxiv_2412_02286/DiscontinuityCaptureCounterexamples.lean`) constructs on the fixed
  bounded open convex square $\Omega = (0, 2)^2 \subset \mathbb{R}^2$, fixed smooth interface
  $\gamma(x, y) = 2x - y$, fixed jump function $\tilde{f}$, and support factor $c = 2$, a family of
  cell-centered $m \times m$ grids ($\Gamma \cap \chi_N = \emptyset$) with exact fill distance
  $h = \sqrt{2}/m \to 0^+$ and separation radius $q_X = h / \sqrt{2}$ whose corner stencil
  $\mathcal{S}_{i_0} = \chi_N \cap B(\mathbf{x}_{i_0}, 2h)$ has $2 + 1 = 3$ nodes crossing $\Gamma$
  (two with $\gamma > 0$ and one with $\gamma < 0$) and satisfies $I_{i_0} = 0$ for arbitrarily
  small $h > 0$.
- **Formalized statement**:
  `Papers.arxiv_2412_02286.smoothnessIndicator_ge_of_unisolvent_jump`
  (`SmoothnessIndicators.lean`),
  `Papers.arxiv_2412_02286.wenoShepardInterp_piecewise_error_c1_linear_of_unisolvent_jump`
  (`DiscontinuityCaptureC1.lean`), and
  `Papers.arxiv_2412_02286.wenoShepardInterp_piecewise_error_of_unisolvent_jump`
  (`DiscontinuityCapture.lean`) establish an $h$-independent positive lower bound $I_i \ge c_I > 0$
  whenever a jump-crossing stencil contains a quantitatively $\Pi_1(\mathbb{R}^n)$-unisolvent
  subset of $n + 1$ nodes on one side of $\Gamma$ together with a node on the opposite side.

## Source & Attribution

- **Title**: *Weighted Essentially Non-Oscillatory Shepard method*
- **Authors**: David Levin, José M. Ramón, Juan Ruiz-Alvarez, Dionisio F. Yáñez
- **Source**: https://arxiv.org/abs/2412.02286 (`arXiv:2412.02286v1`, submitted 2024-12-03)
- **Copyright**: Copyright © 2024 David Levin, José M. Ramón, Juan Ruiz-Alvarez, Dionisio F.
  Yáñez (retained under the source license).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided "as-is" and without warranties of any
  kind, as set forth in Section 5 of CC BY 4.0.
- **Modifications**: These Lean 4 modules (`Papers/arxiv_2412_02286.lean` and
  `Papers/arxiv_2412_02286/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted from the source preprint `arXiv:2412.02286v1`.
- **Non-Endorsement**: Nothing in this formalization constitutes or implies endorsement by the
  original authors.

## Mathematical Scope

Every mathematical definition, construction, lemma, theorem, remark, and analytical test problem
in the compiled TeX manuscript (`nonlinearshepard_v3.tex`, Sections 2–4) is formalized **under
standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero
external megatheorem axioms, and zero unproven conjecture hypotheses:

- **Shifted radial weights, linear Shepard, and WENO-Shepard operators (Section 2)**:
  Shifted radial kernels $\omega_i(x) = \omega(\|x_i - x\| / h)$, linear Shepard weights $W_i(x)$
  and interpolant $\mathcal{I}_{\mathrm{S}}(x)$, nonlinear WENO-Shepard weights
  $\alpha_i(x) = W_i(x) / (\varepsilon + I_i)^t$ and $\mathcal{W}_i(x)$, nonlinear interpolant
  $\mathcal{I}_{\mathrm{WENO-S}}(x)$, partition of unity on the positive-denominator locus
  (established across $\Omega$ when the support radius satisfies $c > 1$ and $\omega > 0$ on
  $[0, 1]$, or globally on $\mathbb{R}^n$ for strictly positive rapid-decay weights), constant
  reproduction, and singular-kernel nodal interpolation limits ($\omega(r) \to +\infty$ as
  $r \to 0^+$).
- **Discrete linear least-squares smoothness indicators (Section 2.1)**:
  Stencil balls $\mathcal{S}_i = \chi_N \cap B(x_i, c h)$ with mesh-packing cardinality bounds,
  discrete $\Pi_1(\mathbb{R}^n)$ least-squares polynomial fitting, $I_i = O(h)$ decay on $C^1$ /
  Lipschitz stencils and $I_i = O(h^2)$ decay on $C^{1,1}$ / $C^2$ stencils (Property P1), and
  $h$-independent positive lower bounds $I_i \ge c_I > 0$ on jump-crossing stencils containing a
  $\Pi_1(\mathbb{R}^n)$-unisolvent same-side subset (Property P2).
- **Smoothness, smooth-region convergence, and discontinuity capture (Section 3)**:
  Global $C^\nu(\Omega)$ regularity of $\mathcal{I}_{\mathrm{WENO-S}}$ when the shifted radial
  kernels are $C^\nu(\Omega)$ (Theorem 3.1), including global $C^2(\mathbb{R}^n)$ and
  $C^4(\mathbb{R}^n)$ regularity for Wendland's compactly supported $W_2$ and $W_4$ radial basis
  functions; first-order $O(h \|\nabla f\|_\infty)$ accuracy on bounded open convex domains with
  interior weight coverage (Theorem 3.2); $O(1)$ cross-interface diffusion of the linear Shepard
  operator within distance $\le c h$ of $\Gamma = \gamma^{-1}(0)$ (Remark 3.1); and near-interface
  discontinuity capture for $\mathcal{I}_{\mathrm{WENO-S}}$ on both $\Omega^+$ and $\Omega^-$ at
  distance $> 2h$ from a $C^2$ hypersurface $\Gamma$ (Theorem 3.3), both under pure $C^1$ branch
  regularity ($O(h) + O(h^t)$, giving $O(h)$ for $t \ge 1$ such as $t = 4$) and under $C^2$ branch
  regularity ($O(h) + O(h^{2t})$ under $\varepsilon = O(h^2)$ scaling).
- **Numerical error metrics, dyadic grids, Halton points, and 2D test problems (Section 4)**:
  Discrete $\ell^\infty$ (`discreteMAE`) and $\ell^2$ (`discreteRMSE`) error norms, empirical
  convergence rates $r_l^\infty$ and $r_l^2$, dyadic grid $\chi_{2^l + 1}$ fill-distance and
  separation-radius identities on $[0, 1]^2$, 2D Halton low-discrepancy point sets (`haltonPoints2D`,
  `haltonGrid2D`), Wendland shape parameter $\varepsilon = \lfloor (2^l + 1)/2 \rfloor / \sqrt{2}$,
  Franke's smooth test function, and piecewise-smooth test functions across diagonal, circular, and
  square interfaces, together with concrete non-degenerate 2D joint witnesses
  (`intendedDomainWitness2D`, `intendedDomainWitness2D_neg`, `intendedDomainWitness2D_unisolvent`,
  `intendedDomainWitness2D_c1`) inside the near-interface diffusion zone satisfying all
  discontinuity-capture hypotheses simultaneously. Floating-point evaluation tables (Tables 1–2)
  and surface plots (Figures 1–3) in Section 4 are numerical experiments in the source paper rather
  than formal theorems.

## Section-to-Module Mapping

| Paper Section (`arXiv:2412.02286v1`) | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| Section 2 & Section 4 (`\label{NE}`, Wendland RBFs) | `Papers.arxiv_2412_02286.Weights` | `shiftedWeight`, `linearShepardWeight`, `linearShepardInterp`, `wenoUnnormWeight`, `wenoWeight`, `wenoShepardInterp`, `sum_wenoWeight_eq_one`, `sum_shiftedWeight_pos_of_fillDistance`, `sum_shiftedWeight_pos_of_pos`, `wenoShepardInterp_const`, `tendsto_linearShepardInterp_node_of_tendsto_atTop`, `tendsto_wenoShepardInterp_node_of_tendsto_atTop`, `wendlandW2`, `wendlandW4`, `contDiff_wendlandW2_norm`, `contDiff_wendlandW4_norm` |
| Section 2.1 | `Papers.arxiv_2412_02286.SmoothnessIndicators` | `stencil`, `card_stencil_le`, `IsDiscretePolyLeastSquares`, `leastSquaresFitOn`, `smoothnessIndicator`, `smoothnessIndicator_le_of_fderiv_lipschitz`, `smoothnessIndicator_le_of_contDiffOn`, `smoothnessIndicator_ge_of_unisolvent_jump` |
| Section 3, Theorems 3.1 & 3.2 | `Papers.arxiv_2412_02286.SmoothnessAndAccuracy` | `contDiffOn_wenoWeight`, `contDiffOn_wenoShepardInterp`, `contDiffOn_wenoShepardInterp_wendlandW2`, `contDiffOn_wenoShepardInterp_wendlandW4`, `wenoShepardInterp_sub_le_of_fderiv`, `wenoShepardInterp_sub_le_of_coordinateDeriv`, `wenoShepardInterp_sub_le_of_fillDistance`, `wenoShepardInterp_wendlandW2_sub_le`, `wenoShepardInterp_wendlandW4_sub_le` |
| Section 3 (`\label{tildef}`, `\label{teo3new}` $C^2$ level-set geometry) | `Papers.arxiv_2412_02286.LevelSetGeometry` | `piecewiseJumpFunc`, `smoothnessIndicator_congr_ball`, `exists_node_in_smooth_region_of_dist_gt_two_h`, `exists_node_in_neg_region_of_dist_gt_two_h`, `exists_normal_ball_of_c2_levelSet_of_dist_gt_two_h`, `exists_normal_ball_neg_of_c2_levelSet_of_dist_gt_two_h` |
| Section 3, Theorem 3.3 (`\label{teo3new}`, $C^1$ / Lipschitz branches) | `Papers.arxiv_2412_02286.DiscontinuityCaptureC1` | `smoothnessIndicator_le_of_lipschitz`, `smoothnessIndicator_le_of_contDiffOn_one`, `wenoPiecewiseErrorBoundC1`, `wenoPiecewiseErrorLinearBoundC1`, `wenoShepardInterp_piecewise_error_c1_of_dist_gt_two_h`, `wenoShepardInterp_piecewise_error_c1_linear_of_dist_gt_two_h`, `wenoShepardInterp_piecewise_error_c1_of_unisolvent_jump`, `wenoShepardInterp_piecewise_error_c1_linear_of_unisolvent_jump`, `wenoShepardInterp_piecewise_error_c1_neg_of_dist_gt_two_h`, `wenoShepardInterp_piecewise_error_c1_neg_linear_of_unisolvent_jump` |
| Section 3, Remark 3.1 & Theorem 3.3 (`\label{teo3new}`, $C^2$ branches) | `Papers.arxiv_2412_02286.DiscontinuityCapture` | `wenoPiecewiseErrorBound`, `wenoShepardInterp_piecewise_error_of_witness`, `wenoShepardInterp_piecewise_error_of_dist_gt_two_h`, `wenoShepardInterp_piecewise_error_of_unisolvent_jump`, `wenoShepardInterp_piecewise_error_neg_of_dist_gt_two_h`, `wenoShepardInterp_piecewise_error_neg_of_unisolvent_jump`, `linearShepardWeight_ge_of_near_jump`, `linearShepardInterp_piecewise_const_error_ge` |
| Section 4 | `Papers.arxiv_2412_02286.NumericalExperiments` | `discreteMAE`, `discreteRMSE`, `discreteRMSE_le_discreteMAE`, `convergenceRate`, `unitSquare2D`, `regularGrid2D`, `fillDistance_regularGrid2D`, `separationRadius_regularGrid2D`, `haltonPoints2D`, `haltonGrid2D`, `wendlandShapeParam`, `frankeFunction`, `contDiff_frankeFunction`, `diagCurve`, `circleCurve`, `squareRegion`, `squareCurve`, `piecewiseFranke` |
| Sections 3 & 4 (2D near-interface joint witnesses) | `Papers.arxiv_2412_02286.DiscontinuityCaptureWitnesses` | `intendedDomainWitness2D`, `intendedDomainWitness2D_neg`, `intendedDomainWitness2D_unisolvent`, `intendedDomainWitness2D_c1` |
| Sections 2 & 3 (regularity & domain sharpness witnesses) | `Papers.arxiv_2412_02286.RegularityCounterexamples` | `exists_sum_linearShepardWeight_ne_one_of_compactSupport`, `counterexample_support_le_one_on_domain`, `counterexample_teo1_not_differentiableAt_node`, `counterexample_teo2_disconnected_domain` |
| Section 3 (2D connected non-convex $C^1(\overline{\Omega})$ witness) | `Papers.arxiv_2412_02286.NonconvexDomainCounterexample` | `counterexample_teo2_connected_nonconvex_domain` |
| Sections 2.1 & 3 (near-interface & stencil sharpness witnesses) | `Papers.arxiv_2412_02286.DiscontinuityCaptureCounterexamples` | `counterexample_teo3new_diameter_vs_radius`, `counterexample_teo3new_fixed_eps`, `counterexample_P2_low_card_stencil` |
| Top-level paper export | `Papers.arxiv_2412_02286` | Re-exports all eleven paper modules |
