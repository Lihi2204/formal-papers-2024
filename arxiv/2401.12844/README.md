# Gelation and Localization in Multicomponent Coagulation with Multiplicative Kernel Through Branching Processes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2401.12844v1` by Jochem Hoogendijk, Ivan Kryven, and Camillo
Schenone, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies in the compiled source
`multicomponent_smoluchowski_through_pde.tex` (`arXiv:2401.12844v1`)
by Jochem Hoogendijk, Ivan Kryven, and Camillo Schenone, *Gelation and localization in
multicomponent coagulation with multiplicative kernel through branching processes*, together with
the verified repairs and genuine-carrier counterexamples formalized under standard Lean axioms in
`Papers.arxiv_2401_12844.Counterexamples`.

### 1. Perron–Frobenius Spectral Radius vs. $\ell^2$ Operator Norm for Asymmetric $A P$

- **Source locations**: Section 2, line 200 (extinction threshold $\|M\|_2 \le 1$ and criticality
  $\|M\|_2 = 1$ citing Harris 1963 and Athreya–Ney 1972); Theorem 2.3
  (line 227, $T_c = \|A P\|_2^{-1}$); Section 3.3,
  line 446; Corollary 2.4 (lines 230–232 and 452–457).
- **Description**: In Harris (1963, Chapter II) and Athreya–Ney (1972, Chapter V), almost-sure
  extinction of an irreducible multitype branching process with mean offspring matrix $M$ is
  governed by the Perron–Frobenius spectral radius $\rho(M) \le 1$ rather than the Euclidean
  $\ell^2$ operator norm $\|M\|_2 \le 1$. Although the coagulation kernel matrix $A$ is real
  symmetric, the product $A P = A \mathrm{diag}(p_1, \ldots, p_m)$ is generally asymmetric when
  the monodisperse weights $p_1, \ldots, p_m$ are unequal (characterized for symmetric
  irreducible $A$ by `isSymm_mul_diagonal_iff_const_of_isIrreducible`), in which case
  $\rho(A P) < \|A P\|_2$ and $\|A P\|_2^{-1} < \rho(A P)^{-1}$.
- **Counterexamples**:
  - `Papers.arxiv_2401_12844.l2OpNorm_inv_lt_criticalGelationTime_counterexample`: for $m = 2$,
    $A = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$, and
    $p = (1/3, 2/3)$, $A$ is symmetric and irreducible and `monodisperseInit p` satisfies all
    standing initial-data assumptions, while $\|A \mathrm{diag}(p)\|_2 = 2/3$ and
    $\rho(A \mathrm{diag}(p)) = \sqrt{2}/3$, so $\|A \mathrm{diag}(p)\|_2^{-1} = 3/2 < 2 <
    \rho(A \mathrm{diag}(p))^{-1} = 3/\sqrt{2}$.
  - `Papers.arxiv_2401_12844.extinctionProb_eq_one_of_l2OpNorm_gt_one_counterexample`: at $t = 2$
    for the same $(A, p)$, the expected offspring matrix $M = 2 A \mathrm{diag}(p)$ satisfies
    $\|M\|_2 = 4/3 > 1$, yet $\rho(M) = 2\sqrt{2}/3 < 1$ and the multitype Poisson branching
    process goes extinct almost surely from every starting type.
- **Formalized repair and symmetric specialization**: `criticalGelationTime A p` is defined as
  $(\mathrm{Matrix.perronRoot}(A * \mathrm{Matrix.diagonal}\, p))^{-1}$, under which Theorem 2.3
  and Corollary 2.4 hold cleanly (`contDiffOn_coagBranchingGF`,
  `solvesCoagulationPDE_coagBranchingGF`, `isGelationTime_reducedSmoluchowskiSol_criticalGelationTime`),
  and `criticalGelationTime_eq_inv_l2OpNorm_of_isSymm` recovers $\|A \mathrm{diag}(p)\|_2^{-1}$
  whenever $A \mathrm{diag}(p)$ is symmetric (in particular for equal weights $p_i = 1/m$).

### 2. Strictly Positive Monodisperse Weights for Finite-Time Gelation

- **Source locations**: Section 2, lines 125–130 (standing initial-condition assumptions),
  Theorem 2.3 (lines 222–228), and Corollary 2.4 (lines 230–232).
- **Description**: Section 2 requires $w_{\mathbf{n}}(0) \ge 0$,
  $\sum_{\mathbf{n}} \lvert \mathbf{n} \rvert w_{\mathbf{n}}(0) = 1$, and monodisperse support on
  $\{\mathbf{e}_i\}_{i=1}^m$, without requiring $p_i = w_{\mathbf{e}_i}(0) > 0$ for every $i$
  prior to Corollary 2.6 (which explicitly adds $p_i \neq 0$ for all $i \in [m]$). When some
  components have $p_i = 0$ and $A$ has zero diagonal entries, $A \mathrm{diag}(p)$ can be
  reducible or nilpotent and the system can be stationary with eternal mass conservation and no
  finite gelation time.
- **Counterexample**:
  - `Papers.arxiv_2401_12844.boundary_monodisperse_no_gelation_counterexample`: for $m = 2$,
    $A = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$, and $p = (1, 0)$, the
    initial distribution `monodisperseInit p` satisfies nonnegativity, unit total mass, and
    nonempty finite monodisperse support, yet `reducedSmoluchowskiSol A (monodisperseInit p)` is
    stationary for all $t \ge 0$, solves the full Smoluchowski equation globally on $[0, \infty)$
    with constant mass vector $p$, and admits no gelation time $T \in \mathbb{R}$, even though
    $\|A \mathrm{diag}(p)\|_2 = 1$.
- **Formalization**: Smoothness and the PDE solution in Theorem 2.3 hold on
  $(0, T_c) \times [0, \infty)^m$ for general nonnegative weights $p_i \ge 0$
  (`contDiffOn_coagBranchingGF`, `solvesCoagulationPDE_coagBranchingGF`), while positivity of
  $T_c$ and finite-time gelation at $T_c$ in Corollary 2.4 require $p_i > 0$ for all $i \in [m]$
  (and $m \ge 1$).

### 3. Column Offspring Rate $((A P)^T \boldsymbol{\rho})_l$, Time Factor in $\Lambda_l$, and Interior Simplex Domain in Localization

- **Source locations**: Section 2, eq. (2.10) (lines 249–251) and Corollary 2.6
  (lines 252–259); Section 3.4, eq. (3.33) (lines 496–498), eq. (3.42)
  (lines 550–552), and eq. (3.43) (lines 554–556).
- **Description**:
  1. In the proof of Corollary 2.6, eq. (3.33) (lines 496–498) defines the type-$l$ Poisson rate
     factor $\sigma_l := \sum_{k=1}^m \rho_k A_{kl} p_l = ((A P)^T \boldsymbol{\rho})_l$ (which
     equals $(P A \boldsymbol{\rho})_l = p_l (A \boldsymbol{\rho})_l$ when $A$ is symmetric) and
     eq. (3.42) (lines 550–552) derives $\Gamma(\boldsymbol{\rho}) = \sum_{l=1}^m (\rho_l
     \log(\rho_l / (t \sigma_l)) + t \sigma_l) - 1$, whereas eq. (2.10) (lines 249–251) writes
     $(A P \boldsymbol{\rho})_l$ in place of $((A P)^T \boldsymbol{\rho})_l$.
  2. In the convexity proof (eq. (3.43), lines 554–556), $\Lambda_l(\boldsymbol{\rho})$ is
     written as $\sup_{\lambda \in \mathbb{R}} \{\lambda \rho_l - \sigma_l (e^\lambda - 1)\}$
     without the time factor $t$, whereas $\sum_{l=1}^m \Lambda_l(\boldsymbol{\rho}) =
     \Gamma(\boldsymbol{\rho})$ requires $\sup_{\lambda \in \mathbb{R}} \{\lambda \rho_l -
     t \sigma_l (e^\lambda - 1)\}$.
  3. Section 2 defines $\Gamma$ and states its convexity on $\Delta_m$ (`probSimplex m`). For
     symmetric irreducible matrices $A$ with zero diagonal entries (such as
     $A = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$), the rate
     $\sigma_l(\boldsymbol{\rho}) = ((A P)^T \boldsymbol{\rho})_l$ can vanish at boundary points of
     the closed simplex $\Delta_m \setminus \Delta_m^\circ$ while $\rho_l > 0$, where the
     rate function has a logarithmic boundary singularity $+\infty$ and admits no finite real-valued
     convex extension from the open simplex $\Delta_m^\circ$ onto $\Delta_m$.
- **Counterexamples**:
  - `Papers.arxiv_2401_12844.localizationRate_ne_rowFormula_counterexample`: for $m = 2$,
    $A = \bigl(\begin{smallmatrix} 1 & 1 \\ 1 & 1 \end{smallmatrix}\bigr)$, $p = (1/3, 2/3)$,
    $t = 1/2 \in (0, T_c)$, and $\boldsymbol{\rho} = (1/2, 1/2)$, the column-rate formula equals
    $\frac{1}{2}\log(9/2) - \frac{1}{2}$ whereas the row-rate expression with
    $(A P \boldsymbol{\rho})_l$ equals $\log 2 - \frac{1}{2}$, so the asymptotic limit of
    $\frac{1}{N} \log w_{N \boldsymbol{\rho}}(t)$ does not equal the negative row-rate expression.
  - `Papers.arxiv_2401_12844.localizationRate_sup_without_time_ne_counterexample`: for $m = 1$,
    $A = (1)$, $p = (1)$, $t = 1/2 \in (0, T_c)$, and $\boldsymbol{\rho} = (1)$, the supremum
    without $t$ equals $0 \neq \log 2 - \frac{1}{2} = \Gamma(\boldsymbol{\rho})$, whereas including
    $t = 1/2$ recovers $\Gamma(\boldsymbol{\rho})$.
  - `Papers.arxiv_2401_12844.localizationRate_boundary_singularity_counterexample`: for $m = 2$,
    $A = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$,
    $p = (1/2, 1/2)$, and $t = 1/4 \in (0, T_c)$, the boundary vertex $\boldsymbol{\rho}_0 = (1, 0)
    \in \Delta_2 \setminus \Delta_2^\circ$ has $\rho_{0,0} > 0$ and $((A P)^T
    \boldsymbol{\rho}_0)_0 = 0$; consequently the extended rate `localizationExtRate A p (1/4) ρ₀`
    equals $\top$, `localizationRate A p (1/4) (1 - ε, ε)` diverges to $+\infty$ as
    $\varepsilon \to 0^+$, and no real-valued convex function on `probSimplex 2` agrees with
    `localizationRate A p (1/4)` on `posProbSimplex 2`.
- **Formalized repair and specializations**: `localizationRate A p t ρ` uses
  $((A * \mathrm{Matrix.diagonal}\, p)^T *ᵥ \boldsymbol{\rho})_l$, matches the row expression
  whenever $A \mathrm{diag}(p)$ is symmetric (`localizationRate_eq_rowFormula_of_isSymm`), equals
  the sum of the $t$-scaled Legendre–Fenchel suprema on the open simplex `posProbSimplex m`, is
  convex on `posProbSimplex m` (and on the full closed simplex `probSimplex m` whenever $A$ has
  strictly positive entries, as well as globally on `probSimplex m` as a $[0, \infty]$-valued
  lower-semicontinuous extended rate `localizationExtRate`), and attains its global minimum at an
  interior configuration in `posProbSimplex m`.

### 4. Boundary Mode $w_{\mathbf{0}}(t)$ in the Converse PDE Transformation

- **Source locations**: Section 2, Theorem 2.2 (eq. (2.6), lines 174–179); Section 3.2
  (eq. (3.14), lines 375–378).
- **Description**: Forming $\mathbf{u}(t, \mathbf{x}) = -\nabla_{\mathbf{x}} U(t, \mathbf{x}) =
  \sum_{\mathbf{n} \in \mathbb{N}_0^m} \mathbf{n} w_{\mathbf{n}}(t) e^{-\mathbf{n} \cdot
  \mathbf{x}}$ eliminates the $\mathbf{n} = \mathbf{0}$ coefficient $w_{\mathbf{0}}(t)$. Since
  zero-cluster coagulation kernels vanish ($K(\mathbf{0}, \mathbf{k}) = 0$) and the reduced
  Smoluchowski ODE for $\mathbf{n} = \mathbf{0}$ requires $\mathrm{d}w_{\mathbf{0}}/\mathrm{d}t =
  0$ (i.e., $w_{\mathbf{0}}(t) = w_{\mathbf{0}}(0)$), knowing that $\mathbf{u}$ solves the Burgers
  PDE alone cannot constrain the evolution of $w_{\mathbf{0}}(t)$.
- **Counterexample**:
  - `Papers.arxiv_2401_12844.coagGFVec_pde_converse_zero_mode_counterexample`: for $m = 1$,
    $A = (1)$, monodisperse initial data $w_0 = \mathrm{monodisperseInit}\,(1)$ satisfying all
    Section 2 standing assumptions, and $w_{\mathbf{n}}(t) = w^{\mathrm{red}}_{\mathbf{n}}(t) +
    t \mathbf{1}_{\{\mathbf{n} = \mathbf{0}\}}$ on $[0, 1)$, $\mathrm{coagGFVec}\, w$ is
    nonzero and satisfies the Burgers PDE together with all local Weierstrass M-test majorants on
    $(0, 1) \times (0, \infty)$, yet $w(1/2, \mathbf{0}) = 1/2 \neq w_0(\mathbf{0})$ and $w$ fails
    `IsReducedSmoluchowskiSolution`.
- **Formalization**: Both directions of Theorem 2.2 (`solvesCoagulationPDE_coagGFVec` and
  `isReducedSmoluchowskiSolution_of_coagGFVec_solvesCoagulationPDE`) make the uniform-convergence
  step of Section 3.2 (`multicomponent_smoluchowski_through_pde.tex:341`) explicit via minimal
  local Weierstrass M-test majorants (for $|w(s, \mathbf{n})| e^{-\mathbf{y}\cdot\mathbf{n}}$ in
  the forward PDE, and for $|w'(s, \mathbf{n})| e^{-\mathbf{y}\cdot\mathbf{n}}$ and
  $|w(s, \mathbf{n})| e^{-\mathbf{y}\cdot\mathbf{n}}$ on $(0, T) \times (0, \infty)^m$ in the
  converse). In addition, `isReducedSmoluchowskiSolution_of_coagGFVec_solvesCoagulationPDE` includes
  the explicit zero-mode invariance hypothesis `hw_zero : ∀ t ∈ Set.Ico 0 T, w t 0 = w₀ 0` (which
  holds trivially when $w_{\mathbf{0}}(0) = 0$ and $w_{\mathbf{0}}(t) = 0$, as for
  monodisperse initial data).

## Source & Attribution

- **Title**: Gelation and localization in multicomponent coagulation with multiplicative kernel
  through branching processes
- **Authors**: Jochem Hoogendijk, Ivan Kryven, Camillo Schenone
- **Copyright**: Copyright © 2024 Jochem Hoogendijk, Ivan Kryven, Camillo Schenone (retained under
  the license below)
- **Source**: https://arxiv.org/abs/2401.12844 (`arXiv:2401.12844v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties of any kind as set forth in Section 5
  of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2401_12844/*.lean`)
  and companion documentation (`README.md`) are an AI-generated mathematical formalization adapted
  from `arXiv:2401.12844v1`. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Mathematical Scope

All definitions, propositions, lemmas, theorems, and corollaries of `arXiv:2401.12844v1` are
formalized inside `namespace Papers.arxiv_2401_12844` under standard Lean axioms, built on
shared foundation modules for formal multivariate Lagrange–Good inversion, Perron–Frobenius
spectral bounds and principal minors, and multitype Galton–Watson total progeny distributions:

- **Multicomponent Smoluchowski equations and global reduced well-posedness (`Defs.lean`)**:
  multiplicative bilinear kernel $K(\mathbf{k}, \mathbf{l}) = \mathbf{k}^T A \mathbf{l}$,
  monodisperse initial distributions, total mass vector, full and reduced Smoluchowski solution
  predicates, gelation time uniqueness, generating function transforms, multidimensional inviscid
  Burgers PDE predicate, Perron-root critical time `criticalGelationTime`, `localizationRate`, and
  global existence, nonnegativity, continuity, and uniqueness of `reducedSmoluchowskiSol`.
- **Equivalence of full and reduced equations and forward PDE transform (`GeneratingPDE.lean`)**:
  Proposition 2.1 establishing pre-gelation coincidence and
  gelation-time equivalence between the full and reduced multicomponent Smoluchowski systems, plus
  the forward direction of Theorem 2.2.
- **Dirichlet-series uniqueness and converse PDE transform (`GeneratingPDEConverse.lean`)**:
  multivariate Laplace–Dirichlet uniqueness on $[1, \infty)^m$ and the converse direction of
  Theorem 2.2.
- **Multitype branching process and Lagrange–Good formula (`LagrangeFormula.lean`)**:
  general multitype offspring-to-progeny Lagrange–Good series and coefficient identity
  (`multitypeProgenyProb_eq_coeff_lagrange`, Lemma 3.2), plus the multitype Poisson
  offspring family, functional fixed-point system for the total progeny PGF, and
  $\mathbb{P}_t(\mathbf{T}^{(i)} = \mathbf{n})$ specialization.
- **Subset-sum closed form and real-analyticity (`ProgenyClosedForm.lean`)**:
  subset-sum Poisson factorization of $\mathbb{P}_t(\mathbf{T}^{(i)} = \mathbf{n})$, real-analyticity
  in $t \in \mathbb{R}$, and linear-in-$\lvert \mathbf{n} \rvert$ derivative bounds.
- **Implicit differentiation and branching PDE solution (`BranchingSolution.lean`)**:
  Lemma 3.1 (implicit time derivative and spatial Jacobian) and Theorem 2.3
  proving smoothness and the PDE identity on
  $(0, T_c) \times [0, \infty)^m$, together with spatial curl-freeness
  $\partial_{x_j} u_i = \partial_{x_i} u_j$ for symmetric $A$.
- **Coordinate symmetry and analytic continuation (`ProgenySymmetry.lean`,
  `BranchingTrajectory.lean`)**: zero-time closed-form evaluation, coordinate vanishing and
  symmetry $n_j p_i \mathbb{P}_t(\mathbf{T}^{(i)} = \mathbf{n}) =
  n_i p_j \mathbb{P}_t(\mathbf{T}^{(j)} = \mathbf{n})$, global reduced solution via the
  branching trajectory when $T_c > 0$, and real-analytic continuation to all $t \ge 0$.
- **Gelation time and explicit cluster-size formula (`GelationCorollaries.lean`)**:
  Corollary 2.4 and Corollary 2.5, linking pre-gelation mass conservation and
  post-gelation mass loss to the criticality threshold $T_c = \rho(A P)^{-1}$ of the multitype
  branching process and proving $w_{\mathbf{n}}(t) = \frac{p_i}{n_i}
  \mathbb{P}_t(\mathbf{T}^{(i)} = \mathbf{n})$ alongside pre-gelation full Smoluchowski solutions.
- **Asymptotic localization and variational rate properties (`LocalizationMinor.lean`,
  `LocalizationDuality.lean`, `LocalizationLimit.lean`, `Localization.lean`)**:
  exact principal-minor Poisson representation of total progeny probabilities, Corollary 2.6
  proving $\lim_{N \to \infty} \frac{1}{N} \log w_{N \boldsymbol{\rho}}(t)
  = -\Gamma(\boldsymbol{\rho})$ directly for reduced, full, and global Smoluchowski solutions
  along arbitrary positive and rational rays, convexity via Legendre–Fenchel duality, global
  minimum attainment on the open probability simplex, and time-independent Perron eigenvector
  minimizers when $A P$ is row-stochastic.
- **Counterexamples and symmetric specializations (`Counterexamples.lean`)**:
  concrete counterexamples and symmetric-case equivalence theorems accompanying `## Formalization Notes`
  (comparing $\rho(A P)^{-1}$ with $\|A P\|_2^{-1}$ and $((A P)^T \boldsymbol{\rho})_l$ with
  $(A P \boldsymbol{\rho})_l$ for unequal monodisperse weights, boundary monodisperse weights
  without gelation, simplex-boundary logarithmic divergence, and the zero-mode converse PDE
  discrepancy).
