# Self-Repellent Branching Random Walk (`arXiv:2407.15533`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anton Bovier, Lisa Hartung, and Frank den Hollander, *Self-repellent
branching random walk* (`arXiv:2407.15533`, `explosion-arxiv.tex`).

## Scope & Verification

All definitions, intermediate lemmas, main theorems (Theorem 1.1 and Theorem 1.2 in
both non-asymptotic parameter-window and large-$N$ fixed-parameter forms, with root normalization
$h^*(\emptyset) = 0$ for Theorem 1.2(ii)–(iii)), and formalization notes counterexamples are
formalized in `namespace Papers.arxiv_2407_15533` and proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Source-statement discrepancies and their
formal counterexamples and repairs are documented in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2407_15533.lean`: umbrella module importing all submodules below.
- `Papers/arxiv_2407_15533/Defs.lean`: deterministic binary branching tree $\mathbb{T}^{(N)}$,
  binary valuation and lexicographic order, spread-out cost $S_{\mathrm{spr}}$, collision local
  time $J_{N,\varepsilon}$, repulsion cost $S_{\mathrm{rep}}$, total energy $S$, spatial diameter
  $L_N$, path Cauchy–Schwarz inequality, and existence of rooted global minimizers.
- `Papers/arxiv_2407_15533/GibbsMeasure.lean`: discrete-time binary branching random walk with
  i.i.d. standard Gaussian edge increments (`ProbabilityTheory.gaussianReal 0 1`), product
  density (eq. (1.5)), partition function $Z_{N,\beta,\varepsilon}$ (eq. (1.4)), and
  self-repellent Gibbs measure $P_{N,\beta,\varepsilon}$ (eq. (1.3)).
- `Papers/arxiv_2407_15533/Monotonicity.lean`: subtree-swap strict monotonicity
  (Lemma 2.1), equivalence of the tree Dirichlet problem (eq. (2.2)) and
  increment flow conservation (eqs. (2.4)–(2.5)), descendant boundary sum
  recursion (Lemma 2.2), and uniqueness of harmonic extensions.
- `Papers/arxiv_2407_15533/Repulsion.lean`: lattice snapping (Lemma 3.1), bucket
  Cauchy–Schwarz lower bounds, confinement bounds (Lemma 3.2), and equispaced flat
  lattice witnesses.
- `Papers/arxiv_2407_15533/Dirichlet.lean`: closed-form general tree Dirichlet solution
  (Lemma 2.3), two-sided horizon approximation (eq. (2.28)), and exact solution
  and spread-out cost bound for the equispaced linear boundary condition (Lemma 3.5).
- `Papers/arxiv_2407_15533/OddDirichlet.lean`: symmetric odd lattice boundary condition
  (eq. (2.29)), large-horizon approximations (Lemma 2.4), $\varepsilon$-separation
  (Lemma 2.5), two-sided bounds (Lemma 2.6), and sharp leading-order spread-out
  cost asymptotics (Lemma 2.7).
- `Papers/arxiv_2407_15533/LowerBound.lean`: tree-ancestor Cauchy–Schwarz displacement inequality,
  order-statistic median dichotomy, non-asymptotic and large-$N$ lower bounds on total energy
  (Lemma 3.3), and tail concentration (Theorem 1.2(iii)).
- `Papers/arxiv_2407_15533/UpperBound.lean`: frozen-Dirichlet configuration (Lemma 3.5)
  and $(\beta\varepsilon)^{2/3} 2^{4N/3}$ upper bound on minimal total cost
  (Lemma 3.4).
- `Papers/arxiv_2407_15533/Spreading.lean`: main two-sided energy scaling theorem (Theorem 1.1)
  and lower, maximal, and tail spatial spread bounds for global minimizers (Theorem 1.2).
- `Papers/arxiv_2407_15533/ErrataCounterexamples.lean`: concrete counterexample configurations
  verifying the formalization notes documented in `## Formalization Notes`.
- `## Formalization Notes`: detailed record of mathematical discrepancies in
  `explosion-arxiv.tex` and their formal repairs.

## Formalization Notes

This section records mathematical discrepancies identified in the LaTeX source
`explosion-arxiv.tex` of Anton Bovier, Lisa Hartung, and Frank den
Hollander, *Self-repellent branching random walk* (`arXiv:2407.15533`), together with formal
counterexample witnesses in `Papers/arxiv_2407_15533/ErrataCounterexamples.lean` and repaired
statements proved under standard Lean axioms.

### 1. Missing $j = n$ Summand in the Descendant Boundary Sum Recursion (Lemma 2.2)

- **Source location**: Section 2.1, Lemma 2.2, eq. (2.13) (line 617)
  and lines 632–633; Lemma 2.3 (lines 659–672); eq. (2.28)
  (lines 727–734); and Section 2.3, Lemma 2.6 (lines 912–929) of `explosion-arxiv.tex`.
- **Note**: When summing $a(\mathbf{z}^{(j)})$ over $j = 1, \dots, n$, the $j = n$ term
  contributes $2^{M-n} a(\mathbf{z}^{(n)})$, which combines with
  $\sum_{j=n+1}^M 2^{M-j} a(\mathbf{z}^{(n)}) = (2^{M-n} - 1) a(\mathbf{z}^{(n)})$ to give
  $(2^{M-n+1} - 1) a(\mathbf{z}^{(n)})$. Line 633 drops the $j = n$ contribution and writes
  $(2^{M-n} - 1) a(\mathbf{z}^{(n)})$. This shift propagates to:
  1. Lemma 2.3 (line 660), where $b_n = (2^{M-n} - 1)^{-1}$ is singular at
     $n = M$ instead of $b_n = (2^{M-n+1} - 1)^{-1}$, and yields different values for eq. (2.16)
     ($1 \ne 1/3$ at $M = 2, n = 1$) and eq. (2.17) ($2/3 \ne 5/21$ at $M = 3, n = 2$,
     even when all denominators are nonzero);
  2. Eq. (2.28) (line 733), where $\bar{h}(\mathbf{z}^{(n)}) \le
     h(\mathbf{z}^{(n)})$ reverses the true inequality $h(\mathbf{z}^{(n)}) \le
     \bar{h}(\mathbf{z}^{(n)}) \le (1 + 2^{-(M-n-1)}) h(\mathbf{z}^{(n)})$, and even under the
     repaired direction the factor $1 + 2^{-M+n}$ fails (at $M = 4, n = 3$, $\bar{h} = 37/420 >
     36/420 = (1 + 2^{-1}) h$);
  3. Lemma 2.6 (eq. (2.53), lines 917 and 928), where the generation-$1$ lower bound is
     stated as $\varepsilon^2 2^{2M-4} / (1 - 2^{-M+1})^2$ instead of
     $\varepsilon^2 2^{2M-6} / (1 - 2^{-M})^2$ (at $M = 2, \varepsilon = 1$,
     $S_{\mathrm{spr}}(h^{\mathrm{Dir}}, \mathbb{T}^{(2)}) = 7/6 < 4$).
- **Counterexample and formalization**: `erratum_lisa_104_counterexample`, `erratum_solution_1_counterexample`,
  `erratum_error_1_counterexample`, and `erratum_cost_101_counterexample`
  (`ErrataCounterexamples.lean`) refute all four literal source statements. The corrected
  identities and bounds are proved in `descendantBoundarySum_eq_of_isFlowHarmonic`
  (`Monotonicity.lean`), `dirichletCoeff`, `dirichletSol`, `treeIncr_eq_of_isTreeHarmonic`, and
  `dirichletApprox_bounds` (`Dirichlet.lean`), and `spreadCost_oddDirichletSol_bounds`
  (`OddDirichlet.lean`).

### 2. Omitted $\frac{1}{2}$ Factor in Spread-Out Cost Asymptotics (Lemma 2.7)

- **Source location**: Section 2.3, Lemma 2.7, eqs. (2.60)–(2.61)
  (lines 959, 969, 989), and Section 3.3, Lemmas 3.4 and 3.5
  (lines 1231–1232, 1257–1265, 1279) of `explosion-arxiv.tex`.
- **Note**: Eq. (2.61) omits the factor $\frac{1}{2}$ from the definition of
  $W_n(h)$ in eq. (1.7) (line 383), yielding leading asymptotic
  $\varepsilon^2 2^{2M-3}$ instead of $\varepsilon^2 2^{2M-4}$ in eq. (2.60) and
  Lemma 3.5 (where line 1257 also writes $S_{\mathrm{rep}}(h^{\mathrm{Dir}},
  \mathbb{T}^{(M)})$ instead of $S_{\mathrm{rep}}(h^{**}, \mathbb{T}^{(N)})$). In
  Lemma 3.4, optimizing with the true $\frac{1}{2}$ factor shifts the continuous
  optimization minimum to $\frac{3}{4}(4/3)^{2/3} \approx 0.9086$, while the source computes the
  stated upper bound constant $(16/3)^{1/3}(\frac{4}{3} + \frac{2}{8}(16/3)^{1/3}) \approx 3.0927$
  via a sign slip on $(16/3)^{-1/3}$; because $3 < 3.0927$, the literal inequality in
  Lemma 3.4 remains true.
- **Counterexample and formalization**: `erratum_conjecture_1_half_factor_counterexample`
  (`ErrataCounterexamples.lean`) proves that for every $C \in \mathbb{R}$ there exists $M \ge 1$
  with $|S_{\mathrm{spr}}(h^{\mathrm{Dir}}, \mathbb{T}^{(M)}) - 2^{2M-3}| > C M^2 2^M$ at
  $\varepsilon = 1$, giving a counterexample to eq. (2.60). `spreadCost_oddDirichletSol_asymptotic`
  (`OddDirichlet.lean`) proves the exact leading term $\varepsilon^2 2^{2M-4}$ with explicit
  $O(\varepsilon^2 M^2 2^M)$ error bound; `totalCost_freezeConfig_linearBoundary_eq`,
  `totalCost_freezeConfig_linearBoundary_asymptotic`, and `totalCost_freezeConfig_linearBoundary_le`
  (`UpperBound.lean`) establish the exact combined decomposition and sharp bound; and
  `totalCost_min_le_const_mul` (constant $3$) and `totalCost_min_le_source_const` (exact
  Lemma 3.4 constant) prove the universal upper bound.

### 3. Positive-Branch Restriction and Ray Simplification in Lemma 2.4

- **Source location**: Section 2.2, Lemma 2.4 (eqs. (2.30)–(2.31),
  lines 753–771 and 867–874) of `explosion-arxiv.tex`.
- **Note**:
  1. Although lines 756–762 state formulas (2.30) and (2.31)
     under the full symmetric odd boundary condition (eq. (2.29)), the proof (line 776)
     immediately restricts to the positive branch $z_1 = 1$. On the negative branch $z_1 = 0$,
     both approximations fail (with opposite sign on $h^{\mathrm{Dir}}$ and $a$).
  2. Along the all-ones ray $1^{(n)}$ ($n \ge 2$), the expression in line 867 gives
     $$2\sum_{k=2}^n 2^{-k} - 2^{-n}\sum_{k=2}^n 1 = (1 - 2^{1-n}) - (n - 1) 2^{-n} =
     1 - (n + 1) 2^{-n}$$
     rather than $1 - n 2^{-n}$ (line 872), so adding $n 2^{-n-1}$ yields $1 - (n + 2) 2^{-n-1}$
     rather than $1 - n 2^{-n-1}$ (lines 765 and 873).
- **Counterexample and formalization**: `erratum_direxpl_branch_false_counterexample` witnesses unbounded
  error against eq. (2.30) and relative error $> 2$ against eq. (2.31)
  on $z = [\mathrm{false}]$, and `erratum_direxpl_ray_counterexample` separates the leading ray
  coefficient $\frac{1}{2}\varepsilon 2^{M-1}$ from $\frac{3}{4}\varepsilon 2^{M-1}$ at $n = 2$
  for all $M \ge 5, \varepsilon > 0$ (`ErrataCounterexamples.lean`). The branch-restricted theorems
  `treeIncr_oddDirichletSol_approx`, `oddDirichletSol_approx`, and the exact ray evaluation
  `oddDirichletApprox_replicate_true` are proved in `OddDirichlet.lean`.

### 4. Unscaled and Closed-Endpoint Confinement in Lemma 3.2

- **Source location**: Section 3.1, Lemma 3.2 (lines 1039–1045) of
  `explosion-arxiv.tex`.
- **Note**:
  1. The interval length is written "$2^K$" without the interaction length scale $\varepsilon$.
  2. Confinement to an interval of length $\varepsilon 2^K$ is stated without excluding the right
     endpoint: two particles at $0$ and $\varepsilon$ lie in $[0, \varepsilon]$ (length
     $\varepsilon \cdot 2^0$) yet have distance $\varepsilon$ and incur $0$ collisions rather than
     $2^0 \cdot 2^1 (2^1 - 1) = 2$.
  3. The statement mixes generation indices $n$ and $N$, refers to $I_{n,\varepsilon}$ as
     "repulsion cost" (omitting $\beta$), and lists $2^K + 2$ lattice sites instead of $2^K$.
- **Counterexample and formalization**: `erratum_flat_1_unscaled_counterexample` and
  `erratum_flat_1_closed_interval_counterexample` exhibit generation-$1$ configurations in $[0, 1]$
  with $0$ collisions. The repaired lower bounds under half-open confinement $[a, a + \varepsilon
  2^K)$ or strict spread $L_n < \varepsilon 2^K$ and the $2^K$-site equality witness are proved in
  `collisionCountAt_ge_flat_of_mem_Ico`, `collisionCountAt_ge_flat`, `repulsionCost_ge_flat`,
  `flatLatticeConfig`, and `collisionCountAt_flatLatticeConfig` (`Repulsion.lean`).

### 5. Leading Constant in Lemma 3.3 (eq. (3.6))

- **Source location**: Section 3.2, Lemma 3.3, eq. (3.6)
  (lines 1052–1061 and 1215) of `explosion-arxiv.tex`.
- **Note**: Eq. (3.6) asserts a minimal total-cost lower bound for
  large $N$ with leading constant $\frac{2}{3} 2^{2/3} \approx 1.0583$ (repeated from the heuristic
  line 517, while even the proof's own optimization at line 1215 yields $3^{-1/3} \approx 0.6934$
  from the $4\times$-inflated $\chi = \varepsilon^2 / (6\beta)$). This literal leading constant
  $\frac{2}{3} 2^{2/3}$ is false for every sufficiently large $N$: taking `freezeConfig
  (linearBoundary M ε) M` with $2^M \in [\frac{3}{2} x, 3x)$, $x = (\beta/\varepsilon^2)^{1/3}
  2^{2N/3}$, yields total cost at most $\frac{593}{576}(\beta\varepsilon)^{2/3} 2^{4N/3} +
  O(\varepsilon^2 N^2 2^{2N/3}) \le \frac{33}{32}(\beta\varepsilon)^{2/3} 2^{4N/3}$ for all large
  $N$, strictly below $\frac{2}{3} 2^{2/3} (\beta\varepsilon)^{2/3} 2^{4N/3}$.
- **Counterexample and formalization**: `erratum_lowerbound_20_counterexample` (`ErrataCounterexamples.lean`)
  proves that for all $\beta > 0, \varepsilon > 0$ there exists $N_0$ such that for all $N \ge N_0$
  a rooted configuration achieves total cost $\le \frac{33}{32}(\beta\varepsilon)^{2/3} 2^{4N/3}$,
  with $\frac{33}{32} + \frac{1}{64} < \frac{2}{3} 2^{2/3}$. The unconditional non-asymptotic and
  large-$N$ lower bounds are proved with explicit constant $c = \frac{1}{128}$ in
  `totalCost_ge_const_mul` and `totalCost_ge_of_fixed_params` (`LowerBound.lean`).

### 6. Parameter-Regime Restrictions in Theorem 1.1 and Theorem 1.2(i)

- **Source location**: Section 1.3, Theorem 1.1 (lines 407–410) and Theorem 1.2(i)
  (lines 422–426) of `explosion-arxiv.tex`.
- **Note**: Unlike Section 1.2 (line 366, "$N$ large and $\beta, \varepsilon$ fixed") and
  Lemmas 3.3–3.4 ("Fix $N \in \mathbb{N}$ sufficiently
  large"), the statements of Theorem 1.1 and Theorem 1.2(i) omit the large-$N$
  threshold $N \ge N_0(\beta, \varepsilon)$ (equivalently, for fixed $N$, the parameter-window
  restriction $2^{-2N} \le \beta / \varepsilon^2 \le 2^{N - 9}$). When $\beta / \varepsilon^2 \gg
  2^N$, placing one particle per $\varepsilon$-spaced site up to generation $N$ incurs zero
  collisions and total cost $O(\varepsilon^2 2^N) \ll (\beta \varepsilon)^{2/3} 2^{4N/3}$.
  Similarly, when $\beta / \varepsilon^2 \le 2^{-2N}$, the identically zero configuration
  $h \equiv 0$ has total cost $\beta 2^N(2^N - 1) < (\beta \varepsilon)^{2/3} 2^{4N/3}$ and
  spread length $L_N = 0$.
- **Counterexample and formalization**: `erratum_main_1_unrestricted_beta_counterexample` constructs, for
  every $c > 0$ at $N = 1, \varepsilon = 1$, a parameter $\beta > 0$ whose global minimizer has
  total cost strictly less than $c (\beta \varepsilon)^{2/3} 2^{4N/3}$. Both the explicit
  parameter-window bounds (`main_cost_bounds` with $c = 1/128, C = 3$, and
  `main_spreadLength_ge` for $N \ge 7$) and the large-$N$ fixed $(\beta, \varepsilon)$ statements
  (`main_cost_bounds_of_fixed_params`, `main_spreadLength_ge_of_fixed_params`) are proved in
  `Spreading.lean`.

### 7. Root Normalization and Unbound Symbol $\gamma$ in Theorem 1.2(ii)–(iii)

- **Source location**: Section 1.3, Theorem 1.2(ii)–(iii) (lines 427–438) of
  `explosion-arxiv.tex`.
- **Note**:
  1. Both $S_{\mathrm{spr}}(h, \mathbb{T}^{(N)})$ and $S_{\mathrm{rep}}(h, \mathbb{T}^{(N)})$ are
     invariant under global spatial translations $h \mapsto h + c$, so an unrooted global minimizer
     need not satisfy origin-centered upper bounds on $|h^*(\mathbf{z})|$.
  2. Line 435 writes the tail threshold as $c'' 2^{2N/3}(\beta\varepsilon)^{1/3}\gamma/\delta$,
     containing a stray unbound symbol $\gamma$ (in Section 4, line 1412, $\gamma$ denotes the
     rescaled cutoff $K 2^{-2N/3}$, not a free parameter).
- **Counterexample and formalization**: `erratum_main_3_unrooted_counterexample` constructs, for every
  $\beta \ge 0$, $\varepsilon, R \in \mathbb{R}$, and $N \in \mathbb{N}$, an unrooted global
  minimizer with $|h(\mathbf{z})| > R$ on all of $\mathbb{T}^{(N)}$. Under the root normalization
  $h^*(\emptyset) = 0$ (guaranteed to exist by `exists_isCostMinimizer_root_zero`),
  `main_max_abs_le` and `main_tail_card_le` (`Spreading.lean`) prove parts `(ii)` and `(iii)`
  with explicit constants $C = 3$ and $c'' = 2\sqrt{3} + 1$.

### 8. Branch-Restriction Adjustment in Lemma 2.5

- **Source location**: Section 2.2, Lemma 2.5 (eq. (2.51)) of `explosion-arxiv.tex`.
- **Note**: Lemma 2.5 specifies the boundary condition
  $u(\mathbf{z}^{(M)}) = \varepsilon \sum_{\ell=2}^M 2^{M-\ell} z_\ell + \tfrac{1}{2}\varepsilon$
  only on the positive branch $z_1 = 1$, while stating the separation bound
  $\min_{\mathbf{z} \neq \mathbf{y} \in \mathbb{T}^{(n)}} |h(\mathbf{z}^{(n)}) - h(\mathbf{y}^{(n)})| \ge \varepsilon$
  over all $\mathbf{z}, \mathbf{y} \in \mathbb{T}^{(n)}$. Without constraining the negative branch
  $z_1 = 0$, the harmonic extension on the $z_1 = 0$ subtree is unconstrained and may coincide with
  values on the $z_1 = 1$ subtree (e.g., yielding $|h([\mathrm{false}]) - h([\mathrm{true}])| = 0 < \varepsilon$).
- **Formalization**: `OddDirichlet.lean` provides both valid completions of Lemma 2.5:
  `abs_sub_ge_of_isTreeHarmonic_head_true` restricts `z, y` to the positive branch
  (`z.head? = some true`, `y.head? = some true`) when `u` is specified only on the positive branch,
  while `abs_sub_oddDirichletSol_ge` establishes $\varepsilon$-separation across all distinct pairs
  in `binGen n` under the full symmetric odd boundary condition `oddLatticeBoundary` (eq. (2.29)).

## Source & Attribution

- **Title**: *Self-repellent branching random walk*
- **Author(s)**: Anton Bovier, Lisa Hartung, Frank den Hollander
- **Copyright**: Copyright © 2024 Anton Bovier, Lisa Hartung, Frank den Hollander (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.15533 (`arXiv:2407.15533v2`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache License 2.0 (`Apache-2.0`)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
