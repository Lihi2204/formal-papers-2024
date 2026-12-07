# DDG Supercloseness on Shishkin Meshes (`arXiv:2402.08912 (v1)`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Xiaoqi Ma, Jin Zhang, Xinyi Feng, and Chunxiao Zhang, *"Supercloseness
of the DDG method for a singularly perturbed convection diffusion problem on Shishkin mesh"*,
`arXiv:2402.08912 (v1)` (submitted `2024-02-13`).

All definitions, intermediate estimates, main supercloseness theorems, benchmark instantiations,
and counterexamples are isolated inside `namespace Papers.arxiv_2402_08912` and verified
**under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and
no custom axioms or external axiomatized theorems.

## Source & Attribution

- **Title**: *Supercloseness of the DDG method for a singularly perturbed convection diffusion problem on Shishkin mesh*
- **Author(s)**: Xiaoqi Ma, Jin Zhang, Xinyi Feng, Chunxiao Zhang
- **Copyright**: Copyright © 2024 Xiaoqi Ma, Jin Zhang, Xinyi Feng, Chunxiao Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.08912 (`arXiv:2402.08912 (v1)`, submitted `2024-02-13`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Scope**: Formalizes all compiled mathematical results of `main.tex`
  (Sections 1–6), excluding `%`-commented draft passages in the TeX source and empirical floating-point
  GMRES tables (`Table 1`), while proving analytical well-posedness, parameter admissibility, and
  supercloseness on the Section 6 benchmark differential operator.
- **Regularity setting**: Uses smooth coercive coefficients `IsCoerciveConvDiffData α γ a b`
  ($a, b \in C^\infty(\mathbb{R})$, $a \ge \alpha > 0$, $b - \frac{1}{2}a' \ge \gamma > 0$ on
  $[0, 1]$) and smooth source $f \in C^\infty(\mathbb{R})$, yielding an arbitrary-order Shishkin
  decomposition `w = S + E` (`IsShishkinDecomposition`, specialized at order `k + 2` as used in
  Section 5 for Gauss–Lobatto superconvergence Eq. (17)).
- **Statement clarifications and repairs**: Seven minor discrepancies in the compiled preprint—covering
  boundary jump penalties in Eq. (7), the Hilbert-matrix admissibility constant in Lemma 2,
  the coercivity factor in Lemma 4, strict $\theta > 1/2$ in Lemma 5, coarse-submesh restriction of
  $P^{(\theta)}$ in Remark 1 / Eq. (12), uniform coercivity-preserving penalty thresholds in
  Eqs. (10) and (44) / Remarks 2–3, and the exponential sign in Section 6's
  exact-solution expression—are documented in [Formalization Notes](#formalization-notes), proved via compiling
  counterexamples on real spaces, and paired with repaired Lean theorems.

## Module Architecture

Root module: [`Papers/arxiv_2402_08912.lean`](Papers/arxiv_2402_08912/).

| Module | Mathematical Content |
| :--- | :--- |
| `Mesh.lean` | 1D partitions `Partition1D`, coarse/fine subpartitions, and Roos–Shishkin mesh `shishkinMesh` |
| `BrokenSpace.lean` | Broken Sobolev spaces `MemBrokenH` (`TauCeti.Wkp`), cellwise $L^2$, traces/jumps/averages, integration by parts, `dgSpace P k` |
| `ConvectionDiffusionBVP.lean` | Operator `convDiffOp`, `IsCoerciveConvDiffData`, `IsClassicalBVPSolution`, $C^\infty$ solvability, small-`ε` comparison principle, benchmark coefficients |
| `Regularity.lean` | Uniform arbitrary-order Shishkin decomposition `IsShishkinDecomposition` (`w = S + E`, Section 2.1 Theorem 1) |
| `DDGScheme.lean` | Constructive polynomial inverse inequalities, boundary-penalized `ddgDiffusiveFlux`, `upwindFlux`, `ddgBilin`, energy norms, and penalty schedules |
| `FluxAdmissibility.lean` | Definition 1, Lemma 1, Corollary 1, repaired Hilbert-matrix Lemma 2, Galerkin orthogonality (Lemma 3), coercivity (Lemma 4), discrete unique solvability |
| `GaussLobatto.lean` | Cellwise Gauss–Lobatto interpolant `gaussLobattoProj` (`G_k`), $W^{l,q}$ bounds, and superconvergence Eq. (17) |
| `GaussRadau.lean` | Cellwise right-endpoint Gauss–Radau projection `gaussRadauProj` (`P_h`, Eq. (13)), stability, and Taylor bounds |
| `Projections.lean` | Global upwind-biased projection `upwindBiasedProj` (`P^{(θ)}`), Lemma 5 (`1/2 < θ ≤ 1`), composite interpolation `compositeInterp`, Remark 1, and $\theta = 1/2$ / full-mesh counterexamples |
| `ShishkinGaussLobatto.lean` | Fine-layer and coarse-mesh Gauss–Lobatto estimates on `shishkinMesh` |
| `InterpolationError.lean` | Coarse upwind-biased Shishkin estimates, Lemma 6, Theorem 2 (`‖w - π w‖_E`), and `‖G_k w - π w‖_E` bridges |
| `SuperclosenessTerms.lean` | Six-term splitting Eq. (33) (`ddgBilin_eta_eq_M1_to_M6`) and estimates for `ℳ_1`, `ℳ_3`, `ℳ_4`, `ℳ_5 = 0`, `ℳ_6` |
| `SuperclosenessFlux.lean` | Diffusive-flux splitting of `ℳ_2`, jump-penalty bound `abs_M2_jump_le`, and nodal `η'` bounds |
| `SuperclosenessFluxAvg.lean` | First-derivative average bounds `abs_M2_avgDeriv_le_thm3` and `abs_M2_avgDeriv_le_thm4` |
| `SecondDerivTraceHelpers.lean` | Interior second-derivative jump `[η'']_j` bounds across coarse, transition, and fine nodes |
| `SuperclosenessJump2.lean` | Unified fine-mesh second-derivative jump bound and Theorem 3 `ℳ_{2,\mathrm{jmp2}}` estimate |
| `SuperclosenessM2.lean` | Theorem 4 `ℳ_{2,\mathrm{jmp2}}` bound and combined `ℳ_2` bounds for Theorems 3 and 4 |
| `MainResults.lean` | DDG error-equation identity, `ddg_supercloseness_thm3`, `ddg_supercloseness_thm4`, penalty-schedule & remark specializations, `existsUnique_ddg_supercloseness_thm3`/`_thm4` |
| `ErrataCounterexamples.lean` | Compiling counterexamples on real spaces for the source discrepancies in Eq. (7), Lemma 2, Lemma 4, penalty schedules, and Section 6 |
| `Benchmark.lean` | Section 6 constant/smooth-source benchmark instantiations (`k = 1` and `k ≥ 2`) and joint parameter non-vacuity checks at `ε = 10⁻⁸` |

## Verification

- Build all modules: `lake build`
- Verify axioms: `lake exe axioms --module Papers.arxiv_2402_08912`
- Run linters: `lake exe runLinter --no-build`

## Formalization Notes

This document records mathematical statement discrepancies and clarifications encountered while
formalizing the compiled LaTeX source (`main.tex`, `arXiv:2402.08912 (v1)`,
submitted `2024-02-13`; `%`-commented draft passages are excluded). Every discrepancy below is
verified by compiling counterexamples in
[`ErrataCounterexamples.lean`](Papers/arxiv_2402_08912/ErrataCounterexamples.lean) and [`Projections.lean`](Papers/arxiv_2402_08912/Projections.lean)
under standard Lean axioms.

---

### 1. Boundary Jump Penalties in the Diffusive Numerical Flux (Eq. (7), `lines 303–304`)

- **Source statement**: In Eq. (7) (`lines 300–306`), the diffusive numerical flux sets
  $\widehat{w_h}(x_0) = w_h'(x_0)$ at $j = 0$ and $\widehat{w_h}(x_N) = w_h'(x_N)$ at $j = N$,
  omitting the boundary jump-penalty terms $(\beta_{0, j} / \Delta h_j) [w_h]_j$, while Definition 1
  (`lines 326–330`), the energy norm Eq. (9) (`line 446`), and
  the penalty schedules Eqs. (10) and (44) include the boundary indices
  $j = 0, N$ with nonzero jumps $[w_h]_0 = w_h(x_0^+)$ and $[w_h]_N = -w_h(x_N^-)$.
- **Discrepancy**: Without boundary jump penalties at $j = 0, N$, the literal flux violates
  Definition 1 (`IsAdmissibleDDGFlux`) on piecewise constant DG elements and loses coercivity in
  Lemma 4 (Eq. (11)) for every choice of $(\beta_0, \beta_1)$. (Note also the
  typographical $u_h$ / $\{w_h\}_j$ in Definition 1, `line 328`, for $w_h$ / $\{w_h'\}_j$.)
- **Counterexamples**:
  - `not_admissible_ddgDiffusiveFluxLiteral` (`ErrataCounterexamples.lean`): disproves admissibility
    of `ddgDiffusiveFluxLiteral` on every partition `Partition1D a b N`, degree `k`, and $(\beta_0, \beta_1)$.
  - `not_coercive_ddgDiffusiveFluxLiteral` (`ErrataCounterexamples.lean`): exhibits `vh ∈ dgSpace P 1`
    on `uniformUnitPartition 4` with `ddgBilinLiteral P 1 benchmarkConvection benchmarkReaction β0 β1 (2/3) vh.1 vh.1 < 0`.
- **Formalization repair**: `ddgDiffusiveFlux` (`DDGScheme.lean`) includes $(\beta_{0, j} / \Delta h_j)[w_h]_j$
  at $j = 0, N$ (matching Eq. (9) and standard DDG formulations in the cited literature),
  while `ddgDiffusiveFluxLiteral` records the literal expression and agrees with `ddgDiffusiveFlux`
  on continuous functions satisfying $w(a) = w(b) = 0$.

---

### 2. Hilbert-Matrix Factor in Lemma 2 (unnumbered display in Lemma 2, `lines 394–400, 425–427`)

- **Source statement**: For $\beta_1 = 0$, Lemma 2 (`line 397`) asserts admissibility of the DDG flux
  whenever $\beta_0 \ge \mu_2 + \frac{1}{4 \mu_1} \lambda_{\max}(H^{-1/2} O H^{-1/2})$ for $\mu_1 \in (0, 1)$,
  $\mu_2 \in (0, 1]$, where $H = (1 / (m + l - 1))_{1 \le m, l \le k}$ and $O = (1)_{1 \le m, l \le k}$,
  and `lines 426–427` specialize $\mu_1 = 1/2, \mu_2 = 1$ to $\beta_{0, j} = \lceil k^2 / 2 \rceil + 1$.
- **Discrepancy**: On general partitions ($\Delta h_j = \min(h_j, h_{j+1})$), each cell contributes
  trace energy at both endpoints via $\{v\}_j^2 \le \frac{1}{2}(v(x_j^+)^2 + v(x_j^-)^2)$ with
  $\lambda_{\max}(H^{-1/2} O H^{-1/2}) = k^2$ (`hilbertOnesRayleighMax_eq_sq`), so the Rayleigh
  bound is $M(k, 0) \le 2 k^2$ rather than $\frac{1}{4} k^2$.
- **Counterexample**:
  - `not_isAdmissibleDDGFlux_hilbert_quarter_factor` (`ErrataCounterexamples.lean`): at `k = 1`,
    `N = 4` (`uniformUnitPartition 4`), `μ₁ = 1/2`, `μ₂ = 1/2`, `β0 = fun _ ↦ 1`, the inequality
    `β0 j ≥ μ₂ + (1 / (4 * μ₁)) * hilbertOnesRayleighMax 1` holds everywhere (`1 ≥ 1`), yet
    `¬ IsAdmissibleDDGFlux P 1 β0 0`.
- **Formalization repair**: `isAdmissibleDDGFlux_zero_beta1_of_hilbert` (`FluxAdmissibility.lean`)
  establishes admissibility on arbitrary partitions under
  `∀ j, β0 j ≥ μ₂ + (2 / μ₁) * hilbertOnesRayleighMax k` (with `hilbertOnesRayleighMax_eq_sq`
  proving `hilbertOnesRayleighMax k = k^2` constructively via shifted Legendre polynomials).

---

### 3. Energy-Norm Coercivity Constant in Lemma 4 (Eq. (11), `line 470`)

- **Source statement**: Under admissibility of the numerical flux (Definition 1)
  and Eq. (2), Lemma 4 (`line 470`) states $B(v_h, v_h) \ge \Vert v_h \Vert_E^2$
  with coercivity constant $1$ in the full $\beta_{0, j}$-weighted energy norm Eq. (9).
- **Discrepancy**: Definition 1 only gives $\mu_1 \in (0, 1)$ and $\mu_2 \in (0, 1]$, leaving at least
  $(1 - \mu_1) \in (0, 1)$ of the diffusive gradient norm and $\mu_2 \in (0, 1]$ of the unit-weight
  jump norm (rather than $1$ of the $\beta_{0, j}$-weighted jump norm).
- **Counterexample**:
  - `not_ddgBilin_ge_one_mul_energyNormSq` (`ErrataCounterexamples.lean`): on a 4-cell Shishkin mesh
    (`ε = 1/16`, `α = 2`, `γ = 3/2`, `σ = 2`, `θ = 2/3`, `k = 1`, `β1 = 0`, `β0 = 64`), both flux
    admissibility and `IsCoerciveConvDiffData` hold, yet there exists `vh ∈ dgSpace P 1` with
    `ddgBilin P (1/16) benchmarkConvection benchmarkReaction β0 0 (2/3) vh.1 vh.1 < ddgEnergyNormSq P (1/16) (3/2) β0 vh.1`.
- **Formalization repair**: `ddgBilin_coercive_of_admissible` (`FluxAdmissibility.lean`) proves
  coercivity with constant `min (1 - μ₁) μ₂` against `ddgEnergyNormSq P ε γ (fun _ ↦ 1) vh.1`,
  and `ddgBilin_half_energyNormSq_le` proves coercivity with constant `1 / 2` in the full
  $\beta_{0, j}$-weighted energy norm `ddgEnergyNormSq P ε γ β0 vh.1` whenever
  `∀ j, 4 * ddgFluxBoundConst k β1 ≤ β0 j`.

---

### 4. Strict $\theta > 1/2$ Condition and Matrix Inverse in Lemma 5 (`lines 511, 597, 606–625`)

- **Source statement**: Section 4.1 (`line 511`) permits $\frac{1}{2} \le \theta \le 1$, and Lemma 5
  (`lines 541–636`, citing Meng et al. (2016, Lemma 2.6)) invokes $\theta > 1/2$ at `line 597`
  while writing $\theta \ge 1/2$ at `line 618` and displaying a bidiagonal matrix for $\mathbb{A}^{-1}$
  at `lines 606–625` that drops terms beyond the first superdiagonal.
- **Discrepancy**: Unique solvability holds for all $\theta > 0$ (`existsUnique_isUpwindBiasedProj`),
  whereas the inverse matrix $\mathbb{A}^{-1}$ is full upper-triangular with geometric entries
  $\theta^{-1} (-(1 - \theta)/\theta)^{m}$, and uniform $O(h^{k+1})$ / $O(h^{k+3/2})$ bounds fail at
  $\theta = 1/2$ because $|(1 - \theta)/\theta| = 1$ causes algebraic growth across cells.
- **Counterexample**:
  - `not_uniform_bound_upwindBiasedProj_half` (`Projections.lean`): at `k = 1`, `θ = 1/2` on
    `uniformUnitPartition N`, for every constant `C > 0` there exist arbitrarily large even `N` and
    a smooth polynomial `w(x) = x^2` where `‖w - P^{(1/2)} w‖_{L^∞(I_0)} > C * (1 / N)^2`.
- **Formalization repair**: `Projections.lean` establishes the full geometric-series inverse bound
  and uniform $L^\infty$ / $W^{1,\infty}$ / $W^{2,\infty}$ / $L^2$ error bounds under strict
  `1 / 2 < θ` and `θ ≤ 1`, which are maintained throughout Theorems 2–4.

---

### 5. Composite Interpolation Definition Eq. (12) and Remark 1 (`lines 486–492, 518–530`)

- **Source statement**: Eq. (12) (`lines 486–492`) writes
  $(\pi w)|_{I_j} = (P^{(\theta)} w)|_{I_j}$ for $1 \le j \le N / 2$, referring to the global
  projection $P^{(\theta)} w$ on $\mathcal{T}_N$, and Remark 1 (Eq. (18),
  `line 521`) concludes $(w - P^{(\theta)} w)(x_{N/2}^-) = 0$ from Eq. (16).
- **Discrepancy**: On the full $N$-cell mesh $\mathcal{T}_N$, Eq. (16) applies only at the
  global right endpoint $x_N^-$, whereas at the interior node $x_{N/2}$ the global projection
  couples left and right traces via Eq. (15), so $(w - P^{(\theta)} w)(x_{N/2}^-) \ne 0$
  whenever $\theta < 1$.
- **Counterexample**:
  - `leftLim_sub_upwindBiasedProj_mid_ne_zero` (`Projections.lean`): on `uniformUnitPartition 4` with
    `k = 1`, `θ = 2/3`, and `w(x) = x^2`, `leftLim (w - (upwindBiasedProj P₄ 1 (2/3) w).1) (P₄.node 2) = -1/64 ≠ 0`.
- **Formalization repair**: `compositeInterp` (`Projections.lean`) applies `upwindBiasedProj` on the
  restricted coarse subpartition `P.coarseSubpartition (N / 2)` covering $[0, x_{N/2}]$, placing
  its terminal condition Eq. (16) at $x_{N/2}^-$ and yielding exact vanishing
  `leftLim_sub_compositeInterp_mid`, `rightLim_sub_compositeInterp_mid`, `nodeJump_sub_compositeInterp_mid`,
  and global upwind-flux orthogonality `upwindFlux_sub_compositeInterp_eq_zero`.

---

### 6. Transition and Coarse Penalty Lower Bounds in Eqs. (10) and (44), Remarks 2–3, and Section 6 (`lines 453, 1261, 1298, 1303, 1318, 1358, 1370–1378`)

- **Source statement**:
  - Eq. (10) (`line 453`) sets $\beta_{0, N/2} = \beta_1^2$ and Remark 2 (`line 1298`)
    sets $\beta_{0, j} = \beta_1^2$ for $0 \le j \le N/2$, with $\beta_1 = 1/(2k^2 + 2k)$ in Section 6.
  - Eq. (44) (`line 1261`), Remark 2 (`line 1303`), Remark 3 (`line 1318`), and Section 6
    (`lines 1358, 1370–1378`) set $\beta_{0, N/2} = \beta_1^2 N^{-1}$ (or $N^{-1}$ when $k = 1, \beta_1 = 0$)
    and take $\beta_{0, j} = \beta_1^2$ or $2$ on $0 \le j \le N/2 - 1$.
- **Discrepancy**: At $\beta_1 = 1/(2k^2 + 2k)$, $\beta_1^2 \le 1/16$, and in the Theorem 4 /
  Remark 2–3 schedules $\beta_{0, N/2} = O(N^{-1}) \to 0$ as $N \to \infty$ (and at $k = 1, \beta_1 = 0$,
  coarse $\beta_{0, j} = 2 < 64$). When the transition penalty falls below $1/8$, a piecewise linear
  tent supported on $I_{N/2} \cup I_{N/2+1}$ makes $B(v_h, v_h) < 0$ for large $N$ in both regimes.
  (Similarly, Remark 3's display for $k = 1, \beta_1 = 0$ assumes constant/sufficiently large coarse
  $\beta_{0, j} \ge 64 = 4\,\mathrm{ddgFluxBoundConst}\,1\,0$.)
- **Counterexamples** (`ErrataCounterexamples.lean`):
  - `ddgBilin_neg_of_penaltyScheduleThm4Literal` (Eq. (44), `line 1261`): for every `k ≥ 1`
    and `β1`, yields even `N` and `ε * N^2 ≤ 1` with `ddgBilin ... vh.1 vh.1 < 0`.
  - `ddgBilin_neg_of_penaltyScheduleThm3Literal` (Eq. (10), `line 453`, `β1 = 1/(2k^2+2k)`):
    yields even `N` and `ε * N ≤ 1` with `ddgBilin ... vh.1 vh.1 < 0`.
  - `ddgBilin_neg_of_remark2_literal` (`lines 1298, 1303`, `k ≥ 2`): proves negativity for all
    sufficiently large even `N` in both Remark 2 schedules.
  - `ddgBilin_neg_of_remark3_literal` (`lines 1318, 1370–1378`, `k = 1`, `β1 = 0`): proves
    negativity for all sufficiently large even `N` under `(2, N⁻¹, N^2)`.
- **Formalization repair**: `penaltyScheduleThm3` (`DDGScheme.lean`) scales by
  `κ₀ ≥ max 1 C_ε * (4 * ddgFluxBoundConst k β1)` and `penaltyScheduleThm4` keeps
  `β_{0, j} = κ₀ ≥ 4 * ddgFluxBoundConst k β1` uniformly on all `0 ≤ j ≤ N/2` (including
  `j = N/2`, and `64 ≤ κ₀` when `k = 1, β1 = 0`). Both schedules satisfy global coercivity and the
  supercloseness theorems (`MainResults.lean`, `Benchmark.lean`). Note also that Theorem 3–4 proofs
  assume $C^{k+2}$ regularity (`IsShishkinDecomposition ... (k + 2)`), as already noted at `lines 235, 849`
  of `main.tex`.

---

### 7. Exponential Sign in the Section 6 Exact-Solution Formula (Section 6, `lines 1333–1335`)

- **Source statement**: Section 6 (`lines 1333–1335`) writes $w(x) = x(1 - e^{2(1-x)/\epsilon})$ for
  the exact solution of `-ε w'' + (3 - x) w' + w = f(x)` on `(0, 1)`.
- **Discrepancy**: With $+2(1-x)/\epsilon$ inside the exponential rather than $-2(1-x)/\epsilon$,
  `wLit ε` satisfies $w(0) = w(1) = 0$ and $w \in C^\infty(\mathbb{R})$, yet both $|w(1/2)|$ and
  the forced source term $(L_\varepsilon w)(1/2)$ blow up exponentially at rate at least $\epsilon^{-1}$
  (specifically `1 / (2 * ε)` and `2 / ε` for `0 < ε ≤ 1/2`) as $\epsilon \to 0^+$, instead of
  describing an $\epsilon$-uniform smooth/layer-type exact solution.
- **Counterexample**:
  - `not_uniform_bound_benchmark_literal_exact` (`ErrataCounterexamples.lean`): proves `wLit ε 0 = 0`,
    `wLit ε 1 = 0`, `ContDiff ℝ ∞ (wLit ε)`, `1 / (2 * ε) ≤ |wLit ε (1 / 2)|`, and
    `2 / ε ≤ convDiffOp ε benchmarkConvection benchmarkReaction (wLit ε) (1 / 2)` for `0 < ε ≤ 1/2`.
- **Formalization treatment**: `Benchmark.lean` formalizes the Section 6 operator `-ε w'' + (3 - x) w' + w = f`
  for any $\epsilon$-uniform smooth source $f \in C^\infty(\mathbb{R})$ (`benchmark_supercloseness_thm3`,
  `benchmark_supercloseness_thm4`) and provides non-degenerate constant-source (`f = 1`) instantiations
  and Table 1 parameter non-vacuity checks (`ε = 10⁻⁸`, even `8 ≤ N ≤ 512`, `1 ≤ k ≤ 4`).
