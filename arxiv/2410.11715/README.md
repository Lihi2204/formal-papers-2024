# Gaussian Upper Heat Kernel Bounds and Faber-Krahn Inequalities on Graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Christian Rose, *"Gaussian upper heat kernel bounds and Faber-Krahn inequalities on graphs"* (`arXiv:2410.11715v2`).

## Formalization Notes

The following discrepancies between the compiled text of Christian Rose, *"Gaussian upper heat kernel bounds and Faber-Krahn inequalities on graphs"* (`arXiv:2410.11715v2`, `main.tex`) and the corresponding Lean 4 theorems were identified and verified during formalization. Each mathematical discrepancy is accompanied by a compiling counterexample on a weighted graph satisfying the standing assumptions and by a amended Lean statement.

Note on macro suppression: `main.tex:113` defines `\newcommand{\eat}[1]{}`, so `main.tex:339–381` (`thm:normalizinggeneralizedglobal`), `2442–2452`, `2497–2507`, `2787–2795`, and `2833–2855` are excluded from the compiled preprint and omitted accordingly.

### 1. Subsection 3.1: Regularized Heat Subsolutions (`lem:ffunctions`, `prop:KRa`, `lemma:maxandintgeneral`, `lem:energyestimate`)

- **Locations**: `main.tex:840–887`, `main.tex:894–905`, `main.tex:909–919`, and `main.tex:984–995`.
- **Discrepancies**:
  1. Lemma 3.1 assumes `F ∈ C¹(ℝ)` with `F|_{(-\infty, 0]} = 0`, `F' ≥ 0`, and `sup_ℝ F' < ∞`, inferring at `main.tex:865` that `F_ε` is convex (`since F' ≥ 0 we have F_ε' ≥ 0 such that F_ε is convex`). Convexity of `F` is required to relate the discrete Laplacian of `F_ε ∘ u` to `F_ε'(u) Δu`.
  2. Proposition 3.2 (adapted from Keller–Rose 2022, Lemma 2.3) omits the hypothesis `v ≥ 0` on the heat subsolution `v`, and writes `2 η_t ∂_t η_t` on the right-hand side (`main.tex:903`) where the proof bounds its spatial supremum over `B`.
  3. Lemmas 3.3 and 3.4 write a linear factor `sup_ℝ F'` (`main.tex:916, 991`) in place of `(sup_ℝ F')²`, which arises from squaring the pointwise inequality `F((u_t - ε)_+) ≤ (sup_ℝ F') (u_t - ε)_+` (`main.tex:967`).
- **Counterexamples**: Proved on `(ℤ, intGraphWeight, 1)` in `Papers/arxiv_2410_11715/SubsolutionMaximal.lean`:
  - `exists_counterexample_lem_ffunctions_int` (monotone non-convex $C^1$ ramp),
  - `exists_counterexample_prop_KRa_neg_int` (spatially constant negative heat subsolution),
  - `exists_counterexample_lem_energyestimate_linear_sup_int` (scaled convex $C^1$ ramp with `sup_ℝ F' = 2000`).
- **Repairs**: `isHeatSubsolutionOn_comp_sub` adds `ConvexOn ℝ Set.univ F`; `prop_KRa_subsolution` adds non-negativity of `v` and takes the spatial supremum of `2 η_t ∂_t η_t`; `maximal_ineq_comp_sub` and `energy_estimate_comp_sub` use `(sup_ℝ F')²`. In Subsections 3.2–3.3, the smooth approximations `posPartApprox` are convex and satisfy `sup_ℝ F_k' ≤ 1`, so all downstream iteration constants remain intact.

### 2. Subsection 6.2: Mixed-Dimension Denominator in Theorem 6.2 (`thm:upperboundgeneral`)

- **Location**: `main.tex:2095–2118` (`\label{thm:upperboundgeneral}`, displayed bound at `main.tex:2105`).
- **Note**: Combining the `z = x` weighted $\ell^2$-estimate with denominator `(a_x τ)^{n_x / 4}` and the `z = y` estimate with denominator `(a_y τ)^{n_y / 4}` (`main.tex:2162–2163`) produces the denominator `a_x^{n_x / 4} a_y^{n_y / 4} τ^{n_{xy} / 2}` (where `n_{xy} = (n_x + n_y) / 2`), rather than the displayed `(√(a_x a_y) τ)^{n_{xy} / 2} = (a_x a_y)^{(n_x + n_y) / 8} τ^{n_{xy} / 2}`. When `n_x ≠ n_y`, the geometric-mean formula is not invariant under joint rescaling `(b, m) ↦ (λ b, λ m)` (under which `a_z` scales by `λ^{2 / n_z}` and `p_t` scales by `λ⁻¹`).
- **Counterexamples**: Proved on `(ℤ, λ b_ℤ, λ, intDist)` with `n_x = 1, n_y = 3` in `Papers/arxiv_2410_11715/GaussianBoundsCounterexample.lean` (`exists_counterexample_upperboundgeneral_unrepaired_int` and `exists_counterexample_upperboundgeneral_unrepaired_int_gamma`).
- **Formalization**: `minimalHeatKernel_le_of_faberKrahn_balls` in `Papers/arxiv_2410_11715/GaussianUpperBounds.lean` uses the exact factor `a_x^{n_x / 4} a_y^{n_y / 4} τ^{n_{xy} / 2}` (coinciding with the source formula when `n_x = n_y`, verified in `minimalHeatKernel_le_of_faberKrahn_balls_eq_dim`).

### 3. Section 7: Scale Conditions in Lemma 7.2 (`lem:FKapriori`)

- **Location**: `main.tex:2291–2317`.
- **Note**: The statement assumes only `0 ≤ r_hat ≤ r`, `O(r_hat, r, α Ψ)`, and `V(r_hat, r, α Φ, n)` in `B_o(r)`, whereas the proof (`main.tex:2306`) invokes Proposition 7.1 on `B_o(r)`, which requires `8 S ≤ r` and `V(r / 4, r, α Φ, n)` in `B_o(r)` (guaranteed by `4 r_hat ≤ r`). Every downstream call site in Section 7 satisfies `32 S ≤ 8 r_hat ≤ r`.
- **Counterexample**: Proved on a three-vertex weighted path (`Fin 3`) in `Papers/arxiv_2410_11715/ReverseDoubling.lean` (`exists_counterexample_lem_FKapriori_unrepaired_fin3`).
- **Formalization**: `dirichletEigenvalue_ge_of_onDiagonal_volumeDoubling` adds `8 * jumpSize b ρ ≤ r` and `4 * r_hat ≤ r`.

### 4. Section 7: Scale Factor `A` and Outer Diameter Bound (`lem:choicegammanprime`, `thm:normalizedclassicalFK`, `thm:fixeddimension`)

- **Locations**: `main.tex:2410–2426`, `main.tex:2566–2576`, and `main.tex:2604–2616`.
- **Discrepancies**:
  1. The scale multiplier `A = exp(2^{19 n} e Φ^{10} Ψ)` (`main.tex:2413, 2611`, and `A = exp(2^{19 n} e)` at `main.tex:2569`) omits the parameters `γ` and `α` needed in `main.tex:2524–2531` to enforce `A^η ≥ 2 / ε = γ α^{11} ln A` (the proof writes `2 / (α^{11} ln A)` without `γ`, and omits powers of `α` and `Φ` needed across the exponent `η = 2^{-21 n} α^{-10} Φ^{-10}`).
  2. The outer diameter hypothesis is stated as `r ≤ diam(M) / 2` (`2 r ≤ diam`), whereas reverse doubling (`main.tex:2516`) is applied on `B_o(A r)` at radius `A r`, which requires `2 A r ≤ diam(X)`.
- **Counterexamples**: Proved in `Papers/arxiv_2410_11715/FaberKrahnCounterexamples.lean`:
  - `exists_counterexample_unrepaired_choiceScaleA_int`: unified counterexample on `ℤ` with `m = deg_b` refuting `A = exp(2^{19 n} e)` for `Φ = Ψ = 1` as `α, γ` grow.
  - `exists_counterexample_unrepaired_diam_fin65`: finite-diameter counterexample on `Fin 65` (`diam = 64 = 2 · 32`) showing `2 r ≤ diam` without `2 A r ≤ diam` fails for every `A > 1`.
- **Repairs**: `choiceScaleA n γ α Φ Ψ = exp(2^{42 n + 2} e γ α^{31} Φ^{20} Ψ)` and `2 * A * r ≤ diam(X)` in `Papers/arxiv_2410_11715/FaberKrahnConverse.lean`; in Theorem 7.5 (`faberKrahn_normalizing_of_onDiagonal_volumeDoubling`), `normalizingGamma` is defined independently of `A` to avoid circularity with `A`.

### 5. Section 7: Variable-Dimension Crossover Threshold, Cylinder Domain, and Implicit `A(r)` (`thm:FKvariable`, `thm:FKlocalregclean`)

- **Locations**: `main.tex:2656–2710` and `main.tex:2760–2863`.
- **Discrepancies**:
  1. `main.tex:2664–2666, 2689–2692` claim `(ln r)^{p(r)} ≤ r` for all `r ≥ exp(1 ∨ 8 R₁)`, which fails when `p(r) > 1` (e.g., at `R₁ = 1/4, r = e^2, p = 4`, `(ln e^2)^4 = 16 > e^2`, making `ι(r) < 0`).
  2. `main.tex:2670–2671, 2758, 2764–2779` restrict `C` and `n` in `A(r)` and `a(r)` to `Q(r) = B_o(r) × [(ln r) / 8, r]` (with `θ` evaluated at `r' / 2` instead of `r' / 16`, and an extra outer `10 θ` term in `n'(r)` at `main.tex:2764`), whereas the proof (`main.tex:2798–2831`) compares balls up to radius `2 A r` over `[r' / 8, 2 A r]`. When `C(x, s)` grows with `s` outside `Q(r)`, both `Q(r)`-restricted `(A(r), a(r))` formulas fail even on constant-dimension graphs.
  3. The expressions for `A(r)` (`main.tex:2778`, and similarly `main.tex:533`) reference `Q^A(r)` / `B_o(A(r) r)` inside the right-hand side defining `A(r)` without a fixed-point or one-hop scale assumption; when `C(x, s) = s` (or on exponential-degree graphs), the circular inequality has no solution `A`.
- **Counterexamples**:
  - `unrepaired_innerScale_counterexample` (`Papers/arxiv_2410_11715/FaberKrahnVariableDimension.lean`): verifies `(ln e^2)^4 > e^2` and `1 / (2 ln(e^2 / 16)) < 0` at `R₁ = 1/4, r = e^2, p = 4`.
  - `exists_counterexample_unrepaired_Q_formula_int` (`Papers/arxiv_2410_11715/FaberKrahnCounterexamples.lean`): constructs `cutIntWeight` on `ℤ` with `m = deg_b` and `C(x, s) = max 200 (6 s)` satisfying all hypotheses `(O), (V), (L)` while giving a counterexample to both `Q(r)`-restricted `(a_var, A_var)` and `(a_loc, A_loc)` formulas.
  - `exists_no_fixedPoint_scaleA_linear_C` (`Papers/arxiv_2410_11715/FaberKrahnCounterexamples.lean`): proves the circular inequality `exp(2^{19 n} e ‖C‖_{Q_o(R, A r)}) ≤ A` has no solution `A ≥ 1` when `C(x, s) = s` and `r ≥ 1`.
- **Repairs**: `varScaleThreshold R₁ p = exp(max (max 4 (8 R₁)) (4 p^2))`, inner time-scale cylinder `innerTimeCyl ρ o r (r' / 8) (2 * A * r) = B_o(r) × [r' / 8, 2 A r]`, `theta` evaluated at `r' / 16`, exact dimension `n' = max n_Q (ln((max 1 ((2 A r)^2) φ_r)^{n_Q ι}))` (without `10 θ`), exact `2^{18 n_Q} C_Q^{13}` prefactor via one-hop double-ball comparison, and explicit one-hop scale/growth assumptions (`faberKrahn_variableDimension_of_onDiagonal_volumeDoubling` and `faberKrahn_of_onDiagonal_volumeDoubling_localRegularity` in `Papers/arxiv_2410_11715/FaberKrahnVariableDimension.lean`).

### 6. Section 1.2: Global Converse Theorems Without `diam_ρ(X) = ∞`, Circular `A(r)`, and `Remark 1.8` (`thm:countingmainglobal`, `thm:generalmainglobal`)

- **Locations**: `main.tex:432–500` (`\label{thm:countingmainglobal}` and `Remark 1.8`) and `main.tex:527–547`.
- **Discrepancies**:
  1. Part `(ii)` of Theorems 1.2 and 1.3 (`main.tex:449, 544`) omits the hypothesis `diam_ρ(X) = ∞` (which is present in Theorem 1.1 at `main.tex:321` and required in the Section 7 proofs via `r ≤ diam(X) / 2`). Without `diam_ρ(X) = ∞`, taking `r ≥ diam_ρ(X)` gives `U = X = B_o(r)`, so `λ(X) = 0` contradicts `FK(R_0, a', n')` for every `a' > 0`.
  2. The Section 1.2 converse formulas (`main.tex:432–443, 527–537`) inherit the threshold, `innerTimeCyl`, `r' / 16`, and self-referential `A(r)` / `B_o(A(r) r)` discrepancies from Section 7; on exponential-degree graphs, the circular `B_o(A r)` inequality `choiceScaleA ... ≤ A` (`main.tex:533`) admits zero solutions `A ∈ ℝ`.
  3. `Remark 1.8` (`main.tex:461–497`) writes `lim_{r → ∞} n'_o(r) ≤ n (2 + k) / 2` under polynomial degree growth `‖deg‖_{B_o(r)} ∈ O(r^k)`, treating `lim_{r → ∞} n'_o(r)` as existing. In general only `n ≤ liminf_{r → ∞} n'_o(r) ≤ limsup_{r → ∞} n'_o(r) ≤ n (2 + k) / 2` holds; sparse degree spikes cause `n'_o(r)` to oscillate without converging.
- **Counterexamples**:
  - `exists_counterexample_counting_general_converse_fin2` (`Papers/arxiv_2410_11715/AsymptoticsAndInstances.lean`): on `K_2` (`Fin 2`, `diam = 1`), `G(R, 6 Ψ, 1)`, `L(R, 6 ν, 1)`, and `V(6 Φ, 1)` hold for every `R ≥ 1` while `FaberKrahnFrom` fails for all `R_0` and all `a' > 0`.
  - `exists_expDegreeGraph_vacuous_circularScaleA_and_inhabited_converses` (`Papers/arxiv_2410_11715/DegreeGrowthExamples.lean`): on `(ℤ × Bool, intBoolWeight expLeafWeight, 1)` (`expLeafWeight k = exp |k|`), all global hypotheses `(G), (L), (V)` and `diam_ρ = ∞` hold, the circular `B_o(A r)` fixed-point condition (`main.tex:533`) admits **zero** solutions `A ∈ ℝ` for all `r ≥ 8 varScaleThreshold 289 4`, whereas both repaired converse theorems (`countingConvScaleA` and `generalConvScaleA`) hold non-vacuously.
  - `exists_oscillating_polyDegreeGrowth_no_dim_limit` (`Papers/arxiv_2410_11715/DegreeGrowthExamples.lean`): on `(ℤ × Bool, intBoolWeight oscLeafWeight, 1)` with uniform polynomial degree growth `‖deg‖_{B_o(r)} ≤ 2 r^4` (`oscLeafWeight` spiking as `|k|^4` at `oscRadius (2 m)` along `R_0 = 100`, `R_{j+1} = R_j^{j+10}`), all global hypotheses hold, `convVarDim` converges to `3` along `R_{2 k}` and to `1` along `R_{2 k + 1}`, and neither `convVarDim` nor the literal `main.tex:434` formula `mainRemarkVarDim` has a limit as `r → ∞`.
- **Repairs**:
  - `gaussian_regularity_doubling_implies_faberKrahnFrom_counting` and `gaussian_regularity_doubling_implies_faberKrahnFrom_general` (`Papers/arxiv_2410_11715/MainResults.lean`) include `intrinsicDiam ρ = ⊤`, `varScaleThreshold`, `convVarDim`, `convVarConst` (exact `2^{18 n_Q} C_Q^{13}` prefactor), unconditional `countingConvScaleA` (via `div_le_subsetMeasure_intrinsicBall_counting` for all infinite-diameter counting graphs), and one-hop `oneHopScaleCond` / `oneHopGrowthCond` for general measures.
  - Under polynomial degree growth `‖deg‖_{B_o(r)} ≤ M r^k`, `countingConvScaleA_le_const_of_polyDegreeGrowth` and `faberKrahn_converse_polyDegreeGrowth_counting` (`Papers/arxiv_2410_11715/AsymptoticsAndInstances.lean`) prove `countingConvScaleA ≤ polyDegConstScaleA (max 1 C) n` for large radii and establish the sharp bounds `n ≤ liminf n'_o ≤ limsup n'_o ≤ n (2 + k) / 2` (`polyDegreeGrowth_dim_liminf_limsup_bounds`) along with exact convergence along subfilters where `ln max(1, ‖deg‖_{B_o(r)}) / ln r → k_0` (`tendsto_convVarDim_of_deg_log_tendsto`).

## Source & Attribution

- **Title**: *Gaussian upper heat kernel bounds and Faber-Krahn inequalities on graphs*
- **Author(s)**: Christian Rose
- **Copyright**: Copyright © 2024 Christian Rose (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.11715 (`arXiv:2410.11715v2`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in this formalization (`Papers.arxiv_2410_11715` and its supporting `PaperLib.Combinatorics.WeightedGraph` library leaves) are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

Every compiled mathematical definition, construction, lemma, proposition, theorem, corollary, and proof in `arXiv:2410.11715v2` (`main.tex`, `3119` lines) is formalized in `Papers/arxiv_2410_11715/`, with statement repairs and explicit finite/lattice counterexamples documented in `## Formalization Notes`. In `main.tex`, lines `339–381`, `2442–2452`, `2497–2507`, `2787–2795`, and `2833–2855` are suppressed from the compiled document by `\newcommand{\eat}[1]{}` (`main.tex:113`) and are excluded accordingly.

## Module Guide

### Supporting Library Modules (`PaperLib`)

- `PaperLib.Combinatorics.WeightedGraph.IntrinsicMetricExt`: positive vertex measures `IsVertexMeasure`, weighted degree `normWeightedDegree`, weighted formal Laplacian `weightedFormalLaplacian`, pointwise gradient norm `pointwiseGradSq`, intrinsic pseudometrics `IsIntrinsicPseudometric`, finite jump size `HasFiniteJumpSize` / `jumpSize`, intrinsic balls `intrinsicBall`, diameter `intrinsicDiam`, and Lipschitz cutoffs `intrinsicCutoff`.
- `PaperLib.Combinatorics.WeightedGraph.DirichletHeatKernel`: weighted $\ell^2$ norm `weightedNormSq`, finite-subset first Dirichlet eigenvalues `dirichletEigenvalue`, spectral bottom `spectralBottom`, and finite-domain Dirichlet heat kernels `dirichletHeatKernel`.
- `PaperLib.Combinatorics.WeightedGraph.MinimalHeatKernel`: Dodziuk's minimal heat kernel `minimalHeatKernel` and minimal heat semigroup `minimalHeatApply` via finite exhaustion, sub-Markov and semigroup laws, $\ell^2(X, m)$ spectral contraction, time differentiability under local finiteness, and diagonal/off-diagonal bounds.

### Paper Modules (`Papers/arxiv_2410_11715/`)

- `Defs.lean`: standing intrinsic path-metric setup (`IsIntrinsicPathMetric`), Davies–Pang rate $\zeta$ and large-time quadratic asymptotics, predicates `FaberKrahn`, `GaussianUpperBound`, `VolumeDoubling`, `LocalRegularity`, `OnDiagonalBound`, degree-dependent correction terms $\theta, \tau_\rho, \nu, \Phi, \Psi$, heat subsolution/solution APIs, and the concrete $\mathbb{Z}$ lattice instance.
- `RegularityDoubling.lean` (Section 2): local regularity (`(FK) ⇒ (L)`), intrinsic distance cutoff bounds, asymptotic and full-scale volume doubling (`(FK) ⇒ (V)`), and normalizing-measure corollaries.
- `SubsolutionMaximal.lean` (Section 3.1 & ramp approximations): convex compositions of heat subsolutions, Keller–Rose maximal differential inequalities, integrated Caccioppoli energy estimates, smooth convex ramp approximations, and three counterexamples on $\mathbb{Z}$.
- `MeanValueInequality.lean` (Sections 3.2–3.3): De Giorgi pointwise and iteration steps and the discrete $\ell^2$-mean value inequality on space-time cylinders.
- `IntegralMaxPrinciple.lean` (Sections 4–5): discrete gradient-exponential identities, finite-domain Dirichlet monotonicity, global integral maximum principle for the minimal heat semigroup, and explicit Hamilton–Jacobi eikonal subsolutions.
- `HeatKernelWeightedL2.lean` (Sections 5 & 6.1): truncated and global weighted $\ell^2$-heat kernel estimates from relative Faber–Krahn inequalities and Davies' semigroup Cauchy–Schwarz splitting.
- `GaussianUpperBounds.lean` (Sections 6.2–6.3): ball-level off-diagonal heat kernel bounds, $\mathrm{arsinh}^2(x) \le 2(\sqrt{1+x^2}-1)$, clean Gaussian upper bounds, and normalizing-measure specialization.
- `GaussianBoundsCounterexample.lean`: scaling counterexample on $(\mathbb{Z}, \lambda b_{\mathbb{Z}}, \lambda)$ with unequal dimensions $n_x = 1, n_y = 3$ refuting the un-repaired denominator $(\sqrt{a_x a_y} \, \tau)^{n_{xy}/2}$.
- `ReverseDoubling.lean` (Section 7): geodesic ball volume comparison, a priori Dirichlet eigenvalue bound (with a `Fin 3` counterexample when scale bounds are omitted), and large-scale reverse volume doubling.
- `FaberKrahnConverse.lean` (Section 7): repaired scale factor `choiceScaleA`, core converse lemma, normalizing-measure converse, and fixed-dimension converse theorem.
- `FaberKrahnCounterexamples.lean`: genuine-carrier counterexamples on $\mathbb{Z}$ (refuting $\gamma,\alpha$-independent $A$) and `Fin 65` (refuting $2 r \le \mathrm{diam}$ without $2 A r \le \mathrm{diam}$).
- `FaberKrahnVariableDimension.lean` (Section 7): repaired crossover threshold `varScaleThreshold` (with an arithmetic counterexample to the un-amended threshold), uniform space-time cylinder bounds on $\nu, \Phi, \Psi$, and variable-dimension/local-regularity converse theorems.
- `MainResults.lean` (Section 1.2 & Section 7 conclusion): uniform global equivalence for the normalizing measure, and forward and repaired converse global characterizations for counting and general measures.
- `AsymptoticsAndInstances.lean` (Section 1.2 remarks & realizations): large-scale limits $\tau_\rho \to \infty$ and $\Phi, \Psi \to 1$, unconditional constant-scale converse and asymptotic dimension bounds $n \le \liminf n'_o(r) \le \limsup n'_o(r) \le n(2+k)/2$ under polynomial degree growth, $K_2$ (`Fin 2`) finite-diameter counterexample, 1D discrete Poincaré/Faber–Krahn bound $FK(1, 1/18, 1)$ on $\mathbb{Z}$, and joint realization of all main theorems on $\mathbb{Z}$.
- `PendantSpineExamples.lean`: genuine infinite-diameter weighted pendant-spine graphs on $\mathbb{Z} \times \mathrm{Bool}$ (`intBoolWeight W`, `intBoolDist`) with counting measure $m \equiv 1$ for any leaf weight $W \ge 1 / 2$, establishing `IsIntrinsicPathMetric`, jump size $s = 1$, $\mathrm{diam}_\rho = \infty$, $m(B_x(r)) \le 6 r$, global 1D pendant-spine Faber–Krahn bound $FK(1, 1/576, 1)$, and simultaneous forward $(G), (L), (V)$ and unconditional counting + general converse characterizations (`countingConvScaleA` and `generalConvScaleA`).
- `DegreeGrowthExamples.lean`: sharp diagnostic witnesses built on `PendantSpineExamples`: exponential-degree witness (`expLeafWeight k = exp |k|`) refuting solvability of the circular $B_o(A r)$ scale inequality (`main.tex:533`) alongside inhabited counting and general converses, and oscillating $O(r^4)$ witness (`oscLeafWeight`) refuting existence of $\lim_{r \to \infty} n'_o(r)$ in `Remark 1.8` (`main.tex:465`) for both `convVarDim` and the literal `main.tex:434` formula `mainRemarkVarDim`.

## Verification

Verified under Lean `v4.36.0` by building `'Papers.arxiv_2410_11715'` together with its supporting `PaperLib.Combinatorics.WeightedGraph` modules and running `lake exe runLinter`, `lake exe module-system`, and `lake exe axioms`.
