# Existence of Stationary Solutions for Some Integro-Differential Equations with the Double Scale Anomalous Diffusion (`arXiv:2411.19383v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vitali Vougalter and Vitaly Volpert, *"Existence of stationary solutions for some integro-differential equations with the double scale anomalous diffusion"* (`arXiv:2411.19383v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Existence of stationary solutions for some integro-differential equations with the double scale anomalous diffusion*
- **Author(s)**: Vitali Vougalter, Vitaly Volpert
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2411.19383 (`arXiv:2411.19383v1`); arXiv math.AP (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers every definition, assumption, lemma, and theorem in `arXiv:2411.19383v1` for the stationary nonlocal integro-differential equation in $\mathbb{R}^3$:
$$-[ (-\Delta)^{s_1} + (-\Delta)^{s_2} ] u + \varepsilon \int_{\mathbb{R}^3} \mathcal{K}(x - y) g(u(y))\,dy + f(x) = 0, \qquad \frac{1}{4} < s_1 < \frac{3}{4}, \quad s_1 < s_2 < 1,$$
built on the fractional Sobolev spaces `TauCeti.RealFracSobolev (EuclideanSpace ℝ (Fin 3)) r`, spectral fractional Laplacians `TauCeti.HasSpectralFracLaplacianL2`, and unitary Bochner–Plancherel Fourier transform `MeasureTheory.Lp.bochnerPlancherelEquiv`. All proofs are complete under standard Lean axioms with zero `sorry`s and zero additional axioms.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2411_19383.lean` | Umbrella export importing all eight paper modules |
| `Papers/arxiv_2411_19383/Defs.lean` | Double-scale fractional Laplacian `doubleScaleLaplacianLp` (eq. (1.14)), Fourier multiplier characterization (eq. (4.1)), and radial norm-power ball integrals in `ℝ³` |
| `Papers/arxiv_2411_19383/CalculusEstimates.lean` | Lemma 1.4 radial minimization (`radialSplitFun`, `radialSplitMinimizer`, `radialSplitMinVal`), `C²(I)` norm `c2NormOn`, Taylor remainder bounds, and `σ < H` comparison |
| `Papers/arxiv_2411_19383/NemytskiiEstimates.lean` | Sobolev range interval `sobolevIntervalR3` (eq. (1.15)) and `L¹(ℝ³) ∩ L²(ℝ³)` Nemytskii composition and Lipschitz estimates (eqs. (2.5), (2.12), (3.6)) |
| `Papers/arxiv_2411_19383/ConvolutionEstimates.lean` | `L²(ℝ³)` and weak-Laplacian regularity bounds for double-scale fractional Poisson equations with `L¹ * (L¹ ∩ L²)` source terms |
| `Papers/arxiv_2411_19383/LinearPoisson.lean` | Lemma 4.1 (eq. (4.3): solvability for `s₁ ∈ (0, 3/4)` and orthogonality equivalence for `s₁ ∈ [3/4, 1)`) and Lemma 4.2 (eq. (4.11): solvability in the sense of sequences) |
| `Papers/arxiv_2411_19383/PerturbedSolution.lean` | Assumptions 1.1 and 1.2 (`IsAdmissibleDoubleScaleData`, `IsAdmissibleNonlinearity`), unperturbed solution `u₀ ∈ H²(ℝ³)` (eq. (1.9)), threshold constants `H` and `σ`, and auxiliary operator `auxSolutionMap` bounds (eqs. (2.8), (2.15)) |
| `Papers/arxiv_2411_19383/StationarySolution.lean` | Contraction mapping `auxContractionMap` on `B_ρ ⊆ H²(ℝ³)`, Theorem 1.3 (`theorem_1_3`, eq. (1.18)), small-`ε` convergence `tendsto_perturbedSolution_zero`, and nontrivial stationary solutions `u = u₀ + u_p` (`exists_stationaryDoubleScaleSolution`) |
| `Papers/arxiv_2411_19383/ContinuityAndExamples.lean` | Theorem 1.5 (`theorem_1_5`, `theorem_1_5_of_solutions`, eqs. (1.19)–(1.20)), intended-domain Gaussian/quadratic instantiation, and `s₁ = 3/4` threshold sharpness |

## Source Correspondence

| Source Item (`arXiv:2411.19383v1`) | Lean Declaration(s) |
|:--- |:--- |
| Equation (1.2) | `Papers.arxiv_2411_19383.IsStationaryDoubleScaleSolution` |
| Assumption 1.1 & eq. (1.5) | `Papers.arxiv_2411_19383.IsAdmissibleDoubleScaleData`, `IsAdmissibleDoubleScaleData.hf_memLp_two` |
| Unperturbed solution `u₀ ∈ H²(ℝ³)` & eq. (1.9) | `Papers.arxiv_2411_19383.existsUnique_unperturbedSolution`, `unperturbedSolution`, `unperturbedSolution_higher_order_eq`, `unperturbedSolution_ne_zero` |
| Equations (1.10)–(1.13) | `Papers.arxiv_2411_19383.IsPerturbedDoubleScaleSolution`, `IsAuxiliaryDoubleScaleSolution` |
| Operator `l` (eq. (1.14)) | `Papers.arxiv_2411_19383.doubleScaleLaplacianLp`, `bochnerPlancherel_doubleScaleLaplacianLp_ae` |
| Interval `I` (eq. (1.15)) & `D_M` (eq. (1.16)) | `Papers.arxiv_2411_19383.sobolevIntervalR3`, `c2NormOn`, `c2BallOn` |
| Assumption 1.2 | `Papers.arxiv_2411_19383.IsAdmissibleNonlinearity`, `IsAdmissibleNonlinearity.pos_bound` |
| Theorem 1.3 (eq. (1.18)) | `Papers.arxiv_2411_19383.thresholdH`, `theorem_1_3`, `perturbedSolution`, `tendsto_perturbedSolution_zero`, `exists_stationaryDoubleScaleSolution`, `stationaryDoubleScaleSolution_ne_zero` |
| Lemma 1.4 | `Papers.arxiv_2411_19383.radialSplitFun`, `radialSplitMinimizer`, `radialSplitMinVal`, `radialSplitFun_minimizer` |
| Theorem 1.5 (eqs. (1.19)–(1.20), (3.1)) | `Papers.arxiv_2411_19383.contractionSigma`, `theorem_1_5`, `theorem_1_5_of_solutions` |
| Lemma 4.1 (eq. (4.3)) | `Papers.arxiv_2411_19383.linearDoubleScale_existsUnique_of_lt_three_quarters`, `exists_linearDoubleScaleSolution_iff_integral_eq_zero`, `linearDoubleScale_existsUnique_iff_integral_eq_zero` |
| Lemma 4.2 (eq. (4.11)) | `Papers.arxiv_2411_19383.tendsto_linearDoubleScaleSolution_of_lt_three_quarters`, `existsUnique_tendsto_linearDoubleScale_of_lt_three_quarters`, `tendsto_linearDoubleScaleSolution_of_ge_three_quarters`, `existsUnique_tendsto_linearDoubleScale_of_ge_three_quarters` |
