# Physics-Compliant Modeling and Scaling Laws of Multi-RIS Aided Systems (`arXiv:2410.13089v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the multiport network model, scattering-parameter channel derivation,
line-of-sight (LoS) global phase optimization, central-limit scaling laws, and relative channel-gain
difference analysis from Matteo Nerini, Gabriele Gradoni, and Bruno Clerckx (*"Physics-Compliant
Modeling and Scaling Laws of Multi-RIS Aided Systems"*, `arXiv:2410.13089v1`), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source paper: Matteo Nerini, Gabriele Gradoni, and Bruno Clerckx, *"Physics-Compliant Modeling and Scaling Laws of Multi-RIS Aided Systems"*, `arXiv:2410.13089v1` (https://arxiv.org/abs/2410.13089).

---

### 1. Phase-Alignment Offset and Sign in Section IV-A (`main.tex`, lines 350–362)

#### Source statement

In Section IV-A (`main.tex`, lines 348–369), each scalar hop factor of the physics-compliant line-of-sight (LoS) channel model is written as

$$
K_\ell = \mathbf{w}_\ell (\boldsymbol{\Theta}_\ell - \mathbf{I}) \mathbf{u}_\ell = \sum_{n_I=1}^{N_I} e^{j\theta_{\ell,n_I}} [\mathbf{w}_\ell]_{n_I} [\mathbf{u}_\ell]_{n_I} - \mathbf{w}_\ell \mathbf{u}_\ell,
$$

where $(\mathbf{w}_L, \mathbf{u}_L) = (\tilde{\mathbf{h}}_{RI,L}, \tilde{\mathbf{a}}_{L,L-1})$, $(\mathbf{w}_1, \mathbf{u}_1) = (\tilde{\mathbf{b}}_{2,1}, \tilde{\mathbf{h}}_{IT,1})$, and $(\mathbf{w}_\ell, \mathbf{u}_\ell) = (\tilde{\mathbf{b}}_{\ell+1,\ell}, \tilde{\mathbf{a}}_{\ell,\ell-1})$ for $\ell = 2, \dots, L - 1$. To globally maximize $\lvert K_\ell \rvert^2$ and attain the maximum channel gain in lines 366–369,

$$
\lvert h \rvert^2 = \Lambda^2 \left(\lvert \tilde{\mathbf{h}}_{RI,L} \tilde{\mathbf{a}}_{L,L-1} \rvert + N_I\right)^2 \prod_{\ell=L-1}^{2} \left(\lvert \tilde{\mathbf{b}}_{\ell+1,\ell} \tilde{\mathbf{a}}_{\ell,\ell-1} \rvert + N_I\right)^2 \left(\lvert \tilde{\mathbf{b}}_{2,1} \tilde{\mathbf{h}}_{IT,1} \rvert + N_I\right)^2,
$$

lines 350–362 display the phase-shift assignment

$$
\theta_{\ell,n_I} = -\arg(\mathbf{w}_\ell \mathbf{u}_\ell) - \arg([\mathbf{w}_\ell]_{n_I}) - \arg([\mathbf{u}_\ell]_{n_I}).
$$

#### Note

Writing $s_\ell = \mathbf{w}_\ell \mathbf{u}_\ell = \lvert s_\ell \rvert e^{j \arg(s_\ell)}$, substituting the printed phase formula yields

$$
\sum_{n_I=1}^{N_I} e^{j\theta_{\ell,n_I}} [\mathbf{w}_\ell]_{n_I} [\mathbf{u}_\ell]_{n_I} = N_I e^{-j \arg(s_\ell)},
$$

so that

$$
\lvert K_\ell \rvert^2 = \left\lvert N_I e^{-j \arg(s_\ell)} - \lvert s_\ell \rvert e^{j \arg(s_\ell)} \right\rvert^2 = N_I^2 + \lvert s_\ell \rvert^2 - 2 N_I \lvert s_\ell \rvert \cos\!\big(2 \arg(s_\ell)\big).
$$

Whenever $N_I > 0$, $s_\ell \neq 0$, and $\cos(2 \arg(s_\ell)) \neq -1$, this value is strictly smaller than $(\lvert s_\ell \rvert + N_I)^2$ because $N_I e^{-j\arg(s_\ell)}$ aligns with $e^{-j\arg(s_\ell)}$ rather than with the negated structural-scattering term $-s_\ell = \lvert s_\ell \rvert e^{j(\pi + \arg(s_\ell))}$.

#### Counterexample on multiport carriers

In `Papers/arxiv_2410_13089/PhaseFormulaAnalysis.lean` (`Papers.arxiv_2410_13089`), this discrepancy is verified on a concrete $L = 2$, $N_I = 2$ multiport impedance network (`errataLoSNetwork`) at reference impedance $Z_0 = 50$ satisfying all six multiport assumptions of Sections II–III (`errataLoSNetwork_multiport_assumptions`), with unit path gains ($\Lambda = 1$), LoS vectors $\tilde{\mathbf{h}}_{RI,2} = \tilde{\mathbf{b}}_{2,1} = [j, 1]$ and $\tilde{\mathbf{a}}_{2,1} = \tilde{\mathbf{h}}_{IT,1} = [1, 1]^T$ ($s_\ell = 1 + j$, $\arg(s_\ell) = \pi / 4$), and lossless reactive diagonal RIS impedance loads $\mathbf{Z}_{I,\ell}^H = -\mathbf{Z}_{I,\ell}$ (`errataPrintedZI_realization`, `errataOptimalZI_realization`):

- `norm_sq_physicsHopFactor_paperPrinted` and `norm_sq_physicsHopFactor_paperPrinted_lt_optimal`: prove the exact formula $N_I^2 + \lvert s_\ell \rvert^2 - 2 N_I \lvert s_\ell \rvert \cos(2 \arg s_\ell)$ and strict suboptimality whenever $\cos(2 \arg s_\ell) \neq -1$.
- `errata_channelOfImpedance_printed_norm_sq`, `errata_channelOfImpedance_optimal_norm_sq`, and `errata_channelOfImpedance_printed_lt_optimal`: prove directly for `channelOfImpedance` that the printed phase formula yields $\lvert h \rvert^2 = 36$, whereas the globally optimal phase formula achieves $\lvert h \rvert^2 = (2 + \sqrt{2})^4 = 68 + 48\sqrt{2} > 36$.

#### Formalization

To align each reflected term $e^{j\theta_{\ell,n_I}} [\mathbf{w}_\ell]_{n_I} [\mathbf{u}_\ell]_{n_I}$ constructively with $-s_\ell = \lvert s_\ell \rvert e^{j(\pi + \arg(s_\ell))}$, the phase assignment in `Defs.lean` (`optimalPhysicsPhase`) is defined as

$$
\theta_{\ell,n_I} = \pi + \arg(\mathbf{w}_\ell \mathbf{u}_\ell) - \arg([\mathbf{w}_\ell]_{n_I}) - \arg([\mathbf{u}_\ell]_{n_I}).
$$

In `LoSOptimization.lean` (`norm_physicsHopFactor_optimalPhysicsPhase`, `norm_sq_physicsCompliantChannel_los_optimal`, `isGreatest_physicsCompliantChannel_los_gain`, `norm_sq_physicsCompliantChannel_los_optimal_split`), this repaired phase profile unconditionally attains the exact maximum channel gain expression in lines 366–369 across all diagonal RIS phase configurations (including when $s_\ell = 0$), leaving every subsequent scaling-law and relative-difference result in Sections IV and V intact. Moreover, `errata_halfFix_suboptimal` in `PhaseFormulaAnalysis.lean` verifies that applying only the $\pi$ offset ($\pi - \arg(s_\ell) - \cdots$, giving $\lvert K_\ell \rvert^2 = 6$) or only the sign flip ($+\arg(s_\ell) - \cdots$, giving $\lvert K_\ell \rvert^2 = (2 - \sqrt{2})^2$) remains strictly suboptimal relative to $(2 + \sqrt{2})^2$.

## Source & Attribution

- **Title**: *Physics-Compliant Modeling and Scaling Laws of Multi-RIS Aided Systems*
- **Author(s)**: Matteo Nerini, Gabriele Gradoni, Bruno Clerckx
- **Copyright**: Copyright © 2024 Matteo Nerini, Gabriele Gradoni, Bruno Clerckx (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.13089 (`arXiv:2410.13089v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Verified scope**: All mathematical definitions, multiport circuit derivations (Section II–III),
  Proposition 1 (explicit block lower bidiagonal matrix inversion), Cayley-transform S-parameter
  channel equivalence and lossless reactive diagonal impedance realization (Section III), rank-one
  LoS factorization and global phase-shift maximization (Section IV), circularly symmetric complex
  Gaussian expectations (Section IV-A), exact finite-$N_I$ random-phase independence/moment
  identities and two-dimensional CLT asymptotic convergence to the closed-form scaling laws
  (Sections IV–V), and relative difference monotonicity, asymptotics, and quantitative benchmarks
  ($\delta > 20$ at $(L, N_I) = (8, 16)$ and $\delta > 2$ at $(L, N_I) = (8, 128)$, Section V) are
  proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Formalization notes**: In Section IV-A (`main.tex`, lines 350–362), the printed phase-shift formula
  $\theta_{\ell, n_I} = -\arg(\mathbf{w}_\ell \mathbf{u}_\ell) - \arg([\mathbf{w}_\ell]_{n_I}) -
  \arg([\mathbf{u}_\ell]_{n_I})$ omits the $\pi$ offset from $\boldsymbol{\Theta}_\ell - \mathbf{I}$
  and inverts the sign on $\arg(\mathbf{w}_\ell \mathbf{u}_\ell)$. Global optimality in
  `LoSOptimization.lean` and downstream scaling laws use the amended formula
  $\theta_{\ell, n_I} = \pi + \arg(\mathbf{w}_\ell \mathbf{u}_\ell) - \arg([\mathbf{w}_\ell]_{n_I})
  - \arg([\mathbf{u}_\ell]_{n_I})$ (`optimalPhysicsPhase`), while `PhaseFormulaAnalysis.lean` and
  `## Formalization Notes` formalize the discrepancy on a concrete lossless reactive $L = 2, N_I = 2,
  Z_0 = 50$ multiport network and prove sharpness of both corrections.
- **Numerical figures**: Empirical Monte Carlo simulation curves plotted in Fig. 3 of Section V are
  not generated as numerical datasets; instead, the exact mathematical claim behind Fig. 3—agreement
  between the expected channel gain under i.i.d. $\mathrm{Uniform}[0, 2\pi]$ physical phases and the
  closed-form scaling laws as $N_I \to \infty$—is proved rigorously in `ScalingLaws.lean`.

## Repository Layout

### Paper Modules (`Papers/arxiv_2410_13089/`)

All paper declarations live inside `namespace Papers.arxiv_2410_13089` across the concrete modules in
[Papers/arxiv_2410_13089/](Papers/arxiv_2410_13089/):

- [Defs.lean](Papers/arxiv_2410_13089/Defs.lean): `PortIdx`, `MultiportNetwork`, block projections, the six multiport
  assumptions, `channelOfImpedance`, `scatteringMatrix`, `physicsCompliantChannel`,
  `widelyUsedChannel`, LoS channel arrays, phase assignments, and scaling-law expressions.
- [MultiportCircuit.lean](Papers/arxiv_2410_13089/MultiportCircuit.lean): reciprocity characterization
  (`isSymmetric_toMatrix_iff`), terminated circuit derivation of Eq. (3) (`channel_eq_of_circuit`,
  `existsUnique_circuit_solution`), single-hop corner reduction, block lower bidiagonal reduction,
  and Proposition 1 (`proposition_one_blockLowerBidiagonal_inv`, `proposition_one_prodBlock_inv`,
  `channelOfImpedance_eq_impedanceProduct`).
- [CascadedChannel.lean](Papers/arxiv_2410_13089/CascadedChannel.lean): S-parameter Cayley substitution
  (`channelOfImpedance_eq_physicsCompliantChannel`, `rxVoltage_eq_physicsCompliantChannel`),
  comparison with `widelyUsedChannel`, lossless reactive diagonal impedance realization
  (`diagonalImpedanceOfUnitScattering`), and an $L = 2, N_I = 2, Z_0 = 50$ witness.
- [LoSOptimization.lean](Papers/arxiv_2410_13089/LoSOptimization.lean): rank-one LoS scalar hop factorizations
  (`physicsCompliantChannel_los_eq_prod`, `physicsCompliantChannel_los_eq_split`,
  `widelyUsedChannel_los_eq_prod`) and global phase maximization (`IsGreatest`) for both models.
- [PhaseFormulaAnalysis.lean](Papers/arxiv_2410_13089/PhaseFormulaAnalysis.lean): exact evaluation of
  `paperPrintedPhysicsPhase`, general suboptimality criterion, concrete lossless reactive multiport
  LoS counterexample ($36$ vs. $68 + 48\sqrt{2}$), and half-fix sharpness (`errata_halfFix_suboptimal`).
- [RelativeDifference.lean](Papers/arxiv_2410_13089/RelativeDifference.lean): circular complex Gaussian Rayleigh moments and
  closed-form expectations (Eqs. (25)–(26)), closed-form relative difference $\delta$ (Eqs.
  (32)–(33)), strict monotonicity in $N_I$ and $L$, asymptotic scaling, and `> 20` / `> 2`
  numerical bounds.
- [RandomLoSPhases.lean](Papers/arxiv_2410_13089/RandomLoSPhases.lean): physical LoS angle index family (`LoSAngleIdx`),
  wrapped hop phases (`wrappedHopPhase`), mutual independence and uniformity, hop inner-product
  moments, and exact finite-$N_I$ expected gain factorizations.
- [ScalingLaws.lean](Papers/arxiv_2410_13089/ScalingLaws.lean): two-dimensional CLT for normalized LoS hop inner products,
  asymptotic convergence of expected channel gains and relative gain difference to the closed-form
  scaling laws, and a concrete infinite-product probability-space witness
  (`scalingLaws_multiRis_witness`).
- `## Formalization Notes`: detailed statement discrepancy, multiport counterexample, and repair notes
  for Section IV-A.

### Supporting General Theory (`PaperLib/`)

- `PaperLib.LinearAlgebra.Matrix.BlockBidiagonal`: block extraction/assembly on `Fin L × n`, block
  lower bidiagonal matrices, determinant factorization, descending chain products, and explicit
  two-sided block lower bidiagonal matrix inverses over rings.
- `PaperLib.LinearAlgebra.Matrix.CayleyTransform`: matrix Cayley transform over commutative and
  involutive rings, resolvent recovery, factor commutativity, and adjoint unitarity for skew-adjoint
  matrices.
- `PaperLib.Probability.Distributions.CircularGaussian`: circularly symmetric scalar complex
  Gaussian measure, Rayleigh modulus pushforward and shifted quadratic moments, and diagonal proper
  complex Gaussian coordinate independence and product expectations.
- `PaperLib.Probability.CentralLimitTheorem.PhaseSumLimit`: Fourier/trigonometric moments of
  uniform phases on $[0, 2\pi]$, 2D CLT for normalized unit-circle phase sums, and modulo-$2\pi$
  addition invariance.
- `PaperLib.Probability.CentralLimitTheorem.PhaseSumMoments`: exact second and fourth moments and
  uniform $L^4$ bound for unit-circle uniform-phase sums, first-moment convergence, asymptotic
  shifted quadratic ratio, and infinite-product probability witness `unitPhaseProductMeasure`.
