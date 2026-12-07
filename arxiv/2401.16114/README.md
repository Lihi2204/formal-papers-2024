# A Spectral Approach to Hebbian-Like Neural Networks (`arXiv:2401.16114v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, remarks, and
appendix proofs of *A spectral approach to Hebbian-like neural networks* (`arXiv:2401.16114v1`).

## Formalization Notes

The notes below record two minor mathematical statement discrepancies encountered while formalizing
Elena Agliari, Alberto Fachechi, and Domenico Luongo, *A spectral approach to Hebbian-like neural
networks*, `arXiv:2401.16114v1` (`AFL_RMT_2023_AMC.tex`), together
with the compiling counterexamples and amended formulations proved in
`namespace Papers.arxiv_2401_16114` under standard Lean axioms.

---

### 1. Remark 4 (`AFL_RMT_2023_AMC.tex:393–395`) — Zero-Stability Tie Boundary

- **Compiled source statement**:
  Remark 4 states that if the neuron stability satisfies
  $\Delta_i(\boldsymbol{\sigma}, \boldsymbol{\sigma}) = \Delta_i(\boldsymbol{\sigma}) \ge 0$ for all
  $i \in \{1, \dots, N\}$, then $\boldsymbol{\sigma}$ is a fixed point for the synchronous update
  $\sigma_i^{(1)} = \mathrm{sign}\!\bigl(\sum_j J_{ij}(t)\sigma_j\bigr)$, and analogously for target
  alignment under $\Delta_i(\boldsymbol{x}, \boldsymbol{\sigma}) \ge 0$.
- **Note**:
  At the boundary $\Delta_i(\boldsymbol{\sigma}) = 0$, the local field
  $h_i(\boldsymbol{\sigma}) = \sum_j J_{ij}(t)\sigma_j$ vanishes. When a binary configuration
  $\boldsymbol{\sigma} \in \{-1, +1\}^N$ contains both $+1$ and $-1$ entries at sites where the
  local field vanishes, no single-valued choice of $\mathrm{sgn}(0) \in \mathbb{R}$ can preserve
  both $\sigma_i = +1$ and $\sigma_j = -1$ simultaneously.
- **Counterexample (`Papers/arxiv_2401_16114/RetrievalDynamics.lean`)**:
  `exists_basicCouplingMatrix_neuronStability_nonneg_not_fixedPoint` instantiates the basic storing
  model with $N = 2$, $P = 1$ ($P / N = 1 / 2 \in (0, 1]$), stored pattern
  $\boldsymbol{\xi}^1 = (1, 1) \in \{-1, +1\}^2$, initial spin configuration
  $\boldsymbol{\sigma} = (1, -1) \in \{-1, +1\}^2$, and arbitrary dreaming parameter $t \ge 0$. For
  every $t \ge 0$, the coupling matrix $\mathbf{J}(t)$ is nonzero ($J_{ij}(t) = 1/2$), every site
  satisfies $\Delta_i(\boldsymbol{\sigma}) = 0 \ge 0$ and
  $\Delta_i(\boldsymbol{\xi}^1, \boldsymbol{\sigma}) = 0 \ge 0$, yet
  $\bigl(\mathrm{sgn}(\sum_j J_{ij}(t)\sigma_j)\bigr)_{i=1}^2 \ne \boldsymbol{\sigma}$ for every
  function $\mathrm{sgn} : \mathbb{R} \to \mathbb{R}$ (and in particular `neuralStep J σ ≠ σ` and
  `neuralStep J σ ≠ ξ 0`).
- **Formalized statement**:
  Replacing weak nonnegativity $\ge 0$ by strict positivity $\Delta_i(\boldsymbol{\sigma}) > 0$
  (respectively $\Delta_i(\boldsymbol{x}, \boldsymbol{\sigma}) > 0$) rules out zero-field ties and
  yields the intended fixed-point and one-step alignment properties, proved in
  `neuralStep_eq_self_of_neuronStability_pos`, `neuralTrajectory_eq_self_of_neuronStability_pos`,
  `neuralStep_eq_target_of_pairAttractiveness_pos`, and
  `neuralStep_eq_target_of_setAttractiveness_pos` (`RetrievalDynamics.lean`).

---

### 2. Remark 8 (`AFL_RMT_2023_AMC.tex:797–800`) — Sign of the Third Centered Moment

- **Compiled source statement**:
  In Appendix D, Remark 8 (`AFL_RMT_2023_AMC.tex:797–800`) writes for independent biased Rademacher
  variables $\eta_j \in \{-1, +1\}$ with $\mathbb{P}(\eta_j = \pm 1) = \frac{1 \pm p}{2}$ and mean
  $\mathbb{E}[\eta_j] = p$ (`AFL_RMT_2023_AMC.tex:436–440`):
  $$\mathbb{E}_{\boldsymbol{\eta}}\bigl[(\eta_j - p)(\eta_k - p)(\eta_l - p)\bigr]
    = 2p(1 - p^2)\,\delta_{jk}\delta_{kl},$$
  leading to the un-absoluted expression
  $$\frac{2p(1 - p^2)}{NP}\,\mathbb{E}_{\boldsymbol{\xi}}\sum_{i,\mu,j} J_{ij}^3\,\xi_i^\mu \xi_j^\mu.$$
- **Note**:
  Evaluating the third centered moment of $\eta_j \sim \mathrm{Rad}(p)$ directly gives a minus sign:
  $$\mathbb{E}\bigl[(\eta_j - p)^3\bigr]
    = \frac{1 + p}{2}(1 - p)^3 + \frac{1 - p}{2}(-1 - p)^3
    = \frac{1 - p^2}{2}\bigl((1 - p)^2 - (1 + p)^2\bigr)
    = -2p(1 - p^2).$$
- **Counterexample (`Papers/arxiv_2401_16114/PatternRetrieval.lean`)**:
  `exists_basicCouplingMatrix_thirdCenteredMoment_ne_posFormula` instantiates the basic storing
  model at $N = 2$, $P = 1$, $t = 0$, $p = 1/2 \in (0, 1)$, and $\boldsymbol{\xi}^1 = (1, 1)$, on
  the product probability space $\Omega = \mathbb{R}^2$ equipped with
  $\mathrm{Rad}(1/2) \otimes \mathrm{Rad}(1/2)$, proving that the normalized empirical average of
  the third centered noisy attractiveness moment equals $-3/16$, whereas the printed $+2p(1 - p^2)$
  formula evaluates to $+3/16$.
- **Amended formulation and downstream impact**:
  `integral_centered_cube_biasedRademacher`, `integral_centered_triple_prod_iidBiasedRademacher`,
  and `integral_centered_cube_noisyAttractiveness` (`PatternRetrieval.lean`) establish the exact
  third centered moment with coefficient $-2p(1 - p^2)$. Because line 804 immediately passes to
  absolute values and $|-2p(1 - p^2)| = 2p(1 - p^2)$ for $p \in [0, 1]$, the finite-$N$ magnitude
  bound $\frac{2p(1 - p^2)}{N}\mathrm{Tr}(\mathbf{J}(t)^2)$ and its thermodynamic limit
  $2p(1 - p^2)\int \lambda^2\,d\mu^t(\lambda)$ hold unchanged
  (`abs_avg_thirdCenteredMoment_noisyAttractiveness_le` and `ae_tendsto_thirdCenteredMomentBound`).

## Source & Attribution

- **Title**: *A spectral approach to Hebbian-like neural networks*
- **Author(s)**: Elena Agliari, Alberto Fachechi, Domenico Luongo (listed in arXiv metadata as Elena Agliari, Domenico Luongo, Alberto Fachechi)
- **Copyright**: Copyright © 2024 Elena Agliari, Alberto Fachechi, Domenico Luongo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.16114 (`arXiv:2401.16114v1`); DOI: https://doi.org/10.1016/j.amc.2024.128689; *Applied Mathematics and Computation* (Elsevier Mathematics Journals)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2401_16114/` are organized inside `namespace Papers.arxiv_2401_16114`
and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no
additional axioms or external `megatheorem` declarations.

- **Spectral theory, squared error, and retrieval/generalization moments**: Every compiled
  definition, lemma, theorem, proposition, and analytical remark in Sections 2–4 and Appendices
  A0, A, B, D, and E of `arXiv:2401.16114v1` is formalized and proved under standard Lean axioms.
- **Working Assumption (Gaussian Approximation, GA)**: In Section 4 (`AFL_RMT_2023_AMC.tex:409-415`),
  the paper introduces a modelling assumption asserting that neuron stabilities / attractivenesses
  behave as independent Gaussian variables when evaluating the one-step Mattis overlap via `erf`
  (Eq. `(4.7)`). This assumption is represented explicitly as the predicate `IsGaussianApproximation`
  in `Defs.lean` and passed as an explicit hypothesis to
  `tendsto_ae_empiricalSign_of_gaussianApproximation` (`RetrievalDynamics.lean`). All moment
  identities and thermodynamic spectral limits in Propositions 2 and 3 hold directly on the genuine
  Rademacher spin ensembles without assuming `IsGaussianApproximation`.
- **Numerical figures**: Figures 1–5 (`fig:pdfs`, `fig:metrics`, `fig:patterns`, `fig:un_sup`,
  `fig:detail`) display finite-size numerical histograms, simulation curves, and schematic diagrams
  illustrating the analytical densities and moment formulas proved in Theorem 1 and Propositions
  1–3; they introduce no separate mathematical theorem statements.
- **Statement discrepancies**: Two minor boundary/sign discrepancies in Remark 4 and Remark 8 are
  documented alongside compiling counterexamples and amended theorems in `## Formalization Notes`.

## Upstream Mathematical Carriers

The formalization states all objects on shared `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- `Matrix.spectralMeasure` (`TauCeti.Analysis.Matrix.SpectralMeasure.Basic`) and
  `Matrix.PosSemidef` (`TauCeti.Analysis.Matrix.Sqrt`, `Mathlib.Analysis.Matrix.PosDef`) for
  empirical eigenvalue distributions and positive-semidefinite coupling flows.
- `TauCeti.Probability.rademacherMeasure` (`TauCeti.Probability.Distributions.Rademacher.Basic`)
  and `ProbabilityTheory.biasedRademacherMeasure`
  (`PaperLib.Probability.Distributions.BiasedRademacher`) for standard Rademacher ground-truth
  patterns, Multiplicative `Rad(r)` / `Rad(p)` example noise, and Gaussian sign expectations.
- `ProbabilityTheory.marchenkoPasturMeasure`
  (`PaperLib.Probability.SpikedSampleCovariance.MarchenkoPastur`) and
  `ProbabilityTheory.anisotropic_sampleCovariance_tendsto_ae_generalizedMarchenkoPastur_of_posSemidef`
  (`PaperLib.Probability.SpikedSampleCovariance.MarchenkoPasturProof`) for Marchenko–Pastur laws
  and almost-sure weak convergence of sample covariance spectra.
- `TauCeti.Real.erf` (`TauCeti.Analysis.SpecialFunctions.Erf`) and Frobenius matrix norms
  `Matrix.Norms.Frobenius` (`Mathlib.Analysis.Matrix.Normed`).

## Module Map

| Module | Paper Sections | Key Formalized Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2401_16114.lean` | Umbrella | Re-exports all eight modules of the formalization. |
| `Papers/arxiv_2401_16114/Defs.lean` | Sec. 2, Sec. 3 (Def. 1), Sec. 4 (GA) | `IsBinarySpin`, `correlationMatrix`, `hebbianCouplingMatrix`, `dreamingCouplingMatrix`, `eigenvalueStream`, basic/supervised/unsupervised matrices and `M → ∞` limit matrices, Remark 1 (`integral_corruptedExample_mul_archetype`), Definition 1 (`IsThermodynamicLimit`), `IsIIDStandardRademacher`, `IsIIDBiasedRademacher`, `IsGaussianApproximation`. |
| `Papers/arxiv_2401_16114/DreamingFlow.lean` | Sec. 3 (Lemma 1, Remark 2), App. A0 | Woodbury push-through identities, Lemma 1 Riccati ODE (`hasDerivAt_dreamingCouplingMatrix`), eigenvalue streaming bijection (`bijOn_spectrum_dreamingCouplingMatrix`), eigenspace invariance (`eigenspace_dreamingCouplingMatrix`), spectral pushforward (`spectralMeasure_dreamingCouplingMatrix`), `t → ∞` Kohonen projector limit (`tendsto_dreamingCouplingMatrix_atTop_projector`), and entry bound `abs_basicCouplingMatrix_entry_le_one`. |
| `Papers/arxiv_2401_16114/SpectralMeasures.lean` | Sec. 3 (Theorem 1 densities, Remark 3) | `shiftedMPMeasure`, `limitingHebbianMeasure`, `dreamingBulkMeasure`, `limitingDreamingMeasure`, explicit Lebesgue densities (`shiftedMPDensity`, `dreamingBulkDensity`), `basicLimitingMeasure`, `supervisedLimitingMeasure`, `unsupervisedLimitingMeasure`, Remark 3 (`t = 0, r = 1` reduction and `t → ∞` projector limits), and Marchenko–Pastur moments. |
| `Papers/arxiv_2401_16114/LimitingSpectrum.lean` | Sec. 3 (Theorem 1), App. A | Eigenvector map `correlationEigenvector` relating `C` and `J(0)`, almost-sure `M → ∞` strong-law limits for supervised and unsupervised coupling matrices, Theorem 1 Parts 1 & 2 (`ae_tendsto_spectralMeasure_{basic,supervisedLimit,unsupervisedLimit}{Hebbian,Coupling}Matrix`), and compact-support spectral integral convergence. |
| `Papers/arxiv_2401_16114/SquaredError.lean` | Sec. 3 (Def. 2, Prop. 1), App. B (Remark 6) | Definition 2 (`squaredErrorMatrix`, `squaredErrorSupervised`, `squaredErrorUnsupervised`), `M → ∞` limits, eigenvalue transfer functions `supervisedEigenTransfer` and `unsupervisedEigenTransfer`, Proposition 1 (`ae_tendsto_squaredError{Supervised,Unsupervised}Limit` and `tendstoInMeasure_*`), and Remark 6 bulk / zero-mode decompositions. |
| `Papers/arxiv_2401_16114/RetrievalDynamics.lean` | Sec. 4 (Defs. 3–4, Remarks 4–5, GA Eq. (4.7)) | `neuralStep`, `neuralTrajectory`, `neuronStability`, `pairAttractiveness`, `setAttractiveness`, Remark 4 strict-positivity fixed-point theorems and `N = 2, P = 1` tie counterexample, overlaps, `erf` Gaussian-approximation limit (`tendsto_ae_empiricalSign_of_gaussianApproximation`), and Remark 5 Hamming-ball concentration. |
| `Papers/arxiv_2401_16114/PatternRetrieval.lean` | Sec. 4 (Prop. 2), App. D (Remarks 7–8) | Proposition 2 stability and noisy-attractiveness moments (`ae_tendsto_empirical{Stability,Attractiveness}Moment{1,2}`), Remark 7 Marchenko–Pastur integral forms, exact `t = 0` Hopfield formulas and `t → ∞` `IsBigO` asymptotics, and Remark 8 repaired third centered moment, `p = 1/2` counterexample, and upper bounds. |
| `Papers/arxiv_2401_16114/GeneralizationMoments.lean` | Sec. 4 (Prop. 3), App. E | `testingExample`, `testingAttractiveness`, `M → ∞` strong-law moment limits, Proposition 3 (`ae_tendsto_{supervised,unsupervised}GeneralizationMoment{1,2}`), and joint non-vacuity witness `exists_joint_dreamingHopfield_probabilitySpace`. |
