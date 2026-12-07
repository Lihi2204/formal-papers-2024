# Lyapunov Stability of Compact Sets in Locally Compact Metric Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Reza Hadadi, *"Lyapunov stability of compact sets in locally compact metric spaces"*, `arXiv:2412.07100v1`. All definitions, lemmas, propositions, and theorems in the compiled source are formalized inside `namespace Papers.arxiv_2412_07100` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or external assumptions.

## Source & Attribution

- **Title**: *Lyapunov stability of compact sets in locally compact metric spaces*
- **Author(s)**: Reza Hadadi
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2412.07100 (`arXiv:2412.07100v1`); arXiv math.DS (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

Every mathematical definition, lemma, proposition, and theorem in `main.tex` is formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Flow ℝ X`, `omegaLimit`, `nhdsSet` / `𝓝ˢ`, `Metric.thickening`, `Metric.cthickening`, `Metric.infDist`, `HasFDerivAt`, `HasGradientAt`, `ODE.IsGlobalForwardODESol`, `ODE.IsSetAsympStableOn`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- `Papers/arxiv_2412_07100.lean`: Umbrella module exporting all paper modules.
- `Papers/arxiv_2412_07100/Basic.lean`: Metric set neighborhoods (`𝓝ˢ M`), open/closed thickenings and distance spheres (`infDistSphere`), continuous dynamical systems (`Flow ℝ X`), orbits and semi-trajectories (`Flow.orbit`, `Flow.forwardOrbit`, `backwardOrbit`), $\omega$-limit sets (`omegaLimit`), forward/backward/two-sided invariant sets (`IsInvariant`, `IsForwardInvariant`, `IsBackwardInvariant`), and locally compact thickening compactness (Definitions 1–5, `L1`, `P2`, `P3`, `P4`, `L4'`, `P5`, `P5'`, `P5''`, `L6`, `L7`, `P8`, `L9`).
- `Papers/arxiv_2412_07100/Attraction.lean`: Weak and strong regions of attraction (`weakRegionOfAttraction`, `regionOfAttraction`), weak and strong attractors (`IsWeakAttractor`, `IsAttractor`), Lyapunov stability (`IsLyapunovStable`), asymptotic stability (`IsAsymptoticallyStable`), openness of regions of attraction, and uniform attraction on compact sets (`D6`, `P10`, `D5`, `P11`, `P12`, `P13`, Definitions 8–9, `P14`, `P15`, `P16`, `P17`).
- `Papers/arxiv_2412_07100/ConverseLyapunov.lean`: Path frontier intersection (`L19`), forward invariance from strict Lyapunov decrease (`L20`), constancy on $\omega$-limits along monotone orbits (`L21`), supremum Lipschitz bounds (`L22`), uniform continuity of the time-supremum distance functional (`P23`), and the necessary and sufficient continuous Lyapunov characterization of asymptotic stability for compact sets in locally compact metric spaces (`T18`: `isAsymptoticallyStable_of_lyapunov`, `exists_lyapunov_of_isAsymptoticallyStable`, `isAsymptoticallyStable_iff_exists_lyapunov`).
- `Papers/arxiv_2412_07100/ODEStability.lean`: Global ODE solution maps (`HasUniqueGlobalODESol`, `odeSol`), joint continuity via the Arzelà–Ascoli theorem (`T24`: `continuous_odeSol`, `continuous_odeSol_euclideanSpace`), induced continuous dynamical systems (`odeFlow`), the main $C^1$ Lyapunov asymptotic stability theorem for autonomous ODEs (`T25`: `isAsymptoticallyStable_odeFlow_of_fderiv_neg`, `isAsymptoticallyStable_odeFlow_of_gradient_inner_neg`, `isAsymptoticallyStable_odeFlow_euclideanSpace_of_gradient_inner_neg`), and an explicit non-vacuity witness (`exists_odeFlow_asymptoticallyStable_origin_witness`).
- `Papers/arxiv_2412_07100/ForwardODEStability.lean`: Forward-only ODE uniqueness and solution semigroup (`HasUniqueForwardODESol`, `forwardOdeSol`), the forward-only formulation of the main $C^1$ ODE asymptotic stability theorem requiring zero backward-time existence (`isSetAsympStableOn_of_fderiv_neg`, `isSetAsympStableOn_of_gradient_inner_neg`, `isSetAsympStableOn_euclideanSpace_of_gradient_inner_neg`), and a separation witness $V(x) = -x^3$ exhibiting unique forward solutions and asymptotic stability alongside finite-time backward blowup (`exists_forwardUnique_backwardBlowup_origin_witness`).
- `## Formalization Notes`: Formalization notes (`None.`).
