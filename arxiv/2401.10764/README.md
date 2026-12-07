# Formalization of `arXiv:2401.10764`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Shadowing, Hyers--Ulam stability and hyperbolicity for nonautonomous
linear delay differential equations* (`arXiv:2401.10764v1`, *Communications in Contemporary
Mathematics*), verified strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Shadowing, Hyers--Ulam stability and hyperbolicity for nonautonomous linear delay differential equations*
- **Author(s)**: Lucas Backes, Davor Dragičević, Mihály Pituk
- **Copyright**: Copyright © 2024 Lucas Backes, Davor Dragičević, Mihály Pituk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.10764 (`arXiv:2401.10764v1`); DOI: https://doi.org/10.1142/s0219199724500123; *Communications in Contemporary Mathematics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate claims, main theorems, and the Remark 2 counterexample in the compiled
source (`main.tex`) are formalized unconditionally **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms:

- **Section 2**:
  - **Definitions and hypotheses**: shadowing (Definition 1), Hyers–Ulam stability (Definition 2),
    exponential dichotomy (Definition 3), and uniform boundedness of the coefficients
    (equation (5)).
  - **Main results**: Theorem 1 (exponential dichotomy implies Hyers–Ulam stability and shadowing),
    Theorem 2 (under the uniform boundedness condition (5), shadowing implies exponential
    dichotomy), and Theorem 3 (under condition (5), Hyers–Ulam stability, shadowing, and
    exponential dichotomy are equivalent).
  - **Remarks**: Remark 2 (explicit Daleckiĭ–Kreĭn counterexample showing that condition (5) cannot
    be omitted). Remark 1 is a bibliographic comparison with Barreira–Valls and has no separate
    theorem beyond Theorem 3.
- **Section 3**:
  - **Proof of Theorem 2**, organized via Claims 1–13 and Lemmas 1–2:
    - Claims 1–8: Perron type property (Claim 1), covariance of the stable subspace (Claim 2),
      algebraic regularity (Claim 3), subcompleteness (Claim 4), closedness and finite codimension
      of $\mathcal{S}(0)$ (Claim 5) via Schäffer's covariant-sequence theorem (Lemma 1) and Hale's
      eventual compactness of the solution operator (Lemma 2), unique bounded solution and
      closed-graph bound (Claim 6), invertibility on unstable subspaces (Claim 7), and
      time-dependent direct-sum splitting (Claim 8).
    - Claims 9–13: uniform and exponential decay estimates on stable subspaces (Claims 9–10),
      backward uniform and exponential decay estimates on unstable subspaces (Claims 11–12), and
      uniform operator-norm bounds on the dichotomy projections (Claim 13, following
      `[MRS, Lemma 4.2]`).
  - Also includes self-contained proofs of `[BDPS, Theorem 2.3]` (for Theorem 1) and
    `[BDPS, Theorem 2.2]` (for the Remark 2 example).

## Canonical Upstream Reuse & Module Map

- **Canonical carriers**: `C(Set.Icc (-r) (0 : ℝ), E)` (`Mathlib.Topology.ContinuousMap.Compact`),
  `BoundedContinuousFunction` (`Mathlib.Topology.ContinuousMap.Bounded.Basic`),
  `Dynamics.HasUniformContMuDichotomyOn` and `Dynamics.contEvolBack`
  (`PaperLib.Dynamics.NonautonomousDichotomy.Continuous`), `ODE.IsNonhomDelaySolOn`,
  `ODE.IsHomDelaySolOn`, `ODE.delayEvolOp`, `ODE.isCompactOperator_delayEvolOp`, and
  `ODE.isHalfLineEvolutionFamily_delayEvolOp`
  (`PaperLib.Analysis.DelayDifferential.LinearHistory` and `LinearHistoryEvolution`), and
  Schäffer's covariant-sequence closedness/finite-codimension theorem
  (`PaperLib.Analysis.Fredholm.CovariantSequence`).
- **Paper modules (`namespace Papers.arxiv_2401_10764`)**:
  - `Papers/arxiv_2401_10764.lean` — root umbrella importing all paper modules.
  - `Papers/arxiv_2401_10764/Defs.lean` — Definitions 1–3 and equation (5) (`IsShadowable`,
    `IsHyersUlamStable`, `IsHyersUlamStable.isShadowable`, `IsUniformlyBounded`,
    `HasExponentialDichotomy`), `stableSubspace`, and $C^1$ / residual calculus helpers.
  - `Papers/arxiv_2401_10764/DichotomyToStability.lean` — Theorem 1:
    `hasExponentialDichotomy_implies_hyersUlamStable` and
    `hasExponentialDichotomy_implies_shadowable`.
  - `Papers/arxiv_2401_10764/PerronAndSplitting.lean` — Claims 1–8 and Lemmas 1–2: Perron property
    (Claim 1), covariance (Claim 2), algebraic regularity (Claim 3), subcompleteness (Claim 4),
    Schäffer closedness & finite codimension (Claim 5, invoking Lemmas 1–2), unique bounded
    solution & closed-graph bound (Claim 6), unstable subspace invertibility (Claim 7),
    time-dependent splitting (Claim 8), and `dichotomyProj`.
  - `Papers/arxiv_2401_10764/ExponentialEstimates.lean` — Claims 9–13: uniform & exponential bounds
    on stable and unstable subspaces (Claims 9–12), uniform projection bounds (Claim 13), and
    `exists_dichotomyProj_exp_estimates`.
  - `Papers/arxiv_2401_10764/UnboundedCounterexample.lean` — Remark 2 explicit Daleckiĭ–Kreĭn
    scalar example (`dkV`, `dkAlpha`, `dkL`, `remark2_unbounded_counterexample`).
  - `Papers/arxiv_2401_10764/MainTheorems.lean` — Theorem 2
    (`isShadowable_implies_hasExponentialDichotomy`), Theorem 3
    (`hyersUlamStable_tfae_shadowable_exponentialDichotomy`,
    `isHyersUlamStable_iff_hasExponentialDichotomy`,
    `isShadowable_iff_hasExponentialDichotomy`,
    `isHyersUlamStable_iff_isShadowable`), and `positive_delay_stability_dichotomy_witness`.
