# Computational Bounds on Randomized Algorithms for Online Bin Stretching (`arXiv:2405.19071v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, game-theoretic constructions, examples,
algorithmic verification schemes, and theorems of Antoine Lhomme, Nicolas Catusse, and Nadia
Brauner, *"Computational bounds on randomized algorithms for online bin stretching"*
(`arXiv:2405.19071v1`), inside `namespace Papers.arxiv_2405_19071` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Title**: *Computational bounds on randomized algorithms for online bin stretching*
- **Author(s)**: Antoine Lhomme, Nicolas Catusse, Nadia Brauner
- **Source**: https://arxiv.org/abs/2405.19071 (`arXiv:2405.19071v1`)

- **Explicit item nonnegativity in `FitsInUnitBins`**: In the online bin stretching model
  (`Papers/arxiv_2405_19071/MixturesAndModels.lean`), `FitsInUnitBins` explicitly requires every
  item size to satisfy `0 ≤ x` in addition to admitting an offline packing into `m` unit-capacity
  bins, making the standard nonnegativity convention for item sizes explicit in Lean.
- **Closed `[0, 1]` probability bounds in `H_i`**: In the Appendix B convergence proof
  (`Papers/arxiv_2405_19071/Convergence.lean`), the probability-kernel spaces `ProbKernelSpace`
  (corresponding to the spaces `H_i` in Appendix B of `arXiv:2405.19071v1`) use the closed interval
  `[0, 1]` rather than the open interval `(0, 1)` written in the preprint, allowing boundary
  probabilities `0` and `1` and ensuring compactness for the Tychonoff / Bolzano–Weierstrass
  subsequence extraction.

## Source & Attribution

- **Title**: *Computational bounds on randomized algorithms for online bin stretching*
- **Author(s)**: Antoine Lhomme, Nicolas Catusse, Nadia Brauner
- **Copyright**: Copyright © 2024 Antoine Lhomme, Nicolas Catusse, Nadia Brauner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.19071 (`arXiv:2405.19071v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all mathematical definitions, properties, examples, verification algorithms,
  and theorems in Sections 1–4 and Appendices A–B of `arXiv:2405.19071v1` (`source_2.tex`, lines
  1–1194). The literature summary table of prior deterministic bounds for `m ≥ 3` bins in Figure 1
  is background context cited from earlier papers rather than a proved result of `arXiv:2405.19071v1`.

## Module Overview

- `Papers/arxiv_2405_19071/Framework.lean` — Request-answer games (`RequestAnswerGame`), causal
  deterministic online algorithms (`DetOnlineAlg`), measurable behavioral strategies and online
  behavioral algorithms (`GeneralBehavioralStrategy`, `BehavioralOnlineAlg`) over the countable
  independent `[0, 1]` sample stream (`MeasureTheory.Measure.infinitePi`), multilinear trajectory
  probability expansion (`expectedPayoff_eq_sum_prod`), minimax game values (`detGameValue`,
  `randGameValue`), subset restriction monotonicity, and Yao's distributional lower bound principle
  (Section 2.2, Section 3, Appendices A & B).
- `Papers/arxiv_2405_19071/MixturesAndModels.lean` — Kuhn behavioral realization of two-algorithm
  convex mixtures (`DetOnlineAlg.mixBehavioral`), the matching pennies benchmark (`detGameValue = 1`,
  `randGameValue = 1 / 2`), the online bin stretching model (`FitsInUnitBins`, `binLoad`,
  `stretchingPayoff`, `onlineBinStretchingGame`, `DiscretizedInstances`), and the exact `4 / 3`
  deterministic minimax value for two bins (Section 1, Figure 2, Section 2.1, Sections 4.1–4.2).
- `Papers/arxiv_2405_19071/TheoreticalLimits.lean` — Finite and countable mixtures of deterministic
  strategies (`FiniteMixedStrategy`, `CountableMixedStrategy`, `IsCountablySupportedStrategy`),
  the unbounded proximity-guessing game on `(0, ∞)` where countably supported strategies have
  infinite worst-case expected payoff while `ProbabilityTheory.expMeasure 1` is bounded by `2 √π`,
  and the bounded `{0, 1}` digit-sequence game on `ℕ → Fin 10` separating countably supported
  strategies (worst-case `1`) from the uniform product measure (expected payoff `0`) (Section 4.4).
- `Papers/arxiv_2405_19071/SequenceFormLP.lean` — Sequence-form flow polyhedra (`IsSequenceFlow`),
  deterministic pure best responses, primal-dual sequence-form linear programming and strong duality
  (`seqLP_strong_duality_of_feasible`, `seqGame_minimax_eq_maximin_of_flow_bounded`), realization-plan
  equivalence on finite restricted games (`RequestAnswerGame.randGameValue_restrict_eq_seqLP`), and
  the Skiing vs. Hot Chocolate game (`skiingDetMinimax_eq_two`,
  `skiing_minimax_eq_neg_twelve_div_twenty_five`) (Section 3, Examples 3.1–3.4, Figures 3–4).
- `Papers/arxiv_2405_19071/LowerBounds.lean` — General deterministic-vs-randomized minimax
  inequality (`onlineBinStretchingGame_randGameValue_le_detGameValue`), Property 2.1, and the
  randomized online bin stretching lower bounds `7 / 6` for `m = 2`, `19 / 16` for `m = 3`, and
  `11 / 9` for `m = 4` (Section 2.1 Property 2.1, Section 4.1 Theorem 4.1).
- `Papers/arxiv_2405_19071/TwoMixtureBounds.lean` — Two-algorithm mixture payoff
  (`twoMixturePayoff`), Kuhn characterization of `BehavioralOnlineAlg.IsInMixtureClass`, Lipschitz
  perturbation bounds in the mixing weight (Section 4.3 Property 4.4), `N`-point probability grid
  verification soundness (Algorithm 1), and the `29 / 24` lower bound on two-algorithm mixtures
  $\mathcal{M}_2$ for two bins (Section 4.3 Theorem 4.5).
- `Papers/arxiv_2405_19071/Convergence.lean` — Sublimits (`sublim`), Bolzano–Weierstrass
  compactness, lexicographic minima on compact simplex products (`SimplexBlock`), diagonal
  behavioral limit construction, backward-induction trajectory perturbation bounds, online dyadic
  floor quantization, and convergence of discretized game values along dyadic granularities `2 ^ k`
  to `(onlineBinStretchingGame m).randGameValue` (Section 4.1 Theorem 4.2, Appendix B Definition B.1
  & Theorem B.1).
- `Papers/arxiv_2405_19071/IntervalTree.lean` — Balanced binary search trees, granularity-`14`
  ceiling-interval transition and `14`-bit offline reachability verifiers, and certified strategy
  tables (`ceilingTree4_ok`, `ceilingTree6_ok`, `ceilingTree6_contains_root`) for parallel
  two-algorithm bin stretching (Section 4.2).
- `Papers/arxiv_2405_19071/IntervalGame.lean` — Ceiling-interval arithmetic, knapsack reachability
  invariant, explicit deterministic online component algorithms (`fiveFourthsDetAlg₁`,
  `fiveFourthsDetAlg₂`), and the continuous real `5 / 4` uniform-mixture payoff bound
  (`twoMixturePayoff_fiveFourthsDetAlg_le`) (Section 4.2).
- `Papers/arxiv_2405_19071/UpperBoundM2.lean` — Borel measurability of `fiveFourthsDetAlg₁` and
  `fiveFourthsDetAlg₂`, behavioral realization `fiveFourthsRandAlg` in `IsInMixtureClass 2`, the
  `5 / 4` randomized competitive upper bound strictly beating `4 / 3` (Section 4.2 Theorem 4.3),
  and the consolidated two-bin bounds summary `[7 / 6, 5 / 4]` and `[29 / 24, 5 / 4]` (Figure 6,
  `onlineBinStretching_two_bounds_summary`).
