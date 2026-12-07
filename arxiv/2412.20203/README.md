# No-Regret Learning in Harmonic Games (`arXiv:2412.20203v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *No-regret learning in harmonic games: Extrapolation in the face of
conflicting interests* (`arXiv:2412.20203v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

This file records minor typographical discrepancies identified during formalization of compiled
claims in Davide Legacci, Panayotis Mertikopoulos, Christos H. Papadimitriou, Georgios Piliouras,
and Bary S. R. Pradelski, *"No-regret learning in harmonic games: Extrapolation in the face of
conflicting interests"* (`arXiv:2412.20203v1`). Both discrepancies are repairable intermediate
typos; the authors' subsequent proofs use the corrected inequalities, and all downstream main
results hold as stated.

### 1. One-step Fenchel coupling inequality (`lem:onestep`, `eq:onestep2`)

- **Source location**: `Appendix/App-Mirror.tex:438-440` (`arXiv:2412.20203v1`).
- **Compiled statement**: In Lemma `lem:onestep` (`eq:onestep2`), the second inequality prints
  $$F(p, y^+) \le F(p, x) + \langle w, x - p \rangle + \tfrac{1}{2} K \|w\|_*^2,$$
  writing $F(p, x)$ instead of $F(p, y)$ and multiplying by $K$ instead of $1/K$. (The proof
  immediately below at `Appendix/App-Mirror.tex:458-466` starts from $F(p, y)$ and uses $1/(2K)$.)
- **Formal counterexamples (standard Lean axioms)**:
  - `Papers.arxiv_2412_20203.lem_onestep_literal_false` (`MirrorMaps.lean`): disproves the
    literal bound with $F(p, x)$ and $+\frac{1}{2} K \|w\|_*^2$ on a valid strongly convex
    regularizer on the 2-simplex.
  - `Papers.arxiv_2412_20203.lem_onestep_coeff_false` (`MirrorMaps.lean`): even after replacing
    $F(p, x)$ with $F(p, y)$, disproves the coefficient $+\frac{1}{2} K \|w\|_*^2$ (when
    $0 < K < 1$).
  - Non-vacuity witness: `Papers.arxiv_2412_20203.exists_regularizer_nontrivial_witness`
    (`MirrorMaps.lean`).
- **Formalized statement**: `Papers.arxiv_2412_20203.fenchCoupling_update_le` (`MirrorMaps.lean`)
  proves the sharp inequality
  $$F(p, y + w) \le F(p, y) + \langle w, x - p \rangle + \frac{1}{2K} \|w\|_*^2.$$

### 2. Factor of `1/2` omitted in the body energy template (`eq:template-main`)

- **Source location**: `Body/Algorithms.tex:328-329` (`arXiv:2412.20203v1`).
- **Compiled statement**: The final term of the body display `eq:template-main` prints
  $$-\sum_{i \in \mathcal{N}} \frac{m_i K_i}{\eta_i}
    \bigl(\|X_{i,n+1} - X_{i,n+1/2}\|^2 + \|X_{i,n+1/2} - X_{i,n}\|^2\bigr),$$
  omitting the factor $\frac{1}{2}$ that enters when lower-bounding the unexpanded Fenchel
  couplings of Proposition `prop:template` via Proposition `prop:Fench` (`eq:Fench-norm`), as used
  correctly in `eq:term4+` in the proof of Proposition `prop:summable` in
  `Appendix/App-Discrete.tex`.
- **Formal counterexample (standard Lean axioms)**:
  - `Papers.arxiv_2412_20203.energy_template_literal_false` (`DiscreteFTRL.lean`): disproves the
    literal inequality without the factor $\frac{1}{2}$ on a concrete two-player harmonic game
    (Matching Pennies) with Euclidean regularization satisfying all standing hypotheses of
    `FTRL+`.
  - Non-vacuity witness: `Papers.arxiv_2412_20203.exists_ftrlPlus_harmonic_witness`
    (`DiscreteFTRL.lean`).
- **Formalized statement**: `Papers.arxiv_2412_20203.ftrlEnergy_template_norm_le`
  (`DiscreteFTRL.lean`) proves the sharp inequality with $-\sum_i \frac{m_i K_i}{2 \eta_i}
  (\|X_{i,n+1} - X_{i,n+1/2}\|^2 + \|X_{i,n+1/2} - X_{i,n}\|^2)$, combining Proposition
  `prop:template` (`ftrlEnergy_update_le`, which keeps the unexpanded Fenchel couplings) with
  Proposition `prop:Fench` (`fenchCoupling_ge_sq`) and matching `eq:term4+` in the proof of
  `prop:summable`; all downstream results (`prop:summable`, `thm:regret`, `thm:convergence`)
  follow from it.

## Source & Attribution

- **Title**: *No-regret learning in harmonic games: Extrapolation in the face of conflicting interests*
- **Author(s)**: Davide Legacci, Panayotis Mertikopoulos, Christos H. Papadimitriou, Georgios Piliouras, Bary S. R. Pradelski
- **Copyright**: Copyright © 2024 Davide Legacci, Panayotis Mertikopoulos, Christos H. Papadimitriou, Georgios Piliouras, Bary S. R. Pradelski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.20203 (`arXiv:2412.20203v1`); arXiv cs.GT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

All declarations live in `namespace Papers.arxiv_2412_20203` and are re-exported by
`Papers/arxiv-2412.20203.lean`:

| Module | Source Sections | Main Formalized Content |
|:--- |:--- |:--- |
| `Defs.lean` | §2, App. A | Normal-form games, simplices (`simplexSet`, `simplexInt`, `strategySpace`), payoff fields (`mixedPayoffVec`, `playerPayoffField`, `payoffField`), `HasPayoffLipschitz`, `DualNormProfile`, mixed Nash equilibria (`IsStrategyMixedNE` with variational and support characterizations), game measures and comeasures, harmonic games (`IsHarmonicWith`, `IsHarmonic`, `IsUniformHarmonic`), and strategic centers (`IsStrategicCenter`). |
| `HarmonicGames.lean` | §2, App. A (`App-Harmonic.tex`) | Preference equivalence (`lemma:harmonic-preference-equivalence`), mixed harmonicity (`lemma:harmonic-mixed`), strategic center characterization (`prop:harmonic-center`), every strategic center is a fully-mixed NE (with non-converse witness), the Siege example (`ex:harmonic-game`), non-strategic games (`def:non-strategic-game`), strategic equivalence (`lemma:strat-equiv-iff-difference-non-strategic`), equal-mass/probability harmonic-to-zero-sum reductions, and two-player zero-sum games with interior NE. |
| `MirrorMaps.lean` | §3, App. B (`App-Mirror.tex`) | Strongly convex regularizers (`IsRegularizer`), convex conjugates (`conjReg`), mirror maps (`mirrorMap`), Fenchel couplings (`fenchCoupling`), subdifferentials (`regSubdiff`, `regSubdiffDom`), polar cones (`polarCone`), mirror-map properties (`prop:mirror` a–e), Fenchel-coupling properties (`prop:Fench`), three-point identity (`lem:3point`), one-step and two-step update inequalities (`lem:onestep`, `lem:twostep`), variational subselection lemma (`lem:subsel-var-new`), plus counterexamples and repair for the typographical slips in `eq:onestep2` (see `## Formalization Notes`). |
| `MatchingPennies.lean` | §4.1 (`Body/Algorithms.tex`) | Matching Pennies payoff field `(4 x₂ - 2, 2 - 4 x₁)`, unique Nash equilibrium `(1/2, 1/2)`, uniform harmonicity, continuous-time conserved invariant, and the exact geometric outward spiral `D_{n+1} = (1 + 16 η²) D_n` of vanilla Euclidean FTRL. |
| `ContinuousFTRL.lean` | §3, App. C (`App-Continuous.tex`) | Continuous-time FTRL dual flow (`ftrlDualFlow`) and primal curve (`ftrlPrimalCurve`), entropic regularizer (`negEntropyVec`), logit choice map (`logitMap`), derivation of replicator dynamics, `O(1)` continuous-time regret (`thm:reg-cont`) and `O(1/T)` CCE convergence, initialization sensitivity witness (`exists_yInit_playerRegretCont_ftrl_gt_range`), conserved weighted Fenchel energy (`eq:constant-fenchel`) and entropic product invariant (`eq:energy-special`), related vector fields (`lem:related-vector-fields`), score-difference projection `DiffSpace` / `piDiffProd` / `effMirrorProd` (`diag:FTRL-diagram`, `lem:Q-invarianti-PI-fibers`, `eq:Z-dynamical-system`), and boundedness of reduced orbits (`lem:bounded-score-differences`, `lem:bounded-score-differences-1`). |
| `ContinuousRecurrence.lean` | §3, App. C (`App-Continuous.tex`) | Liouville's theorem (`measurePreserving_flowOfLipschitz_of_div_eq_zero`), Poincaré recurrence for bounded volume-preserving flows (`ae_isRecurrentFlowPt_of_measurePreserving_bounded`), vanishing divergence of `diffVectorField`, unconditional volume preservation `measurePreserving_diffFlow` for arbitrary strongly convex regularizers via Gauss–Seidel block-shear splitting (without requiring differentiability of the mirror map), and `thm:recurrence` in reduced-space, dual-space, and pushforward-measure forms (`ae_recurrent_diffFlow_of_isHarmonic`, `ae_recurrent_ftrlPrimalCurve_of_isHarmonic`, `ae_recurrent_ftrlPrimalCurve_pushforward_of_isHarmonic`) with a Matching Pennies witness. |
| `DiscreteFTRL.lean` | §4.2, App. D (`App-Discrete.tex`) | Vanilla FTRL and the extrapolated `FTRL+` template (`ftrlPlusYBase`, `ftrlPlusXBase`, `ftrlPlusYLead`, `ftrlPlusXLead`), Lyapunov energy (`ftrlEnergy`), exact and norm-form energy template inequalities (`prop:template`, `ftrlEnergy_template_norm_le`), counterexample to the omitted factor `1/2` in `Body/Algorithms.tex:328-329` (see `## Formalization Notes`), square-summability of step differences (`prop:summable`), quasi-Fejér energy inequality, and `‖X_{n+1/2} - X_n‖ → 0`, `‖X_{n+1} - X_{n+1/2}‖ → 0`. |
| `DiscreteRegret.lean` | §4.2, App. D (`App-Discrete.tex`) | Individual regret template, `O(1)` leading-iterate regret (`thm:regret`: `regretLeading_le_uniform`, `regretLeading_le_energy`, `regretLeading_le`), `O(1/T)` leading-iterate CCE convergence (`isEpsCoarseCorrelatedEquilibrium_average_leading`), and `O(√T)` base-iterate regret (`regretBase_le_sublinear`, `hasNoRegret_ftrlPlusXBase`) with `O(1/√T)` CCE convergence (`isEpsCoarseCorrelatedEquilibrium_average_base`). |
| `DiscreteConvergence.lean` | §4.2, App. D (`App-Discrete.tex`) | Quasi-Fejér convergence (`tendsto_of_quasiFejer`, `exists_tendsto_ftrlEnergy_ftrlPlus`), boundedness of reduced dual iterates (`bounded_piDiffProd_ftrlPlusYBase`), shifted subsequence limits (`tendsto_ftrlPlus_shift`), continuous subdifferential selection (`HasContinuousSubdiffSelection`), variational limit characterization (`isStrategyMixedNE_of_subseq_ftrlPlus`), last-iterate convergence of both base and leading iterates of `FTRL+` to the set of Nash equilibria (`thm:convergence` in open-neighborhood and `Metric.infDist → 0` forms for heterogeneous positive learning rates), verification of `HasContinuousSubdiffSelection` for Euclidean and entropic regularizers, and a joint Matching Pennies witness (`exists_ftrlPlus_convergence_witness`). |

## Scope & Notes

- **Axioms**: Every theorem in `Papers/arxiv-2412.20203/` depends only on standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
- **Formalization notes**: Two minor typographical slips in intermediate inequalities
  (`Appendix/App-Mirror.tex:438-440` and `Body/Algorithms.tex:328-329`) are documented with
  formal counterexamples and amended statements in `## Formalization Notes`; all downstream theorems hold in
  full generality.
- **Initialization & iterate conventions**:
  - In `thm:reg-cont` (`Body/Dynamics.tex:104-107`), the continuous-time regret bound
    `Reg_i(T) ≤ H_i` uses the `y(0) = 0` initialization built into the integral form `eq:FTRL-x`
    (`Body/Dynamics.tex:22-30`); `exists_yInit_playerRegretCont_ftrl_gt_range` records that an
    arbitrary nonzero initial dual state can violate the `H_i` bound.
  - In `thm:regret` (`Body/Algorithms.tex:199-221`, `Appendix/App-Discrete.tex:314-371`), the
    proof establishes the `O(1)` bound `eq:reg-bound` for the leading iterates `X_{n+1/2}`
    (`regretLeading_le`); we additionally prove `O(√T)` regret and `O(1/√T)` CCE convergence for
    the base iterates `X_n` (`regretBase_le_sublinear`, `hasNoRegret_ftrlPlusXBase`,
    `isEpsCoarseCorrelatedEquilibrium_average_base`).
- **Figures**: `fig:portraits` (`Body/Algorithms.tex:237-251`) consists of numerical phase
  portraits illustrating the proved theorems. The figure file `HarmonicGame-22-siege.pdf`
  referenced in `App-Harmonic.tex` is absent from the `arXiv:2412.20203v1` source tarball, while
  the complete payoff matrix of the Siege game is written explicitly in `App-Harmonic.tex:215-300`
  and formalized in `HarmonicGames.lean`.
