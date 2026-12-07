# Deciding the Synthesis Problem for Hybrid Games through Bisimulation (`arXiv:2409.05498v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the alternating-bisimulation reduction from turn-based
initialized singular hybrid games to timed turn-based games, proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of `Mathlib` and `Cslib`.

## Source & Attribution

- **Title**: *Deciding the synthesis problem for hybrid games through bisimulation*
- **Author(s)**: Catalin Dima, Mariem Hammami, Youssouf Oualhadj, Régine Laleau
- **Copyright**: Copyright © 2024 Catalin Dima, Mariem Hammami, Youssouf Oualhadj, Régine Laleau (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.05498v3 (`arXiv:2409.05498v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache-2.0 (see `formalization.yaml`)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all definitions, lemmas, and reductions in `arXiv:2409.05498v3`
(`main.tex`), reusing `Cslib.LTS`, `Cslib.LTS.Deterministic`, `Cslib.LTS.Execution`,
`Cslib.LTS.OmegaExecution`, and `Cslib.ωSequence` for transition-system semantics, executions, and
infinite traces:

- Every initialized singular game $\mathcal{G}_S$ is reduced through three alternating
  bisimulations — singular to stopwatch ($\gamma_1$, Section 3), stopwatch to updatable timed
  ($\beta^{\mathrm{rep}} = \beta_1^{\mathrm{rep}} \circ \beta_2^{\mathrm{rep}}$, repaired
  Section 4), and updatable timed to timed ($\gamma_2$, Section 5) — to a finite-location timed
  turn-based game $\mathcal{G}_T$ (`singular_bisimilar_timed`).
- Combined with simulation composition (`WitnessesSim.comp`) and strategy transfer
  (`strategy_transfer`), this yields bidirectional preservation of admissible Player 1 winning
  strategies for arbitrary $\omega$-regular / trace properties (`synthesis_equivalence`).
- Section 4's literal Step 2 construction (`toUpdatableTimedLiteral`) keeps stopped-variable
  guards unchanged when setting all flows to $1$; both directions of the literal bisimulation
  claim (Lemma 7 and Corollary 1) are refuted by compiling counterexamples under standard Lean
  axioms (`literal_counterexample_reverse`, `literal_counterexample_forward`), and repaired within
  the exact compact-interval updatable timed game class (`toUpdatableTimedRep`,
  `beta2Rep_witnessesBisim`, `betaRep_witnessesBisim`). See `## Formalization Notes` below.

## Module Structure

- `Papers/arxiv_2409_05498/Defs.lean` — Compact rational intervals (`RatInterval`), hybrid edges,
  `InitializedSingularGame`, subclass predicates (`IsStopwatchGame`, `IsUpdatableTimedGame`,
  `IsTimedGame`, `EdgeDeterministic`), `Cslib.LTS` transition semantics, infinite runs/traces via
  `Cslib.LTS.OmegaExecution` and `Cslib.ωSequence`, strategies, outcomes, and alternating
  simulation / bisimulation (`IsAlternatingSimulation`, `WitnessesSim`, `Simulates`,
  `WitnessesBisim`, `Bisimilar`).
- `Papers/arxiv_2409_05498/AlternatingSimulation.lean` — Simulation composition
  (`IsAlternatingSimulation.comp`, `WitnessesSim.comp`, `WitnessesBisim.comp`) and strategy
  transfer (`strategy_transfer`, `satisfiesProperty_of_simulates`).
- `Papers/arxiv_2409_05498/SingularToStopwatch.lean` — Section 3 flow-rescaling reduction
  `toStopwatch`, bijection `gamma1Map` / `gamma1InvMap`, `gamma1_witnessesSim`,
  `gamma1Inv_witnessesSim`, `gamma1_witnessesBisim`, and determinism preservation.
- `Papers/arxiv_2409_05498/StopwatchToUpdatable.lean` — Section 4 Step 1 (`toAugmentedStopwatch`,
  `beta1_witnessesSim`, `beta1Inv_witnessesSim`), literal Step 2 counterexamples
  (`literal_counterexample_reverse`, `literal_counterexample_forward`), and the sharp
  compact-interval repair (`toAugmentedStopwatchRep`, `toUpdatableTimedRep`,
  `beta1Rep_witnessesBisim`, `beta2Rep_witnessesBisim`, `betaRep_witnessesBisim`,
  `toUpdatableTimedRep_edgeDeterministic`).
- `Papers/arxiv_2409_05498/UpdatableToTimed.lean` — Section 5 offset-encoding reduction `toTimed`,
  `toTimed_isTimedGame`, `gamma2_witnessesSim`, `gamma2Inv_witnessesSim`, `gamma2_witnessesBisim`,
  and `toTimed_edgeDeterministic`.
- `Papers/arxiv_2409_05498/MainResults.lean` — End-to-end reduction `singularToTimed`,
  `singularToTimed_witnessesBisim`, `singular_bisimilar_timed`, `synthesis_equivalence`, and the
  unconditional 2-player joint non-vacuity witness `nontrivialGame_joint_witness`.

## Source Correspondence

All declarations reside in `namespace Papers.arxiv_2409_05498`.

| Source (`arXiv:2409.05498v3`, `main.tex`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| Definition 1 (Initialized Singular Game, `L205-240`) | `InitializedSingularGame`, `RatInterval`, `HybridEdge`, `InitializedSingularGame.lts` | Faithful |
| Definition 2 (Strategy on $T(\mathcal{G}_S)$, `L263-266`) | `InitializedSingularGame.Strategy`, `IsAdmissibleP1Strategy`, `OutcomeRuns`, `OutcomeTraces` | Faithful |
| Definition 3 (Alternating Simulation, `L296-320`) | `IsAlternatingSimulation`, `WitnessesSim`, `Simulates`, `WitnessesBisim`, `Bisimilar` | Faithful |
| Lemma 1 (Simulation Composition, `L321-325`) | `IsAlternatingSimulation.comp`, `WitnessesSim.comp`, `Simulates.trans`, `WitnessesBisim.comp` | Faithful |
| Lemma 2 (Strategy Transfer, `L344-351`) | `strategy_transfer`, `satisfiesProperty_of_simulates` | Faithful (explicit determinism & admissibility) |
| Definition 4 (Initialized Stopwatch Game, `L367-371`) | `InitializedSingularGame.IsStopwatchGame` | Faithful |
| Section 3.1 Transformation (`L373-453`) | `toStopwatch`, `toStopwatch_isStopwatchGame`, `gamma1Map`, `gamma1InvMap` | Faithful |
| Lemma 3 ($\gamma_1 : T(\mathcal{G}_S) \preceq_s T(\mathcal{G}_W)$, `L457-460`) | `gamma1_witnessesSim` | Faithful |
| Lemma 4 ($\gamma_1^{-1} : T(\mathcal{G}_W) \preceq_s T(\mathcal{G}_S)$, `L611-614`) | `gamma1Inv_witnessesSim`, `gamma1_witnessesBisim` | Faithful |
| Definition 5 (Updatable Timed Game, `L705-709`) | `InitializedSingularGame.IsUpdatableTimedGame` | Faithful |
| Section 4.1 Step 1 (`L724-749`) | `toAugmentedStopwatch`, `beta1Rel` | Faithful |
| Lemma 5 ($\beta_1 : T(\mathcal{G}_W) \preceq_s T(\overline{\mathcal{G}_W})$, `L782-784`) | `beta1_witnessesSim` | Faithful |
| Lemma 6 ($\beta_1^{-1} : T(\overline{\mathcal{G}_W}) \preceq_s T(\mathcal{G}_W)$, `L807-809`) | `beta1Inv_witnessesSim`, `beta1_witnessesBisim` | Faithful |
| Lemma 7 ($\beta_2$ bisimulation, `L833-835`) | Refuted for literal `toUpdatableTimedLiteral` (`literal_counterexample_reverse`, `literal_counterexample_forward`); repaired via `beta2Rep_witnessesBisim` | Source note repaired |
| Corollary 1 ($\beta$ bisimulation, `L842-844`) | Refuted for literal `toUpdatableTimedLiteral` (`literal_counterexample_reverse`, `literal_counterexample_forward`); repaired via `betaRep_witnessesBisim` | Source note repaired |
| Definition 6 (Timed Turn-Based Game, `L847-850`) | `InitializedSingularGame.IsTimedGame` | Faithful |
| Section 5.1 Transformation (`L855-894`) | `toTimed`, `toTimed_isTimedGame`, `gamma2Rel`, `gamma2InvRel` | Faithful |
| Lemma 8 ($\gamma_2 : T(\mathcal{G}_U) \preceq_s T(\mathcal{G}_T)$, `L897-900`) | `gamma2_witnessesSim` | Faithful |
| Lemma 9 ($\gamma_2^{-1} : T(\mathcal{G}_T) \preceq_s T(\mathcal{G}_U)$, `L970-972`) | `gamma2Inv_witnessesSim`, `gamma2_witnessesBisim` | Faithful |
| Section 6 Main Reduction (`L1041-1073`) | `singularToTimed`, `singularToTimed_witnessesBisim`, `singular_bisimilar_timed`, `synthesis_equivalence` | Proved via repaired Section 4 |

## Formalization Notes

### 1. Section 4 Step 2 Guards on Stopped Variables (Lemma 7 and Corollary 1, `main.tex:752-766`, `829-844`, `arXiv:2409.05498v3`)

In Section 4.1 Step 2 (`main.tex:752-766`), the updatable timed game $\mathcal{G}_U$ constructed
from $\overline{\mathcal{G}_W}$ sets all variable flows to $1$ while keeping every edge guard
$\varphi$ identical to $\overline{\mathcal{G}_W}$ ("Note that $\mathsf{E}_U$ is same as
$\overline{\mathsf{E}}$ with different reset function $\mathsf{rst}_U(\mathsf{X})$ on each edge"),
and Lemma 7 (`main.tex:833-835`) asserts that the identity map $\beta_2$ is a bisimulation between
$T(\overline{\mathcal{G}_W})$ and $T(\mathcal{G}_U)$, from which Corollary 1 (`main.tex:842-844`)
deduces that $\beta = \beta_1 \circ \beta_2$ is a bisimulation between $T(\mathcal{G}_W)$ and
$T(\mathcal{G}_U)$.

When a location has a stopped variable ($\mathsf{flow}(l, x) = 0$), keeping the guard $\varphi(x)$
unchanged under clock dynamics ($\mathsf{flow}_U(\overline{l}, x) = 1$) breaks alternating
simulation in both directions:

- **Reverse direction (`Papers.arxiv_2409_05498.literal_counterexample_reverse`)**:
  For the 1-variable edge-deterministic stopwatch game `counterexampleGameReverse` with
  $\mathsf{flow}(l_0, x) = 0$ and a single edge guarded by $x \in [1, 1]$, no transition leaves
  the initial configuration in $T(\overline{\mathcal{G}_W})$ (since $0 + t \cdot 0 = 0 \notin [1, 1]$),
  whereas $T(\mathcal{G}_U)$ takes the edge at delay $t = 1$ (since $0 + 1 \cdot 1 = 1 \in [1, 1]$).
  Hence no alternating simulation exists from $T(\mathcal{G}_U)$ to $T(\overline{\mathcal{G}_W})$
  or $T(\mathcal{G}_W)$.
- **Forward direction (`Papers.arxiv_2409_05498.literal_counterexample_forward`)**:
  For the 2-variable edge-deterministic stopwatch game `counterexampleGameForward` with
  $\mathsf{flow}(l_0, x_0) = 0$, $\mathsf{flow}(l_0, x_1) = 1$, and a single edge guarded by
  $x_0 \in [0, 0] \wedge x_1 \in [1, 1]$, $T(\mathcal{G}_W)$ and $T(\overline{\mathcal{G}_W})$
  transition at delay $t = 1$, whereas $T(\mathcal{G}_U)$ has no outgoing transition from its
  initial configuration because clock flow $1$ forces $t = 0$ and $t = 1$ simultaneously. Hence
  no alternating simulation exists from $T(\overline{\mathcal{G}_W})$ or $T(\mathcal{G}_W)$ to
  $T(\mathcal{G}_U)$.

**Sharp repair (`toAugmentedStopwatchRep`, `toUpdatableTimedRep`, `beta2Rep_witnessesBisim`,
`betaRep_witnessesBisim`):**
The reduction is repaired entirely within the paper's compact-interval updatable timed game class:

1. Initialize the memory function consistently with initial flows:
   $f_{l_0}(x) = \bot$ if $\mathsf{flow}(l_0, x) = 1$, and $f_{l_0}(x) = 0$ if
   $\mathsf{flow}(l_0, x) = 0$ (`initMemFunRep`).
2. Let $m_{\min} = \min K \le 0$ and $M_{\max} = \max K \ge 0$ over the finite set $K$ of rational
   constants used in $\mathcal{G}_W$ (including $0$, reset values, and guard endpoints), and set
   $B = M_{\max} - m_{\min} \ge 0$ (`delayBound`). Along any reachable configuration of
   $\mathcal{G}_W$, every variable satisfies $v(y) \ge m_{\min}$ (`RepInvariant`), so any delay
   $t$ enabling an edge with at least one running variable $y$ satisfies $0 \le t \le B$.
3. Include an edge from $(l_1, f_{l_1})$ in $\mathcal{G}_U^{\mathrm{rep}}$ only when every
   stopped variable $x$ satisfies the static guard check $f_{l_1}(x) = c_x \in \varphi(x)$
   (`StoppedGuardSat`), and replace $\varphi(x)$ on stopped variables by the compact rational
   interval $[c_x, c_x + B]$ (`updatableRepEdge`). When all variables at $l_1$ are stopped,
   delay $t' = 0$ simulates any delay $t$ with identical post-valuation.
4. Restricting $\beta_1$ and $\beta_2$ to configurations satisfying `RepInvariant` yields full
   alternating bisimulations `beta1Rep_witnessesBisim`, `beta2Rep_witnessesBisim`, and
   `betaRep_witnessesBisim`, preserves finiteness and edge determinism, and feeds directly into
   Section 5 to prove `singular_bisimilar_timed` and `synthesis_equivalence`.

### 2. Clarified Conventions

- **Determinism and strategy admissibility (`main.tex:267-279`, `344-351`)**:
  The paper writes outcomes functionally as $q_{i+1} = \delta_S(q_i, \sigma_i(q_0 \dots q_i))$,
  implicitly requiring a deterministic transition function and strategies that select enabled
  moves. In Lean, `InitializedSingularGame.lts` is modeled as a general `Cslib.LTS` relation;
  simulation composition and all three bisimulation reductions hold without assuming determinism,
  while `strategy_transfer` takes `(hdet₂ : G₂.lts.Deterministic)` and `G₁.IsAdmissibleP1Strategy σ₁`.
  Syntactic edge determinism (`EdgeDeterministic`) implies `G.lts.Deterministic` and is proved
  preserved across all three transformations (`singularToTimed_edgeDeterministic`).
- **Negative rational flows (`main.tex:215`, `397-402`)**:
  When $\mathsf{flow}(l, x) < 0$, dividing a compact interval $[a, b]$ by $\mathsf{flow}(l, x)$
  reverses endpoints (`RatInterval.scaleInv`), yielding $[b / c, a / c]$. With this set-image
  division, Section 3 holds unconditionally for all rational flows $\mathsf{flow}(l, x) \in \mathbb{Q}$.
- **Finite edge sets and nonempty compact intervals (`main.tex:190-240`, `730`)**:
  `InitializedSingularGame.edges_finite` makes explicit the standard assumption that the edge set
  $\mathsf{E}$ of a finite-location hybrid game is finite (implicitly used when forming the finite
  set $K$ of constants in Section 4 and $K_U$ in Section 5), and `RatInterval.le` requires
  compact rational intervals $[a, b]$ to be nonempty ($a \le b$).
- **Target-location memory in Eq. (15) (`main.tex:756-765`)**:
  In Eq. (15), $\mathsf{rst}_U(x)$ references $f_l(x)$; as clarified in the accompanying prose
  (`main.tex:765`), this is the target location's memory $f_{l_2}(x)$ from Eq. (14) (`nextMemFun`),
  so clocks that are stopped in the target location $l_2$ are reset to their stored constant.
