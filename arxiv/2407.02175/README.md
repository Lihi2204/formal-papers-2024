# Interaction Spaces: Towards a Universal Mathematical Theory of Complex Systems (`arXiv:2407.02175v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, theorems, examples, and classical-model embeddings
in Paolo Giordano's *Interaction spaces: towards a universal mathematical theory of complex
systems* (`arXiv:2407.02175v1`).

## Formalization Notes

This document records verified discrepancies between literal statements in Paolo Giordano,
*Interaction spaces: towards a universal mathematical theory of complex systems*
(`arXiv:2407.02175v1`, `IS.tex`), and the mathematical consequences
of the definitions in Section 3. Each item below is accompanied by a formally verified
counterexample and a sharp amended theorem in `Papers/arxiv_2407_02175/`, proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Theorem 8(i) and Theorem 8(vii) (`IS.tex:1218, 1228`, `arXiv:2407.02175v1`) — Existence of
   $\min(T)$ and $\max(T)$, and inclusion of $+\infty$ in the range when $t_{\mathrm{end}} = +\infty$.**
   - *Statement in source*: Claims that every discrete/continuous event set $T$ satisfies
     $\exists \min(T), \max(T)$ with $\tau(t_{\mathrm{st}}) = \min(T) \in T$, and that if
     $\max(T) < t_{\mathrm{end}}$ then
     $T \cup \{+\infty\} = \tau([t_{\mathrm{st}}, t_{\mathrm{end}}])$.
   - *Counterexample*: First, the empty set $T = \emptyset$ is a valid discrete/continuous event
     set (with $N = M = \emptyset$), yet has neither a minimum nor a maximum
     (`Papers.arxiv_2407_02175.not_exists_isLeast_empty`). Second, Definition 2 (`IS.tex:1016`)
     allows $t_{\mathrm{end}} = +\infty$. On $[0, +\infty)$, the discrete set $T = \mathbb{N}$ is
     a valid discrete/continuous event set with no maximum element, and
     $+\infty \notin \tau([0, +\infty))$. Verified in
     `Papers.arxiv_2407_02175.isDiscrContEventSet_nat_top`,
     `Papers.arxiv_2407_02175.not_exists_isGreatest_nat_range`, and
     `Papers.arxiv_2407_02175.range_clockOfEvents_nat_top`.
   - *Adjusted formulation*: $\min(T)$ exists with $\tau(t_{\mathrm{st}}) = \min(T) \in T$
     whenever $T$ is nonempty
     (`Papers.arxiv_2407_02175.IsDiscrContEventSet.exists_isLeast_clock_start`), and $\max(T)$
     exists whenever $T$ is nonempty and bounded above — in particular whenever
     $t_{\mathrm{end}} < +\infty$
     (`Papers.arxiv_2407_02175.IsDiscrContEventSet.exists_isGreatest`,
     `Papers.arxiv_2407_02175.IsDiscrContEventSet.exists_isGreatest_of_lt_top`). Under the
     hypothesis that $T$ has a greatest element $M < t_{\mathrm{end}}$, the exact range identity
     $T \cup \{+\infty\} = \tau([t_{\mathrm{st}}, t_{\mathrm{end}}])$ holds
     (`Papers.arxiv_2407_02175.range_clockOfEvents_eq_image_union_top`). Moreover, the uniqueness
     conclusion $T = \tau([t_{\mathrm{st}}, t_{\mathrm{end}}]) \setminus \{+\infty\}$ holds
     unconditionally for all discrete/continuous event sets $T$, including unbounded and empty sets
     (`Papers.arxiv_2407_02175.clockEventSet_clockOfEvents`,
     `Papers.arxiv_2407_02175.clockOfEvents_injOn`).

2. **Theorem 8(v) (`IS.tex:1224-1226`, `arXiv:2407.02175v1`) — Left endpoint of gap intervals.**
   - *Statement in source*: Claims that if $t_2 \in T$, $t_1 < t_2$, and
     $(t_1, t_2) \cap T = \emptyset$, then $\tau(t) = t_2$ for all $t \in [t_1, t_2]$.
   - *Counterexample*: When $t_1 \in T$, Theorem 8(iii) forces $\tau(t_1) = t_1 \ne t_2$ (this jump
     at the left endpoint is also visible in Figure 3 / `clockFnc.jpg`). Verified on $[0, 2]$ with
     $T = \{0, 2\}$ in `Papers.arxiv_2407_02175.clockOfEvents_pair_at_left_ne`.
   - *Adjusted formulation*: Constancy and left-continuity hold unconditionally on the half-open interval
     $(t_1, t_2]$ (`Papers.arxiv_2407_02175.clockOfEvents_eq_on_Ioc_of_disjoint_Ioo`,
     `Papers.arxiv_2407_02175.clockOfEvents_continuousWithinAt_left_of_disjoint_Ioo`), and extend
     to the closed interval $[t_1, t_2]$ if and only if $t_1 \notin T$
     (`Papers.arxiv_2407_02175.clockOfEvents_eq_on_Icc_iff_notMem`).

3. **Theorem 10(i) (`IS.tex:1324-1325`, `arXiv:2407.02175v1`) — Piecewise constancy of
   $t_i^{\mathrm{a}}$.**
   - *Statement in source*: States that $t_i^{\mathrm{a}}: [t_{\mathrm{st}}, t_{\mathrm{end}}]
     \to [t_{\mathrm{st}}, t_{\mathrm{end}}] \cup \{+\infty\}$ is piecewise constant.
   - *Counterexample*: Even on a compact horizon $[0, 2]$, the discrete/continuous event set
     $T^{\mathrm{o}} = \{1 - 1 / (n + 2) \mid n \in \mathbb{N}\} \cup [1, 2]$ has infinitely many
     connected components (accumulating only at $1 \in [1, 2]$), so $t_i^{\mathrm{a}}$ has infinite
     range and is not piecewise constant on any finite partition. The same holds for
     $T^{\mathrm{o}} = \mathbb{N}$ on $[0, +\infty)$. Verified in
     `Papers.arxiv_2407_02175.infinite_range_arrivalTime_compact` and
     `Papers.arxiv_2407_02175.infinite_range_arrivalTime_natRange`.
   - *Adjusted formulation*: In full generality, $t_i^{\mathrm{a}}$ is monotone with at most countable range
     and order-connected (interval) fibers
     (`Papers.arxiv_2407_02175.InteractionRunData.arrivalClock_monotone`,
     `Papers.arxiv_2407_02175.InteractionRunData.arrivalClock_countable_range`,
     `Papers.arxiv_2407_02175.InteractionRunData.ordConnected_preimage_arrivalClock`). When
     $T^{\mathrm{o}}$ has finitely many connected components, $t_i^{\mathrm{a}}$ has finite range
     (finitely piecewise constant), proved in
     `Papers.arxiv_2407_02175.InteractionRunData.finite_range_arrivalClock_of_finite_components`.

4. **Theorem 10(iv) (`IS.tex:1335-1337`, `arXiv:2407.02175v1`) — Existence of a starting time
   $t' \le t$.**
   - *Statement in source*: Claims that for all $i \in I$ and $t \in [t_{\mathrm{st}},
     t_{\mathrm{end}}]$, there exists $t' \in [t_{\mathrm{st}}, t]$ such that
     $t_i^{\mathrm{s}}(t') = t' \le t_i^{\mathrm{a}}(t')$.
   - *Counterexample*: If $i$ starts strictly after $t$ (e.g., $T^{\mathrm{s}} = T^{\mathrm{o}} =
     \{1\}$ on $[0, 2]$ at $t = 0$) or never starts ($T^{\mathrm{s}} = \emptyset$), no such
     $t' \in [t_{\mathrm{st}}, t]$ exists. Verified in
     `Papers.arxiv_2407_02175.not_exists_start_le_zero_delayedStart` and
     `Papers.arxiv_2407_02175.not_exists_start_emptyStart`.
   - *Adjusted formulation*: Such $t' \in [t_{\mathrm{st}}, t]$ exists whenever there is at least one
     starting event $s \in T^{\mathrm{s}}$ with $s \le t$ (in particular, for all $t$ whenever
     $t_{\mathrm{st}} \in T^{\mathrm{s}}$), and globally whenever $T^{\mathrm{s}}$ is nonempty
     (`Papers.arxiv_2407_02175.InteractionRunData.exists_start_le_of_mem_eventSet`,
     `Papers.arxiv_2407_02175.InteractionRunData.exists_start_le_of_tst_mem_eventSet`,
     `Papers.arxiv_2407_02175.InteractionRunData.exists_start_of_nonempty_eventSet`).

5. **Subsection 3.4.1 (`IS.tex:1353-1354`, `arXiv:2407.02175v1`) — Product activation for
   simultaneous vector interactions.**
   - *Statement in source*: Defines the activation of a simultaneous vector interaction $(i, j)$ by
     $\mathrm{ac}_{(i,j)}^e(t) := \mathrm{ac}_i^e(t) \cdot \mathrm{ac}_j^e(t)$ for agents, propagator,
     and patient.
   - *Counterexample*: When $i$ and $j$ are simultaneous interactions with disjoint active agent
     sets, $\mathrm{ac}_i^a(t) \cdot \mathrm{ac}_j^a(t) = 0$ for every agent
     $a \in \mathrm{ag}(i, j)$, so condition `(CE)` fails for $(i, j)$ despite holding for $i$ and
     $j$ individually. Verified in
     `Papers.arxiv_2407_02175.disjointAgent_simultaneous`,
     `Papers.arxiv_2407_02175.disjointAgent_prod_eq_zero`, and
     `Papers.arxiv_2407_02175.disjointAgent_not_compatible`.
   - *Adjusted formulation*: The product-activation vector interaction satisfies `(CF)`, `(SA)`, `(CE)`,
     and `(NE)` under the compatibility condition `Papers.arxiv_2407_02175.AreAgentCompatible`
     (and `Papers.arxiv_2407_02175.AreTupleAgentCompatible` for finite tuples), which requires a
     jointly active agent at every start-arrival event.

6. **Definition 11 remark (`IS.tex:1388-1393`, `arXiv:2407.02175v1`) — Claim that $t^1$ is a
   clock function.**
   - *Statement in source*: Remarks that
     $t^1(t) := \inf \{ t_i^{\mathrm{a}}(t) \mid i \in I,\, t_i^{\mathrm{s}}(t) = t \}$ is the clock
     function generated by the values of $t_i^{\mathrm{a}}(t)$.
   - *Counterexample*: For a single interaction with delayed arrival $T^{\mathrm{s}} = \{0\}$,
     $T^{\mathrm{o}} = [1, 2]$ on $[0, 2]$, one has $t^1(0) = 1$ and $t^1(1) = +\infty$, so $t^1$
     is not a clock function (`Papers.arxiv_2407_02175.not_isClockFunction_firstArrival_delayed`).
     Even more strongly, for $T^{\mathrm{s}} = \{0, 1\}$, $T^{\mathrm{o}} = \{1/2, 1\}$ on $[0, 2]$,
     $t^1(1/2) = +\infty > 1 = t^1(1)$, so $t^1$ need not even be monotone
     (`Papers.arxiv_2407_02175.not_monotone_firstArrival`,
     `Papers.arxiv_2407_02175.not_isClockFunction_firstArrival_nonMonotone`).
   - *Adjusted formulation*: On a finite horizon $t_{\mathrm{end}} < +\infty$, if every instant has an
     instantaneous start-arrival interaction, then $t^1(t) = t$ is a clock function
     (`Papers.arxiv_2407_02175.isClockFunction_firstArrival_of_instantaneous`). In general,
     whenever the set of finite started arrival values is discrete/continuous, its generated clock
     function is a valid clock function bounding $t^1$ below
     (`Papers.arxiv_2407_02175.isClockFunction_clockOfEvents_startedArrivalSet`,
     `Papers.arxiv_2407_02175.clockOfEvents_startedArrivalSet_le_firstArrival`).

7. **Subsection 4.1 (`IS.tex:1695, 1702`, `arXiv:2407.02175v1`) — Continuous ODE ongoing event set
   on an unbounded horizon.**
   - *Statement in source*: Permits $t_{\mathrm{st}} < t_{\mathrm{end}} \le +\infty$ and sets the
     ongoing event set to $T^{\mathrm{o}} := [t_{\mathrm{st}}, t_{\mathrm{end}}]$ with
     $t^{\mathrm{o}}(t) = t$.
   - *Counterexample*: By Definition 6(i) (disjoint countable union of singletons and compact
     intervals $[t_k^1, t_k^2]$) and the Baire category theorem, no closed ray
     $[t_{\mathrm{st}}, +\infty)$ is a discrete/continuous event set, so $t \mapsto t$ is not a
     clock function on $[t_{\mathrm{st}}, +\infty)$. Verified in
     `Papers.arxiv_2407_02175.not_isDiscrContEventSet_Ici`,
     `Papers.arxiv_2407_02175.ode_ongoing_not_isDiscrContEventSet_top`, and
     `Papers.arxiv_2407_02175.ode_ongoing_not_isClockFunction_top`.
   - *Adjusted formulation*: Restrict to any finite horizon $t_{\mathrm{st}} < b < +\infty$, where
     $[t_{\mathrm{st}}, b]$ is a single compact interval in `IsDiscrContEventSet`, yielding the
     complete ODE embedding and injectivity theorem in `Papers/arxiv_2407_02175/ClassicalDynamical.lean`.

8. **Subsection 4.3 (`IS.tex:1783-1784`, `arXiv:2407.02175v1`) — Synchronous cellular automaton
   clock formula.**
   - *Statement in source*: Specifies synchronous CA occurrence times by
     $t_i^{\mathrm{s}}(t) = t_i^{\mathrm{o}}(t) = t_i^{\mathrm{a}}(t) = t_{\mathrm{st}} + k$ if
     $t_{\mathrm{st}} + k \le t < t_{\mathrm{st}} + k + 1$ ($k \in \mathbb{N}$).
   - *Counterexample*: This floor formula yields $\tau(t_{\mathrm{st}} + 1/2) = t_{\mathrm{st}} <
     t_{\mathrm{st}} + 1/2$, violating $\tau(t) \ge t$ (Definition 6(iv) / Theorem 8(iii)), and is
     therefore not a clock function (`Papers.arxiv_2407_02175.not_isClockFunction_caFloorClock`).
   - *Adjusted formulation*: The genuine clock function generated by the synchronous discrete event set
     $T = \{t_{\mathrm{st}} + k \mid k \in \mathbb{N}\}$ is the ceiling clock
     `Papers.arxiv_2407_02175.caSyncClock`, which equals $t_{\mathrm{st}} + \lceil t -
     t_{\mathrm{st}} \rceil$ (taking value $t_{\mathrm{st}}$ at $t_{\mathrm{st}}$ and
     $t_{\mathrm{st}} + k + 1$ on $(t_{\mathrm{st}} + k, t_{\mathrm{st}} + k + 1]$) and satisfies
     $t_i^{\mathrm{s}} = t_i^{\mathrm{o}} = t_i^{\mathrm{a}}$
     (`Papers.arxiv_2407_02175.isClockFunction_caSyncClock`,
     `Papers.arxiv_2407_02175.caSyncClock_eq_natCeil`,
     `Papers.arxiv_2407_02175.arrivalTime_caSyncClock`).

9. **Typographical slips in Definition 9 (`IS.tex:1275-1277, 1289`, `arXiv:2407.02175v1`).**
   - Lines 1275–1277 write $t_t^{\mathrm{s}}(t)$ in condition `(SA)` instead of $t_i^{\mathrm{s}}(t)$;
     formalized as $t_i^{\mathrm{s}}(t) \le t_i^{\mathrm{a}}(t)$ in
     `Papers.arxiv_2407_02175.InteractionRunData.start_le_arrival`.
   - Line 1289 writes $E_t := \{e \in E_i \mid \exists i \in I : \mathrm{ac}_i^e(t) \ne 0\}$ in
     condition `(NE)` instead of $e \in E$; formalized with $e \in E$ in
     `Papers.arxiv_2407_02175.StateSystem.activeEntities`.

## Source & Attribution

- **Title**: *Interaction spaces: towards a universal mathematical theory of complex systems*
- **Author(s)**: Paolo Giordano
- **Copyright**: Copyright © 2024 Paolo Giordano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.02175 (`arXiv:2407.02175v1`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Context

All mathematical definitions, remarks, theorems, examples, and formal classical-model embeddings
in `IS.tex` (`arXiv:2407.02175v1`) are formalized in Lean 4 inside
`namespace Papers.arxiv_2407_02175`. Where a literal statement in the preprint fails on an edge
case (such as $t_{\mathrm{end}} = +\infty$, a left endpoint $t_1 \in T$, infinite-component event
sets, unstarted interactions, disjoint-agent product activations, non-monotonicity of $t^1$, or the
floor formula for synchronous cellular-automaton clocks), we commit both a concrete counterexample
and the sharp amended theorem; see [Formalization Notes](#formalization-notes) for the complete list with exact
`IS.tex` line numbers and Lean declaration names. Purely qualitative discussion subsections in
Section 4 without equations or formal constructions (Subsections 4.4, 4.5, 4.7, 4.8) and Section 5
conclusions carry no additional theorem obligations.

## Module Structure

| Module | Contents | Source (`IS.tex`) |
| --- | --- | --- |
| `Papers.arxiv_2407_02175.Defs` | Time intervals `timeInterval`/`TimePoint`, `Interaction`, `EntityInteractionSystem`, `EntityFullState`, `StateSystem`, `HasZeroResources`, `IsEventDecomposition`, `IsDiscrContEventSet`, `clockOfEvents`, `IsClockFunction`, `arrivalTime`, and `@[simp]` API | Defs. 2, 4, 6, 9; Rems. 3(a,d), 5(b), 7(a,c); Figs. 1–2 |
| `Papers.arxiv_2407_02175.EventSets` | Closedness of discrete/continuous event sets, Baire-category connected-component structure, unbounded-ray obstruction `[a, +∞)`, and Remark 7(b) harmonic accumulation non-example | Def. 6; Rem. 7(b) |
| `Papers.arxiv_2407_02175.ClockFunctions` | All seven parts of Theorem 8, counterexamples (`t_end = +∞`, `T = ∅`, `t_1 ∈ T`) and adjusted formulations, unconditional uniqueness `T = τ([t_st, t_end]) \ {+∞}`, clock constructors, and `arrivalTime` monotonicity/countable-range properties | Thm. 8; Fig. 3 (`clockFnc.jpg`); Def. 9 |
| `Papers.arxiv_2407_02175.InteractionRun` | Concrete `arrivalTime` evaluations, delayed-arrival example (`IS.tex:1300-1312`), Theorem 10 (all 4 parts + compact/unbounded infinite-range and delayed/empty-start counterexamples and adjusted formulations), and Subsection 3.4.1 pairwise & finite-tuple simultaneous vector interactions (with disjoint-agent counterexample and `AreAgentCompatible` repair) | Def. 9; `IS.tex:1300-1312`; Thm. 10; Subsec. 3.4.1 |
| `Papers.arxiv_2407_02175.EvolutionDefs` | `IsStartArrivalEvent`, `InteractionRunData`, `firstArrival`, `activePatientInteractions`, `InPatientNeighDomain`, `neighState`, `restrictedNeighState`, `EvolutionSystem` (Def. 11), and `InteractionSpace` (Def. 13) | Defs. 9, 11, 13 |
| `Papers.arxiv_2407_02175.EvolutionAndExamples` | `firstArrival` properties, counterexamples and adjusted formulations for the `IS.tex:1388-1393` clock-function remark, Remark 1(e) activation/goods equations, Sec. 2.8(f) non-patient constancy, Example 12(1)–(5) (deterministic stone, random-initial-condition stone, stochastic pedestrian with expectation computation, continuous persistence, feedback interaction), and Subsection 3.5.1 stochastic clock generation | Rem. 1(e); Sec. 2.8(f); Def. 11; Ex. 12(1)–(5); Subsec. 3.5.1 |
| `Papers.arxiv_2407_02175.ClassicalDynamical` | Unbounded-horizon obstruction for continuous ODE ongoing clocks; Subsection 4.1 continuous ODE embedding, FTC equivalence, and `derivWithin` injectivity; Remark 1(f) (Eq. (2.5)) and Subsection 4.2 discrete dynamical system embedding, stepwise equivalence, and `(V_F, x_0)` injectivity | Rem. 1(f) (Eq. (2.5)); Subsecs. 4.1–4.2 |
| `Papers.arxiv_2407_02175.ClassicalAutomataNetworks` | Subsection 4.3 synchronous & asynchronous cellular automata (floor-clock counterexample, ceiling-clock repair, general CA-to-IS embedding, injective recovery, bridge to `PaperLib.Dynamics.CellularAutomaton.Basic`'s `Dynamics.twoSidedCA`, Rule 90 witness); Subsection 4.6 time-varying undirected networked dynamical systems on `SimpleGraph`/`Sym2`, activation law, injective recovery of `(V_t, G_t)`, and concrete `Fin 3` witness | Subsecs. 4.3, 4.6 |

## Building

```bash
lake build
```
