# Tight MIP Formulations for Optimal Operation and Investment of Storage Including Reserves (`arXiv:2411.17484v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the polyhedral convex-hull theorems, multi-period
tightening results, and analytical examples from Maaike B. Elgersma, Germán Morales-España,
Karen I. Aardal, Niina Helistö, Juha Kiviluoma, and Mathijs M. de Weerdt, *Tight MIP Formulations
for Optimal Operation and Investment of Storage Including Reserves* (`arXiv:2411.17484v3`). All
formalized results are proved using only standard Lean axioms.

## Formalization Notes

All section, equation, theorem, and example references below correspond to the preprint
`arXiv:2411.17484v3` (2024; v3 submitted 2025-11-11, updated 2025-11-12).

### 1. Inequalities Eq. (6e) and Eq. (6f) in the `TIR-MIP` / `TIR-LP` Formulation (Section III-D, Theorem 3)

#### Source location
- Section III-D, `TIR-MIP` formulation Eq. (6) — specifically Eq. (6e) and Eq. (6f) — and
  Theorem 3.

#### Description of the discrepancies
In `TIR-MIP` / `TIR-LP` (Eq. (6)), the two extra capacity facets are printed as:
$$
  \eta^{\mathrm{C}} p^{\mathrm{C}}_t \Delta \le (1 - \theta)(\overline{E}_0 \delta_t + \overline{e})
  \qquad \text{(6e)},
$$
$$
  \frac{1}{\eta^{\mathrm{D}}} p^{\mathrm{D}}_t \Delta \le (1 - \theta)(\overline{E}_0 \delta_t + \overline{e})
  \qquad \text{(6f)}.
$$
When the initially installed storage capacity is positive ($\overline{E}_0 > 0$), two distinct
discrepancies arise relative to the true Balas–Fourier–Motzkin convex hull of `BIR-MIP` (Eq. (3)):

1. **Binary coefficient in Eq. (6f) ($\delta_t$ instead of $1 - \delta_t$)**:
   Equation (6f) multiplies $\overline{E}_0$ by $\delta_t$ instead of $1 - \delta_t$.
   During discharging ($\delta_t = 0$), with zero new energy-capacity investment ($\overline{e} = 0$)
   and positive existing energy capacity ($\overline{E}_0 > 0$), the printed right-hand side
   collapses to $0$, forcing $p^{\mathrm{D}}_t = 0$ and excluding valid discharging solutions of
   `BIR-MIP`. Consequently, `BIR-MIP` is not contained in the printed `TIR-LP` (nor in the printed
   `TIR-MIP`).
2. **Missing reserve terms $r^{\mathrm{C}-}_t$ and $r^{\mathrm{D}+}_t$ in Eq. (6e)–(6f)**:
   In the Balas disjunctive system for `BIR-MIP`, the charging energy bound constrains the sum
   $p^{\mathrm{C}}_t + r^{\mathrm{C}-}_t$ and the discharging energy bound constrains
   $p^{\mathrm{D}}_t + r^{\mathrm{D}+}_t$. Eliminating the lifted initial-state and
   energy-investment variables therefore produces the facets
   $$
     \eta^{\mathrm{C}} (p^{\mathrm{C}}_t + r^{\mathrm{C}-}_t) \Delta
       \le (1 - \theta)(\overline{E}_0 \delta_t + \overline{e}),
   $$
   $$
     \frac{1}{\eta^{\mathrm{D}}} (p^{\mathrm{D}}_t + r^{\mathrm{D}+}_t) \Delta
       \le (1 - \theta)(\overline{E}_0 (1 - \delta_t) + \overline{e}).
   $$
   Omitting $r^{\mathrm{C}-}_t$ and $r^{\mathrm{D}+}_t$ from Eq. (6e)–(6f) leaves the printed
   relaxation strictly larger than $\mathrm{conv}(\mathrm{BIR\text{-}MIP})$ even after replacing
   $\delta_t$ by $1 - \delta_t$ in Eq. (6f).

Notice that in the Greenfield setting $\overline{E}_0 = 0$ (which is the regime used in the paper's
Section IV-B transmission expansion planning case study, detailed in Appendix B), both inequalities
become redundant consequences of Eq. (6a) and Eq. (6b), so the printed and repaired formulations
coincide exactly (`tirPrintedLPSet_eq_tirLPSet_of_eup0_eq_zero`).

#### Compiling counterexamples (under all standing parameter assumptions)
In `Papers/arxiv_2411_17484/Investment.lean`, the parameter tuple `invCounterexampleParams` sets
$\overline{E}_0 = 2$, $E = 10$, $\overline{P^{\mathrm{C}}_0} = 1$, $C = 5$,
$\overline{P^{\mathrm{D}}_0} = 1$, $D = 5$, $\theta = \frac{1}{4}$, $\eta^{\mathrm{C}} = 1$,
$\eta^{\mathrm{D}} = 1$, $\Delta = 1$. It satisfies every standing parameter assumption from
Section III-A, including strict slack
$\overline{P^{\mathrm{C}}_0} + C = \overline{P^{\mathrm{D}}_0} + D = 6 < 9 = (\overline{E}_0 + E)(1 - \theta)$
(`invCounterexampleParams_isValid`):

- **Counterexample 1 (discharging `BIR-MIP` point excluded by printed Eq. (6f))**:
  The binary discharging point $p_1$ with $e_{t-1} = 2$, $e_t = 1$, $p^{\mathrm{D}}_t = 1$,
  $\overline{d} = 1$, $\delta_t = 0$, and all other variables equal to $0$ satisfies
  `p₁ ∈ birMIPSet invCounterexampleParams` (hence `p₁ ∈ convexHull ℝ (birMIPSet invCounterexampleParams)`),
  yet violates printed Eq. (6f) ($1 \not\le 0$), so `p₁ ∉ tirPrintedLPSet invCounterexampleParams`
  (`not_birMIPSet_subset_tirPrintedLPSet`, `convexHull_birMIPSet_ne_tirPrintedLPSet`).
- **Counterexample 2 (non-convex-hull point admitted when $r^{\mathrm{C}-}_t$ is omitted)**:
  The fractional point $p_2$ with $e_{t-1} = e_t = 1$, $r^{\mathrm{C}-}_t = 1$, $\overline{c} = 1$,
  $\delta_t = \frac{1}{2}$, and all other variables equal to $0$ satisfies every printed `TIR-LP`
  constraint as well as the $(1 - \delta_t)$-corrected version of Eq. (6f), yet violates
  $\eta^{\mathrm{C}}(p^{\mathrm{C}}_t + r^{\mathrm{C}-}_t)\Delta \le (1 - \theta)(\overline{E}_0 \delta_t + \overline{e})$
  ($1 \not\le \frac{3}{4}$), so `p₂ ∉ convexHull ℝ (birMIPSet invCounterexampleParams)`
  (`exists_mem_tirPrintedLPSet_notMem_convexHull_birMIPSet`).

#### Amended statement proved in Lean
Replacing Eq. (6e)–(6f) with the two amended inequalities above yields `tirMIPSet` and `tirLPSet` in
`Papers/arxiv_2411_17484/Investment.lean`, for which:
- `convexHull_birMIPSet_eq_tirLPSet` and `isTightFormulation_birMIPSet_tirLPSet` prove
  $\mathrm{conv}(\mathrm{BIR\text{-}MIP}) = \mathrm{TIR\text{-}LP}$ under all Section III-A
  parameter assumptions (`StorageInvestmentParams.IsValid`),
- `tirMIPSet_eq_birMIPSet` proves exact MIP equivalence, and
- `isTighterFormulation_tirLPSet_birLPSet` proves strict LP tightening whenever positive charge,
  discharge, and storage capacities are available.

### 2. Minor typographical notes (not affecting theorem statements)
- Section III-A writes $\phi$ in place of $\theta$ in the first investment capacity condition
  $\overline{P^{\mathrm{C}}_0} + C \le \frac{1}{\eta^{\mathrm{C}}\Delta}(\overline{E}_0 + E)(1 - \phi)$
  (and $0 \le \phi < 1$), whereas the Nomenclature, `BIR-MIP` (Eq. (3a)), `TIR-MIP` (Eq. (6a),
  Eq. (6e)–(6f)), and the second investment capacity inequality in Section III-A all use $\theta$
  for the same ratio.
- Section III-B prints the $\delta_t$-eliminated bound in prose as
  $\frac{p^{\mathrm{C}}_t}{\overline{P^{\mathrm{C}}}} + \frac{p^{\mathrm{C}}_t}{\overline{P^{\mathrm{C}}}} \le 1$
  instead of
  $\frac{p^{\mathrm{C}}_t}{\overline{P^{\mathrm{C}}}} + \frac{p^{\mathrm{D}}_t}{\overline{P^{\mathrm{D}}}} \le 1$;
  the exact projection identity is proved in `Papers.arxiv_2411_17484.exists_delta_bounds_iff`.
- Appendix A Eq. (8) prints $p^{\mathrm{D}2} \le \overline{P^{\mathrm{C}}} \delta^2$ instead of
  $\overline{P^{\mathrm{D}}} \delta^2$ (corrected in Eq. (9f)) and omits the factor $\Delta$ in
  the charging/discharging energy inequalities (restored in Eq. (9b) and Eq. (9d)).

## Source & Attribution

- **Title**: *Tight MIP Formulations for Optimal Operation and Investment of Storage Including Reserves*
- **Author(s)**: Maaike B. Elgersma, Germán Morales-España, Karen I. Aardal, Niina Helistö, Juha Kiviluoma, and Mathijs M. de Weerdt
- **Source**: [https://arxiv.org/abs/2411.17484](https://arxiv.org/abs/2411.17484) (`arXiv:2411.17484v3`, 2024; v3 submitted 2025-11-11, updated 2025-11-12)
- **Copyright**: Copyright © 2024–2025 Maaike B. Elgersma, Germán Morales-España, Karen I. Aardal, Niina Helistö, Juha Kiviluoma, and Mathijs M. de Weerdt (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2411_17484.lean` and `Papers/arxiv_2411_17484/*.lean`) and accompanying `README.md` constitute an AI-generated Lean 4 formalization adapted from the source preprint: informal definitions, polyhedral models, theorems, and analytical examples were translated into Lean 4 with machine-checked proofs, and statement discrepancies discovered during verification are recorded with counterexamples and repaired statements in `## Formalization Notes`. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: This formalization covers all formal mathematical results in the paper:
  - **Theorem 1** (Section III-B): exact single-period convex-hull characterization
    $\mathrm{conv}(\mathrm{BO\text{-}MIP}) = \mathrm{TO\text{-}LP}$, together with the Appendix A
    disjunctive decomposition and Fourier–Motzkin elimination proof (Eq. (7)–(10)), MIP
    equivalence, strict LP tightening (single-period and multi-period), Example 1 and Example 2
    cutoffs, binary-variable projection, and the strict two-period convex-hull gap from Section V.
  - **Theorem 2** (Section III-C): exact single-period convex-hull characterization
    $\mathrm{conv}(\mathrm{BOR\text{-}MIP}) = \mathrm{TOR\text{-}LP}$, MIP equivalence, strict
    LP tightening, multi-period tightening, and the Appendix C flexible-reserve model (`BOF-MIP`)
    with its two analytical reserve-flexibility and efficiency-mismatch examples.
  - **Theorem 3** (Section III-D, repaired): exact single-period convex-hull characterization
    $\mathrm{conv}(\mathrm{BIR\text{-}MIP}) = \mathrm{TIR\text{-}LP}$ for the repaired `TIR-LP`
    inequalities, exact agreement with the printed inequalities in the Greenfield case
    $\overline{E}_0 = 0$, MIP equivalence, strict LP tightening, multi-period tightening, and
    compiling counterexamples to the two printed discrepancies in Eq. (6e)–(6f) when
    $\overline{E}_0 > 0$ (see `## Formalization Notes`).
- **Explicitly out of scope**: Section IV presents empirical numerical case studies solved with
  Julia/JuMP and Gurobi (Tables 1–4) using external unit-commitment and transmission-expansion
  network data from Arroyo et al. (2020) that are not reproduced in the paper; those solver
  experiments are not formalized here.

## Module Structure

- Umbrella module: [`Papers/arxiv_2411_17484.lean`](Papers/arxiv_2411_17484/)
  (`Papers.arxiv_2411_17484`, all paper declarations in `namespace Papers.arxiv_2411_17484`).
- Reusable disjunctive-hull infrastructure used:
  `PaperLib.Optimization.IntegerProgramming.DisjunctiveHull` (one-variable Fourier–Motzkin
  interval elimination, binary disjunctive unions, Balas convex joins and perspective extended
  formulations, and tight/tighter LP formulation properties).

| Module | Source section | Key Lean declarations |
|:--- |:--- |:--- |
| [`Operation.lean`](Papers/arxiv_2411_17484/Operation.lean) | Sections II-A, III-A–B, V, Appendix A (Eq. (1), Eq. (4), Theorem 1, Examples 1–2, Eq. (7)–(10)) | `StorageOperationParams`, `boMIPSet`, `boLPSet`, `toMIPSet`, `toLPSet`, `boBalasLiftedSet_eq_toLPSet`, `convexHull_boMIPSet_eq_toLPSet`, `isTightFormulation_boMIPSet_toLPSet`, `isTighterFormulation_toLPSet_boLPSet`, `isTighterFormulation_toMultiLPSet_boMultiLPSet`, `example1_mem_boLPSet_and_notMem_toLPSet`, `example2_twoPeriod_cutoffs`, `convexHull_boMultiMIPSet_ssubset_toMultiLPSet_two` |
| [`Reserves.lean`](Papers/arxiv_2411_17484/Reserves.lean) | Sections II-B, III-C, Appendix C (Eq. (2), Eq. (5), Theorem 2, `BOF-MIP`) | `StorageReserveParams`, `borMIPSet`, `borLPSet`, `torMIPSet`, `torLPSet`, `convexHull_borMIPSet_eq_torLPSet`, `isTightFormulation_borMIPSet_torLPSet`, `isTighterFormulation_torLPSet_borLPSet`, `bofMIPSet`, `borMIP_discharging_reserve_bounds`, `bofMIP_admits_flexible_down_reserve`, `bofMIP_overestimates_down_reserve` |
| [`Investment.lean`](Papers/arxiv_2411_17484/Investment.lean) | Sections II-C, III-D (Eq. (3), Eq. (6), Theorem 3) | `StorageInvestmentParams`, `birMIPSet`, `birLPSet`, `tirMIPSet`, `tirLPSet`, `tirPrintedMIPSet`, `tirPrintedLPSet`, `convexHull_birMIPSet_eq_tirLPSet`, `isTightFormulation_birMIPSet_tirLPSet`, `isTighterFormulation_tirLPSet_birLPSet`, `tirPrintedLPSet_eq_tirLPSet_of_eup0_eq_zero`, `not_birMIPSet_subset_tirPrintedLPSet`, `exists_mem_tirPrintedLPSet_notMem_convexHull_birMIPSet` |

## Verification Commands

```bash
lake build --no-ansi -q PaperLib.Optimization.IntegerProgramming.DisjunctiveHull Papers.arxiv_2411_17484
lake exe runLinter --no-build PaperLib.Optimization.IntegerProgramming.DisjunctiveHull Papers.arxiv_2411_17484
lake exe module-system PaperLib Papers
lake exe axioms --module PaperLib.Optimization.IntegerProgramming.DisjunctiveHull
lake exe axioms --module Papers.arxiv_2411_17484
```
