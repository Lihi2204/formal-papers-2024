# Formalization of *The Graph Coloring Game on $4\times n$-Grids* (`arXiv:2412.17668v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Caroline Brosse, Nicolas Martins, Nicolas Nisse, and
Rudini Sampaio, *The Graph Coloring Game on $4\times n$-Grids* (`arXiv:2412.17668v1`), built on
canonical `SimpleGraph` carriers (`SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`,
`SimpleGraph.boxProd`) and the Bodlaender–Brams coloring game library in
`PaperLib/Combinatorics/ColoringGame/Basic.lean`. All results are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalized Results

All paper declarations live in `namespace Papers.arxiv_2412_17668` and are re-exported by
`Papers/arxiv_2412_17668.lean`:

| Paper Result (`arXiv:2412.17668v1`) | Lean Declaration | Module |
|---|---|---|
| Claim 1: $\chi_g(P_4 \square P_n) \le 5$ and $\chi_g(P_4 \square C_n) \le 5$ | `gameChromaticNumber_pathGraph_four_boxProd_pathGraph_le_five`, `gameChromaticNumber_pathGraph_four_boxProd_cycleGraph_le_five` | `Preliminaries.lean` |
| Claim 2: $\chi_g(P_4 \square P_n) \ge 4$ and $\chi_g(P_4 \square C_n) \ge 4$ for $n \ge 18$ | `four_le_gameChromaticNumber_pathGraph_four_boxProd_pathGraph`, `four_le_gameChromaticNumber_pathGraph_four_boxProd_cycleGraph` | `Preliminaries.lean` |
| Lemma 1: $\chi_g^{\mathcal{B}}(P_4 \square P_n) = \chi_g^{\mathcal{B}}(P_4 \square C_n) = 4$ for $n \ge 9$ | `bobStartGameChromaticNumber_pathGraph_four_boxProd_pathGraph`, `bobStartGameChromaticNumber_pathGraph_four_boxProd_cycleGraph` | `Preliminaries.lean` |
| Observation 1: border vertices in $\alpha, \beta, \gamma, \delta, \pi$ are safe or sound | `observation_border_safe_or_sound` | `Configurations.lean` |
| Property (3): no valid border is 2-colored on all 4 vertices | `not_two_colored_of_hasValidBorderConfig` | `Configurations.lean` |
| Theorem 1 (upper bound): $\chi_g(P_4 \square P_n) \le 4$ for all $n \ge 1$ (and $n = 0$) | `aliceWinsColoringGame_pathGraph_four_boxProd_pathGraph`, `gameChromaticNumber_pathGraph_four_boxProd_pathGraph_le_four` | `MainTheorem.lean` |
| Theorem 1 (exact value): $\chi_g(P_4 \square P_n) = 4$ for all $n \ge 18$ | `gameChromaticNumber_pathGraph_four_boxProd_pathGraph_eq_four` | `MainTheorem.lean` |

## Module Structure

- `PaperLib/Combinatorics/ColoringGame/Basic.lean`: paper-independent Bodlaender–Brams
  $k$-coloring game (`ColoringGameWin`, `AliceWinsColoringGame`, `AliceWinsColoringGameBobStart`),
  game chromatic numbers (`gameChromaticNumber`, `bobStartGameChromaticNumber`), blocked-vertex
  criterion, greedy upper bound $\chi_g(G) \le \Delta(G) + 1$, and invariant winning-strategy
  criterion (`aliceWinsColoringGame_of_invariant`).
- `Papers/arxiv_2412_17668/Preliminaries.lean`: Section 2 (Claim 1, Claim 2, Lemma 1).
- `Papers/arxiv_2412_17668/Configurations.lean`: Section 3 definitions of blocks, borders, safe/sound
  vertices, doctor maps, border configurations ($\alpha, \beta, \gamma, \delta, \pi$), special
  configurations ($\Delta, \Delta', \Delta'_2, \Lambda, \Lambda_2, \Lambda', \Lambda'_2$),
  Observation 1, Property (3), `ValidGridState`, and opening-move initialization.
- `Papers/arxiv_2412_17668/StateTransitions.lean`: shared grid geometry, border/special-configuration
  preservation, `.D` dissolution, and the Case 1/2/3 dispatch predicates (`HitsCase1`,
  `IsCase1DoctorTrigger`, `AliceRestores`).
- `Papers/arxiv_2412_17668/Case1Frame.lean`, `Case1Doctors.lean`, `Case1Delta.lean`,
  `Case1DeltaPrimeHelpers.lean`, `Case1DeltaPrime.lean`, `Case1Lambda.lean`,
  `Case1LambdaPrime.lean`, `Case1SafeBorders.lean`, `Case1Safe.lean`: complete Case 1 proof
  ($1\Delta$, $1\Delta'$, $1\Delta'_2$, $1\Lambda$, $1\Lambda'$, $1\text{-doc}$, $1\gamma\text{-doc}$,
  and $1\text{-safe}$ including $1\delta$, $1\pi$, $1\gamma$, $1\alpha\beta F$, $1\beta$,
  $1\alpha 1\text{--}3$).
- `Papers/arxiv_2412_17668/Case2Infra.lean`, `Case2Borders.lean`, `Case2Alpha.lean`,
  `Case2AlphaPrimeHelpers.lean`, `Case2AlphaPrime.lean`: complete Case 2 proof ($2\delta$,
  $2\alpha\beta\gamma F$, $2\beta 1\text{--}4$, $2\gamma 1\text{--}3$, $2\alpha 1\text{--}6$,
  $2\alpha' 0\text{--}6$, and `step_case2`).
- `Papers/arxiv_2412_17668/Case3Common.lean`, `Case3Engine.lean`, `Case3Delta.lean`,
  `Case3Free.lean`, `Case3GammaF.lean`, `Case3GammaBeta.lean`, `Case3Alpha.lean`,
  `Case3Dispatch.lean`: complete Case 3 proof ($3\text{-new}$, $3\pi$, $3\delta 1\text{--}5$,
  $3\alpha F 1\text{--}3$, $3\beta F 1\text{--}7$, $3\gamma F 1\text{--}8$, $3\gamma 1\text{--}3$,
  $3\beta 1\text{--}6$, $3\alpha 1\text{--}6$, and `step_case3`).
- `Papers/arxiv_2412_17668/MainTheorem.lean`: `step_case1`, `step_validGridState`, and Theorem 1.
- `Papers/arxiv_2412_17668.lean`: umbrella entry point re-exporting all modules.

## Source & Attribution

- **Title**: *The Graph Coloring Game on $4\times n$-Grids*
- **Author(s)**: Caroline Brosse, Nicolas Martins, Nicolas Nisse, Rudini Sampaio
- **Copyright**: Copyright © 2024 Caroline Brosse, Nicolas Martins, Nicolas Nisse, Rudini Sampaio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.17668 (`arXiv:2412.17668v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
