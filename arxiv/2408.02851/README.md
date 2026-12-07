# Wythoff's Nim with Finite Alterations (`arXiv:2408.02851`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Mirabel Hu, Daniel Sleator, and William Tsin, *"Wythoff's Nim with Finite Alterations"* (`arXiv:2408.02851v2`, publication date 2024-08-05).

## Formalization Notes

None.

All formalizable theorem, lemma, and corollary statements in the compiled LaTeX source of Mirabel Hu, Daniel Sleator, and William Tsin, *"Wythoff's Nim with Finite Alterations"* (`arXiv:2408.02851`, publication date 2024-08-05), hold as formalized. The following routine standing conventions and minor informal-proof typos were handled transparently during formalization:

- **Non-empty box convention (`offset.tex`):** `asymptoticallyEqual_box_offset` explicitly assumes `0 < a` and `0 < b` so that $\mathrm{Box}(a, b)$ is a non-empty box of width $a$ and height $b$ (for empty boxes `a = 0` or `b = 0`, `box a b = natural`, whose unique asymptotic offset is `(0, 0)`).
- **Informal proof-text clarifications:**
  - `properties.tex` (lines 76–79, Observation 2 in `\label{lemma:saturation}`): the informal proof attributes two adjacent unused rows in `[ℓ_t, u_t]` to a single Case 2 step, whereas Case 2 alone leaves row `u_{t-1} + 1` unused and covers `u_{t-1} + 2`; the formalized proof obtains the two adjacent unused rows from a Case 1 step (which cannot repeat) followed immediately by Case 2.
  - `bitstrings.tex` (lines 77, 85, 134, 197, 199): minor indexing/sign slips in the informal proof prose (`k - l - 1` / `k - l` suffix length choices, `(x - l) - (y + k)` expanded as `x - y - (y - k)`, and `x + y - 1` vs. 1-based defect index `x + y + 1` with "ones"/"zeros" swapped) are bypassed cleanly in `Bitstrings.lean`.
  - `conclusions.tex` (lines 51–53): minor extra right braces in set-builder notation have unambiguous intended Beatty sets `nimhoff02BeamSet`.

## Source & Attribution

- **Title:** Wythoff's Nim with Finite Alterations
- **Authors:** Mirabel Hu, Daniel Sleator, William Tsin
- **Copyright:** Copyright © 2024 Mirabel Hu, Daniel Sleator, and William Tsin (retained by the authors under the source license)
- **Source:** [https://arxiv.org/abs/2408.02851](https://arxiv.org/abs/2408.02851) (`arXiv:2408.02851`, publication date 2024-08-05)
- **Source Paper License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties:** The source work and this adaptation are provided as-is without warranties of any kind (see Section 5, *Disclaimer of Warranties and Limitation of Liability*, of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice:** This directory (`Papers/arxiv_2408_02851/` and `Papers/arxiv_2408_02851.lean`, including this `README.md`) is an AI-generated Lean 4 formalization adapted from the source preprint. Mathematical definitions, theorem statements, and proofs were translated and proved in Lean 4; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized coverage:** Every theorem, lemma, corollary, and concrete mathematical example across Sections 1–5 (`introduction.tex`, `basic-analysis.tex`, `properties.tex`, `bitstrings.tex`, `offset.tex`) and the mathematical definitions/theorems of Section 6 (`conclusions.tex`: `LinearNimhoff` games, natural Wythoff equivalence, and the two-beam Beatty characterization for rules `{(1, 0), (0, 2), (1, 1)}`) is formalized and verified.
- **Outside theorem scope:** Experimental remarks and computer plots in Section 6 (`conclusions.tex`, Figures 6–7 discussing numerical experiments on altered `{(1, 0), (0, 2), (1, 1)}` and `{(1, 0), (0, 1), (1, 1), (2, 1)}`) are non-theorem empirical observations in the source text and are not claimed as formal theorems.

## Module Overview

| Module | Source section(s) | Main contents |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2408_02851/Defs.lean) | §1–§3, §5 (`introduction.tex`, `basic-analysis.tex`, `properties.tex`, `offset.tex`) | `WythoffAlteration`, `IsWythoffMove`, recursive `isPPosition`, natural Beatty characterization (`pPositions_natural_eq_wythoffBeattySet`, `wythoffBeatty_step_cases`), misère `3 × 3` analysis, bounding box height `my + 2t`, natural-column uniqueness, `rowCovered`/`diagCovered`, `lowerDiag`/`upperDiag`, `IsSaturated`, `columnString`, and natural saturation. |
| [Bitstrings.lean](Papers/arxiv_2408_02851/Bitstrings.lean) | §3–§4 (`properties.tex`, `bitstrings.tex`) | `wythoffUpdate`, `wythoffSubst` ($w$), `IsBalanced`, balanced convergence (`exists_balanced_wythoffUpdate`), unit-area geometry (`IsBetween`, `areaBetween`, `areaBetween_example_ten`, `forwardmap`, `backwardmap`), area invariance, `IsDefect`, `DifferByDefects` (`diffdefect`), Fibonacci iterates (`fibmap`), convergence (`w-converge`, `corollary:convergence`), defect preservation, and mismatch-density convergence (`tendsto_mismatchCount_div`). |
| [Saturation.lean](Papers/arxiv_2408_02851/Saturation.lean) | §2–§3 (`basic-analysis.tex`, `properties.tex`) | Row-fill property (`row_fill_property`), Saturation Lemma (`exists_isSaturated_of_isNaturalCol`), String Update Lemma (`columnString_succ_eq_wythoffUpdate`, `columnString_add_eq_wythoffUpdate_iterate`), orbit formulas, and the `3 × 3` witness (`threeByThreeForcedZero_saturation_at_seven`). |
| [Asymptotic.lean](Papers/arxiv_2408_02851/Asymptotic.lean) | §5 (`offset.tex`) | `offsetSet`, `latticeBall`, `ballCount`, `AsymptoticallyEqual` (equivalence relation and symmetric-difference criteria), `HasSublinearBoundary`, natural Wythoff ball-count linear growth bounds, and translation-invariance uniqueness (`unique_offset_of_asymptoticallyEqual_wythoffIntSet`). |
| [Offset.lean](Papers/arxiv_2408_02851/Offset.lean) | §1, §5 (`introduction.tex`, `offset.tex`) | Step aperiodicity (`not_periodic_wythoffStep`), Unique Offset Theorem (`existsUnique_offset_asymptoticallyEqual`), General Offset Theorem (`asymptoticallyEqual_general_offset`), and Offset of a Box (`asymptoticallyEqual_box_offset`, `asymptoticallyEqual_box_eight_thirteen`). |
| [LinearNimhoff.lean](Papers/arxiv_2408_02851/LinearNimhoff.lean) | §6 (`conclusions.tex`) | `LinearNimhoff` game framework, Wythoff equivalence (`isLinearNimhoffPPosition_wythoff_eq`), Hölder conjugacy of `(1 + 1/√3, 1 + √3)`, and the two-beam Beatty characterization for `{(1, 0), (0, 2), (1, 1)}` (`linearNimhoffPPositions_nimhoff02_eq`). |
