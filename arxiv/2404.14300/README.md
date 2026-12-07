# Linear Search for an Escaping Target with Unknown Speed (`arXiv:2404.14300`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) of all definitions, algorithms, lemmas, and theorems in J. Coleman, D. Ivanov, E. Kranakis, D. Krizanc, and O. Morales-Ponce, *Linear Search for an Escaping Target with Unknown Speed* (`arXiv:2404.14300`).

## Source & Attribution

- **Title**: *Linear Search for an Escaping Target with Unknown Speed*
- **Author(s)**: Jared Coleman, Dmitry Ivanov, Evangelos Kranakis, Danny Krizanc, Oscar Morales-Ponce
- **Copyright**: Copyright © 2024 Jared Coleman, Dmitry Ivanov, Evangelos Kranakis, Danny Krizanc, Oscar Morales-Ponce (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.14300 (`arXiv:2404.14300v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

A unit-speed mobile robot starts at the origin `0` of the real line and searches for an oblivious mobile target that starts at distance `d ≥ 1` on an unknown side `σ ∈ {0, 1}` and moves away from the origin at an unknown constant speed `0 ≤ v < 1` (evasiveness `u = 1 / (1 - v) ≥ 1`). The offline optimum capture time is `T_opt(u, d) = u * d`, and the competitive ratio of a strategy `A` is `CR_A(u, d) = max(CR^0_A(u, d), CR^1_A(u, d))`.

All results of `arXiv:2404.14300` are proved unconditionally under standard Lean axioms inside `namespace Papers.arxiv_2404_14300`:

- **Known starting distance `d > 0`, unknown speed `v` (Section 2)**:
  - **Zigzag dominance** (`main.tex:241`): proved from first principles that every successful unit-speed strategy is dominated in competitive ratio by a zigzag strategy.
  - **Lower bound (Theorem 1)**: no successful strategy `A` satisfies `CR_A(u, d) ∈ O(u^{4 - ε})` for any `ε > 0`.
  - **Upper bound (Algorithm 1 & Theorem 2)**: the zigzag strategy with evasiveness sequence `u_i = 2^{3 · 2^i √(i + 1) - 1}` satisfies `CR(u, d) = 9` for `1 ≤ u ≤ 4` and `CR(u, d) ≤ 56.18 · u^{4 - (log_2 log_2 u)^{-2}}` for `u > 4`.
- **Unknown starting distance `d ≥ 1` and unknown speed `v` (Section 3)**:
  - **Worst-case reduction (Lemma 11)**: `T^σ_A(u, d) ≤ T^σ_A(u * d, 1)` and `CR_A(u, d) ≤ CR_A(u * d, 1)` for every strategy catching `(u * d, 1)`.
  - **Upper bound (Algorithm 2 & Theorem 3)**: running Algorithm 1 with `d = 1` is successful for all `u ≥ 1, d ≥ 1` and achieves `CR(u, d) ≤ 1 + 8 / d` for `u * d ≤ 4` and `CR(u, d) ≤ 1 + (1 / d) * (56.18 · (u * d)^{4 - (log_2 log_2 (u * d))^{-2}} - 1)` for `u * d > 4`.
  - **Lower bound corollary (`main.tex:883`)**: no successful unknown-distance strategy satisfies `CR_A(u, d) ∈ O(u^{4 - ε})` for any `d ≥ 1` and `ε > 0`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2404_14300.lean` | Public umbrella re-exporting all submodules |
| `Papers/arxiv_2404_14300/Defs.lean` | Definitions 1–2, target trajectories, capture time, competitive ratio, Lemma 2, Lemma 5 |
| `Papers/arxiv_2404_14300/LowerBound.lean` | Lemmas 1, 3, 4, unconditional zigzag dominance (`main.tex:241`), Theorem 1 |
| `Papers/arxiv_2404_14300/FiniteDiff.lean` | Backward differences, Lemma 8, iterated `√x` derivatives, Lemmas 9–10 |
| `Papers/arxiv_2404_14300/UpperBound.lean` | Lemmas 6–7, Algorithm 1, summation-by-parts & numerical analysis, Theorem 2 |
| `Papers/arxiv_2404_14300/UnknownDistance.lean` | Lemma 11, Algorithm 2, Theorem 3, unknown-distance lower bound, non-vacuity witness |

## Paper-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2404_14300`.

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Definition 1 (`def:strat`, L180–184) & §1.1 | `Strategy`, `Strategy.Catches`, `Strategy.IsSuccessfulForDist`, `Strategy.IsSuccessful`, `targetSpeed`, `evasiveness`, `targetPos`, `catchTime`, `optTime`, `competitiveRatioSide`, `competitiveRatio` | `Defs.lean` |
| Definition 2 (`def:zigzag`, L237–239) | `ZigzagStrategy`, `ZigzagStrategy.roundDist`, `ZigzagStrategy.cumDist`, `ZigzagStrategy.toStrategy`, `ZigzagStrategy.catchRound` | `Defs.lean` |
| Zigzag dominance (L241) | `exists_zigzag_le_competitiveRatio` | `LowerBound.lean` |
| Theorem 1 (`thm:no_speed:lower`, L243–410) | `not_isBigO_competitiveRatio_zigzag`, `not_isBigO_competitiveRatio` | `LowerBound.lean` |
| Lemma 1 (`lem:no_speed:lower:cru`, L257–281) | `ZigzagStrategy.competitiveRatio_ge_of_mem_Ioc` | `LowerBound.lean` |
| Lemma 2 (`lem:si_recurrence`, L284–303) | `ZigzagStrategy.cumDist_succ` | `Defs.lean` |
| Lemma 3 (`lem:no_speed:lower:li_uprod`, L306–321) | `ZigzagStrategy.d_mul_prod_evas_le_cumDist` | `LowerBound.lean` |
| Lemma 4 (`lem:no_speed:lower:k_condition`, L365–401) | `not_eventually_sum_le_mul` | `LowerBound.lean` |
| Algorithm 1 (`alg:no_speed:upper:sqrt_for_upbound`, L418–432) | `alg1Evas`, `alg1Zigzag`, `alg1Strategy` | `UpperBound.lean` |
| Theorem 2 (`thm:nospeed_upbound`, L434–440, L656–826) | `alg1_competitiveRatio_eq_nine`, `alg1_competitiveRatio_le`, `theorem_nospeed_upbound` | `UpperBound.lean` |
| Lemma 5 (`lem:no_speed:lower:cru_value`, L448–465) | `ZigzagStrategy.competitiveRatioSide_eq`, `ZigzagStrategy.competitiveRatioSide_eq_at` | `Defs.lean` |
| Lemma 6 (`lem:no_speed:upper:only_key_pts`, L468–502) | `ZigzagStrategy.competitiveRatio_le_of_key_pts` | `UpperBound.lean` |
| Lemma 7 (`lem:sum_leq_prod`, L505–531) | `ZigzagStrategy.cumDist_le_pow_mul_prod` | `UpperBound.lean` |
| Backward differences (L535–552) | `backDiff`, `backDiff_add`, `deriv_backDiff_one`, `iteratedDeriv_backDiff_eq_of_pos` | `FiniteDiff.lean` |
| Lemma 8 (`lem:sum_decomp`, L554–575) | `sum_mul_backDiff_eq` | `FiniteDiff.lean` |
| Lemma 9 (`lem:no_speed:upper:diff_deriv_positivity`, L577–597) | `sqrt_backDiff_iteratedDeriv_nonneg`, `sqrt_iteratedDeriv_backDiff_nonneg` | `FiniteDiff.lean` |
| Lemma 10 (`lem:no_speed:upper:diff_bounds`, L599–641) | `sqrt_backDiff_bounds` | `FiniteDiff.lean` |
| Lemma 11 (`lem:d1_worstcase`, L834–849) | `catchTime_le_mul_one`, `competitiveRatio_le_mul_one`, `Strategy.IsSuccessful.le_mul_one` | `UnknownDistance.lean` |
| Algorithm 2 (`alg:no_knowledge`, L852–857) | `alg2Strategy`, `alg2Strategy_isSuccessful` | `UnknownDistance.lean` |
| Theorem 3 (`thm:noknow_upbound_cr2param`, L859–881) | `alg2_competitiveRatio_le_early`, `alg2_competitiveRatio_le_late`, `theorem_noknow_upbound` | `UnknownDistance.lean` |
| Unknown-distance lower bound (L224, L883) | `not_isBigO_competitiveRatio_unknown_dist` | `UnknownDistance.lean` |

## Formalization Notes

- **Strategy carrier**: A search strategy (Definition 1) is modeled directly as a `1`-Lipschitz map `ℝ≥0 → ℝ` with `A 0 = 0` (`Strategy`), using Mathlib's `LipschitzWith 1`. This captures continuity and the unit speed limit with no out-of-domain values for `t < 0`.
- **Indexing of cumulative distances**: To avoid negative-integer indexing, `ZigzagStrategy.cumDist k` represents `s_{k-1} = ∑_{n=0}^{k-1} x_n` (so `cumDist 0 = s_{-1} = 0` and `cumDist (i + 1) = s_i`).
- **Unconditional zigzag dominance**: On `main.tex:241`, the paper cites Alpern and Gal (2003) to restrict Theorem 1's proof to zigzag strategies. Here we prove `exists_zigzag_le_competitiveRatio` directly under standard Lean axioms by extracting record-breaking side-switching epochs from any successful general strategy, so Theorem 1 (`not_isBigO_competitiveRatio`) holds unconditionally for every successful strategy in Definition 1.
- **Section 2 starting distance**: While Section 1.1 states the standing assumption `d ≥ 1` (needed in Section 3 for Lemma 11 and Theorem 3), all Section 2 results hold for arbitrary `d > 0` and are formalized at that natural generality.
- **Capture-time guard in Lemma 11**: Because Lean's `sInf ∅ = 0` in `ℝ`, Lemma 11 explicitly carries the capture hypothesis `A.Catches σ (u * d) 1` (discharged automatically for any `A.IsSuccessful` strategy) rather than allowing vacuous comparison against an uncaught target.
