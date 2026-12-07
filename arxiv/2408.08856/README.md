# Variants of Conway Checkers and $k$-nacci Jumping (`arXiv:2408.08856`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Glenn Bruda, Joseph Cooper, Kareem Jaber, Raul Marquez, and Steven J. Miller,
*Variants of Conway Checkers and $k$-nacci Jumping* (`arXiv:2408.08856`).

All definitions, intermediate lemmas, propositions, corollaries, and theorems from the compiled
source `finaledited.tex` are proved completely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2408_08856`.

## Source & Attribution

- **Title**: *Variants of Conway Checkers and k-nacci Jumping*
- **Author(s)**: Glenn Bruda, Joseph Cooper, Kareem Jaber, Raul Marquez, Steven J. Miller
- **Copyright**: Copyright © 2025 Glenn Bruda, Joseph Cooper, Kareem Jaber, Raul Marquez, Steven J. Miller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.08856 (`arXiv:2408.08856v3`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- `Papers/arxiv_2408_08856.lean` — Umbrella module re-exporting the full formalization.
- `Papers/arxiv_2408_08856/Defs.lean` — Boardstates on $\mathbb{Z}^d$, taxicab distance
  (Definition 2.1), board energy (Definition 2.2), pagoda functions (Definition 2.3),
  the fundamental theorem of Conway checkers (Theorem 2.4), and maximum attainable row $n_M$
  (Definition 2.9).
- `Papers/arxiv_2408_08856/Knacci.lean` — $k$-nacci sequence $F_k(n)$ (Definition 2.5),
  characteristic polynomial and $k$-nacci constant $\phi_k \in (1, 2)$ (Lemma 2.6),
  $\phi_k \to 2$ (Remark 2), Binet asymptotics $F_k(n) \sim c\phi_k^n$ (Corollary 2.7), and the
  inhomogeneous recurrence $a_{n+k} = a_n + \cdots + a_{n+k-1} + 1$ (Lemma 2.8).
- `Papers/arxiv_2408_08856/Pagoda.lean` — Standard taxicab pagoda function
  $p(x) = \phi_k^{-d(x, T)}$, initial board energy formulas in $d$ dimensions, Conway's row-5
  impossibility proof (Section 3), Lemma 4.4 upper bound, Lemma 4.5 ($d$-dimensional row upper
  bound and $m = 1, k = 2$ strictness), and Theorem 4.11 single-square upper bound.
- `Papers/arxiv_2408_08856/OneDim.lean` — Localized finite-segment moves, $k$-nacci jumping
  (Lemma 4.1), the convolution identity $\sum_{j=1}^k S_{k-j}(n) F_k(k - j + i) = F_k(n + i + k - 1)$
  (Lemma 4.2), Section 4.2 ($k = 2$) and Theorem 4.3 one-dimensional lower bounds, and Lemma 4.4
  finite-segment lower bound.
- `Papers/arxiv_2408_08856/Projection.lean` — Combined one-dimensional results (Theorem 4.3,
  Lemma 4.4), axial-line lifting and iterated dimensional projection, $C(d)$ and $\mathcal{E}(m)$
  (Definitions 4.7–4.8), Lemma 4.9 ($\mathcal{E}(m) < 1$), and Theorem 4.11 single-square checker
  bounds.
- `Papers/arxiv_2408_08856/DensityAndEriksson.lean` — Asymptotic density $0$ of small fractional
  parts of $\log_{\phi_k}(A m)$, Lucas numbers Binet formula (Definition 4.10, using `Nat.lucas`),
  and the 2D 13-checker quadrant construction used for the $(1, 2, d)$ lower bound.
- `Papers/arxiv_2408_08856/MainTheorem.lean` — Theorem 4.6 (asymptotic density $0$ of exceptions,
  implying lower asymptotic density $0$), Eriksson–Lindström $(1, 2, d)$ exact row theorem
  $n_M = 3d - 2$ (including Conway's $n_M = 4$ in $\mathbb{Z}^2$), and Theorem 1.1
  (Equations (1.1) and (1.2)).

## Result Index

| Paper Item | Lean Declaration (`Papers.arxiv_2408_08856.*`) |
| --- | --- |
| Theorem 1.1 (Eq. (1.1), Eq. (1.2), almost-all) | `main_theorem_general`, `main_theorem_two`, `main_theorem` |
| Definition 2.1 | `taxicabDist` |
| Definition 2.2 (Energy) | `boardEnergy` |
| Definition 2.3 (Pagoda function) | `IsPagodaFunction` |
| Theorem 2.4 | `not_reachable_of_boardEnergy_gt`, `not_reachable_of_infinite_removed` |
| Definition 2.5 | `knacci`, `knacci_add` |
| Lemma 2.6 | `knacciCharPoly`, `knacciConstant`, `knacciCharPoly_root_properties` |
| Remark 2 | `tendsto_knacciConstant_atTop` |
| Corollary 2.7 | `exists_pos_tendsto_knacci_div_pow` |
| Lemma 2.8 | `knacciPlusOneSeq`, `eq_knacciPlusOneSeq_of_rec` |
| Definition 2.9 ($n_M$) | `RowAttainable`, `maxRowAttainable` |
| Section 3 (Conway's Solution) | `conway_not_rowAttainable_five`, `conway_maxRowAttainable` |
| Lemma 4.1 | `knacciJumpTarget`, `knacci_jumping` |
| Section 4.2 ($k = 2$, $d = 1$) | `maxRowAttainable_one_dim_two` |
| Lemma 4.2 | `sum_knacciJumpTarget_mul_knacci` |
| Theorem 4.3 | `maxRowAttainable_one_dim`, `maxRowAttainable_one_one_dim` |
| Lemma 4.4 | `row_one_max_checkers` |
| Lemma 4.5 ($d$-dim upper bound) | `maxRowAttainable_le_upperBound`, `maxRowAttainable_one_two_le` |
| Theorem 4.6 (Almost-all upper bound) | `hasAsymptoticDensity_zero_exceptions`, `lowerAsymptoticDensity_zero_exceptions`, `hasAsymptoticDensity_one_upperBound_attained` |
| Definition 4.7 | `projErrorSum`, `projErrorConst` |
| Definition 4.8 | `projLogError` |
| Lemma 4.9 ($\mathcal{E}(m) < 1$) | `projLogError_lt_one`, `maxRowAttainable_ge_lowerBound` |
| Definition 4.10 (Lucas numbers) | `Nat.lucas` (via `PaperLib.Data.Nat.Zeckendorf`), `lucas_binet`, `lucas_32_eq` |
| Theorem 4.11 (Max checkers on one square) | `exists_reachable_single_square_lower`, `checker_count_le_floor_pow`, `single_square_checker_bounds` |
| Eriksson–Lindström $(1, 2, d)$ theorem | `rowAttainable_one_two_lower`, `maxRowAttainable_one_two_eq` |
