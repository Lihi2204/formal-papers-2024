# A camel with a less strict diet (`arXiv:2404.02828v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michiel de Bondt, *"A camel with a less strict diet"*, covering the generalized $(B, 2)$-camel model, potential monotonicity, one-way and round-trip upper bounds (including jeep reductions), David Klarner's original camel-banana problem ($B = 1$, stomach $1$), and constructive lower bounds for $B = 1$, $B = 2$ (both counted and uncounted final stomach fuel), and the original problem.

## Source & Attribution

- **Title**: *A camel with a less strict diet*
- **Author(s)**: Michiel de Bondt
- **Copyright**: Copyright © 2024 Michiel de Bondt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.02828 (`arXiv:2404.02828v1`); arXiv math.HO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

All modules are formalized strictly inside `namespace Papers.arxiv_2404_02828` and depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Three statements in `arXiv:2404.02828v1` contain minor mathematical discrepancies under the paper's stated hypotheses (documented in detail with verified Lean counterexamples and sharp repairs in [Formalization Notes](#formalization-notes)):
- **Theorem 2.2** displays $p_1^{-1}(N/B) + B/2$ instead of $p_B^{-1}(N/B) + B/2$ (`theorem_2_2_misprint_counterexample`).
- **Lemma 3.1** prints $n \le N \le 3n$ instead of $n + 1 \le N \le 3n$ for the fractional step (`lemma_3_1_lower_range_counterexample`).
- **Theorem 3.3** states $p_1^{-1}(N) + 1/2$ attainability for all real $N \ge 1$, whereas $N = 13/2$ is unattainable (`theorem_3_3_fractional_counterexample`); the formalization proves exactness on the sharp domain $1 \le N \le 6 \lor N \in \mathbb{N}$ (`b1_round_trip_exact`).

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv_2404_02828.lean` | Umbrella module re-exporting all 16 leaf modules |
| `Papers/arxiv_2404_02828/Potential.lean` | Potential function $p_B$, inverse $p_B^{-1}$, convexity, linearity on cells |
| `Papers/arxiv_2404_02828/CamelModel.lean` | `CamelState`, `CamelStep`, `CamelTrace`, `OrigCamel*`, $P_B$, Lemma 1.1 |
| `Papers/arxiv_2404_02828/TraceBounds.lean` | Distance-in-interval bounds, `fuelRight`, 3-pass jeep inequalities |
| `Papers/arxiv_2404_02828/PrefixBounds.lean` | `truncateState`, `truncateTrace`, `countGe` crossing bounds |
| `Papers/arxiv_2404_02828/ReturnTraceTools.lean` | Return-trip level sums and domain-mapped banana accounting |
| `Papers/arxiv_2404_02828/ReturnCheckpoints.lean` | Maximal penetration splitting and return checkpoints near $c - B/2$ |
| `Papers/arxiv_2404_02828/UpperBounds.lean` | Theorems 2.1 and 2.2 plus `theorem_2_2_misprint_counterexample` |
| `Papers/arxiv_2404_02828/OrigAndJeepUpperBounds.lean` | Theorem 2.3 ($B = 2$ jeep bounds), Theorem 2.4, Corollary 2.5 |
| `Papers/arxiv_2404_02828/OrigLowerBounds.lean` | Lemma 3.7 and Theorem 3.8 (original camel-banana exact bounds) |
| `Papers/arxiv_2404_02828/LowerBoundsB1Core.lean` | Trace shifting, stock addition, and folding tools for $B = 1$ |
| `Papers/arxiv_2404_02828/LowerBoundsB1.lean` | Lemma 3.1 (+ counterexample), Theorem 3.2, Theorem 3.3 ($N \le 6 \lor N \in \mathbb{N}$) |
| `Papers/arxiv_2404_02828/LowerBoundsB1Errata.lean` | Theorem 3.3 fractional counterexample at $N = 13/2$ |
| `Papers/arxiv_2404_02828/LowerBoundsB2Core.lean` | Core $B = 2$ preparation, skipping-eat shift, and base round trips |
| `Papers/arxiv_2404_02828/LowerBoundsB2.lean` | Lemma 3.4 Part 2 (eliminating leftward banana transport, $N \le 2n + 2$) |
| `Papers/arxiv_2404_02828/LowerBoundsB2Theorems.lean` | Lemma 3.4 Parts 1 & 3 and Theorem 3.5 ($B = 2$ optimal round trips) |
| `Papers/arxiv_2404_02828/LowerBoundsB2Uncounted.lean` | Theorem 3.6 (uncounted final stomach fuel round-trip characterization) |

## Result Index

| Paper Item | Lean Declaration(s) | Module |
|---|---|---|
| $p_B$, $p_B^{-1}$ | `potential`, `invPotential` | `Potential.lean` |
| Operational model & $P_B$ | `CamelState`, `CamelTrace`, `statePotential` | `CamelModel.lean` |
| Lemma 1.1 | `statePotential_le_of_mile` | `CamelModel.lean` |
| Theorem 2.1 | `one_way_upper_bound` | `UpperBounds.lean` |
| Theorem 2.2 | `round_trip_upper_bound`, `theorem_2_2_misprint_counterexample` | `UpperBounds.lean` |
| Theorem 2.3 | `round_trip_b2_jeep_upper_bound_le6`, `round_trip_b2_jeep_upper_bound_ge6` | `OrigAndJeepUpperBounds.lean` |
| Theorem 2.4 | `orig_one_way_upper_bound` | `OrigAndJeepUpperBounds.lean` |
| Corollary 2.5 | `orig_one_way_upper_bound_pow_two` | `OrigAndJeepUpperBounds.lean` |
| Lemma 3.1 | `b1_step_reach`, `b1_step_deliver_round_trip`, `b1_frac_step_reach`, `lemma_3_1_lower_range_counterexample` | `LowerBoundsB1.lean` |
| Theorem 3.2 | `b1_one_way_lower_bound`, `b1_one_way_exact` | `LowerBoundsB1.lean` |
| Theorem 3.3 | `b1_round_trip_lower_bound`, `b1_round_trip_exact_nat`, `b1_round_trip_exact` | `LowerBoundsB1.lean` |
| Theorem 3.3 counterexample | `theorem_3_3_fractional_counterexample` | `LowerBoundsB1Errata.lean` |
| Lemma 3.4 | `b2_step_round_trip`, `b2_frac_step_round_trip_le`, `b2_frac_step_round_trip_ge` | `LowerBoundsB2.lean`, `LowerBoundsB2Theorems.lean` |
| Theorem 3.5 | `round_trip_b2_upper_bound`, `round_trip_b2_lower_bound`, `round_trip_b2_exact_le4`, `round_trip_b2_exact_pow_two`, `round_trip_b2_not_attained_4_to_8`, `round_trip_b2_exact_4_to_6`, `round_trip_b2_exact_6_to_8` | `LowerBoundsB2Theorems.lean` |
| Theorem 3.6 | `round_trip_b2_uncounted_upper_bound`, `round_trip_b2_uncounted_attained` | `LowerBoundsB2Uncounted.lean` |
| Lemma 3.7 | `orig_two_banana_reduction`, `orig_three_banana_reduction`, `orig_half_mile_reduction` | `OrigLowerBounds.lean` |
| Theorem 3.8 | `orig_one_way_lower_bound_pow_two`, `orig_one_way_exact_pow_two` | `OrigLowerBounds.lean` |

## Formalization Notes

Mathematical issues identified while formalizing Michiel de Bondt, *"A camel with a less strict diet"*, `arXiv:2404.02828v1` (`main.tex`).

### 1. Theorem 2.2 (, Section 2, lines 128–134, line 131; proof line 188)

- **Printed statement**:
  *"In the round trip variant, the camel cannot penetrate farther than $p_1^{-1}(N/B) + B/2$ miles into the desert if $N \ge B$."* (Similarly, line 188 writes *"The last time $P_1$ is computed..."*.)
- **Mathematical discrepancy**:
  For $B \ge 2$, the bound $p_1^{-1}(N/B) + B/2$ is a typographical misprint for $p_B^{-1}(N/B) + B/2$.
- **Machine-verified counterexample**:
  `Papers.arxiv_2404_02828.theorem_2_2_misprint_counterexample` (`Papers/arxiv_2404_02828/UpperBounds.lean`) constructs a valid round trip for $B = 2$ and $N = 4$ reaching distance $c = 2$, whereas the printed formula gives $p_1^{-1}(4/2) + 2/2 = 3/2 < 2$.
- **Repaired theorem**:
  `Papers.arxiv_2404_02828.round_trip_upper_bound` (`Papers/arxiv_2404_02828/UpperBounds.lean`) proves the intended upper bound $p_B^{-1}(N/B) + B/2$ for all $B \ge 1$ and $N \ge B$.

### 2. Lemma 3.1 (Section 3, lines 305–309, line 308)

- **Printed statement**:
  *"Let $N \in \mathbb{R}$ such that $n \le N \le 3n$. With $N$ bananas, the camel can penetrate (at least) $(N - n - 1)/(2n - 1)$ miles farther than with $n + 1$ bananas."*
- **Mathematical discrepancy**:
  When $n \le N < n + 1$, the increment $(N - n - 1)/(2n - 1)$ is negative, and the proof's construction (lines 314–316) requires consuming $N - n \ge 1$ bananas at the desert border so that the camel reaches $x = (N - n - 1)/(2n - 1) \ge 0$ carrying $n$ bananas.
- **Machine-verified counterexample**:
  `Papers.arxiv_2404_02828.lemma_3_1_lower_range_counterexample` (`Papers/arxiv_2404_02828/LowerBoundsB1.lean`) takes $n = 2$ and $N = 2$ (which satisfies $n \le N \le 3n$): with $n + 1 = 3$ bananas the camel reaches $3$ miles, so the printed formula claims $3 + (2 - 2 - 1)/(2 \cdot 2 - 1) = 8/3$ miles with $2$ bananas, whereas Theorem 2.1 implies that at $B = 1, N = 2$ the maximum reach is at most $p_1^{-1}(1) + 2 = 2 < 8/3$ miles.
- **Repaired theorem**:
  `Papers.arxiv_2404_02828.b1_frac_step_reach` (`Papers/arxiv_2404_02828/LowerBoundsB1.lean`) proves the fractional stepping bound under the sharpened hypothesis $n + 1 \le N \le 3n$.

### 3. Theorem 3.3 (Section 3, lines 347–353)

- **Printed statement**:
  *"In the round trip variant of the case $B = 1$, the camel can penetrate exactly $p_1^{-1}(N) + \frac{1}{2}$ miles into the desert if $N \ge 1$."*
- **Mathematical discrepancy**:
  For fractional supplies $N > 6$, the bound $p_1^{-1}(N) + \frac{1}{2}$ is not always attainable because whole bananas transported between integer checkpoints cannot absorb arbitrary fractional initial stomach fuel $N - \lfloor N \rfloor \in (0, 1)$.
- **Machine-verified counterexample**:
  `Papers.arxiv_2404_02828.theorem_3_3_fractional_counterexample` (`Papers/arxiv_2404_02828/LowerBoundsB1Errata.lean`) proves $\neg\,\mathrm{CanRoundTrip}\,1\,(13/2)\,(p_1^{-1}(13/2) + 1/2)$: at $N = 13/2$, the upper bound evaluates to $25/12$ miles, which cannot be achieved by any valid $B = 1$ round trip.
- **Repaired theorems**:
  `Papers.arxiv_2404_02828.b1_round_trip_lower_bound`, `Papers.arxiv_2404_02828.b1_round_trip_exact_nat`, and `Papers.arxiv_2404_02828.b1_round_trip_exact` (`Papers/arxiv_2404_02828/LowerBoundsB1.lean`) prove exact attainability of $p_1^{-1}(N) + \frac{1}{2}$ for all real $1 \le N \le 6$ and for all integers $N \in \mathbb{N}$ with $N \ge 1$.
