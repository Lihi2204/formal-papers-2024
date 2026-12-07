# One-Way Communication Complexity of Partial XOR Functions (`lipics-icalp-2024-116`)

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ICALP.2024.116`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *One-Way Communication Complexity of Partial XOR Functions*
(LIPIcs ICALP 2024, `doi:10.4230/LIPIcs.ICALP.2024.116`), proving all 36 numbered
definitions, lemmas, theorems, corollaries, and remarks unconditionally under standard Lean
axioms, together with joint non-vacuity and sharpness witnesses.

## Source & Attribution

- **Title**: *One-Way Communication Complexity of Partial XOR Functions*
- **Author(s)**: Vladimir V. Podolskii, Dmitrii Sluch
- **Copyright**: Copyright © Vladimir V. Podolskii, Dmitrii Sluch (retained under CC BY 4.0).
- **Source**: `lipics-icalp-2024-116`; DOI: https://doi.org/10.4230/LIPIcs.ICALP.2024.116; LIPIcs ICALP 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/lipics_icalp_2024_116/Defs.lean` | Core definitions: `PartialBoolFun`, `Dom`, `undefCount`, `xorFun`, `OneWayProtocol`, `OneWayMessageProtocol`, `oneWayComplexity`, `TwoWayProtocol`, `twoWayComplexity`, `cslibTwoWayComplexity`, `NADTProtocol`, `nadtComplexity`, `ParityDT`, `pdtComplexity`, `IsGoodShift`, `goodShifts`, `totalInducedGraph`, `partialInducedGraph`, `closedNbhd`, `openNbhd`, `vertexBoundary`, `halesLT`, `halesInitSeg`, `IsCoveringCode`, `codeDirectSum`, `fk`, `Fk` |
| `Papers/lipics_icalp_2024_116/Framework.lean` | Basic complexity inequalities, induced-graph characterization of valid protocols, subspace characterization of `NADT^⊕`, and comparison with `Cslib.Communication.Protocol` (Lemmas 4, 14; Theorems 16, 17; Corollary 18; Remark 27) |
| `Papers/lipics_icalp_2024_116/Harper.lean` | Coordinate-compression proof of Harper's vertex-isoperimetric theorem on `{0, 1}^m` (Theorem 3) |
| `Papers/lipics_icalp_2024_116/Isoperimetry.lean` | Local LYM inequality and quotient-space vertex-isoperimetric lower bound in `{0, 1}^k` (Lemma 24) |
| `Papers/lipics_icalp_2024_116/Equality.lean` | Equality `D_cc^→(F) = NADT^⊕(f)` when `f` has few undefined inputs (Lemmas 20–23; Theorem 19) |
| `Papers/lipics_icalp_2024_116/Covering.lean` | Covering-code volume bounds, Hamming codes, direct sums, and binomial/entropy asymptotics (Theorems 6, 7; Lemmas 9–13) |
| `Papers/lipics_icalp_2024_116/Separations.lean` | Parity-tree complexity of `f_k`, covering-code one-way protocols, linear and `√(n log n)` vs `O(log n)` separations, and undefined-input asymptotics (Theorems 26, 28, 29; Corollaries 30, 31) |
| `Papers/lipics_icalp_2024_116/ExtremeCases.lean` | Extreme low-complexity equalities for `D_cc^→(F) = 1` and `D_cc^→(F) = 2` via Walsh–Hadamard analysis (Theorems 32, 33) |
| `Papers/lipics_icalp_2024_116/ExtremeSeparations.lean` | Extreme high-complexity equalities (`NADT^⊕(f) ∈ {n - 1, n}`, `n - 2`), the `D_cc^→(F_7) ≤ 7 < 8 = NADT^⊕(f_7)` separation via `R(RM(1, 5)) ≤ 12`, and joint non-vacuity witnesses (Theorems 34–36) |

## Upstream Libraries Used

- **`Cslib`**: `Cslib.Foundations.Data.BitString` (`BitString`, `BitString.dotProduct`), `Cslib.Communication.Protocol`.
- **`CslibFrontier`**: `CslibFrontier.Foundations.Data.BitString.Weight`, `CslibFrontier.Foundations.Data.BitString.Hamming`, `CslibFrontier.Foundations.Data.BitString.ZModSpace`, `CslibFrontier.Computability.Communication.Protocol`.
- **`PaperLib`**: `PaperLib.InformationTheory.Coding.CoveringRate`, `PaperLib.InformationTheory.Coding.EntropyTail`, `PaperLib.InformationTheory.Coding.SpherePacking` (and transitively `TauCeti` `Real.qaryEntropyBase`, `TauCeti.hammingBallVolume`).
- **`Mathlib`**: finite sets, linear algebra over `ZMod 2`, simple graphs, Hamming distance, real logarithms, and Stirling/binomial asymptotics.

## 1:1 Mapping of Source Results

All declarations below reside in `namespace Papers.lipics_icalp_2024_116`.

| Paper item | Lean declaration(s) | File |
| :--- | :--- | :--- |
| Definition 1 (Neighborhood & boundary) | `closedNbhd`, `openNbhd`, `vertexBoundary` | `Defs.lean` |
| Definition 2 (Hales order) | `halesLT`, `halesLE`, `halesRank`, `halesInitSeg` | `Defs.lean` |
| Theorem 3 (Harper's theorem) | `harper_closedNbhd`, `harper_vertexBoundary` | `Harper.lean` |
| Lemma 4 (`D_cc^→(F) ≤ NADT^⊕(f)`) | `oneWayComplexity_le_nadtComplexity` | `Framework.lean` |
| Definition 5 (Covering code) | `IsCoveringCode` | `Defs.lean` |
| Theorem 6 (Covering-code bounds) | `theorem6_covering_lower`, `theorem6_covering_upper` | `Covering.lean` |
| Theorem 7 (Hamming code partition & covering) | `theorem7_hamming_partition`, `theorem7_hamming_covering` | `Covering.lean` |
| Definition 8 (Direct sum of codes) | `codeDirectSum` | `Defs.lean` |
| Lemma 9 (Direct sum parameters) | `lemma9_directSum_covering` | `Covering.lean` |
| Lemma 10 (Hamming ball volume bounds) | `lemma10_hammingBallVol_bounds` | `Covering.lean` |
| Lemma 11 (Binomial & ball volume asymptotics) | `lemma11_choose_bigO`, `lemma11_hammingBallVol_bigO` | `Covering.lean` |
| Lemma 12 (Near-half ball volume asymptotics) | `lemma12_hammingBallVol_lower`, `lemma12_hammingBallVol_upper` | `Covering.lean` |
| Lemma 13 (Binary entropy perturbation) | `lemma13_binEntropy_perturbation` | `Covering.lean` |
| Lemma 14 (Good shifts preserve `f`) | `eq_of_isGoodShift` | `Framework.lean` |
| Definition 15 (Induced graphs) | `totalInducedGraph`, `partialInducedGraph` | `Defs.lean` |
| Theorem 16 (Protocol existence via components) | `exists_bob_iff_const_on_components` | `Framework.lean` |
| Theorem 17 (`NADT^⊕` subspace characterization) | `exists_nadtProtocol_iff_exists_subspace` | `Framework.lean` |
| Corollary 18 (`NADT^⊕` from connected cosets) | `nadtComplexity_le_of_connected_cosets` | `Framework.lean` |
| Theorem 19 (`D_cc^→ = NADT^⊕` for few undefined inputs) | `theorem19_nadt_eq_oneWay` | `Equality.lean` |
| Lemma 20 (Coset partition gives `NADT^⊕ ≤ t`) | `lemma20_nadt_le_of_coset_partition` | `Equality.lean` |
| Lemma 21 (Good shifts span dimension `> n - t`) | `lemma21_goodShifts_rank_gt` | `Equality.lean` |
| Lemma 22 (Hypercube embedding in components) | `lemma22_totalInducedGraph_components`, `lemma22_hypercube_embedding` | `Equality.lean` |
| Lemma 23 (Minimum degree of `totalInducedGraph`) | `lemma23_degree_lower` | `Equality.lean` |
| Lemma 24 (Hypercube vertex-boundary lower bound) | `lemma24_boundary_lower` | `Isoperimetry.lean` |
| Definition 25 (Separation family `f_k`, `F_k`) | `fk`, `Fk`, `undefCount_fk` | `Defs.lean`, `Separations.lean` |
| Theorem 26 (`NADT^⊕(f_k) = DT^⊕(f_k) = k + 1`) | `theorem26_fk_complexity` | `Separations.lean` |
| Remark 27 (`D_cc(F) ≤ D_cc^→(F)`) | `twoWayComplexity_le_oneWayComplexity`, `cslibTwoWayComplexity_le_oneWayComplexity_add_one` | `Framework.lean` |
| Theorem 28 (Covering code to one-way protocol) | `theorem28_covering_messageProtocol`, `theorem28_covering_oneWay` | `Separations.lean` |
| Theorem 29 (One-way upper bound for `F_k`) | `theorem29_fk_message_upper`, `theorem29_fk_oneWay_upper` | `Separations.lean` |
| Corollary 30 (Linear separation & undefined counts) | `corollary30_linear_gap`, `corollary30_undef_lt_half`, `corollary30_undef_half`, `corollary30_undef_gt_half` | `Separations.lean` |
| Corollary 31 (`√(n log n)` vs `O(log n)` separation) | `corollary31_sqrt_log_gap`, `corollary31_undef_asymptotics` | `Separations.lean` |
| Theorem 32 (`D_cc^→(F) = 1 ⇒ NADT^⊕(f) = 1`) | `theorem32_oneWay_eq_one` | `ExtremeCases.lean` |
| Theorem 33 (`D_cc^→(F) = 2` with `< 2^(n-3)` undefined) | `theorem33_oneWay_eq_two` | `ExtremeCases.lean` |
| Theorem 34 (`NADT^⊕(f) ≥ n - 1 ⇒ D_cc^→(F) = NADT^⊕(f)`) | `theorem34_nadt_ge_pred` | `ExtremeSeparations.lean` |
| Theorem 35 (`D_cc^→(F_{n-3}) ≤ n - Θ(log n)`) | `theorem35_nadt_n_sub_2` | `ExtremeSeparations.lean` |
| Theorem 36 (`D_cc^→(F_7) ≤ 7 < 8 = NADT^⊕(f_7)`) | `rm15_covering_code`, `theorem36_oneWay_le_seven` | `ExtremeSeparations.lean` |

### Joint Non-Vacuity Witnesses

`ExtremeSeparations.lean` also proves joint non-vacuity on concrete intended-domain partial
Boolean functions:
- `theorem19_nonvacuous` (`n = 3, t = 1`, `undefCount = 0 < C(3, 0)`)
- `theorem32_nonvacuous` (`n = 3`, `D_cc^→ = 1`, `NADT^⊕ = 1`)
- `theorem33_nonvacuous` (`n = 4`, `f x = some (x 0 && x 1)`, `D_cc^→ = 2`, `undefCount = 0 < 2^(4 - 3)`, `NADT^⊕ = 2`)
- `theorem34_nonvacuous` (`n = 4`, `fk 4 3`, `NADT^⊕ = 4 ≥ 3`, `D_cc^→ = 4`)

## Formalization Notes

The formalization follows the mathematical statements and proofs of `lipics-icalp-2024-116`
while recording six minor boundary and convention points, each backed by a compiling witness
theorem:

1. **Closed vs. open neighborhood in Harper's theorem (Definition 1 & Theorem 3)**: The
   hypercube isoperimetric inequality requires the closed neighborhood `N[A] = A ∪ N(A)` (as
   in the standard Bollobás–Leader / Harper formulation); replacing `N[A]` by the open
   neighborhood fails at `m = 3, |A| = 4` (the even-weight vertices of `Q_3`, where
   `|openNbhd A| = 4 < 7 = |openNbhd I_4^3|`), witnessed by
   `Papers.lipics_icalp_2024_116.openNbhd_harper_counterexample` (`Harper.lean`). Both
   `harper_closedNbhd` and `harper_vertexBoundary` are proved for the closed neighborhood and
   vertex boundary `∂A = N[A] \ A`.
2. **Dimension condition `m ≤ k` in Lemma 24**: Lemma 24 compares a subset `A ⊆ {0, 1}^k`
   against Hamming ball volumes in dimension `m`. The statement requires `m ≤ k` (used with
   `m = n - t + 1 ≤ k` in the proof of Theorem 19). Without `m ≤ k`, the inequality fails at
   `k = 4, m = 5` (where `|Γ' A| = 4 < 5`), witnessed by
   `Papers.lipics_icalp_2024_116.lemma24_needs_m_le_k_counterexample` (`Isoperimetry.lean`).
3. **Parameter range `k < n` in Theorem 26**: For `k ≥ n`, the function `fk n k` is total
   (returning `true` at Hamming weight `n` and `false` at all weights `< n`), so
   `NADT^⊕(fk n k) = n ≠ k + 1` (for example, `NADT^⊕(fk 2 2) = 2` at `n = 2, k = 2`). This
   boundary case is witnessed by
   `Papers.lipics_icalp_2024_116.fk_theorem26_needs_k_lt_n` (`Separations.lean`), and
   `theorem26_fk_complexity` explicitly carries `hk : k < n`.
4. **Two-way communication convention in Remark 27**: In `TwoWayProtocol` (following standard
   communication complexity where a leaf outputs the answer directly without an extra bit),
   `twoWayComplexity_le_oneWayComplexity` gives `D_cc(F) ≤ D_cc^→(F)`. Under the
   `Cslib.Communication.Protocol` convention (where the final output is transmitted as a
   1-bit message), `cslibTwoWayComplexity_le_oneWayComplexity_add_one` gives
   `D_cc^cslib(F) ≤ D_cc^→(F) + 1`, and the `+ 1` is tight even for the 1-bit coordinate
   projection, witnessed by
   `Papers.lipics_icalp_2024_116.coord0_oneWay_eq_one_cslibTwoWay_eq_two` (`Framework.lean`).
5. **Exact message count vs. integer bit rounding in Theorem 29**: Theorem 6 constructs a
   covering code of size `K ≤ ⌈(n ln 2) · 2^n / V(n, R)⌉`, which yields a one-way protocol
   with `K` messages (`theorem29_fk_message_upper`) and `⌈log₂ K⌉` bits
   (`theorem29_fk_oneWay_upper`, matching `n - log₂ V(n, R) + log₂ n + O(1)`). The rounding
   gap between `⌈log₂ K⌉` and the real logarithm is illustrated by
   `Papers.lipics_icalp_2024_116.theorem29_rounding_gap_witness` (`Separations.lean`).
6. **Range `n ≥ 3` in Theorem 35**: For `F_{n - 3}` to satisfy `NADT^⊕(f_{n - 3}) = n - 2`,
   we need `n ≥ 3` (since `n - 3` saturates to `0` in `ℕ` for `n < 3`, where `f_0` has
   `NADT^⊕(f_0) = 1 ≠ 0 = 2 - 2`), witnessed by
   `Papers.lipics_icalp_2024_116.theorem35_needs_n_ge_3` (`ExtremeSeparations.lean`).

## Verification

```bash
lake build
lake exe module-system Papers.lipics_icalp_2024_116
lake exe axioms --module Papers.lipics_icalp_2024_116
lake exe runLinter --no-build
```
