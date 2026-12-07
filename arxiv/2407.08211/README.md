# Distance Antimagic Labeling of Zero-Divisor Graphs (`arXiv:2407.08211v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of V. Sivakumaran, K. Sankar, and S. Prabhu, *"Distance Antimagic Labeling of Zero-Divisor Graphs"* (`arXiv:2407.08211v1`, source `dalzdg3.tex`, dated 2024-07-11), isolating all project declarations inside `namespace Papers.arxiv_2407_08211`.

## Source & Attribution

- **Title**: *Distance Antimagic Labeling of Zero-Divisor Graphs*
- **Author(s)**: V. Sivakumaran, K. Sankar, S. Prabhu
- **Copyright**: Copyright © 2024 V. Sivakumaran, K. Sankar, S. Prabhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.08211 (`arXiv:2407.08211v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Zero placeholders**: Every theorem and lemma is proved with zero `sorry` placeholders and zero external axioms.
- **Canonical carriers**: Zero-divisor graphs use `SimpleGraph.zeroDivisorGraph` on `Ring.nonZeroZeroDivisors (ZMod n)` (`PaperLib.NumberTheory.PseudoCographsPolar.ZeroDivisorGraph`) along with `SimpleGraph.join`, `SimpleGraph.disjointUnion`, `SimpleGraph.boxProd` (`□`), `SimpleGraph.compl`, `SimpleGraph.pathGraph`, `SimpleGraph.completeGraph`, and `completeBipartiteGraph`.
- **Self-contained external citations**: In Theorem 2.10, the paper cites a communicated manuscript (`\cite{ss}`) stating that `P₂ □ Kₙ` admits a distance antimagic labeling for all `n ≥ 3`. Rather than assuming this as an external hypothesis, this formalization proves `admitsDAML_pathGraph_two_boxProd_completeGraph` directly under standard Lean axioms.
- **Proof-level discrepancies**: All 13 compiled results in Section 2 (Theorems 2.1–2.12 and Corollary 2.1) and the Section 1 examples hold as stated. Two proof constructions in the preprint (`Theorem 2.7` for `n = 3, 4` and the vertex-count formula `2m + 2` in `Theorem 2.12` for `m = 1` and composite `m`) fail as written and are repaired with explicit compiling witnesses in [Formalization Notes](#formalization-notes). Section 3 ("Conclusion") poses open problems for future research (`Γ(ℤ_m) × Γ(ℤ_n)` and triple products), which contain no theorems to formalize.

## Module Map

- [`Papers/arxiv_2407_08211.lean`](Papers/arxiv_2407_08211/): Root umbrella exporting all four paper modules.
- [`Defs.lean`](Papers/arxiv_2407_08211/Defs.lean): Definitions of `distanceWeight`, `IsDistanceAntimagicLabeling`, `AdmitsDAML`, `IsADDistanceAntimagicLabeling`, `IsADDistanceAntimagic`; graph isomorphism invariance; open-neighborhood twin obstructions; and explicit identifications of `Γ(ℤ₄)`, `Γ(ℤ₆)`, `Γ(ℤ₉)`, `Γ(ℤ₁₀)`, `Γ(ℤ₁₅)`, and `Γ(ℤ_{m²})`.
- [`JoinGraphs.lean`](Papers/arxiv_2407_08211/JoinGraphs.lean): Theorems 2.1–2.7, Corollary 2.1, and the `n = 3` labeling collision witness for the proof of Theorem 2.7.
- [`CartesianProducts.lean`](Papers/arxiv_2407_08211/CartesianProducts.lean): Theorems 2.8–2.11, including `(8, 1)`-distance antimagicness for `(Γ(ℤ₉) + Γ(ℤ₄)) □ Γ(ℤ₉)` and the direct proof of `P₂ □ Kₙ` (`n ≥ 3`).
- [`OddThreeMulProduct.lean`](Papers/arxiv_2407_08211/OddThreeMulProduct.lean): Theorem 2.12 (`Γ(ℤ₉) □ Γ(ℤ_{3m})` for all odd `m` with `m % 3 ≠ 0`) via antipodal proper-divisor stratum labeling, plus `m = 1` and `m = 25` vertex-count witnesses.

## Result Correspondence

| Source (`dalzdg3.tex`) | Lean declaration (`Papers.arxiv_2407_08211`) | Notes |
| :--- | :--- | :--- |
| Sec. 1, Fig. 1 (`Γ(ℤ₁₀)`) | `nonZeroZeroDivisors_zmod_ten`, `zeroDivisorGraph_zmod_ten_adj_iff`, `zeroDivisorGraphZModTenIso` | Exact vertex/edge sets and `K_{4,1}` isomorphism |
| Sec. 1, Fig. 2 (`Γ(ℤ₁₅)`) | `nonZeroZeroDivisors_zmod_fifteen`, `zeroDivisorGraph_zmod_fifteen_adj_iff`, `zeroDivisorGraphZModFifteenIso` | Exact vertex/edge sets and `K_{4,2}` isomorphism |
| Defs. 1.1–1.2, DAML | `SimpleGraph.join`, `SimpleGraph.boxProd`, `IsDistanceAntimagicLabeling`, `AdmitsDAML`, `IsADDistanceAntimagic` | Canonical Mathlib/PaperLib carriers + `AdmitsDAML.neighborSet_ne_of_ne` |
| Theorem 2.1 | `not_admitsDAML_zeroDivisorGraph_two_mul_join_zmod_four` | `Γ(ℤ_{2m}) + Γ(ℤ₄)` for prime `m ≥ 3` |
| Theorem 2.2 | `not_admitsDAML_zeroDivisorGraph_two_mul_join` (+ 4 specializations) | Generalized to arbitrary right join factor `G` |
| Theorem 2.3 | `not_admitsDAML_zeroDivisorGraph_three_mul_join` (+ 5 specializations) | Generalized to arbitrary right join factor `G` |
| Theorem 2.4 | `admitsDAML_disjointUnion_zmod_nine_join_zmod_four_iff` | `m Γ(ℤ₉) + n Γ(ℤ₄)` for `m, n ≥ 1` |
| Theorem 2.5 | `not_admitsDAML_disjointUnion_zmod_six_join_zmod_four` | Generalized to all `n : ℕ` (`m ≥ 1`) |
| Theorem 2.6 | `not_admitsDAML_disjointUnion_zmod_six_join_zmod_nine` | Generalized to all `n : ℕ` (`m ≥ 1`) |
| Corollary 2.1 | `not_admitsDAML_disjointUnion_zmod_six_join_zmod_nine_compl` | Generalized to all `m : ℕ` |
| Theorem 2.7 | `admitsDAML_disjointUnion_zmod_six_compl_join_zmod_nine_iff` | Proof repaired for `n ≥ 2`; see [Formalization Notes](#formalization-notes) |
| Theorem 2.8 | `isADDistanceAntimagic_zmod_nine_join_zmod_four_boxProd_zmod_nine`, `admitsDAML_disjointUnion_zmod_nine_join_zmod_four_boxProd_zmod_nine` | Includes `(8, 1)`-DAML at `m = 1` and general `m ≥ 1` |
| Theorem 2.9 | `admitsDAML_zeroDivisorGraph_zmod_six_boxProd_two_mul` | `Γ(ℤ₆) □ Γ(ℤ_{2m})` for odd prime `m` |
| Theorem 2.10 | `admitsDAML_pathGraph_two_boxProd_completeGraph`, `admitsDAML_zeroDivisorGraph_zmod_nine_boxProd_prime_sq` | `P₂ □ Kₙ` (`n ≥ 3`) proved directly |
| Theorem 2.11 | `admitsDAML_zeroDivisorGraph_zmod_six_boxProd_prime_sq` | `Γ(ℤ₆) □ Γ(ℤ_{m²})` for prime `m ≥ 3` |
| Theorem 2.12 | `admitsDAML_zeroDivisorGraph_zmod_nine_boxProd_three_mul` | All odd `m` with `m % 3 ≠ 0`; see [Formalization Notes](#formalization-notes) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2407_08211'
```

## Formalization Notes

This file records verified mathematical discrepancies in the proofs of V. Sivakumaran, K. Sankar, and S. Prabhu, *"Distance Antimagic Labeling of Zero-Divisor Graphs"* (`arXiv:2407.08211v1`, source `dalzdg3.tex`, dated 2024-07-11). In both cases below, the theorem statement itself remains true and is proved in full under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Theorem 2.7 Proof Labeling (`dalzdg3.tex`, lines 250–257)

- **Source location**: Section 2, proof of Theorem 2.7, lines 250–257 (`dalzdg3.tex` in `arXiv:2407.08211v1`, dated 2024-07-11).
- **Discrepancy**: For `m = 1` and `n ≥ 1`, let `N = 2n`. The proof defines `f(vᵢ) = i` for `1 ≤ i ≤ N + 3` by assigning `{1, …, N}` to `n Γ(ℤ₉)` and `{N + 1, N + 2, N + 3}` to `Γ(ℤ₆)ᶜ`, stating the resulting weights `w(vᵢ)` are pairwise distinct (`3N + i + 7` for odd `1 ≤ i ≤ N - 1`, `3N + i + 5` for even `2 ≤ i ≤ N`, `w(v_{N+1}) = (N² + 3N + 4)/2`, `w(v_{N+2}) = (N² + 3N + 2)/2`, `w(v_{N+3}) = (N² + N)/2`). These weights are not pairwise distinct for `n = 3` (`N = 6`) or `n = 4` (`N = 8`):
  - At `n = 3` (`N = 6`), `w(v₃) = 3(6) + 3 + 7 = 28` equals `w(v₈) = (6² + 3 · 6 + 2)/2 = 28`, and `w(v₆) = 3(6) + 6 + 5 = 29` equals `w(v₇) = (6² + 3 · 6 + 4)/2 = 29`.
  - At `n = 4` (`N = 8`), `w(v₅) = 3(8) + 5 + 7 = 36` equals `w(v₁₁) = (8² + 8)/2 = 36`.
- **Lean witness**: In [`JoinGraphs.lean`](Papers/arxiv_2407_08211/JoinGraphs.lean), `Papers.arxiv_2407_08211.paperZModSixComplJoinThreeZModNineLabeling` implements the paper's `n = 3` labeling, `bijOn_paperZModSixComplJoinThreeZModNineLabeling` verifies it is a bijection onto `{1, …, 9}`, and `not_isDistanceAntimagicLabeling_paper_zmod_six_compl_join_three_zmod_nine` proves it fails to be a distance antimagic labeling (witnessed by `w(v₃) = w(v₈) = 28`).
- **Repair**: The theorem statement (`admitsDAML_disjointUnion_zmod_six_compl_join_zmod_nine_iff`) holds as stated. For `n = 1` the paper's `f(vᵢ) = i` labeling succeeds (`admitsDAML_pathThree_compl_join_completeTwo`), and for all `n ≥ 2` assigning `{1, 2, 3}` to `Γ(ℤ₆)ᶜ` (`2 ↦ 1`, `4 ↦ 2`, `3 ↦ 3`) and `{4, …, 2n + 3}` to `n Γ(ℤ₉)` yields distinct weights (`admitsDAML_pathThree_compl_join_disjointUnion_completeTwo`).

### 2. Theorem 2.12 Vertex-Count Assumption (`dalzdg3.tex`, lines 465–485)

- **Source location**: Section 2, proof of Theorem 2.12, lines 465–485 (`dalzdg3.tex` in `arXiv:2407.08211v1`, dated 2024-07-11).
- **Discrepancy**: The proof states that `|V(Γ(ℤ₉) × Γ(ℤ_{3m}))| = 2m + 2` for all odd `m` with `m ≢ 0 (mod 3)`, and defines its labeling `f : V(G) → {1, …, 2m + 2}` using this vertex count. In fact, `|V(Γ(ℤ₉) × Γ(ℤ_{3m}))| = 2m + 2` holds only when `m ≥ 5` is prime (so `|V(Γ(ℤ_{3m}))| = (m - 1) + 2 = m + 1`):
  - At `m = 1`, `ℤ₃` is a field, so `Γ(ℤ₃)` is empty and `|V(Γ(ℤ₉) × Γ(ℤ₃))| = 0 ≠ 2 · 1 + 2 = 4`.
  - For composite odd `m` with `m ≢ 0 (mod 3)`, `Γ(ℤ_{3m})` contains additional proper-divisor strata beyond multiples of `3` and `{m, 2m}`; for instance at `m = 25`, `|V(Γ(ℤ₉) × Γ(ℤ₇₅))| = 68 ≥ 54 > 2 · 25 + 2 = 52`.
- **Lean witness**: In [`OddThreeMulProduct.lean`](Papers/arxiv_2407_08211/OddThreeMulProduct.lean), `Papers.arxiv_2407_08211.card_zeroDivisorGraph_zmod_nine_boxProd_three_mul_errata` proves on the genuine `Ring.nonZeroZeroDivisors` carrier that `Nat.card (Ring.nonZeroZeroDivisors (ZMod 9) × Ring.nonZeroZeroDivisors (ZMod (3 * 1))) ≠ 2 * 1 + 2` and `Nat.card (Ring.nonZeroZeroDivisors (ZMod 9) × Ring.nonZeroZeroDivisors (ZMod (3 * 25))) ≠ 2 * 25 + 2`.
- **Repair**: The theorem statement (`admitsDAML_zeroDivisorGraph_zmod_nine_boxProd_three_mul`) holds for all odd `m` with `m % 3 ≠ 0`. In `OddThreeMulProduct.lean`, the `m = 1` empty-graph case is handled by `admitsDAML_of_isEmpty`, and for all odd `m ≥ 5` with `m % 3 ≠ 0` the result is proved via an antipodal proper-divisor stratum labeling `prodLabelEquiv (3 * m)` on `K₂ □ Γ(ℤ_{3m})`.
