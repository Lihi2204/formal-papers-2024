# Formalization of *A Stability Result for Almost Perfect Matchings* (`arXiv:2404.09720`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, module system) formalization of Mingyang Guo and Hongliang Lu, *"A Stability Result for Almost Perfect Matchings"* (`arXiv:2404.09720`, *Journal of Graph Theory*, 2026).

## Formalization Notes

Notes on statement discrepancies encountered when formalizing Mingyang Guo and Hongliang Lu,
*"A Stability Result for Almost Perfect Matchings"* (`arXiv:2404.09720`, *Journal of Graph Theory*,
2026, `main.tex`).

### 1. Lemma 2.4 (`main.tex:369–372`) — Pure Coordinate Shifts vs. Permutation-Interleaved Shifts

- **Source location**: `main.tex`, lines 369–372 (proof at lines 375–423).
- **Source statement**: Lemma 2.4 states that if `k ≥ 3`, `0 < β ≤ 1/(9k)`, `s > s₀`, `ks + k ≤ n ≤ (1 + β)ks + k - 2`, and `ℱ ⊆ ([n] choose k)` is non-trivial with `|ℱ| ≥ binom(ks + k - 2, k)`, then there exists a non-trivial `k`-graph `ℱ*` *"obtained from `ℱ` via successive shifts"* that is shifted on `[n - 3β ks]`.
- **Note**: In the proof (`main.tex:376`), after performing each meaningful coordinate shift `S_{x,y}`, the authors explicitly rename/permute the ground set `[n]` so that the degrees are sorted non-increasingly (`|N(1)| ≥ |N(2)| ≥ ... ≥ |N(n)|`). Under **pure coordinate shifts alone** (`Finset.IsCoordShiftReachable` on fixed ordered coordinates `Fin n`, without vertex permutations), the literal statement of Lemma 2.4 is false for every `k ≥ 3`, every `0 < β ≤ 1/(9k)`, and arbitrarily large `s > s₀`.
- **Lean counterexample**: Proved under standard Lean axioms as `Papers.arxiv_2404_09720.non_trivial_shift_pure_counterexample` in `Papers/arxiv_2404_09720/ShiftCounterexample.lean`.
  Specifically, choose `s > max s₀ (⌈k / β⌉)` and `n = ⌊(1 + β)ks⌋ + k - 2`, partition `Fin n` into `B = {0, ..., n - k}` and `H = {n - k + 1, ..., n - 1}`, set `E₀ = {0} ∪ H`, and define
  `ℱ = ((B \ {0}) choose k) ∪ {E₀}`.
  Then `ℱ` is `k`-uniform, has no isolated vertex, and satisfies `#ℱ = (n - k).choose k + 1 ≥ (ks + k - 2).choose k`. Any family `ℱ'` reachable from `ℱ` via pure coordinate shifts (`IsCoordShiftReachable ℱ ℱ'`) satisfies either `ℱ' = ℱ` (which is not shifted on `[n - ⌈3β ks⌉]`, since `{1, ..., k} ∈ ℱ` while `{0, 1, ..., k - 1} ∉ ℱ`), or `∑ A ∈ ℱ', #(A ∩ H) < k - 1` (forcing an isolated vertex in `H`), or `∃ v ∈ B` isolated in `ℱ'` with `induceSubfamily ℱ' B = (B \ {v}) choose k`.
- **Formalization**: `Papers.arxiv_2404_09720.exists_non_trivial_shifted_of_ge` in `Papers/arxiv_2404_09720/NonTrivialShift.lean` proves the intended lemma under `IsShiftPermReachable` (`Defs.lean`), allowing finitely many elementary left-shifts and vertex permutations (`Equiv.Perm (Fin n)`), with target shifted set `finInitialSegment n (n - ⌈3β ks⌉)`. Because vertex permutations preserve `k`-uniformity, cardinality, non-triviality, and matching number (`IsShiftPermReachable.card_eq`, `.sized`, `.setMatchingNum_le`), the downstream proofs of Theorem 1.3, Corollary 1.4, Corollary 1.5, and Theorem 1.2 (`k ≥ 3`) remain completely intact.

## Source & Attribution

- **Title**: *A Stability Result for Almost Perfect Matchings*
- **Author(s)**: Mingyang Guo, Hongliang Lu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2404.09720 (`arXiv:2404.09720v1`); DOI: https://doi.org/10.1002/jgt.70007; *Journal of Graph Theory* (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Conditional Hypotheses

Every compiled definition, lemma, proposition, theorem, corollary, conjecture equivalence, and remark from `main.tex` is formalized inside `namespace Papers.arxiv_2404_09720` on canonical `Mathlib` and `PaperLib` set-family and graph carriers (`Finset.setMatchingNum`, `Finset.setVertexCoverNum`, `Finset.HasNoIsolatedVertex`, `Finset.setCliqueNum`, `Finset.IsSetMatchingSaturated`, `Finset.coordShift`, `Finset.IsLeftCompressed`, `Finset.IsCoordShiftReachable`, `Finset.finMatchingStar`, `Finset.finMatchingClique`, `Finset.finMatchingHiltonMilner`, `Set.PairwiseCrossIntersecting`, `SimpleGraph.tutte`).

- **Open conjectures**: Conjecture 1.1 (`Finset.ErdosMatchingConjecture`), Conjecture 1.2 (`Finset.FranklKupavskiiStabilityConjecture`), and Conjecture 1.3 (`Finset.FranklNonTrivialMatchingConjecture`) are defined as `Prop` predicates in `PaperLib` (not axioms) and passed explicitly as hypotheses where assumed.
- **Discrepancy note**: Literal Lemma 2.4 requires vertex permutations interleaved with coordinate shifts (`IsShiftPermReachable`); see `## Formalization Notes` for the counterexample under pure shifts (`IsCoordShiftReachable`) and the repaired theorem.

## Module Map

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2404_09720.lean](Papers/arxiv_2404_09720/) | Root export importing all modules in the paper |
| [ExtremalFamilies.lean](Papers/arxiv_2404_09720/ExtremalFamilies.lean) | Extremal families `ℰ₀(n, k, s)`, `ℰ₁(n, k, s)`, exact sizes, non-triviality, `ν ≤ s`, `IsPermSubfamily` |
| [Defs.lean](Papers/arxiv_2404_09720/Defs.lean) | `induceSubfamily`, `induceSubtype`, links `linkOne`/`linkTwo`/`linkOneAvoid`, `degreeSqSum`, `IsShiftedOn`, `IsShiftPermReachable` |
| [IntroResults.lean](Papers/arxiv_2404_09720/IntroResults.lean) | Conjecture 1.1, Theorem 1.1, Hilton–Milner remark, Conjectures 1.2 & 1.3, and `k = 2` Theorem 1.2 (`SimpleGraph.tutte`) |
| [Shifting.lean](Papers/arxiv_2404_09720/Shifting.lean) | Lemma 2.1 (`shift_prop`), Proposition 2.2 (`shift_stop_one`/`two`), Lemma 2.3 (`large_clique_of_isLeftCompressed`) |
| [ShiftCounterexample.lean](Papers/arxiv_2404_09720/ShiftCounterexample.lean) | Counterexample (`non_trivial_shift_pure_counterexample`) showing literal Lemma 2.4 fails under pure shifts |
| [NonTrivialShift.lean](Papers/arxiv_2404_09720/NonTrivialShift.lean) | Repaired Lemma 2.4 (`exists_non_trivial_shifted_of_ge`) under `IsShiftPermReachable` |
| [MainTheorem.lean](Papers/arxiv_2404_09720/MainTheorem.lean) | Theorem 3.1 (SFQ), Theorem 3.2 (GLP), and Theorem 1.3 (`main_stability_thm`) |
| [Corollaries.lean](Papers/arxiv_2404_09720/Corollaries.lean) | Corollary 1.4, Corollary 1.5, Theorem 1.2 (`k ≥ 2`), and joint non-vacuity/sharpness witnesses |

## Key Declarations

| Paper Item | Lean Declaration (`Papers.arxiv_2404_09720.*`) |
| :--- | :--- |
| Ext. families `ℰ₀, ℰ₁` (`main.tex:177–190`) | `extremalFamilyE0`, `extremalFamilyE1`, `card_extremalFamilyE0`, `card_extremalFamilyE1` |
| Conjecture 1.1 (`conj`) | `card_le_of_erdosMatchingConjecture` (using `Finset.ErdosMatchingConjecture`) |
| Theorem 1.1 (`bollobas`) | `bollobas_daykin_erdos_stability` |
| Remark (`ℬ(n, k, s)`, `main.tex:134–139`) | `hiltonMilner_tightness`, `isPermSubfamily_finMatchingStar_of_gt_hiltonMilner` |
| Conjecture 1.2 (`conj1`) | `franklKupavskiiStability_known_regimes` (using `Finset.FranklKupavskiiStabilityConjecture`) |
| Theorem 1.2 (`clique-sta`) | `frankl_clique_stability_two` (`k = 2`), `frankl_clique_stability` (`k ≥ 2`) |
| Conjecture 1.3 (`stability-clique-conj`) | `franklNonTrivialMatchingConjecture_iff_extremalFamilyE0` |
| Theorem 1.3 (`main-thm`) | `main_stability_thm` |
| Corollary 1.4 (`main.tex:221–273`) | `stability_exact_add_const` |
| Corollary 1.5 (`main.tex:285–295`) | `isPermSubfamily_finMatchingClique_of_gt_extremal` |
| Lemma 2.1 (`shift-prop`) | `shift_prop` |
| Proposition 2.2 (`shift-stop`) | `shift_stop_one`, `shift_stop_two` |
| Lemma 2.3 (`large-clique`) | `large_clique_of_isLeftCompressed` |
| Lemma 2.4 (`non-trivial-shift`) | `non_trivial_shift_pure_counterexample` (counterexample), `exists_non_trivial_shifted_of_ge` (repaired) |
| Theorem 3.1 (`t-crossintersecting`) | `sfq_pairwiseCrossIntersecting_sum_le`, `sfq_pairwiseCrossIntersecting_eq_iff` |
| Theorem 3.2 (`big-clique`) | `saturated_clique_bound` |
| Non-vacuity & tightness | `exists_joint_stability_witnesses`, `exists_main_stability_tightness_witnesses`, `frankl_clique_stability_sharpness`, `isPermSubfamily_finMatchingClique_witness` |

## Verification

Scoped build and checks run against the frozen commit:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2404_09720
lake exe axioms --module Papers.arxiv_2404_09720
```
