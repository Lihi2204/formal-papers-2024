# $r$-Minimal Codes with Respect to Rank Metric (`arXiv:2408.15592v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yang Xu, Haibin Kan, and Guangyue Han, *"$r$-Minimal Codes with Respect to Rank Metric"* (`arXiv:2408.15592v1`, Sections 1–5).

## Formalization Notes

### Missing degree hypothesis `[E : F] ≥ 2` in Lemma 5.1(2)

- **Source location**: `arXiv:2408.15592v1`, Section 5, Lemma 5.1(2) (`main.tex`, lines 956–961).
- **Published statement**: Under the Section 5 standing assumption that `E / F` is a finite-dimensional field extension of degree `m = [E : F]` (`main.tex` line 936) and the Lemma 5.1 hypothesis `"Suppose that E is finite"`, Lemma 5.1(2) asserts:
  > For any `k ∈ ℕ` with `k ≥ ⌊√m⌋ + 2`, it holds that `ϖ_{E/F}(k, 1) ≥ m + k` (`[8, Corollary 3.5]`).
  (The stronger restriction `m ≥ 2` is only introduced later in Section 5.2 at `main.tex` line 1100.)
- **Issue**: When `m = 1` (i.e. `E = F`, so the rank metric degenerates to the trivial extension over the base field), `⌊√m⌋ + 2 = 3`. Setting `F = E = 𝔽₂` (`ZMod 2`) and `k = 3` satisfies `k ≥ ⌊√1⌋ + 2 = 3`, yet `E³ = (𝔽₂)³` itself is a `[3, 3]` `1`-minimal rank-metric code over `𝔽₂ / 𝔽₂` (since every nonzero codeword spans a `1`-dimensional rank support, no two distinct `1`-dimensional subcodes have comparable rank supports). Consequently,
  $$\varpi_{\mathbb{F}_2/\mathbb{F}_2}(3, 1) = 3 < 4 = m + k.$$
- **Formalized counterexample**: `Papers.arxiv_2408_15592.lemma_5_1_2_counterexample` and the accompanying code witness `Papers.arxiv_2408_15592.isRankMinimalCode_top_fin_three_zmod2` in `Papers/arxiv_2408_15592/LiteratureSurvey.lean`.
- **Formalized statement**: Adding `2 ≤ Module.finrank F E` restores the bound, formalized both in Section 5.2 as `Papers.arxiv_2408_15592.add_le_minCuttingBlockingDim_one_of_floor_sqrt_le` (`MinLengthBounds.lean`) and in the finite-field survey as `Papers.arxiv_2408_15592.minCuttingBlockingDim_one_ge_add_of_floor_sqrt_le` (`LiteratureSurvey.lean`).

### Unspecified `(q, m)` hypothesis in Lemma 5.1(8)

- **Source location**: `arXiv:2408.15592v1`, Section 5, Lemma 5.1(8) (`main.tex`, line 973).
- **Published statement**:
  > If `m ≥ 5` and `2 ∤ m`, then `ϖ_{E/F}(3, 1) = m + 2` with some additional assumptions on `E / F` (`[9, Theorem 5.1]` and `[31, Theorem 3.5]`).
- **Formalization note**: The survey summary in `main.tex` line 973 does not write out the explicit condition on `q = |F|` and `m = [E : F]` from `[31, Theorem 3.5]` (S. Lia, G. Longobardi, G. Marino, and R. Trombetti, *Short rank-metric codes and scattered subspaces*, *SIAM J. Discrete Math.* 38 (2024), no. 4, 2578–2598, DOI `10.1137/23M1574749`). In `Papers/arxiv_2408_15592/LiteratureSurvey.lean`, `Papers.arxiv_2408_15592.minCuttingBlockingDim_three_one_eq_add_two_of_odd_ge_five` formalizes the exact condition `4 ≤ Nat.card F ∨ ¬ 3 ∣ Module.finrank F E` unconditionally under standard Lean axioms via `Projectivization.liaLongobardiMarinoTrombetti_exists_isHScattered_one` (combining three-term Bonferroni counting for `q ≥ 4` in `PaperLib/LinearAlgebra/Projectivization/OddDegreePlane.lean` and the explicit Frobenius-shift subspace for `q ∈ {2, 3}` with `3 ∤ m` in `PaperLib/LinearAlgebra/Projectivization/FrobeniusShiftPlane.lean`).

## Source & Attribution

- **Title**: *$r$-Minimal Codes with Respect to Rank Metric*
- **Author(s)**: Yang Xu, Haibin Kan, Guangyue Han
- **Copyright**: Copyright © 2024 Yang Xu, Haibin Kan, Guangyue Han (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.15592 (`arXiv:2408.15592v1`); DOI: https://doi.org/10.1109/tit.2025.3585604; IEEE Transactions on Information Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, corollaries, examples, and remarks in Sections 2–5 of `arXiv:2408.15592v1` are formalized inside `namespace Papers.arxiv_2408_15592` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including the three cited finite-field literature results in Lemma 5.1(6)–(8) imported from `PaperLib/LinearAlgebra/LinearSet/ScatteredPlane.lean`:

- **Lemma 5.1(6)** (`minCuttingBlockingDim_four_one_eq_eight_of_finrank_eq_four`) uses `Projectivization.bartoliMarinoNeri_exists_isEvasive_two_three` ([8, Proposition 4.9]: D. Bartoli, G. Marino, and A. Neri, *Ann. Mat. Pura Appl.* 202 (2023), 115–142), proved under standard Lean axioms.
- **Lemma 5.1(7)** (`minCuttingBlockingDim_three_one_eq_add_two_of_mod_six_ne`) and the `m ≡ 1 (mod 6)` subcase of **Lemma 5.1(8)** (`minCuttingBlockingDim_three_one_eq_add_two_of_mod_six_eq_one`) use `Projectivization.alfaranoBorelloNeriRavagnani_exists_isHScattered_one` ([3, Theorem 6.7]: G. N. Alfarano, M. Borello, A. Neri, and A. Ravagnani, *J. Combin. Theory Ser. A* 192 (2022), 105658), proved under standard Lean axioms.
- **Lemma 5.1(8)** (`minCuttingBlockingDim_three_one_eq_add_two_of_odd_ge_five`) uses `Projectivization.liaLongobardiMarinoTrombetti_exists_isHScattered_one` ([31, Theorem 3.5]: S. Lia, G. Longobardi, G. Marino, and R. Trombetti, *SIAM J. Discrete Math.* 38 (2024), no. 4, 2578–2598, DOI `10.1137/23M1574749`) for odd `m ≥ 5` with `4 ≤ Nat.card F ∨ ¬ 3 ∣ Module.finrank F E`, proved under standard Lean axioms.

## Module Map

| Module | Paper Section | Key Formalized Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2408_15592.lean` | Sections 1–5 | Root umbrella exporting all 13 paper modules |
| `Papers/arxiv_2408_15592/RankSupport.lean` | Section 2.1 | Dual sets, rank supports, column evaluation map, Lemma 2.1, Corollary 2.1, Definitions 2.1–2.2 |
| `Papers/arxiv_2408_15592/RankAttainment.lean` | Section 2.1 | Rank-support attainment Lemma 2.2 (`n ≤ m`, finite and infinite fields) |
| `Papers/arxiv_2408_15592/EvasiveSubspaces.lean` | Section 2.2 | Evasive subspaces, Definition 2.3, Lemma 2.3(1)–(3) |
| `Papers/arxiv_2408_15592/QBinomialBounds.lean` | Sections 2.2–2.3 | Cutting $r$-blocking sets (Definition 2.4, Proposition 2.1), $q$-binomial inequalities (Proposition 2.2), matrix-rank subspace counting |
| `Papers/arxiv_2408_15592/LatticeMinimal.lean` | Sections 3, 3.2, 3.3 | General $(\sigma, r)$-minimal codes on lattices over division rings (Lemma 3.1, Theorems 3.1–3.5, Remark 3.1, Proposition 3.1, Corollaries 3.1–3.3) |
| `Papers/arxiv_2408_15592/LatticeExamples.lean` | Section 3.1 | Lattice realizations: rank metric, Hamming metric, general products, sum-rank metric (Examples 3.1–3.4) |
| `Papers/arxiv_2408_15592/PosetMinimal.lean` | Section 3.1 | Outer $r$-minimal codes and poset metric codes (Examples 3.5–3.6) |
| `Papers/arxiv_2408_15592/CuttingBlocking.lean` | Sections 4.1–4.2 | Subspace avoidance (Theorem 4.1, Proposition 4.1), linearity index, cutting $r$-blocking characterizations (Theorem 4.2, Proposition 4.2, Corollaries 4.1–4.2) |
| `Papers/arxiv_2408_15592/RankMinimalChars.lean` | Sections 4.3, 5.0 | Characterizations of $r$-minimal rank-metric codes (Theorems 4.3–4.6, Remark 4.3, Corollary 4.3), `minCuttingBlockingDim`, Proposition 5.1, Corollary 5.1 |
| `Papers/arxiv_2408_15592/MinLengthEvasive.lean` | Section 5.1 | Inductive evasive-dimension bounds (Notation 5.1, Proposition 5.2, Lemma 5.2, Theorem 5.1, Corollary 5.2) |
| `Papers/arxiv_2408_15592/MinLengthBounds.lean` | Section 5.2 | Lower bounds on minimal length (Theorem 5.2, Corollary 5.3(1)–(5), Theorem 5.3(1)–(2)) |
| `Papers/arxiv_2408_15592/UpperBound.lean` | Section 5.3 | Enumeration of $[n, r+1]$ $r$-minimal codes (Proposition 5.3), matrix-rank sum identity, upper bound (Theorem 5.4, Corollary 5.4(1)) |
| `Papers/arxiv_2408_15592/LiteratureSurvey.lean` | Sections 3.1, 4.1, 5.0, 5.3 | Corollary 5.4(2), Remark 5.4, Lemma 5.1(1)–(8), amended Lemma 5.1(2) and counterexample, Example 3.5 sum-rank bridge, Remark 4.2 tightness |
| `PaperLib/LinearAlgebra/LinearSet/ScatteredPlane.lean` | Literature prerequisite | Field-reduction bounds, base cases, sharpness refutations, and proved theorems `[8, Prop. 4.9]`, `[3, Thm. 6.7]`, and `[31, Thm. 3.5]` |
