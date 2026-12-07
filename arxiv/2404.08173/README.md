# Anarchy in the APSP: Algorithm and Hardness for Incorrect Implementation of Floyd-Warshall

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of Jaehyun Koo's paper *Anarchy in the APSP: Algorithm and Hardness for Incorrect Implementation of Floyd-Warshall* (`arXiv:2404.08173v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Anarchy in the APSP: Algorithm and Hardness for Incorrect Implementation of Floyd-Warshall*
- **Author(s)**: Jaehyun Koo
- **Copyright**: Copyright © 2024 Jaehyun Koo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.08173 (`arXiv:2404.08173v1`); DOI: https://doi.org/10.4230/LIPIcs.FUN.2024.19
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Upstream Reuse

The formalization builds directly on canonical `Mathlib`, `Cslib`, and `CslibFrontier` shortest-path and query-complexity abstractions rather than duplicating them:

- **Tropical algebra**: `MinTropical` (`Mathlib.Algebra.Tropical.Basic`, `CslibFrontier.Foundations.Algebra.Tropical`) with `LinearOrderedAddCommMonoidWithTop R` (instantiated concretely on `WithTop ℤ` for counterexamples and witnesses).
- **Shortest paths & Floyd–Warshall**: `walkWeight`, `NoNegCycle`, `IsShortestDistances`, `exists_nodup_walk`, `isShortestDistances_of_sound_complete`, `withOneDiag`, `one_add_eq_withOneDiag`, `one_add_pow_apply_le`, `exists_walk_of_one_add_pow`, `fwStep`, `isShortestDistances_foldl_fwStep`, `tripartite`, `noNegCycle_tripartite`, and `IsShortestDistances.tripartite_block` (`CslibFrontier.Algorithms.ShortestPaths.{Walk,Power,FloydWarshall,Tripartite}`).
- **Query complexity & cost accounting**: `Cslib.FreeM`, `FreeM.eval`, `FreeM.cost`, `Cslib.Query.tabulate`, and `Cslib.Query.minPlusViaAPSP` (`Cslib.Algorithms.Lean.Query.FreeM`, `CslibFrontier.Algorithms.Lean.Query.FreeM.Tabulate`, `CslibFrontier.Algorithms.Lean.Query.ShortestPaths.MinPlus`), extended with explicit elementary operation ticks (`chargeTicks`, `chargeMatrixTicks`) so both oracle calls and polynomial overhead are accounted for.

### Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2404_08173.Defs` | Path classes (Defs. 2.4–2.7), triple-sequence relaxation & `Realized` (Def. 2.1, Algs. 1–2, Def. 1.1), Lemma 3.3, Corollary 2.2 |
| `Papers.arxiv_2404_08173.MainTheorem` | Theorem 3.1, Corollary 2.3, repaired Corollary 3.2 + counterexample, Observation 4.1, Section 1 4×4 separating example |
| `Papers.arxiv_2404_08173.SparseAlgorithm` | Algorithm 3 (`sparseIncorrectApsp`), Theorem 1.2 (`thm_sparse`), and concrete `n = 4` witness |
| `Papers.arxiv_2404_08173.Hardness` | Lemma 5.3 (`realized_ijkSeq_repeat_three`), 3-iteration IJK APSP theorem, Theorem 5.1 (`apspViaIncorrectApsp`) |
| `Papers.arxiv_2404_08173.ValleyReduction` | Lemma 5.4 counterexample + repaired `IsGLB` equivalence, Algorithm 4 formalization + counterexample |
| `Papers.arxiv_2404_08173.LowerPrefix` | Repaired Schur-complement divide-and-conquer theory (`IsLowerPrefixDist`, block theorem, padding, upper-triangle IJK) |
| `Papers.arxiv_2404_08173.SubcubicEquiv` | Repaired Theorem 5.2 (`incorrectApspViaApsp`), Theorem 1.3 (`thm_complete_subcubic_equiv`), and `n = 4` witnesses |

## Source-to-Lean Inventory

| Paper Item (`main.tex`, `arXiv:2404.08173v1`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| Algorithm 1 (`alg:kij`, L393–407) | `kijSeq`, `kijMatrix`, `kijMatrix_eq_foldl_fwStep`, `isShortestDistances_kijMatrix` | Faithful |
| Algorithm 2 (`alg:ijk`, L410–424) & Sec. 1 4×4 example (L427–447) | `ijkSeq`, `ijkMatrix`, `introExampleMatrix`, `ijkMatrix_introExample_ne_kijMatrix` | Faithful |
| Definition 1.1 (`Incorrect-APSP`, L451–453) | `IsIncorrectApsp` | Faithful |
| Theorem 1.2 (`thm:sparse`, L462–465) | `thm_sparse`, `eval_sparseIncorrectApsp_eq_ijkMatrix`, `cost_sparseIncorrectApsp_le`, `witness_thm_sparse_introExample` | Faithful |
| Theorem 1.3 (`thm:complete`, L467–470) | `thm_complete_subcubic_equiv` | Faithful |
| Definition 2.1 (`def:realize`, L499–508) | `Realized` | Faithful |
| Corollary 2.2 (`def:obvrel_kij`, L512–514) | `kijMatrix_isGLB_realized` | Faithful |
| Corollary 2.3 (`def:obvrel_ijk`, L523–525) | `ijkMatrix_isGLB_realized` | Faithful |
| Definition 2.4 (`def:Pinc`, L532–535) | `IsIncreasingPath` | Faithful |
| Definition 2.5 (`def:Pdec`, L536–539) | `IsDecreasingPath` | Faithful |
| Definition 2.6 (`def:Pvalley`, L540–543) | `IsValleyPath` | Faithful |
| Definition 2.7 (`def:Pproper`, L544–547) | `IsProperPath` | Faithful |
| Theorem 3.1 (`thm:main`, L551–558) | `IsIjkPattern`, `realized_ijkSeq_iff` | Faithful |
| Corollary 3.2 (`cor:main`, L562–569) | `ijkMatrix_diag`, `ijkMatrix_isGLB_properInc`, `ijkMatrix_isGLB_decProper`, `cor_main_literal_counterexample` | Repaired (see Notes) |
| Lemma 3.3 (`lem:floydwarshall`, L578–580) | `realized_kijSeqPrefix_iff`, `interior_lt_of_realized_kijSeqPrefix` | Repaired (see Notes) |
| Observation 4.1 (`obs:reverse`, L623–624) | `realized_ijkSeq_reverse_iff`, `ijkMatrix_transpose` | Faithful |
| Algorithm 3 (`alg:sparse`, L643–660) | `sparseRowUpper`, `sparseUpper`, `sparseIncorrectApsp` | Faithful |
| Theorem 5.1 (`thm:hard`, L667–670) | `apspViaIncorrectApsp`, `isShortestDistances_apspViaIncorrectApsp`, `cost_apspViaIncorrectApsp_le_rpow`, `witness_apspViaIncorrectApsp_introExample` | Faithful |
| Theorem 5.2 (`thm:easy`, L676–679) | `incorrectApspViaApsp`, `eval_incorrectApspViaApsp_eq_ijkMatrix`, `cost_incorrectApspViaApsp_le_rpow`, `witness_incorrectApspViaApsp_alg4Counterexample` | Faithful (via repaired Alg. 4) |
| Lemma 5.3 (`lem:hard`, L685–687) | `realized_ijkSeq_repeat_three`, `isShortestDistances_ijkMatrix_three` | Faithful |
| Lemma 5.4 (`lem:propvalley`, L713–715) | `sqGraph`, `exists_valley_sq_le_of_proper`, `exists_proper_of_valley_sq`, `isGLB_properPath_iff_valleyPath_sq`, `lem_propvalley_literal_counterexample` | Repaired (see Notes) |
| Algorithm 4 (`alg:complete`, L736–767) | `paperAlg4`, `paperAlg4_counterexample`; repaired by `IsLowerPrefixDist`, `isLowerPrefixDist_block`, `upperAnswer_eq_ijkMatrix`, `lowerPrefixRec`, `incorrectApspUpperViaApsp`, `incorrectApspViaApsp` | Repaired (see Notes) |

## Formalization Notes

Four statements in `main.tex` (`arXiv:2404.08173v1`) require minor mathematical refinements when verified literally against all standing hypotheses; each is documented below along with its sharp formalization (and, where applicable, a compiling counterexample under standard Lean axioms), preserving all headline theorems (Theorems 1.2, 1.3, 3.1, 5.1, and 5.2):

1. **Corollary 3.2 (`cor:main`, `main.tex:567`)**: In the `i > j` clause, the text prints `p_x ≥ p_0` instead of `p_x ≥ p_k` (matching Theorem 3.1, `main.tex:556`, which correctly states `p_i ≥ p_k`). On the 4-vertex DAG `3 → 2 → 1 → 0` with unit edge weights (`corMainCounterexampleMatrix`), `ijkMatrix W 3 0 = 3`, whereas requiring a decreasing prefix from `3` to end at `p_x ≥ 3` forces `x = 0` and requires the entire path `3 → 2 → 1 → 0` to be proper, which fails at adjacent interior vertices `2, 1 > 0`.
   - **Counterexample**: `Papers.arxiv_2404_08173.cor_main_literal_counterexample` (`MainTheorem.lean`).
   - **Repair**: Using `p_x ≥ p_k` (`j ≤ l₁.getLastD i`, matching Theorem 3.1), `Papers.arxiv_2404_08173.ijkMatrix_isGLB_decProper` proves exact equivalence with `ijkMatrix W i j` for all `i > j`.

2. **Lemma 3.3 (`lem:floydwarshall`, `main.tex:578–580`)**: The lemma states that for all `0 ≤ t ≤ n`, a path `P = {p_0, p_1, ..., p_k}` is realized by the `t n²`-length prefix of `T_{kij}(n)` if and only if every interior vertex satisfies `p_i ≤ t` (0-indexed: `< t`). Literally applied to arbitrary non-simple walks, the backward direction fails: for example, the non-simple walk `[0, 1, 0, 1, 0]` has all interior vertices `< 2`, yet is not realized by `kijSeqPrefix 2 2`.
   - **Repair**: `Papers.arxiv_2404_08173.realized_kijSeqPrefix_iff` (`Defs.lean`) adds the simple-path hypothesis `(p₀ :: l).Nodup` for the equivalence, which suffices for all shortest-path applications under `NoNegCycle W`. The forward direction `Papers.arxiv_2404_08173.interior_lt_of_realized_kijSeqPrefix` holds without `Nodup`.

3. **Lemma 5.4 (`lem:propvalley`, `main.tex:713–715`)**: The lemma states that a proper path of `G` from `i` to `j` of exact weight `w` exists if and only if a valley path of `G²` from `i` to `j` of exact weight `w` exists. Because the entry `A(G²)[i, j]` takes the minimum over walks of length at most `2`, a cheaper 2-edge detour can overwrite a heavier direct edge: on the 3-vertex DAG `0 → 1` (weight `10`), `0 → 2` (weight `1`), `2 → 1` (weight `1`) (`propValleyCounterexampleMatrix`), the simple proper path `0 → 1` has weight `10` in `G`, while every valley walk from `0` to `1` in `G²` has weight `2 ≠ 10`.
   - **Counterexample**: `Papers.arxiv_2404_08173.lem_propvalley_literal_counterexample` (`ValleyReduction.lean`).
   - **Repair**: The intended application in Section 5.2 only needs equality of minimum weights. `Papers.arxiv_2404_08173.exists_valley_sq_le_of_proper`, `exists_proper_of_valley_sq`, and `isGLB_properPath_iff_valleyPath_sq` prove that under `NoNegCycle W`, the minimum weight (`IsGLB`) of a proper path from `i` to `j` in `G` equals the minimum weight of a valley path from `i` to `j` in `G²`.

4. **Algorithm 4 (`alg:complete`, `main.tex:722–767`)**: To prove Theorem 5.2 (`thm:easy`), the paper proposes computing minimum valley paths in `G²` via `⌈log₂ n⌉` iterations of `V_l = APSP(DescendingValley) ⊙ APSP(AscendingValley)`, based on the claim (`main.tex:728`) that concatenating ascending and descending valley paths yields a valley path. However, `APSP(AscendingValley)` from `i` to `j` (`i < j`) permits intermediate vertices `v` satisfying `i < v < j`, violating the valley condition `v ≤ min(i, j)`. On the 4-vertex unit-weight DAG `0 → 1 → 3 → 2` (`alg4CounterexampleMatrix`), `ijkMatrix W 0 2 = ∞` (no proper-then-increasing walk reaches `2` from `0`), whereas `A(G²)[0, 1] = 1` and `A(G²)[1, 2] = 2` allow `APSP(AscendingValley)` to chain `0 → 1 → 2` through `1 > 0`, giving `paperAlg4 W 0 2 = 3`.
   - **Counterexample**: `Papers.arxiv_2404_08173.paperAlg4_counterexample` (`ValleyReduction.lean`).
   - **Repair**: Theorem 5.2 (`thm:easy`) and Theorem 1.3 (`thm:complete`) remain true—in fact without any extra `log n` factor—via a tropical Schur-complement divide-and-conquer recursion (`LowerPrefix.lean`, `SubcubicEquiv.lean`). Padding `H = sqGraph W` to `N = 2 ^ ⌈log₂ n⌉`, `lowerPrefixRec` computes `IsLowerPrefixDist H D` (minimum walks from `i` to `j ≤ i` with interior vertices `< i`) by eliminating the lower half `L = {0, ..., 2^k - 1}` into the Schur complement `H'_R = H_RR + (H_RL ⊙ APSP(H_LL)) ⊙ H_LR`, recursing on `H_LL` and `H'_R`, and setting `D_RL = D_RR ⊙ (H_RL ⊙ APSP(H_LL))` (`isLowerPrefixDist_block`). Masking `D ⊙ H` to `i ≤ j` gives exact minimum valley paths in `G²` (`isGLB_valley_of_lowerPrefixDist`), multiplying by `APSP(upperStrict W)` gives the exact upper triangle of `ijkMatrix W` (`upperAnswer_eq_ijkMatrix`), and applying the same reduction to `Wᵀ` gives the lower triangle (`eval_incorrectApspViaApsp_eq_ijkMatrix`, `cost_incorrectApspViaApsp_le_rpow`).
