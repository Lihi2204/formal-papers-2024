# Computing String Covers in Sublinear Time (`arXiv:2409.14559`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of Jakub Radoszewski and Wiktor Zuba,
*"Computing String Covers in Sublinear Time"* (`arXiv:2409.14559`), proved unconditionally under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and
zero external theorem axioms.

## Source & Attribution

- **Title**: *Computing String Covers in Sublinear Time*
- **Author(s)**: Jakub Radoszewski, Wiktor Zuba
- **Copyright**: Copyright © 2024 Jakub Radoszewski, Wiktor Zuba (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.14559 (`arXiv:2409.14559v1`); DOI: https://doi.org/10.1007/978-3-031-72200-4
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse (`Mathlib`, `Cslib`, `CslibFrontier`)

All definitions and theorems build on canonical upstream carriers rather than duplicating standard
machinery:

- **Word RAM model & bit-packed arrays**: `Cslib.DataStructure.Dictionary.WordRAM.Model`
  (`Program .standard`, `¬prog.ReadsWidth`, `State`, `Runs`, `Executes`),
  `Cslib.DataStructure.Dictionary.WordRAM.Memory` (`Memory.Prog`, `Realizes .exact`, `realize`),
  and `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray` (`readPacked`, `writePacked`,
  `packedWords`).
- **String periodicity & LCP**: `Cslib.Algorithms.Lean.KMP` (`IsPeriod`, `minPeriod`,
  `maxBorderLen`, `IsProperBorderLen`) and `CslibFrontier.Foundations.Data.List.CommonPrefix`
  (`List.lcpLen`).
- **Query complexity & de Bruijn sequences**: `Cslib.Algorithms.Lean.Query.FreeM` (`FreeM`,
  `FreeM.eval`, `FreeM.countQueries`) and
  `CslibFrontier.Foundations.Combinatorics.Multidigraph.BEST` (`natCard_isEulerianCircuit`).

## Formalization Notes

Every compiled claim in `main.tex` (`arXiv:2409.14559`) is
formalized under standard Lean axioms. Three minor discrepancies in compiled intermediate
statements are documented below with public compiling counterexamples and sharp repairs that
preserve all downstream theorems:

1. **Three Squares Lemma (`\label{lem:3sq}`, `main.tex:195-197`, `arXiv:2409.14559`)**:
   The compiled lemma writes the strict inequality `|Z| > |X| + |Y|` for primitively rooted square
   prefixes `X²`, `Y²`, `Z²` with `|X| < |Y| < |Z|`. Equality `|Z| = |X| + |Y|` can hold:
   `Papers.arxiv_2409_14559.three_squares_strict_disproof` (`Periodicity.lean`) proves under
   standard Lean axioms that `U = 01010010101001` has primitively rooted square prefixes
   `X² = (01)²`, `Y² = (01010)²`, and `Z² = (0101001)²` with `|X| = 2 < |Y| = 5 < |Z| = 7 = |X| + |Y|`.
   The sharp inequality `|X| + |Y| ≤ |Z|` (Crochemore–Rytter 1995) is proved in
   `Papers.arxiv_2409_14559.three_squares_lemma` and suffices unchanged for the `O(log n)`
   count of primitively rooted square prefixes (`primSquarePrefixHalves_length_le`) and Theorem 2
   (`cover_array_sublinear_ds`).

2. **Short-Covers Characterization Claim (`main.tex:281-283`, `arXiv:2409.14559`)**:
   The compiled claim inside the proof of `\label{lem:short}` states that for `i ∈ [1 .. c]`,
   `C = T[0 .. i)` covers `T` iff `C` is a border of `T` and occurrences of `C` in every
   length-`3c` aligned factor `S ∈ F` cover the middle length-`c` part of `S`. Because those
   middle parts only cover `[c .. n - c)`, positions in `[i .. c)` (and symmetrically
   `[n - c .. n - i)`) can remain uncovered when `i < c`. Concretely,
   `Papers.arxiv_2409_14559.short_cover_claim_disproof` (`ShortCovers.lean`) proves under
   standard Lean axioms that for `T = 01 0^{4096}` (`n = 4098`, `c = ⌊(log₂ 4098)/6⌋ = 2`,
   `i = 1`), `C = [0]` is a border covering every aligned middle block yet fails to cover
   position `1`. The exact repaired equivalence adding coverage of `[0 .. c)` inside `T[0 .. 2c)`
   and `[c .. 3c)` inside `T[n - 3c .. n)` is proved in
   `Papers.arxiv_2409_14559.short_cover_iff_repaired` and realized by the sublinear-time Word
   RAM short-covers algorithm (`shortCoversCoreProg_spec`, `short_covers_sublinear_time`).

3. **Example `\label{ex:ababa}` (`main.tex:340-342`, `arXiv:2409.14559`)**:
   For `T = a^(2m) b a^(3m) b a^(2m)` (`m ≥ 1`, length `7m + 2`), the compiled example states that
   all prefixes of length at least `2m + 1` are aperiodic. In fact, every prefix of length
   `ℓ ∈ [6m + 2 .. 7m + 2]` has period `3m + 1` with `2(3m + 1) ≤ ℓ`. Concretely,
   `Papers.arxiv_2409_14559.ex_ababa_aperiodic_disproof` (`FibonacciCovers.lean`) proves
   periodicity for every `ℓ ∈ [6m + 2 .. 7m + 2]`, `ex_ababa_aperiodic_prefixes` proves exact
   aperiodicity on `[2m + 1 .. 6m + 1]`, and `ex_ababa_coverArray` proves the stated proper-cover
   values `Cov_T[6m + 2 + k] = 3m + 1 + k` for `0 ≤ k ≤ m`.

4. **Unconditional Word RAM realization without external IPM axioms**:
   Rather than postulating the cited packed IPM / Period Query structure (`\label{thm:IPM}`,
   `main.tex:300-302`, Kociumaka et al.) as an axiom, `\label{lem:long}` and `\label{thm:main1}`
   are proved unconditionally under standard Lean axioms via a direct Word RAM implementation
   (`LongCovers.lean`, `SublinearCovers.lean`) combining sparse-Z doubly-linked-list cover
   filtering (`LongCoversOccs`, `LongCoversZ`, `SparseZDLL`, `SparseZCovers`) for aperiodic
   prefixes with maximal period-run analysis (`LongCoversPerExt`, `LongCoversRuns`,
   `LongCoversFilter`, `LongCoversCases`) for periodic prefixes. The real-valued asymptotic bridge
   `sublinear_nat_le_real_logb` (`SublinearCoversHelpers.lean`) proves
   `((n * charBits σ / max 1 (Nat.log 2 n) : ℕ) : ℝ) ≤ 4 * (n / Real.logb σ n)` for all
   `2 ≤ n`, `2 ≤ σ`.

## Module Overview

- `Papers/arxiv_2409_14559.lean`: umbrella export of all 32 submodules.
- `Defs.lean`, `Periodicity.lean`, `BorderProgressions.lean`: core stringology definitions, Fine–Wilf,
  Three Occurrences, Three Squares (disproof + sharp repair), and `O(log n)` AP representations of
  borders and covers.
- `FibonacciCovers.lean`: Example `\label{ex:ababa}` (disproof + exact range + cover array),
  Theorem `\label{thm:fib}`, and Corollary `\label{cor}`.
- `CoverArrayStruct.lean`, `CoverArrayDS.lean`: structural decomposition of `Cov_T` via primitively
  rooted square prefixes and Theorem `\label{thm:online}` (`cover_array_sublinear_ds`).
- `PillarModel.lean`, `PillarLowerBound.lean`: binary de Bruijn sequences via BEST, six PILLAR
  primitives, adversary morphism, Theorem `\label{thm:main2}` (`pillar_superprimitive_lower_bound`,
  `pillar_prefix_cover_lower_bound`, `pillar_shortest_cover_lower_bound`), and the Section 3 PILLAR
  upper-bound Remark (`pillar_longCovers_upper_bound`).
- `PackedPrimitives.lean`, `PackedBitmask.lean`, `PackedBoolTransform.lean`: bit-packed Word RAM
  primitives and Section 1 packed Boolean array conversion (`covers_to_packed_bool_array`).
- `DyadicAPBuf.lean`, `DyadicAPOps.lean`, `ShortCovers.lean`, `RadixSort.lean`, `SparseZDLL.lean`,
  `LinearZ.lean`, `SparseZCovers.lean`, `LinearCovers.lean`: dyadic AP buffer, repaired short-cover
  checker, radix sort, sparse Z-array and doubly linked list cover machinery, and linear-time
  small-`n` fallback.
- `LongCoversTables.lean`, `LongCoversOccs.lean`, `LongCoversLcp.lean`, `LongCoversPerExt.lean`,
  `LongCoversZ.lean`, `LongCoversRuns.lean`, `LongCoversHelpers.lean`, `LongCoversFilter.lean`,
  `LongCoversCases.lean`, `LongCovers.lean`: unconditional Word RAM long-covers algorithm.
- `SublinearCoversHelpers.lean`, `SublinearCovers.lean`: headline Word RAM theorems
  (`all_covers_sublinear_time`, `short_covers_sublinear_time`, `long_covers_sublinear_time`) and
  `sublinear_nat_le_real_logb`.
- `HeadlineWitnesses.lean`: unconditional non-degenerate joint-hypothesis witnesses instantiating
  all headline theorems.

## Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `thm:main1` (`main.tex:109-111`) | `Papers.arxiv_2409_14559.all_covers_sublinear_time`, `sublinear_nat_le_real_logb` | Source: packed length-`n` string `T` over `[0, σ)` on a `w ≥ log₂ n`-bit Word RAM. Lean: `1 ≤ T.length`, `1 ≤ σ`, `∀ a ∈ T, a < σ`, `Nat.log 2 T.length + 6 ≤ w`, `σ ≤ 2 ^ (w - 1)` (constant `+6` word-width slack, standard Word RAM). | Exact width-blind `Program .standard r` (`¬prog.ReadsWidth`) halting on `encodePackedText σ w T` in `O(n * charBits σ / max 1 (Nat.log 2 n) + 1)` (`O(n / Real.logb σ n)`) steps, outputting `≤ Nat.log 2 n + 1` disjoint APs representing `coverLengths T`. | Canonical `Cslib` Word RAM `Program .standard`, `BitPackedArray`, `ArithProg`, `RepresentsSet`, `coverLengths`. | Joint non-degenerate witness `headline_wordRAM_witness` (`T = abaababa`, `n = 8, σ = 2, w = 10`); unconditional under standard Lean axioms; zero `sorry` or external axioms. | `FAITHFUL` |
| Section 1 packed Boolean transform (`main.tex:113`) | `Papers.arxiv_2409_14559.covers_to_packed_bool_array` | Source: `Covers(T)` representation of `O(log n)` APs on `[1 .. n]`. Lean: `1 ≤ n`, `Nat.log 2 n + 6 ≤ w`, `aps.length ≤ 2 * (Nat.log 2 n + 1)`, valid AP bounds in `[1 .. n]`, total span `≤ 4 * n`. | Width-blind `Program .standard r` halting in `O(n / max 1 (Nat.log 2 n) + 1)` steps with 1-bit packed output `readPacked outPtr 1 w y.mem (ℓ - 1) = 1 ↔ ∃ ap ∈ aps, ℓ ∈ ap.toFinset`. | Canonical `Program .standard`, `BitPackedArray.readPacked`, `ArithProg`, `encodeArithProgs`. | Jointly instantiated on `n = 8, w = 10, aps = [⟨3,0,1⟩, ⟨8,0,1⟩]` in `headline_wordRAM_witness`; exact bit equivalence checked on `[1 .. n]`. | `FAITHFUL` |
| `thm:online` (`main.tex:145-147`) | `Papers.arxiv_2409_14559.cover_array_sublinear_ds` | Source: length-`n` text `T` over alphabet size `σ`, query `ℓ ∈ [1 .. n]`. Lean: `1 ≤ T.length`, `Nat.log 2 T.length + 6 ≤ w`, `1 ≤ ℓ ≤ T.length`. | Width-blind `Program .standard r` and static `ds : List ℕ` of length `≤ C_space * n * (charBits σ + log₂(log₂ n + 2) + 1) / max 1 (log₂ n) + 20` returning `coverArray T ℓ` in `≤ Q_time` (`O(1)`) steps. | Canonical `Program .standard`, `Executes`, `coverArray`, `charBits`, `primSquarePrefixHalves`. | Jointly instantiated in `headline_wordRAM_witness` querying `ℓ = 8` on `abaababa` (`coverArray T 8 = 3`); unconditional under standard Lean axioms. | `FAITHFUL` |
| `thm:main2` & consequence (`main.tex:174-182`) | `Papers.arxiv_2409_14559.pillar_superprimitive_lower_bound`, `pillar_prefix_cover_lower_bound`, `pillar_shortest_cover_lower_bound` | Source: any correct PILLAR algorithm for superprimitivity, prefix-cover testing, or shortest cover on binary strings of length `n`. Lean: `alg` as `FreeM PillarOp` satisfying `hcorrect` against `pillarOracle [T]` on all nonempty `T : List Bool`. | For every `N`, there exist `n ≥ N` and binary `T` (`|T| = n`) forcing `≥ n / (540 * Real.log n)` (`Ω(n / log n)`) PILLAR operations. | Canonical `Cslib` `FreeM`, six-op `PillarOp`, `pillarOracle`, binary de Bruijn sequences via `CslibFrontier` BEST theorem, `IsSuperprimitive`, `IsCover`, `shortestCoverLen`. | Concrete `FreeM PillarOp` algorithms (`pillarReadAll`) proved to satisfy `hcorrect` and instantiated at `N = 100` in `headline_pillar_witness`; zero vacuity. | `FAITHFUL` |
| `perlemma` (`main.tex:189-191`) | `Papers.arxiv_2409_14559.fine_and_wilf`, `fine_and_wilf_strong` | Source: `p, q > 0`, periods of `U`, `p + q ≤ |U|`. Lean: `0 < p`, `0 < q`, `p + q ≤ U.length` (and sharper `p + q - gcd p q ≤ U.length`), `IsPeriod U p`, `IsPeriod U q`. | `IsPeriod U (Nat.gcd p q)`. | Canonical `Cslib.Algorithms.Lean.KMP.IsPeriod` on universe-polymorphic `List α`. | Exact binder match; `fine_and_wilf_strong` generalizes to the sharp Fine–Wilf threshold; zero junk values. | `GENERALIZES` |
| `lem:3sq` (`main.tex:195-197`) | `Papers.arxiv_2409_14559.three_squares_strict_disproof`, `three_squares_lemma`, `primSquarePrefixHalves_length_le` | Source: primitively rooted square prefixes `X², Y², Z²` of `U` with `|X| < |Y| < |Z|`. Lean: `three_squares_lemma` needs only `IsPrimitive X`, `(X++X) <+: U`, `(Y++Y) <+: U`, `(Z++Z) <+: U`, `|X| < |Y| < |Z|`. | Literal `|Z| > |X| + |Y|` refuted by `three_squares_strict_disproof` (`U = 01010010101001`); sharp `|X| + |Y| ≤ |Z|` proved in `three_squares_lemma` and yields `≤ 2 * log₂ n + 2` square prefixes. | `IsPrimitive`, `List.IsPrefix`, `primSquarePrefixHalves` on polymorphic `List α`. | Counterexample satisfies all standing and local hypotheses (`IsPrimitive X, Y, Z`) under standard Lean axioms; all downstream uses preserved. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| `lem:short` & Claim (`main.tex:226-228, 281-283`) | `Papers.arxiv_2409_14559.short_covers_sublinear_time`, `short_cover_claim_disproof`, `short_cover_iff_repaired` | Source: packed length-`n` string `T`, `c = ⌊(log_σ n)/6⌋`. Lean: same Word RAM hypotheses as `thm:main1`; Claim disproof uses `T = 01 0^{4096}`, `c = 2, i = 1`; repair adds `1 ≤ c, 3c ≤ n, 1 ≤ i ≤ c`. | Computes `SCovers(T)` in `O(n / log_σ n)` Word RAM time; literal middle-only Claim refuted by `short_cover_claim_disproof` and repaired with prefix/suffix windows in `short_cover_iff_repaired`. | `Program .standard`, `shortCoverLengths`, `OccursAt`, `subword`, `ArithProg`, `RepresentsSet`. | Counterexample satisfies all Claim hypotheses (`c = 2`, `1 ≤ i ≤ c`, border, every aligned middle block covered) under standard Lean axioms; algorithm jointly witnessed in `headline_wordRAM_witness`. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| `lem:long` (`main.tex:304-306`) | `Papers.arxiv_2409_14559.long_covers_sublinear_time` | Source: packed length-`n` string `T`, `c = ⌊(log_σ n)/6⌋`. Lean: same Word RAM hypotheses as `thm:main1`. | Width-blind `Program .standard r` computing `≤ Nat.log 2 n + 1` disjoint APs representing `longCoverLengths T c` in `O(n / log_σ n)` Word RAM time, unconditionally without external IPM axioms. | `Program .standard`, `longCoverLengths`, `ArithProg`, `RepresentsSet`, `BitPackedArray`. | Jointly instantiated in `headline_wordRAM_witness`; unconditional under standard Lean axioms. | `FAITHFUL` |
| PILLAR long-covers Remark (`main.tex:331-333`) | `Papers.arxiv_2409_14559.pillar_longCovers_upper_bound`, `pillarFindOccs_covers_iff` | Source: dyadic candidate long borders (`> c`, at most 2 per dyadic bucket `[2^j, 2^(j+1))`). Lean: `1 ≤ c`, `lens : List ℕ` with `≤ 2` per dyadic interval, `∀ ℓ ∈ lens, c < ℓ ∧ ℓ ≤ n`. | Exact occurrence finding via `pillarFindOccs` (`pillarFindOccs_covers_iff`) using `≤ 8 * n / c + 2 * (Nat.log 2 n + 1)` (`O(n / c)`) PILLAR `IPM` operations. | `FreeM PillarOp`, `pillarOracle`, `pillarFindOccs`, `ipmAnswer_spec`. | Jointly instantiated on `n = 16, c = 2, lens = [3, 5, 10]` in `headline_pillar_witness`. | `FAITHFUL` |
| `ex:ababa` (`main.tex:340-342`) | `Papers.arxiv_2409_14559.ex_ababa_aperiodic_disproof`, `ex_ababa_aperiodic_prefixes`, `ex_ababa_coverArray` | Source: `T = a^(2m) b a^(3m) b a^(2m)` for `m ≥ 1`. Lean: `ababaWord m`, `1 ≤ m`. | Refutes literal aperiodicity on `[6m + 2 .. 7m + 2]` (period `3m + 1`), proves exact aperiodicity on `[2m + 1 .. 6m + 1]`, and proves `coverArray (ababaWord m) (6m + 2 + k) = 3m + 1 + k` (`0 ≤ k ≤ m`). | `ababaWord`, `IsPeriodic`, `IsAperiodic`, `coverArray`. | Disproof holds for every `m ≥ 1` and `ℓ ∈ [6m + 2 .. 7m + 2]` under standard Lean axioms; exact cover array verified. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| `thm:fib` (`main.tex:350-359`) | `Papers.arxiv_2409_14559.fib_coverArray_theorem`, `coverArray_fibWord_eq` | Source: infinite Fibonacci word `Fib` (`Fib_0 = b, Fib_1 = a, Fib_m = Fib_{m-1} Fib_{m-2}`), `F_k = |Fib_k|`, `ℓ ≥ 1`. Lean: exact matching `fibWord`, `fibLen`, `infFibPrefix`. | Exact six-clause characterization: `ℓ` (`ℓ ≤ 2`), `3` (`F_k`, odd `k ≥ 3`), `5` (`F_k`, even `k ≥ 4`), `ℓ` (`F_k - 1` or `2 F_k - 1`, `k ≥ 4`), and recursion `Cov_Fib[ℓ] = Cov_Fib[ℓ - F_{k-1}]` otherwise. | `fibWord`, `fibLen`, `infFibPrefix`, `shortestCoverLen`, `coverArray`. | Instantiated on `Fib_7` (matching Figure 1 `main.tex:115-141`) in `headline_fibonacci_witness`; exact case partition. | `FAITHFUL` |
| `cor` (`main.tex:379-381`) | `Papers.arxiv_2409_14559.fib_coverArray_distinct_and_superprimitive_theta`, `fib_coverArray_no_consecutive` | Source: `m ≥ 1`, and `ℓ ∈ [5 .. F_m)` for non-consecutiveness. Lean: `1 ≤ m`, `5 ≤ ℓ`, `ℓ < fibLen m`. | Distinct values in `Cov_{Fib_m}` equal superprimitive prefix count and lie in `[m, 2m]` (`Θ(m)`); `coverArray (fibWord m) ℓ + 1 ≠ coverArray (fibWord m) (ℓ + 1)`. | `fibWord`, `fibLen`, `coverArray`, `IsSuperprimitive`. | Instantiated on `m = 7, ℓ = 18` in `headline_fibonacci_witness`; exact equality `card = 2m - 4` proved for `m ≥ 5`. | `FAITHFUL` |
| `lem:3occs` (`main.tex:394-396`) | `Papers.arxiv_2409_14559.three_occurrences_periodic` | Source: `|X| < |Y| < 2|X|` and three distinct occurrences of `X` in `Y`. Lean: `X.length < Y.length`, `Y.length < 2 * X.length`, `i₁ < i₂ < i₃`, `OccursAt X Y i₁/i₂/i₃`. | `IsPeriodic X`. | `OccursAt`, `IsPeriodic` on universe-polymorphic `List α`. | Exact 1:1 binder match; used in `CoverArrayStruct` to bound prefix occurrences in `thm:online`. | `FAITHFUL` |
| Covers `O(log n)` AP structure (`main.tex:102-103`) | `Papers.arxiv_2409_14559.exists_covers_representation_log_aps`, `borders_dyadic_arithProg` | Source: any string `T` of length `n`. Lean: `[DecidableEq α] (T : List α)`. | Existence of `aps : List ArithProg` with `RepresentsSet (coverLengths T) aps` and `aps.length ≤ Nat.log 2 T.length + 1`. | `ArithProg`, `RepresentsSet`, `coverLengths`. | Works for all `T` including empty `T`; exact dyadic border/cover AP characterization. | `FAITHFUL` |
