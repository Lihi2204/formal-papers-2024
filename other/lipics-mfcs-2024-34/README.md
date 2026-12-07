# On the Number of Quantifiers Needed to Define Boolean Functions

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.MFCS.2024.34`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `lipics-mfcs-2024-34` (*On the Number of Quantifiers Needed to Define Boolean Functions*, LIPIcs MFCS 2024, DOI: `10.4230/LIPIcs.MFCS.2024.34`) by Marco Carmosino, Ronald Fagin, Neil Immerman, Phokion G. Kolaitis, Jonathan Lenchner, and Rik Sengupta, verified under standard Lean axioms with zero `sorry`, zero `admit`, and zero `native_decide`.

## Source & Attribution

- **Title**: *On the Number of Quantifiers Needed to Define Boolean Functions*
- **Author(s)**: Marco Carmosino, Ronald Fagin, Neil Immerman, Phokion G. Kolaitis, Jonathan Lenchner, and Rik Sengupta
- **Copyright**: Copyright © Marco Carmosino, Ronald Fagin, Neil Immerman, Phokion G. Kolaitis, Jonathan Lenchner, and Rik Sengupta (retained under CC BY 4.0).
- **Source**: `lipics-mfcs-2024-34`; DOI: https://doi.org/10.4230/LIPIcs.MFCS.2024.34; LIPIcs MFCS 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the published LIPIcs MFCS 2024 article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Main Results

- [`QuantifierNumber.lean`](Papers/lipics_mfcs_2024_34/QuantifierNumber.lean): Quantifier number (`quantifierNumber`), prenex prefix patterns (`Quantifier`, `HasPrefix`, `altPat`, `flipPat`), inequality `quantifierRank_le_quantifierNumber`, and `exists_prenex_hasPrefix_equiv` (building on `CslibFrontier.Logics.FirstOrder.QuantifierRank`).
- [`MultiStructural.lean`](Papers/lipics_mfcs_2024_34/MultiStructural.lean): Pebbled structures (`PebbledStructure`), partial-isomorphism matching pairs (`IsMatchingPair`), explicit Spoiler strategies (`SpoilerStrategy`, **Definition 3**), unmatched-board discarding (`observation2_discard_left`, `observation2_discard_right`, **Observation 2**), pattern equivalence (`lemma4_pattern_iff_prefix`, **Lemma 4**), the fundamental theorem of MS games (`theorem1_fundamental_ms`, **Theorem 1**), and both parallel play theorems (`lemma5_parallel_play`, `lemma6_generalized_parallel_play`, **Lemmas 5 & 6**).
- [`IntervalGames.lean`](Papers/lipics_mfcs_2024_34/IntervalGames.lean): General ordered-interval MS game machinery (`IsFinOrdBoard`, `IsIntervalInstance`), irreducible base games (`interval_forall_1`, `interval_exists_2`, `interval_forall_2`, `interval_forall_3`), interval splitting rules (`claim8_splitting_rules`, **Claim 8**), CMA recurrences (`qForallStar`, `qExistsStar`, `qStar`, `lemma10_cma_recurrences`, **Lemma 10**), and alternating interval separation (`interval_smaller_vs_larger_alt`).
- [`AlternationOneVsAll.lean`](Papers/lipics_mfcs_2024_34/AlternationOneVsAll.lean): Exact-interval one-vs-all alternating game (`IsExactIntervalInstance`, `interval_one_vs_all_alt`), reusable across both linear orders and binary strings.
- [`LinearOrders.lean`](Papers/lipics_mfcs_2024_34/LinearOrders.lean): Linear order structures `L_ord ℓ` over `tauOrd = ⟨<; min, max⟩`, quantifier-rank characterization `theorem7_quantifier_rank` (**Theorem 7**), `lemma9_cma_well_specified` (**Lemma 9**), `not_msl_exists_1_1` (`¬ MSL_{∃,1}(1)`), `theorem11_q_bounds` (**Theorem 11**: `r(ℓ) ≤ q(ℓ) ≤ r(ℓ) + 1`), `theorem12_alternation_smaller_vs_larger` (**Theorem 12**), and `theorem13_alternation_one_vs_all` (**Theorem 13**).
- [`Strings.lean`](Papers/lipics_mfcs_2024_34/Strings.lean): Binary string vocabulary `tauString = ⟨<, S; min, max⟩` and structures `B_str hn w`, **Proposition 14 Upper Bound** (`prop14_one_vs_one_upper`), multi-round existential pebble sequences (`addPebbleSeq`, `duplicatorSeq`, `spoilerWinsPattern_ex_seq`), permutation partitioning (`perm_partition_strategy`), and **Lemma 15** (`lemma15_clog_factorial`).
- [`Prop14Lower.lean`](Papers/lipics_mfcs_2024_34/Prop14Lower.lean): **Proposition 14 Lower Bound** (`prop14_one_vs_one_lower`), establishing the `Nat.log 2 n` lower bound for all `n ≥ 4` via explicit dyadic bit-interval invariants.
- [`StringSeparation.lean`](Papers/lipics_mfcs_2024_34/StringSeparation.lean): Pebbled One-vs-All separation (`pebbled_one_vs_all_win`), permutation-partition parallel play, **Theorem 16** (`theorem16_one_vs_all`), **Theorem 17** (`theorem17_poly_vs_all`), and **Theorem 18** (`theorem18_arbitrary_upper`).
- [`BooleanFunctions.lean`](Papers/lipics_mfcs_2024_34/BooleanFunctions.lean): Definability of Boolean functions (`DefinesBooleanFunction`, `IsSparseFamily`), **Theorem 19** (`theorem19_arbitrary_lower`), **Theorem A** (`theoremA_boolean_functions`), and **Theorem B** (`theoremB_sparse_boolean_functions`).

## Formalization Notes

- Binary strings of length `n ≥ 1` are indexed on `Fin n` (`0` to `n - 1`) with endpoints `.min ↦ ⟨0, hn⟩` and `.max ↦ ⟨n - 1, _⟩`; similarly linear orders `L_ord ℓ` (`ℓ ≥ 1`) have `ℓ + 1` elements (`Fin (ℓ + 1)`) so `max - min = ℓ` matches the paper's edge-count length convention.
- `prop14_one_vs_one_lower` establishes the sharp `Nat.log 2 n` lower bound for every `n ≥ 4` directly by EF-invariant construction on strings with a single `1`-bit at adjacent positions near `n / 2`.
- `theorem17_poly_vs_all` is stated slightly more generally for any `𝒜_sets.card ≤ f n` (covering both sets of exact size `f n` and polynomially sparse Boolean functions under a unified hypothesis).
