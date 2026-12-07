# Hilbert Functions and Low-Degree Randomness Extractors

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Hilbert Functions and Low-Degree Randomness Extractors*
(`arXiv:2405.10277`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`, `admit`, or `native_decide`. All declarations live under
`namespace Papers.arxiv_2405_10277` and are re-exported by `Papers/arxiv-2405.10277.lean`.

Two boundary-hypothesis sharpenings in Section 8 (`thm:extrForSources` bullets 3–4 and
`thm:extr-multi-output`) are documented in [Formalization Notes](#formalization-notes) together
with compiling counterexample theorems and sharp repaired theorems.

## Source & Attribution

- **Title**: *Hilbert Functions and Low-Degree Randomness Extractors*
- **Author(s)**: Alexander Golovnev, Zeyu Guo, Pooya Hatami, Satyajeet Nagargoje, Chao Yan
- **Copyright**: Copyright © 2024 Alexander Golovnev, Zeyu Guo, Pooya Hatami, Satyajeet Nagargoje, Chao Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.10277 (`arXiv:2405.10277v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv-2405.10277/Defs.lean` | Finite grids, lexicographic initial/final segments, Hilbert functions, standard monomials, degree-`d` closure, structured sources, dispersers, extractors |
| `Papers/arxiv-2405.10277/HilbertStandardMonomials.lean` | Standard monomial basis (`lem:standard-cardinality`), realizability (`lem:realizable`), grid characterization (`lem:minimum-of-hilbert`, `cor:characterization`, `cor:hH`, `lem:A-to-F`) |
| `Papers/arxiv-2405.10277/DownClosedGrid2D.lean` | Down-closed complement lemmas (`lem:delta`, `lem:DeltaM`) and 2D Clements–Lindström base case |
| `Papers/arxiv-2405.10277/DownClosedGrid.lean` | General Clements–Lindström theorem (`thm:general-BD`), Beelen–Datta shadow theorem (`thm:BD`), cube Hilbert bounds (`thm:hilbertbound`, `cor:boundsOnHilbert`) |
| `Papers/arxiv-2405.10277/BooleanContiguous.lean` | Direct Boolean contiguous-block lemmas (`Lem:number of small HW`, `lem:first k strings-low hamming weight-binary case`) |
| `Papers/arxiv-2405.10277/DegreeClosure.lean` | Full-cube Hilbert function, Nie–Wang bound (`thm:Nie-Wang`), tight closure bound and tightness (`thm:tight-bound-cl`, `thm:closure-tightness`), `cor:bound-span`, Examples 1.8–1.9 |
| `Papers/arxiv-2405.10277/InputReduction.lean` | Self-contained affine subspace input reduction (`lem:inpRedForDisp`, `thm:inputRedExtr`) |
| `Papers/arxiv-2405.10277/SourceCounting.lean` | Counting bounds for local, decision-forest, polynomial, and `AC[⊕]` circuit sources (`prop:countingSources`, `prop:countPolys`) |
| `Papers/arxiv-2405.10277/AffineComposition.lean` | Closure of degree-`ℓ` polynomial maps and `AC[⊕]` circuits under affine precomposition |
| `Papers/arxiv-2405.10277/Dispersers.lean` | Low-degree dispersers (`thm:pr-nonconst`, `cor:disp`, `cor:localdisperser`, `thm:dispPolys`, `thm:dispCkts`) |
| `Papers/arxiv-2405.10277/FullHilbertCover.lean` | Full-Hilbert random subset probability and point-inclusion bounds (`clm:probability-good subset`, `clm:probability-x-in-good-subset`) |
| `Papers/arxiv-2405.10277/FixedSourceExtractor.lean` | Chernoff/Hoeffding recalls, low-degree correlation bound (`thm:intro-correlationbound`), fixed-source extractor (`thm:main-extractor`) |
| `Papers/arxiv-2405.10277/Extractors.lean` | Convex-combination stability and single-bit extractors for small families (`thm:extr` / `thm:intro-extractor`) |
| `Papers/arxiv-2405.10277/StructuredExtractors.lean` | Single-bit extractors for local, decision-forest, polynomial, and `AC[⊕]` circuit sources (`thm:extrForSources`) |
| `Papers/arxiv-2405.10277/MultiOutputExtractors.lean` | Multi-output low-degree extractors (`thm:extr-multi-output`, both repaired regimes) |
| `Papers/arxiv-2405.10277/Counterexamples.lean` | Compiling sharpness counterexamples for the two Section 8 notes and concrete non-vacuity witnesses |

## Theorem Index

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2405_10277.*`) |
| :--- | :--- |
| Def. 1.1 (`def:Span`, L102) | `degClosure` |
| Def. 2.1 (`def:h`, L394) | `minDownClosedWeightLe`, `minCubeWeightLe` |
| Thm. 2.2 (`chernoff`, L440) | `chernoff_bound` (recalled from `Cslib.Probability.PMF`) |
| Thm. 2.3 (`hoeffding`, L448) | `hoeffding_bound` (recalled from `Cslib.Probability.PMF`) |
| Def. 2.4–2.6 (`def:sources`, L457–493) | `IsConvexComb`, `IsCloseToConvexComb`, `IsLocalSource`, `IsDecisionForestSource`, `IsDegreeSource`, `IsACPlusCircuitSource` |
| Prop. 2.7 (`prop:countingSources`, L498) | `card_localSources_le`, `card_decisionForestSources_le` |
| Prop. 2.8 (`prop:countPolys`, L519) | `card_degreeMaps_le`, `card_acPlusCircuitMaps_le`, `card_acPlusCircuitMaps_pow_le` |
| Def. 2.9–2.10 (L535–541) | `IsDisperserFor`, `IsDisperser`, `IsBitExtractorFor`, `IsBitExtractor`, `IsDetExtractorFor`, `IsDetExtractor` |
| Def. 2.11–2.15 (L551–577) | `hilbertFunc`, `IsDegreeCompatible`, `stdMonomials`, `stdMonomialsLe` |
| Lem. 2.16 (`lem:standard-cardinality`, L600) | `card_stdMonomials_eq`, `hilbertFunc_eq_card_stdMonomialsLe` |
| Lem. 3.1 (`lem:realizable`, L631) | `stdMonomials_sigmaGrid` |
| Lem. 3.2 (`lem:minimum-of-hilbert`, L663) | `min_hilbertFunc_eq_min_monomials` |
| Cor. 3.3 (`cor:characterization` / `prop:hilbert`, L698) | `min_hilbertFunc_eq_minDownClosedWeightLe` |
| Cor. 3.4 (`cor:hH`, L713) | `hilbertFunc_ge_minCubeWeightLe` |
| Lem. 3.5 (`lem:A-to-F`, L723) | `hilbertFunc_sigmaGrid`, `phiEquiv`, `sigmaA` |
| Thm. 4.1 (`thm:hilbertbound`, L784) | `minCubeWeightLe_eq` |
| Cor. 4.2 (`cor:boundsOnHilbert` / `thm:intro-main-hilbert-1`, L791) | `min_hilbertFunc_fq_eq`, `hilbertFunc_ge_card_weightLe_cubeLexInit`, `hilbertFunc_f2_ge_chooseLe` |
| Lem. 4.3 (`Lem:number of small HW`, L835) | `card_weightLe_le_cubeLexInit_of_isContiguous` |
| Lem. 4.4 (`lem:first k strings-low hamming weight-binary case`, L891) | `card_weightLe_le_weightLt_cubeLexInit_of_disjoint` |
| Thm. 4.5 (`thm:general-BD`, L987) | `card_weightLe_lexInit_le`, `minDownClosedWeightLe_eq` |
| Thm. 4.6 (`thm:BD`, L1001) | `card_upClosure_lexFinalWeightLe_le` |
| Lem. 4.7 (`lem:delta`, L1008) | `downCompl_spec` |
| Lem. 4.8 (`lem:DeltaM`, L1026) | `downCompl_lexFinalWeightLe_eq_lexInit` |
| Lem. 5.1 (L1119) | `hilbertFunc_univ_eq_monomialCount` |
| Thm. 1.5 (`thm:Nie-Wang`, L191) | `card_degClosure_mul_hilbertFunc_univ_le`, `card_degClosure_le_nie_wang` |
| Thm. 5.2 (`thm:tight-bound-cl` / `introthm:tight-bound-cl`, L1163) | `card_degClosure_le_closureBound`, `closureBound_eq_piecewise` |
| Thm. 5.3 (`thm:closure-tightness`, L1199) | `exists_degClosure_eq_closureBound`, `tight_bound_degClosure_summary` |
| Cor. 1.7 (`cor:bound-span`, L215) & Ex. 1.8–1.9 (L225–243) | `card_degClosure_lt_pow`, `card_degClosure_lt_two_pow`, `monomialCount_one`, `monomialCount_of_le` |
| Thm. 6.1 (`thm:pr-nonconst`, L1265) | `prob_eval_eq_fun_le`, `uniform_eval_restrict_of_hilbertFunc_eq_card` |
| Cor. 6.2 (`cor:disp` / `thm:cor-disp-small`, L1287) | `prob_isDisperser_ge` |
| Cor. 6.3 (`cor:localdisperser`, L1327) | `exists_disperser_localSources`, `exists_disperser_decisionForestSources` |
| Lem. 6.4 (`lem:inpRedForDisp`, L1369) | `inputReduction_dispersers` |
| Thm. 6.5 (`thm:dispPolys`, L1405) | `exists_disperser_degreeSources`, `exists_disperser_degreeSources_sqrt` |
| Thm. 6.6 (`thm:dispCkts`, L1437) | `exists_disperser_acPlusCircuitSources` |
| Claim 7.1 (`clm:probability-good subset`, L1655) | `prob_good_subset_ge` |
| Lem. 7.2 (`clm:probability-x-in-good-subset`, L1673) | `prob_mem_good_subset_bounds` |
| Thm. 1.16 (`thm:intro-correlationbound`, L339) | `prob_lowDegree_correlation_bound` |
| Thm. 7.3 (`thm:main-extractor` / `thm:intro-extractor-fixedsource`, L1715) | `prob_isBitExtractorFor_ge` |
| Thm. 8.1 (`thm:extr` / `thm:intro-extractor`, L1849) | `prob_isBitExtractor_convex_ge` |
| Thm. 8.2 (`thm:inputRedExtr`, L1878) | `inputReduction_extractors` |
| Thm. 8.3 (`thm:extrForSources` / `thm:intro-extrForSources`, L1886) | `exists_bitExtractor_localSources`, `exists_bitExtractor_decisionForestSources`, `exists_bitExtractor_degreeSources`, `exists_bitExtractor_acPlusCircuitSources` |
| Thm. 8.4 (`thm:extr-multi-output`, L1912) | `prob_isDetExtractor_multiOutput_ge`, `prob_isDetExtractor_multiOutput_quarter_ge` |

## Formalization Notes

1. **Degree threshold for polynomial and circuit extractors (`thm:extrForSources`, `main.tex:1886–1894`, `arXiv:2405.10277`)**:
   In `main.tex:1886`, Theorem 8.3 is stated for all integers `ℓ, d ≥ 1`, with min-entropy thresholds `k ≥ (3^ℓ n)^{6 / (d - 2ℓ)}` for degree-`ℓ` polynomial sources (bullet 3) and `k ≥ 3 n^{4(ℓ + 1) / (d - 4)}` for `n^ℓ`-size `AC[⊕]` circuit sources (bullet 4). When `d ≤ 2ℓ` (bullet 3) or `d ≤ 4` (bullet 4), the exponents in those thresholds are undefined or negative, making the min-entropy condition vacuous while no low-degree extractor exists.
   - **Compiling counterexample**: `Papers.arxiv_2405_10277.counterexample_extrForSources_small_deg` proves under standard Lean axioms that at `d = 1, ℓ = 1` and for every `n ≥ 2`, every degree-1 polynomial `p ∈ F2Poly n 1` is constant on an explicit min-entropy-`(n - 1)` distribution that is simultaneously a degree-1 polynomial source and a size-`n` `AC[⊕]` circuit source, giving statistical distance `1/2` to uniform.
   - **Repaired formalizations**: `Papers.arxiv_2405_10277.exists_bitExtractor_degreeSources` adds the sharp positivity hypothesis `2 * ℓ < d` and `Papers.arxiv_2405_10277.exists_bitExtractor_acPlusCircuitSources` adds `4 < d`. Bullets 1 and 2 (`exists_bitExtractor_localSources` and `exists_bitExtractor_decisionForestSources`) hold without restriction for all `ℓ, d ≥ 1`.

2. **Output-length regime for multi-output extractors (`thm:extr-multi-output`, `main.tex:1912–1919`, `arXiv:2405.10277`)**:
   In `main.tex:1912`, Theorem 8.4 is stated for all `t < k` with single-bit error `ε = (2d / k^{1/4})^d + ε' ≤ 1/4` and success probability at least `1 - |𝒳| · exp(3n + t + 1 - 30 (k - 2t)^{d/2} / n²)`. As shown in the proof (`main.tex:1923–1931`), conditioning on each output bit reduces min-entropy by `2`, so the `t`-th step requires residual min-entropy `k - 2t ≥ 5 log₂ n` and either the residual error parameter `(2d / (k - 2t)^{1/4})^d + ε'` or the quarter-entropy regime `4t ≤ k`.
   - **Compiling counterexample**: `Papers.arxiv_2405_10277.counterexample_extrMultiOutput_large_t` proves under standard Lean axioms that at `d = 8, k = n, t = n - 1, 𝒳 = 𝒴 = {U_n}, ε' = 0` (which satisfies all literal hypotheses of `thm:extr-multi-output`, including `t < k`, `k ≥ 5 log₂ n`, `ε ≤ 1/4`, and even `(k - 2t)^{d/2} = (2 - n)^4 = (n - 2)^4 > 0`), 4-wise independence and fourth-moment anticoncentration force the probability of obtaining a `(t ε)`-extractor to be at most `227/255` for all `n ≥ 2^40`, strictly below the literal claimed lower bound `1 - exp(4n - 30 (n - 2)^4 / n²)`.
   - **Repaired formalizations**: Both natural sharpenings are proved unconditionally under standard Lean axioms: `Papers.arxiv_2405_10277.prob_isDetExtractor_multiOutput_ge` (under `k - 2t ≥ 5 log₂ n` with `ε = (2d / (k - 2t)^{1/4})^d + ε' ≤ 1/4`) and `Papers.arxiv_2405_10277.prob_isDetExtractor_multiOutput_quarter_ge` (under `4t ≤ k` and `k - 2t ≥ 5 log₂ n` with the literal `ε = (2d / k^{1/4})^d + ε' ≤ 1/4`).

3. **Concrete non-vacuity and upstream reuse**:
   Joint-hypothesis non-vacuity witnesses on concrete intended-domain objects are compiled in `Papers.arxiv_2405_10277.nonvacuity_hilbert_and_closure`, `Papers.arxiv_2405_10277.nonvacuity_fullHilbert_cover`, and `Papers.arxiv_2405_10277.nonvacuity_multiOutput_extractors`. The formalization directly reuses upstream `Mathlib`, `Cslib.Probability.PMF` (min-entropy, Chernoff and Hoeffding bounds, uniform distributions), `Cslib.Circuits` (Boolean unbounded-fan-in `AC[⊕]` circuits), and `CslibFrontier.Probability` (statistical distance, `PMF.filter`, event probability helpers).
