# Towards odd-sunflowers: Temperate families and lightnings (`arxiv-2406.18437`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms of Jan Petr and Pavel Turek, *Towards odd-sunflowers: temperate families and lightnings* (`arXiv:2406.18437`, `main.tex`). All paper-level declarations are scoped inside `namespace Papers.arxiv_2406_18437` and built on canonical `Mathlib` and `PaperLib` set-family carriers.

## Formalization Notes

This document notes four minor edge-case discrepancies in the compiled source of Jan Petr and Pavel Turek, *Towards odd-sunflowers: temperate families and lightnings* (`arXiv:2406.18437`, DOI `10.1016/j.jcta.2025.106133`, `main.tex`; the staged `NOTICE` carries identifier `arXiv:2406.18437` without an explicit `vN` revision suffix), all occurring in the introductory background of Subsection 1.1, together with compiling Lean counterexamples and sharp amended statements.

---

### 1. Strict Inequality in the Cited Erdős–Rado Bound (`main.tex`, Subsection 1.1, line 163)

1. **Source location**: `main.tex` (`arXiv:2406.18437`), Subsection 1.1, line 163:
   > "In 1960, Erdős and Rado showed that an $r$-sunflower-free family $\mathcal{F}$ where every set $A \in \mathcal{F}$ satisfies $|A| \le w$ satisfies $|\mathcal{F}| < w! \cdot (r - 1)^w$."
2. **Note**: Equality $|\mathcal{F}| = w! \cdot (r - 1)^w$ is attained at $w = 0$ (where $\mathcal{F} = \{\emptyset\}$ on `Fin 2` has $|\mathcal{F}| = 1 = 0! \cdot (r - 1)^0$) and at $w = 1$ (where $\mathcal{F} = \{\{(0, j)\} : j \in \mathrm{Fin}(r - 1)\}$ on `Fin 1 × Fin (r - 1)` is a family of $r - 1 = 1! \cdot (r - 1)^1$ pairwise disjoint singletons, containing no $r$-sunflower for any $r \ge 3$).
3. **Compiled Lean counterexamples**:
   - `Papers.arxiv_2406_18437.exists_counterexample_erdos_rado_strict_zero` (`Papers/arxiv_2406_18437/SunflowersAndTemperate.lean`)
   - `Papers.arxiv_2406_18437.exists_counterexample_erdos_rado_strict_one` (`Papers/arxiv_2406_18437/SunflowersAndTemperate.lean`)
4. **Formalized statement**:
   - `Papers.arxiv_2406_18437.card_le_factorial_mul_pow_of_not_isRSunflowerOf` (`#ℱ ≤ w ! * (r - 1) ^ w` for all `3 ≤ r` and `w : ℕ`).

---

### 2. Empty Set in Odd-Sunflower-Free Bridges (`main.tex`, Subsection 1.1, lines 171 and 188)

1. **Source location**: `main.tex` (`arXiv:2406.18437`), Subsection 1.1, lines 171 and 188:
   > Line 171: "However, any $3$-sunflower is an odd-sunflower. Thus every family that does not contain an odd-sunflower is guaranteed to be sunflower-free."
   > Line 188: "any set $A$ together with an even sunflower $\mathcal{E} \subseteq \mathcal{P}(A) \setminus \{A\}$ form an odd-sunflower, and thus by Theorem `thm:even`, we need $\mu_{\mathcal{F}}(A) \le |A| + 1$ for all $A \in \mathcal{F}$. Furthermore, as two disjoint sets are considered an odd-sunflower, every family that does not contain an odd-sunflower is intersecting."
2. **Note**: Line 169 defines even-sunflowers and odd-sunflowers as families of *nonempty* sets, whereas lines 171 and 188 do not explicitly exclude $\emptyset$ from the ambient family $\mathcal{F}$. When $\emptyset$ is allowed:
   - $\mathcal{S} = \{\emptyset, \{0\}, \{1\}\}$ on `Fin 2` is a $3$-sunflower (`IsRSunflowerOf 3 𝒮`) with empty core, yet not an odd-sunflower (`¬ IsOddSunflower 𝒮`).
   - $\mathcal{F} = \{\emptyset, \{0\}\}$ on `Fin 2` is odd-sunflower-free (`IsOddSunflowerFree ℱ`), yet is not intersecting (since $\emptyset \cap \{0\} = \emptyset$) and attains `layerSubDeg ℱ {0} = 2 = #{0} + 1` rather than the tighter bound `≤ #A` that holds when $\emptyset \notin \mathcal{F}$.
   - Even when $\emptyset \in \mathcal{F}$ is permitted, `IsOddSunflowerFree` still implies both classical $3$-sunflower-freeness and $1$-temperateness (`layerSubDeg ℱ A ≤ #A + 1`).
3. **Compiled Lean counterexamples**:
   - `Papers.arxiv_2406_18437.exists_counterexample_empty_oddSunflower_bridges` (`Papers/arxiv_2406_18437/SunflowersAndTemperate.lean`)
   - `Papers.arxiv_2406_18437.isOddSunflowerFree_empty_allowed_witness` (`Papers/arxiv_2406_18437/SunflowersAndTemperate.lean`)
4. **Amended statements**:
   - Restricting to nonempty sets (`∀ A ∈ ℱ, A.Nonempty`): `Papers.arxiv_2406_18437.isOddSunflowerFree_properties` (`Papers/arxiv_2406_18437/SunflowersAndTemperate.lean`) and `Finset.intersecting_of_isOddSunflowerFree` (`PaperLib/Combinatorics/SetFamily/OddSunflower.lean`).
   - Unconditional generalizations (permitting `∅ ∈ ℱ`): `Finset.not_isRSunflower_of_isOddSunflowerFree` (`PaperLib/Combinatorics/SetFamily/OddSunflower.lean`) and `Papers.arxiv_2406_18437.isTemperate_of_isOddSunflowerFree` (`Papers/arxiv_2406_18437/SunflowersAndTemperate.lean`).

---

### 3. Nonemptiness Assumption in `Theorem thm:even` (`main.tex`, Subsection 1.1, lines 173–177)

1. **Source location**: `main.tex` (`arXiv:2406.18437`), Subsection 1.1, lines 173–177:
   > "Let $f_{\mathrm{even}}(n)$ be the maximum size of a family of sets in $[n]$ that contains no even-sunflower... Theorem `thm:even`: $f_{\mathrm{even}}(n) = n$."
2. **Note**: Line 173 does not explicitly exclude $\emptyset$ from the family $\mathcal{F}$. Because an even-sunflower consists only of nonempty sets (line 169), adjoining $\emptyset$ to the $n$ singletons $\{\{i\} : i \in \mathrm{Fin}\, n\}$ produces an even-sunflower-free family of cardinality $n + 1$.
3. **Compiled Lean counterexample**:
   - `Papers.arxiv_2406_18437.fEvenWithEmpty_eq` (`Papers/arxiv_2406_18437/SunflowersAndTemperate.lean`, proving `fEvenWithEmpty n = n + 1`, backed by `Finset.isEvenSunflowerFree_insert_empty_singletons` in `PaperLib/Combinatorics/SetFamily/OddSunflower.lean`).
4. **Formalized statement**:
   - `Papers.arxiv_2406_18437.fEven_eq` (`Papers/arxiv_2406_18437/SunflowersAndTemperate.lean`), proving `fEven n = n` for families of nonempty subsets (`∀ A ∈ ℱ, A.Nonempty`).

---

### 4. Missing Asymptotic Threshold in Cited Frankl–Pach–Pálvölgyi Bound (`main.tex`, Subsection 1.1, lines 181–183)

1. **Source location**: `main.tex` (`arXiv:2406.18437`), Subsection 1.1, lines 181–183:
   > "Theorem: $f_{\mathrm{odd}}(n) > 1.502^n$."
2. **Note**: The cited Frankl–Pach–Pálvölgyi lower bound is asymptotic (holding for sufficiently large $n$) rather than valid for all $n$. For $n \in \{0, 1, 2, 3\}$, the maximum size of an odd-sunflower-free family of nonempty subsets of $[n]$ satisfies $f_{\mathrm{odd}}(n) = n < 1.502^n$ ($0 < 1$, $1 < 1.502$, $2 < 2.256004$, and $3 < 3.388518008$).
3. **Compiled Lean counterexamples**:
   - `Papers.arxiv_2406_18437.fOdd_lt_fpp_const_of_le_three`, backed by `fOdd_zero`, `fOdd_one`, `fOdd_two`, and `fOdd_three` (`Papers/arxiv_2406_18437/SunflowersAndTemperate.lean`).
4. **Amended statements**:
   - `Papers.arxiv_2406_18437.fOdd_gt_fpp_const_eventually` (`∃ N₀, ∀ n ≥ N₀, ((1502 : ℚ) / 1000) ^ n < (fOdd n : ℚ)`), `Papers.arxiv_2406_18437.fOdd_four_gt_fpp_const` ($n = 4$), and `Papers.arxiv_2406_18437.pow_div_three_le_fOdd` ($3^{\lfloor n/3 \rfloor} \le f_{\mathrm{odd}}(n)$ for all $n \ge 1$) (`Papers/arxiv_2406_18437/SunflowersAndTemperate.lean`, backed by `Finset.exists_isOddSunflowerFree_gt_fpp_const_eventually` in `PaperLib/Combinatorics/SetFamily/OddSunflowerBound.lean`).

## Source & Attribution

- **Title**: *Towards odd-sunflowers: Temperate families and lightnings*
- **Author(s)**: Jan Petr, Pavel Turek
- **Copyright**: Copyright © 2026 Jan Petr, Pavel Turek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.18437 (`arXiv:2406.18437v2`); DOI: https://doi.org/10.1016/j.jcta.2025.106133; Journal of Combinatorial Theory, Series A (Rank #42). The staged LaTeX bundle (`NOTICE`) identifies the paper as `arXiv:2406.18437` without an explicit `vN` revision suffix and corresponds to the published JCTA 2026 version (`DOI: 10.1016/j.jcta.2025.106133`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, observation, lemma, theorem, conjecture, and construction of Petr and Turek in `main.tex` (Sections 1, 2, 3, and Concluding Remarks), together with the three Subsection 1.1 background bounds directly used in the paper's setup (Erdős–Rado, `Theorem thm:even`, and the asymptotic Frankl–Pach–Pálvölgyi lower bound $f_{\mathrm{odd}}(n) > 1.502^n$), is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.
- Outside scope: historical survey citations mentioned in Subsection 1.1 prose (Alweiss–Lovett–Wu–Zhang / Rao / Tao / Bell–Chueluecha–Warnke $O(r \cdot \log w)^w$, Naslund–Sawin $\phi < 1.890$, Deuber–Erdős–Gunderson–Kostochka–Meyer $\phi > 1.551$, and the Sunflower and Erdős–Szemerédi conjectures) as well as the unproved Section 3 remark stating that ad-hoc arguments show the weak even-$n$ upper bound is not attained for sufficiently large $n$ (`main.tex`, line 329).
- The open even-$n$ conjecture proposed in the paper (`Conjecture conj:intersecting-even`) is defined as the `Prop` predicate `IntersectingTemperateEvenConjecture` (and pointwise `IntersectingTemperateEvenConjectureAt`) in `Papers.arxiv_2406_18437.Temperate`. Results in the paper that depend on it are stated conditionally as implications from `IntersectingTemperateEvenConjectureAt k`, and its base cases $k \in \{0, 1, 2\}$ are proved unconditionally.

## Reusable `PaperLib` Foundations

- `PaperLib.Combinatorics.SetFamily.PrefixChain`:
  `Finset.lubellWeight`, `Finset.lubellWeightSum`, `Finset.prefixSubfamily`, `Finset.IsChainMaximal`, `Finset.chainMax?`, Lubell double-counting and LYM expectation identities, conditional prefix factorization (`Finset.card_filter_chainMax?_and_isPrefix_mul_choose`), and chain-maximality separation witnesses.
- `PaperLib.Combinatorics.SetFamily.OddSunflower`:
  `Finset.IsRSunflowerOf`, `Finset.IsRSunflower`, `Finset.IsEvenSunflower`, `Finset.IsOddSunflower`, `Finset.IsEvenSunflowerFree`, `Finset.IsOddSunflowerFree`, unconditional classical sunflower-freeness (`Finset.not_isRSunflower_of_isOddSunflowerFree`), binary linear-algebra upper bound `#ℱ ≤ |α|` (`Finset.card_le_card_of_isEvenSunflowerFree`), disjoint-sum product closure (`Finset.sumProdFamily`), and `3^(n/3)` / small-`n` bounds.
- `PaperLib.Combinatorics.SetFamily.OddSunflowerBound`:
  Triangle-substitution blowup (`Finset.triangleSubstFamily`), odd co-singleton layer odd-sunflower-freeness (`Finset.isOddSunflowerFree_powersetCard_sub_one_of_odd`), the Frankl–Pach–Pálvölgyi `27`-element block of size `59049` (`Finset.exists_fpp_block_27`), and the asymptotic lower bound `∃ N₀, ∀ n ≥ N₀, ... > 1.502 ^ n` (`Finset.exists_isOddSunflowerFree_gt_fpp_const_eventually`).

## Section-to-Module Map (`Papers/arxiv_2406_18437/`)

- `Papers/arxiv_2406_18437.lean`: top-level module re-exporting all six paper modules below.
- `Papers/arxiv_2406_18437/Temperate.lean`: Section 1 — `IsTemperate`, basic closure properties (small-set automaticity, antichains, chains, consecutive layers, middle layers), `temperateMax`, `intersectingTemperateMax`, `lightningFamily`, `IntersectingTemperateEvenConjecture{,At}`, and `Fin 3` separation witnesses.
- `Papers/arxiv_2406_18437/SunflowersAndTemperate.lean`: Subsection 1.1 and Concluding Remarks — `fEven`, `fEvenWithEmpty`, `fOdd`, `fEven_eq`, `fEvenWithEmpty_eq`, Erdős–Rado bound with `w ∈ {0, 1}` strict-`<` counterexamples, odd-sunflower-free bridges to `1`-temperateness (`layerSubDeg_le_card_of_isOddSunflowerFree`, `layerSubDeg_le_card_add_one_of_isOddSunflowerFree`, `isTemperate_of_isOddSunflowerFree`, `isOddSunflowerFree_properties`, and empty-set counterexamples), Frankl–Pach–Pálvölgyi exponential lower bounds (`pow_div_three_le_fOdd`, `fOdd_four_gt_fpp_const`, `fOdd_gt_fpp_const_eventually`) alongside `n ≤ 3` exact values/refutations, and direct proof of `bubblingUp_pred` (`le:bubbling up`).
- `Papers/arxiv_2406_18437/ExtremalTemperate.lean`: Section 2 (`ob:weight`, `th:nintersecting`) — slice-prefix numbering count (`card_filter_nonempty_slice_prefixSubfamily_mul`), Lubell weight expectation identity (`lubellWeight_expectation_fin_eq`), binomial ratio monotonicity and window unimodality, conditional downward Lubell inequality (`sum_filter_choose_div_choose_le`), middle-layer upper bound (`card_le_sum_choose_middleLayerIndices_of_isTemperate`), `temperateMax_eq_sum_choose`, `max_card_isTemperate_fin`, and `temperateMax_eq_two_pow_of_le`.
- `Papers/arxiv_2406_18437/ExtremalClassification.lean`: Section 2 (`th:nintersecting-class`) — complete equality classification across even-parity (`isTemperate_and_card_eq_iff_even`, `isTemperate_extremal_iff_even_fin`), boundary `t + 1 = n` (`isTemperate_and_card_eq_iff_pred`, `temperateMax_pred_fin`, `isTemperate_extremal_iff_pred_fin`), and mismatched-parity interior (`isTemperate_and_card_eq_iff_odd_not_pred`, `isTemperate_extremal_iff_odd_not_pred_fin`) regimes via Johnson-walk propagation, plus `Fin 4` witnesses.
- `Papers/arxiv_2406_18437/ChainExpectationAndOddMax.lean`: Section 3 (`le:chain`, `eq:level bounds`, `th:intersecting-odd`, `n = 3` classification) — average chain-intersection bound `≤ 2` and equality rigidity (`sum_card_slice_div_choose_le_two_of_isTemperate`, `chain_intersection_expectation_le_two_fin`, `chain_expectation_gt_two_empty_witness_fin_three`), complementary-layer intersecting bounds, odd-`n` intersecting `1`-temperate maximum (`card_le_choose_add_choose_of_intersecting_isTemperate`, `odd_intersecting_temperate_max_fin`, `two_mul_add_one_intersecting_temperate_max_fin`), and the four-family `Fin 3` classification (`fin_three_intersecting_temperate_extremal_iff`).
- `Papers/arxiv_2406_18437/OddClassificationAndLightnings.lean`: Section 3 (`th:intersecting-class`, `conj:intersecting-even`, lightnings, weak even bound, three-layer restriction) — odd-`n` uniqueness for `k ≠ 2` (`isIntersecting_and_isTemperate_card_eq_iff_odd`, `odd_intersecting_temperate_extremal_iff_fin`), lightning properties and `k ≥ 2` complement-exchange non-uniqueness (`card_lightningFamily`, `lightningFamily_exchange`, `lightning_fin_summary`, `lightning_exchange_nonunique_fin`), weak even-`n` LYM bound and strict lightning gap (`weak_even_bound_rat_fin`, `lightning_lt_weak_even_rat_fin`), even-`n` conjecture equivalences and `k ∈ {0, 1, 2}` base cases, `IntersectingTemperateEvenThreeLayerConjectureAt`, and `Fin 4` / `Fin 5` witnesses.

See `## Formalization Notes` for formalization notes and counterexamples in Subsection 1.1.
