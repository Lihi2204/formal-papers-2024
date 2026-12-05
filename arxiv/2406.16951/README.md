# Extended Equivalence of Fuzzy Sets (`arXiv:2406.16951v1`)

Lean 4 formalization of Venkat Murali and Sithembele Nkonkobe, *Extended Equivalence of Fuzzy Sets* (`arXiv:2406.16951v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Corollary 4.1 numerator (`theorem:200`, `document3.tex`, line 301)**:
   - **Compiled statement**: For $\tau_k(t) = \sum_{n=0}^{\infty} F_{n,2}(k)\frac{t^n}{n!} = \frac{e^{2t}}{(2 - e^t)^{k+1}}$, Corollary 4.1 states
     $$\frac{F_{n, 2k+2}(k)}{(\varepsilon)_n\, n!} = \sum_{j=0}^{q} \frac{W(n, j)}{(\varepsilon - n + j)_j} + o\left(\frac{W(n, q)}{(\varepsilon - n + q)_q}\right)$$
     as $|\varepsilon| \to \infty$, where $W(n, j) = \sum_{\sigma(n, n-j)} \prod_{i=1}^{n} \frac{1}{k_i!}\left(\frac{F_{i,2}(k)}{i!}\right)^{k_i}$.
   - **Discrepancy & counterexample**: In Theorem 4.1 (`theorem:30`, line 287), the left-hand side numerator is the generalized Stirling bracket ${\beta \varepsilon \brace n} = [t^n]\,(\tau(t))^{\beta \varepsilon}$, which at $\beta = 1$ and $\tau = \tau_k$ is ${\varepsilon \brace n}_{\tau_k} = [t^n]\,(\tau_k(t))^\varepsilon$ (for $\varepsilon \in \mathbb{N}$, $n!\,{\varepsilon \brace n}_{\tau_k} = F_{n, 2\varepsilon}(\varepsilon(k+1)-1)$). In line 301, the subscript $2\varepsilon$ was typeset as $2k+2$ (independent of $\varepsilon$, and not among the three families $F_{n,2}, F_{n,1}, F_{n,0}$ defined in Section 3). For any $\varepsilon$-independent constant $C \in \mathbb{C}$, any $k \in \mathbb{N}$, any $n \ge 1$, and any $q < n$, the left-hand side converges to $-W_k(n, 0) = -\frac{(k+3)^n}{n!} \ne 0$ along $\varepsilon = M \to \infty$ while the right-hand side is $O(1)$ (and $o(1)$ for $q \ge 1$), falsifying the asymptotic relation (`not_corollary4_1_literal_eps_independent` in `Papers/arxiv_2406_16951/CorollaryAsymptotics.lean`).
   - **Formalized statement**: `corollary4_1_stirlingBracket` in `Papers/arxiv_2406_16951/CorollaryAsymptotics.lean` formalizes the corrected specialization of Theorem 4.1 at $\beta = 1$ and $\tau = \tau_k$:
     $$\frac{{\varepsilon \brace n}_{\tau_k}}{(\varepsilon)_n} - \sum_{j=0}^{q} \frac{W_k(n, j)}{(\varepsilon - n + j)_j} = o\left(\frac{W_k(n, q)}{(\varepsilon - n + q)_q}\right)$$
     as $|\varepsilon| \to \infty$ (`Bornology.cobounded ℂ`) for $q < n$ and $W_k(n, q) \ne 0$, together with the matching four-term asymptotic equivalence `stirlingBracket_f₂EgfC_four_term_isEquivalent` (lines 422–424).

## Source & Attribution

- **Title**: *Extended Equivalence of Fuzzy Sets*
- **Author(s)**: Venkat Murali, Sithembele Nkonkobe
- **Copyright**: Copyright © 2024 Venkat Murali, Sithembele Nkonkobe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.16951 (`arXiv:2406.16951v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

The source paper introduces *extended equivalence* on fuzzy subsets of a finite set $X_n$ whose membership values avoid $k$ fixed interior *spikes* $0 = a_0 < a_1 < \cdots < a_k < a_{k+1} = 1$, refining Murali's preferential equality ($k = 0$) and Makamba's and Volf's equivalences. It establishes exact Stirling–binomial enumeration formulas and recurrences for the equivalence class counts $F_{n,0}(k)$, $F_{n,1}(k)$, and $F_{n,2}(k)$, exponential generating functions, Hsu–Shiue cobounded asymptotic expansions, image cardinality invariance, and pinned-flag characterizations.

All compiled definitions, theorems, propositions, corollaries, and numerical examples in `arXiv:2406.16951v1` (`document3.tex`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with one typographical numerator correction in Corollary 4.1 documented alongside a compiling counterexample in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2406_16951.lean`: top-level import module re-exporting all submodules below.
- `Papers/arxiv_2406_16951/Defs.lean`: core definitions on `FuzzySet.LFuzzySet unitInterval X` (`alphaCut`, `fuzzyImage`, `fuzzyKernelBlock`, `fuzzyKernel`, `fuzzyCore`, `fuzzySupport`), classical equivalences (`volfEquiv`, `makambaEquiv`, `preferentialEquiv`), Rosenfeld fuzzy subgroups (`FuzzySubgroup`), `SpikeConfig`, `TightFuzzySet`, `extendedEquiv`, quotient classes `TightFuzzyClass₂`, `TightFuzzyClass₁`, `TightFuzzyClass₀`, cardinalities `tightCard₂`, `tightCard₁`, `tightCard₀`, closed formulas `f₀Formula` and `f₂Formula`, `tightAlphaCut`, `Flag`, `Keychain`, and `PinnedFlag`.
- `Papers/arxiv_2406_16951/Combinatorics.lean`: equivalence hierarchy (`preferentialEquiv_makambaEquiv`, `makambaEquiv_volfEquiv`), $k = 0$ coincidence (`extendedEquiv_zero_iff_preferentialEquiv`), fuzzy subgroup equivalence (`extendedEquiv_fuzzySubgroup_equivalence`), kernel/core/support properties (`fuzzyKernel_mem_nonempty`, `fuzzyKernel_pairwiseDisjoint`, `fuzzyKernel_sUnion_eq_univ`, `fuzzyCore_subset_fuzzySupport`, `fuzzyCore_eq_empty_iff`, `fuzzySupport_eq_univ_iff`, `fuzzySet_eq_iSup_kernelBlock`), and tight-$\alpha$-cut Cases I–III (`tightAlphaCut_caseI`, `tightAlphaCut_caseII`, `tightAlphaCut_caseIII`).
- `Papers/arxiv_2406_16951/Counting.lean`: rank-and-region bijection and Equation (6) (`tightCard₀_eq_f₀Formula`).
- `Papers/arxiv_2406_16951/Recurrences.lean`: closed-form recurrences for Theorem 3.1 (`f₂Formula_add_eq_four_mul_f₀Formula`, `f₂Formula_eq_four_mul_f₀Formula_sub`) and Theorem 3.2 (`f₂Formula_succ`).
- `Papers/arxiv_2406_16951/TightCounting.lean`: one-boundary count (`tightCard₁_eq_sum_tightCard₀`), Theorem 3.3 (`tightCard₂_eq_sum_tightCard₀`, `tightCard₂_eq_f₂Formula`), quotient recurrences for Theorems 3.1 and 3.2 (`tightCard₂_add_eq_four_mul_tightCard₀`, `tightCard₂_eq_four_mul_tightCard₀_sub`, `tightCard₂_succ`), running example $F_{1,2}(k) = k + 3$ (`tightCard₂_one`), and Table 1 verification (`table1_values`).
- `Papers/arxiv_2406_16951/GeneratingFunctions.lean`: formal and real convergent exponential generating functions for Equation (8) (`one_sub_exp_pow_mul_f₀Egf`, `one_sub_exp_pow_mul_f₂Egf`, `hasSum_f₀Formula_div_factorial`, `hasSum_f₂Formula_div_factorial`).
- `Papers/arxiv_2406_16951/Asymptotics.lean`: fractional power series `fpsFracPow`, generalized Stirling brackets `stirlingBracket`, partition weights `partitionWeight`, exact falling-factorial decompositions (`stirlingBracket_mul_eq_sum_descPochhammer`, `stirlingBracket_mul_div_descPochhammer`), and Theorem 4.1 (`stirlingBracket_asymptotic_expansion`, `stirlingBracket_asymptotic_expansion_of_le`).
- `Papers/arxiv_2406_16951/CorollaryAsymptotics.lean`: Corollary 4.1 (`corollary4_1_stirlingBracket`), compiling counterexample to the literal $\varepsilon$-independent numerator (`not_corollary4_1_literal_eps_independent`), explicit partition weights $W(n, 0..3)$ (`partitionWeight_zero`–`partitionWeight_three`), and four-term asymptotic equivalence (`stirlingBracket_f₂EgfC_four_term_isEquivalent`).
- `Papers/arxiv_2406_16951/PinnedFlags.lean`: pinned-flag evaluation and weak $\alpha$-cut recovery (`PinnedFlag.toFuzzySet_apply_of_mem_diff`, `PinnedFlag.alphaCut_eq_subset`, `PinnedFlag.alphaCut_eq_subset_last`), image order-isomorphism and Theorem 5.1 (`extendedEquiv_image_orderIso`, `extendedEquiv_ncard_image_eq`), Proposition 5.1 (`preferentialEquiv_pinnedFlag_iff`, `preferentialEquiv_pinnedFlag_boundary_iff`), spiked pinned-flag characterization (`extendedEquiv_tightPinnedFlag_iff`), and non-degenerate witness (`exists_nondegenerate_tightPinnedFlag_equiv_witness`).

## Source Correspondence

| Source Reference (`document3.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1, Definitions 1a, 1*, 1 (`definition:1a`, `definition:1*`, `definition:1`) | `volfEquiv`, `makambaEquiv`, `preferentialEquiv`, `preferentialEquiv_makambaEquiv`, `makambaEquiv_volfEquiv` |
| Section 1 & Section 3, Equivalence Relation * / 2 (`definition:*`, `definition:2`) | `SpikeConfig`, `TightFuzzySet`, `extendedEquiv`, `extendedEquiv_zero_iff_preferentialEquiv`, `extendedEquiv_preferentialEquiv` |
| Section 2, Image, kernel, core, support (`section:2`) | `fuzzyImage`, `fuzzyKernel`, `fuzzyCore`, `fuzzySupport`, `fuzzyKernel_mem_nonempty`, `fuzzyKernel_pairwiseDisjoint`, `fuzzyKernel_sUnion_eq_univ`, `fuzzyCore_subset_fuzzySupport`, `fuzzySet_eq_iSup_kernelBlock` |
| Section 3, Tight-$\alpha$-cut & Cases I–III | `tightAlphaCut`, `tightAlphaCut_caseI`, `tightAlphaCut_caseII`, `tightAlphaCut_caseIII` |
| Section 3, Equation (6) (`equation:6`) | `tightCard₀_eq_f₀Formula` |
| Section 3, One-boundary count (line 168) | `tightCard₁_eq_sum_tightCard₀` |
| Section 3, Theorem 3.1 (`theoreom:3`, `equation:5`) | `f₂Formula_add_eq_four_mul_f₀Formula`, `f₂Formula_eq_four_mul_f₀Formula_sub`, `tightCard₂_add_eq_four_mul_tightCard₀`, `tightCard₂_eq_four_mul_tightCard₀_sub` |
| Section 3, Theorem 3.2 (`equation:7`) | `f₂Formula_succ`, `tightCard₂_succ` |
| Section 3, Theorem 3.3 (`theorem:t`) | `tightCard₂_eq_sum_tightCard₀`, `tightCard₂_eq_f₂Formula` |
| Section 3, Running example & Table 1 | `tightCard₂_one`, `table1_values` |
| Section 4, Equation (8) (`equation:8`) | `one_sub_exp_pow_mul_f₀Egf`, `one_sub_exp_pow_mul_f₂Egf`, `hasSum_f₀Formula_div_factorial`, `hasSum_f₂Formula_div_factorial` |
| Section 4, Theorem 4.1 (`theorem:30`) | `stirlingBracket_asymptotic_expansion`, `stirlingBracket_asymptotic_expansion_of_le` |
| Section 4, Corollary 4.1 (`theorem:200`, `equation:200`) | `corollary4_1_stirlingBracket` (see `## Formalization Notes`) |
| Section 4, Explicit $W(n, 0..3)$ & 4-term equivalence | `partitionWeight_zero`–`partitionWeight_three`, `stirlingBracket_f₂EgfC_four_term_isEquivalent` |
| Section 5, Theorem 5.1 & Proposition 5.1 (`proposition:1`) | `extendedEquiv_image_orderIso`, `extendedEquiv_ncard_image_eq`, `preferentialEquiv_pinnedFlag_iff`, `preferentialEquiv_pinnedFlag_boundary_iff`, `extendedEquiv_tightPinnedFlag_iff` |
| Section 1 (`equivalence:1*`) & Section 5, Fuzzy subgroups | `FuzzySubgroup`, `extendedEquiv_fuzzySubgroup_equivalence` |
