# Formalization of `arXiv:2403.01441v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On a mod $3$ property of $\ell $-tuples of pairwise commuting permutations*
- **Author(s)**: Abdelmalek Abdesselam, Bernhard Heim, Markus Neuhauser
- **Copyright**: Copyright © 2024 Abdelmalek Abdesselam, Bernhard Heim, Markus Neuhauser (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.01441 (`arXiv:2403.01441v1`); DOI: https://doi.org/10.1007/s11139-024-00967-7; *The Ramanujan Journal* (Rank #211)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions and theorems live inside `namespace Papers.arxiv_2403_01441` and compile with zero `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms or external axiomatic pillars.

- **Verified mathematical content (`main.tex`, `arXiv:2403.01441v1`)**:
  - **Section 1 & Section 2**: Commuting $\ell$-tuples $C_{\ell,n}$ (`Equiv.Perm (Fin n)`), canonical bijections with $\mathrm{Hom}(\mathbb{Z}^\ell, S_n)$ and $\mathbb{Z}^\ell$-actions on `Fin n`, normalized counts $N_\ell(n)$ (`commutingPermNorm`, `commutingPermNormNat`), integrality $n! \mid |C_{\ell,n}|$ for $\ell \ge 1$, Theorem 1.1 (`\label{th:BF}`, `bryanFulman_generating_series`), $N_2(n) = p(n) = |\mathrm{ConjClasses}(S_n)|$, prime-power closed form and bounds for $g_\ell(n)$, equations (2.1)–(2.2), and Lemma 2.1 (`commutingPermDiscr_small_indices`).
  - **Tables & Finite Classification**: Exact verification of Tables 1 and 2 for $1 \le n \le 30, 0 \le \ell \le 40$ (`exceptions_table_one_and_two`), and complete classification of exceptions for $1 \le n \le 20$ across all $\ell \in \mathbb{N}$ via compressed exponential-polynomial tail certificates (`exception_classification_one_to_twenty` / `theorem_klassifikation`, Table 3 `\label{klassifikation}`).
  - **Section 3, Main Theorem & Corollaries**: Equation (3.1) (`lowerTermA_le_commutingPermNorm`, `commutingPermNorm_le_commutingPermNorm_two_mul_maxPartProduct`), repaired Lemma 3.1 (`lemma_three_one`), Lemma 3.2 (`lemma_three_two`), Sections 3.1–3.3 and Case $n = 20$ bounds, Theorem 1.2 (`\label{th:main}`, `theorem_main`, `theorem_main_finite`, `logConcave_cofinite_iff_three_dvd_of_twenty_le`), Corollary 1.3 (`\label{lineareschranken}`, both `corollary_lineareschranken` and the literal `main.tex:341` variant `corollary_lineareschranken_lit`), Corollaries 1.5 and 1.6 (`corollary_one_five`, `corollary_one_six`, `corollary_one_six_logConcave`, `not_exists_pos_threshold_at_one`, `not_eventually_eventually_logConcave`), Remark 3.4 (`\label{bessereschranken}`, `commutingPermDiscr_of_logBoundL`), and Table 6 (`\label{schrankenn}`, `tableSixCeil_eq` and `tableSixCeil_lit_twenty_eq` for $1 \le n \le 20$).
- **Outside the proved scope**:
  - Section 1.3 (`main.tex:387–396`): The cited external theorem of Nicolas (1978) and DeSalvo–Pak (2015) that $p(n)$ is log-concave for all even $n$ and all odd $n > 25$ is not formalized here; at $\ell = 2$, the formalization verifies exact log-concavity / exceptions for $1 \le n \le 30$ (`commutingPermDiscr_two_left_pos_iff`, `isException_two_right_le_thirty`).
  - Section 1.3 (`main.tex:397–443`): The experimental search tables Table 4 (`\label{l=10}`, checked to $n \le 10^5$ for $\ell = 3$ and $n \le 10^4$ for $4 \le \ell \le 10$) and Table 5 (`\label{45}`, checked to $n \le 10^3$) are numerical evidence outside the asymptotic theorems, except for the $\ell = 1$ row ($\Delta_1(n) = 0$, no exceptions for all $n \in \mathbb{N}$ via `commutingPermDiscr_one_left`) and the $1 \le n \le 30$ slice of $\ell = 2$.
- **Source discrepancies & formalization notes**:
  - Five localized formula/inequality discrepancies in `arXiv:2403.01441v1` (`main.tex:648, 730–738, 816, 836–838, 851`) are documented with compiling counterexamples and proved repairs in [Formalization Notes](#formalization-notes).
  - **Corollary 1.3 & Remark 3.4 at $n = 20$ (`main.tex:341, 859`)**: The displayed $n = 20$ formulas write `1 / (6! 2^6)` (which equals $C_1(20)$) in place of $C_2(20) = 43 / (4! 4! 3! 2^3)$ from `main.tex:824–826`. Because $27 \le \kappa_{\mathrm{lit}}(20) < \kappa(20)$ (`kappaBoundLit_twenty_bounds`), $\lceil L_{\mathrm{lit}}(20) \rceil = 487 = \lceil L(20) \rceil$ (`tableSixCeil_lit_twenty_eq`), and $(20, \ell)$ is an exception for all $\ell \ge 27$ (`exception_classification_one_to_twenty`), the literal `main.tex:341` and Table 6 (`n = 20`) statements remain true as printed (`corollary_lineareschranken_lit`, `tableSixCeil_lit_twenty_eq`).
  - **Piecewise $M_2(n)$ at $n = 2$ (`main.tex:628–643`)**: Lemma 3.1 quantifies over $n > 1$, while the displayed piecewise table for $M_2(n)$ starts at $n = 3$. Defining $M_2(2) = 1$ (attained by the unique non-maximal positive composition `[1, 1]` of $2$) makes `lemma_three_one` valid uniformly for all $n \ge 2, \ell \ge 2$.
  - **Boundary at $\ell = 1$ and $n < 20$ clause in Corollary 1.3**: Section 3's standing assumptions take $n, \ell \ge 2$ (`main.tex:512`); outside this range at $\ell = 1$, the lower bound $B_\ell(n) \le N_\ell(n)$ fails at $n = 4$ (`not_leadingTermB_le_commutingPermNorm_at_one_four`). In Corollary 1.3 (`main.tex:347–352`), the concluding sentence omits explicitly repeating the $n \equiv 2 \pmod 3, n < 20$ case even though $\kappa(n)$ (`main.tex:336–339`) includes `n = 2` and `2 < n ≤ 17`; `corollary_lineareschranken` proves all four cases.

## Module Map

| File | Mathematical Contents |
| :--- | :--- |
| [`Papers/arxiv_2403_01441.lean`](Papers/arxiv_2403_01441/) | Public umbrella exporting all paper modules |
| [`Defs.lean`](Papers/arxiv_2403_01441/Defs.lean) | $C_{\ell,n}$, $\mathrm{Hom}(\mathbb{Z}^\ell, S_n)$ & action bijections, $N_\ell(n)$, $\Delta_\ell(n)$, `IsException`, $g_\ell(p^m)$ closed forms & bounds |
| [`BryanFulman.lean`](Papers/arxiv_2403_01441/BryanFulman.lean) | Theorem 1.1 (`th:BF`), $N_\ell(n) = p_{g_{\ell-1}}(n) \in \mathbb{N}$, $N_2(n) = p(n) = |\mathrm{Cl}(S_n)|$, eqs. (2.1)–(2.2), Lemma 2.1, `main.tex:836–838` ratio disproof |
| [`PartProductBounds.lean`](Papers/arxiv_2403_01441/PartProductBounds.lean) | $M_2(n)$, $M_3(20)$, $A_\ell(n)$, $C_1(n)$, $B_\ell(n)$, $C_2(19..21)$ |
| [`IntExpPoly.lean`](Papers/arxiv_2403_01441/IntExpPoly.lean) | Pure-`ℤ` exponential-polynomial arithmetic, compression, and monotone dominance engine |
| [`ExpPolyEngine.lean`](Papers/arxiv_2403_01441/ExpPolyEngine.lean) | `5040`-scaled subgroup-growth polynomials and linear DP for $5040^n n! N_\ell(n)$ ($n \le 21$) |
| [`ExpPolyTables.lean`](Papers/arxiv_2403_01441/ExpPolyTables.lean) | Kernel-verified `gScaled5040SplitTable` and compressed envelope table `boundTable21` |
| [`LeadingAsymptotics.lean`](Papers/arxiv_2403_01441/LeadingAsymptotics.lean) | Partition counts $p(0..21)$, Eq. (3.1), repaired Lemma 3.1, and `main.tex:648` counterexample |
| [`AsymptoticBounds.lean`](Papers/arxiv_2403_01441/AsymptoticBounds.lean) | Maximizer summary, partition monotonicity, Sections 3.1–3.3 bounds ($n \ne 20$), `main.tex:730–736` counterexamples |
| [`CaseTwenty.lean`](Papers/arxiv_2403_01441/CaseTwenty.lean) | Lemma 3.2, Case $n = 20$ bound, and `main.tex:816` missing-factor-`2` counterexample |
| [`ExceptionClassification.lean`](Papers/arxiv_2403_01441/ExceptionClassification.lean) | DP evaluator (`n ≤ 31`), Tables 1–2 (`n ≤ 30, ℓ ≤ 40`), $\ell = 2$ check, Theorem 1.4 / Table 3 (`n ≤ 20`, all $\ell$) |
| [`MainAsymptotics.lean`](Papers/arxiv_2403_01441/MainAsymptotics.lean) | Theorem 1.2, Corollary 1.3 (both variants), Corollaries 1.5–1.6, Remark 3.4, Table 6 (`n ≤ 20`), `main.tex:738, 851` counterexamples |

## Canonical Upstream Carriers

- `Equiv.Perm (Fin n)`, `ConjClasses`, `Nat.Partition n`, `ArithmeticFunction.sigma` (`Mathlib`)
- `TauCeti.card_conjClasses_perm` (`TauCeti.RepresentationTheory.Symmetric.Partitions`), `PowerSeries.logOf`, `PowerSeries.subst` (`TauCeti.RingTheory.PowerSeries`)
- `Group.subgroupGrowth`, `Group.permHomCount`, `Group.permHomExpSeries` (`PaperLib.GroupTheory.SubgroupGrowth.{AbelianZeta,WohlfahrtFormula}`)
- `Combinatorics.weightedPartitionCount`, `PowerSeries.weightedPartitionSeries` (`PaperLib.Combinatorics.Enumerative.WeightedPartition`)
- `PowerSeries.plethysticExp`, `PowerSeries.oneSubXPowUnit` (`PaperLib.AlgebraicGeometry.DonaldsonThomas.Plethystic`)
- `Combinatorics.posCompositions`, `Combinatorics.maxPartProduct` (`PaperLib.Combinatorics.Enumerative.MaxPartProduct`)
- `IsLogConcaveAt`, `IsStrictLogConvexAt`, `logConcaveDiscr`, `natLogConcaveDiscr` (`PaperLib.Combinatorics.Enumerative.LogConcaveSeq`)

## Formalization Notes

Formalization notes recording localized formula and inequality discrepancies observed in the compiled LaTeX source `main.tex` (`arXiv:2403.01441v1`), each paired with a compiling counterexample under all standing and local assumptions and the corresponding proved statement in Lean 4.

### 1. Lemma 3.1 (`main.tex:646–648`): omitted exponent $\ell - 1$ on $M_2(n)$

- **Compiled source**: Under Section 3's standing assumptions $n, \ell \ge 2$ (`main.tex:512`), Lemma 3.1 states
  $$B_\ell(n) \le N_\ell(n) \le B_\ell(n) + p(n) M_2(n).$$
- **Discrepancy**: The upper-bound error term omits the exponent $\ell - 1$ on $M_2(n)$ (it should read $B_\ell(n) + p(n) M_2(n)^{\ell - 1}$).
- **Counterexample**: [`not_lemma_three_one_literal_at_three_four`](Papers/arxiv_2403_01441/LeadingAsymptotics.lean#L242-L251) shows that at $n = 3, \ell = 4$, $N_4(3) = 21 > \frac{39}{2} = B_4(3) + p(3) M_2(3)$.
- **Repaired statement**: Proved with $M_2(n)^{\ell - 1}$ for all $\ell, n \ge 2$ in [`lemma_three_one`](Papers/arxiv_2403_01441/LeadingAsymptotics.lean#L1141-L1147).

### 2. Section 3.3, $n \ge 23$ (`main.tex:730–738`): difference vs. ratio bound, inverted ratio $M_1/M_2$, and dropped `1 +`

- **Compiled source**: For $n \equiv 2 \pmod 3$ and $n \ge 23$, `main.tex:730–738` writes:
  1. (`main.tex:730–733`) The *difference* $(N_\ell(n))^2 - N_\ell(n-1) N_\ell(n+1)$ bounded above by $\frac{C_1(n)^2}{C_1(n-1) C_1(n+1)} \left(\frac{M_1(n)^2}{M_1(n-1) M_1(n+1)}\right)^{\ell - 1} \left(1 + \frac{p(n)}{C_1(n)} \left(\frac{M_2(n)}{M_1(n)}\right)^{\ell - 1}\right)^2$ and then $\le \frac{6}{7} \frac{n+1}{n-2}\left(1 + \frac{1}{97}\right)^2 \le 1$;
  2. (`main.tex:736`) The side condition $\frac{p(n)}{C_1(n)} \left(\frac{M_1(n)}{M_2(n)}\right)^{\ell - 1} \le \frac{1}{97}$;
  3. (`main.tex:738`) The equality $1 + \log_{M_1(n)/M_2(n)}\!\left(97 \frac{p(n)}{C_1(n)}\right) = \log_{9/8}\!\left(97 \cdot 2^{(n-2)/3} \left(\frac{n-2}{3}\right)! p(n)\right)$.
- **Discrepancy**:
  1. Lines `730–733` apply to the *ratio* $N_\ell(n)^2 / (N_\ell(n-1) N_\ell(n+1))$ (with strict bound `< 1`, which implies $\Delta_\ell(n) < 0$), not to the difference $\Delta_\ell(n) = N_\ell(n)^2 - N_\ell(n-1) N_\ell(n+1)$.
  2. Line `736` inverts the fraction $(M_2(n) / M_1(n))^{\ell - 1} = (8/9)^{\ell - 1}$ into $(M_1(n) / M_2(n))^{\ell - 1} = (9/8)^{\ell - 1}$.
  3. Line `738` drops the leading `1 +` on the right-hand side.
- **Counterexamples**:
  - [`not_discr_le_line_731_at_twentythree_five`](Papers/arxiv_2403_01441/AsymptoticBounds.lean#L739-L792) verifies under the standing assumptions ($n = 23 \ge 23, n \equiv 2 \pmod 3, \ell = 5 \ge 2$) that $\Delta_5(23) = 171485601429562188077235$ strictly exceeds the literal RHS of `main.tex:731` (and [`not_discr_le_ratio_bound_at_twentythree_three`](Papers/arxiv_2403_01441/AsymptoticBounds.lean#L710-L734) evaluates $\Delta_3(23) = 3362073136$ against `main.tex:732`).
  - [`not_inverted_ratio_le_one_div_ninetyseven`](Papers/arxiv_2403_01441/AsymptoticBounds.lean#L797-L821) proves that for all $n \ge 23$ with $n \equiv 2 \pmod 3$ and every $\ell \in \mathbb{N}$, the literal LHS of `main.tex:736` is $\ge 1 > \frac{1}{97}$.
  - [`not_main_tex_738_eq`](Papers/arxiv_2403_01441/MainAsymptotics.lean#L864-L884) proves that for all $n \ge 23$ with $n \equiv 2 \pmod 3$, the LHS of `main.tex:738` exceeds the literal RHS by $1$, so the two sides are never equal.
- **Repaired statement**: Proved with the uninverted $(8/9)^{\ell - 1}$ tail condition, the ratio inequality $< 1$, and the `1 +` offset in [`commutingPermDiscr_neg_of_pow_mod_two_twentythree_le`](Papers/arxiv_2403_01441/AsymptoticBounds.lean#L586-L677), [`commutingPermDiscr_neg_of_linear_mod_two_twentythree_le`](Papers/arxiv_2403_01441/AsymptoticBounds.lean#L680-L703), and [`commutingPermDiscr_of_logBoundL`](Papers/arxiv_2403_01441/MainAsymptotics.lean#L492-L594).

### 3. Section 3.3, Case $n = 20$ (`main.tex:816`): omitted factor $2$ in intermediate cross term

- **Compiled source**: In the expansion of the Lemma 3.2 upper bound for $(N_\ell(20))^2 - N_\ell(19) N_\ell(21)$, `main.tex:816` writes $+ C_1(20) p(20) (M_1(20) M_3(20))^{\ell - 1}$ before restoring the factor $2$ on line `817`.
- **Discrepancy**: The cross term in $\left(C_1(20) M_1(20)^{\ell-1} + C_2(20) M_2(20)^{\ell-1} + p(20) M_3(20)^{\ell-1}\right)^2$ carries coefficient $2 C_1(20) p(20)$, and the dropped negative term $C_2(19) C_2(21) (M_2(19) M_2(21))^{\ell - 1}$ is strictly smaller than $C_1(20) p(20) (M_1(20) M_3(20))^{\ell - 1}$ for all $\ell \in \mathbb{N}$.
- **Counterexample**: [`not_case_twenty_intermediate_literal`](Papers/arxiv_2403_01441/CaseTwenty.lean#L578-L613) proves that for every $\ell \in \mathbb{N}$, the Lemma 3.2 proxy difference exceeds the literal RHS of `main.tex:816`.
- **Repaired statement**: Derived cleanly with the full $2 C_1(20) p(20)$ term in [`commutingPermDiscr_twenty_neg_of_pow_bound`](Papers/arxiv_2403_01441/CaseTwenty.lean#L439-L553).

### 4. Section 3.3 (`main.tex:836–838`): reversed inequality sign in $N_\ell(1) N_\ell(3) / N_\ell(2)^2$

- **Compiled source**: Following the closed forms for $N_\ell(1), N_\ell(2), N_\ell(3)$, `main.tex:836–838` writes $\frac{N_\ell(1) N_\ell(3)}{(N_\ell(2))^2} > 1$ for $\ell \ge 2$ (and $2/3$ for $\ell = 0$, $1$ for $\ell = 1$).
- **Discrepancy**: Consistent with Lemma 2.1 ($\Delta_\ell(2) > 0$ for $\ell \ge 2$), the ratio satisfies $\frac{N_\ell(1) N_\ell(3)}{(N_\ell(2))^2} < 1$ for all $\ell \ge 2$ rather than $> 1$.
- **Counterexample**: [`commutingPermNorm_ratio_two_at_two`](Papers/arxiv_2403_01441/BryanFulman.lean#L737-L740) gives $N_2(1) N_2(3) / N_2(2)^2 = \frac{3}{4} < 1$, and [`commutingPermNorm_ratio_two_lt_one`](Papers/arxiv_2403_01441/BryanFulman.lean#L743-L747) proves $N_\ell(1) N_\ell(3) / N_\ell(2)^2 < 1$ for every $\ell \ge 2$ (alongside exact values $\frac{2}{3}$ at $\ell = 0$ and $1$ at $\ell = 1$).

### 5. Remark 3.4 (`main.tex:851`): transposed exponent $3^{3n/2}$ vs. $3^{2n/3}$

- **Compiled source**: In the displayed piecewise definition of $L(n)$ (`main.tex:845–864`), the $n \equiv 0 \pmod 3$ branch (`main.tex:851`) writes $1 + \log_{9/8}\!\left(((n/3)!)^2 p(n-1) p(n+1) 3^{3n/2}\right)$.
- **Discrepancy**: Consistent with Section 3.1 (`main.tex:586`) and Corollary 1.3 (`main.tex:334`), the exponent of $3$ is $2n/3$, not $3n/2$. With $3^{3n/2}$, the value at $n = 3$ gives $\lceil L(3) \rceil = 63$, contradicting the entry $40$ reported in Table 6 (`main.tex:874`).
- **Counterexample**: [`not_logBoundLErr_three_ceil_eq_forty`](Papers/arxiv_2403_01441/MainAsymptotics.lean#L888-L931) establishes $\lceil \mathrm{logBoundLLit}(3) \rceil = 63 \ne 40$.
- **Repaired statement**: Using $3^{2n/3}$ in [`logBoundL`](Papers/arxiv_2403_01441/MainAsymptotics.lean#L374-L391) proves the threshold property [`commutingPermDiscr_of_logBoundL`](Papers/arxiv_2403_01441/MainAsymptotics.lean#L492-L594) and reproduces all twenty entries of Table 6 (`n = 3 ↦ 40`) in [`tableSixCeil_eq`](Papers/arxiv_2403_01441/MainAsymptotics.lean#L710-L826).
