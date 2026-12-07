# Formalization of `arXiv:2404.05733v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This folder contains a Lean 4 formalization of the mathematical results from:

> Bojan Banjac, Branko Malešević, Miloš Mićović, Bojana Mihailović, and Milica Savatović,
> *"The best possible constants approach for Wilker-Cusa-Huygens inequalities via stratification"*,
> *Applicable Analysis and Discrete Mathematics* **18**(1) (2024), 244–288.
> `arXiv:2404.05733v2` | DOI: `10.2298/AADM240308012B`

All formalized claims are verified under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) strictly inside `namespace Papers.arxiv_2404_05733`.

---

## Source & Attribution

- **Title**: *The best possible constants approach for Wilker-Cusa-Huygens inequalities via stratification*
- **Author(s)**: Bojan Banjac, Branko Malesevic, Milos Micovic, Bojana Mihailovic, Milica Savatovic
- **Copyright**: Copyright © 2024 Bojan Banjac, Branko Malesevic, Milos Micovic, Bojana Mihailovic, Milica Savatovic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.05733 (`arXiv:2404.05733v2`); DOI: https://doi.org/10.2298/AADM240308012B; Applicable Analysis and Discrete Mathematics 18(1), 244-288,   (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Formalization Notes

1. **Stratified minimax theorems (`Theorem 7` and `Theorem 7'`, `arXiv.TeX:211-272`, `arXiv:2404.05733v2`)**:
   - **Literal open-interval formulation**: As printed in `arXiv.TeX:211-239` (Theorem 7, citing Theorem 1 of Malešević–Mihailović 2021) and `arXiv.TeX:246-272` (Theorem 7', citing Theorem 1' of Malešević–Mihailović 2021), the hypotheses require continuity of $\varphi_p(x)$ and $\varphi_p(b-)$ in $p$ only on the open parameter interval $(c, d)$ (omitting closed-interval endpoint continuity on $[c, d]$), omit boundary comparisons between $|\varphi_c(x)|$ and $\varphi_c(b-)$ and between $\varphi_d(x)$ and $-\varphi_d(b-)$ (and in Theorem 7'(c), `arXiv.TeX:255`, write $\varphi_p(x) < 0$ near $a$), while asserting uniqueness across all $p \in \mathbb{R}^+$.
   - **Disproofs & standing-hypothesis non-vacuity**: `Papers.arxiv_2404_05733.theorem7_literal_false` (on `counterexampleThm7` / `counterexampleThm7Boundary`) and `Papers.arxiv_2404_05733.theorem7'_literal_false` (on `counterexampleThm7'` / `counterexampleThm7'Boundary`) in [Errata.lean](Papers/arxiv_2404_05733/Errata.lean) prove under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that all literal hypotheses hold on $(a, b) = (0, 1)$ and $(c, d) = (1, 2)$ while no $p_0 \in (0, \infty)$ solves $|\varphi_{p_0}(t^{(p_0)})| = \varphi_{p_0}(1-)$. `Papers.arxiv_2404_05733.stratifiedMinimax_repaired_nonvacuous` provides explicit polynomial witnesses satisfying the repaired hypotheses.
   - **Sharp repair & downstream results**: Adding closed-interval continuity on $[c, d]$ and the endpoint boundary comparisons yields `Papers.arxiv_2404_05733.theorem7_repaired` and `Papers.arxiv_2404_05733.theorem7'_repaired` (via `PaperLib.Analysis.Real.StratifiedMinimax`), under which all downstream results in the paper—Statements 1–6, Propositions 1–6, Lemmas 1–11, Appendices A1–A7, and Mortici's Theorems 1–6—hold unconditionally.

2. **Section 2.2 MTP multiple-angle and Maclaurin formulas (`arXiv.TeX:449-473, 572-584`, `arXiv:2404.05733v2`)**:
   - **Multiple-angle index sign in Eq. `(2)` and Eq. `(*)`**: Table 1 (`arXiv.TeX:399-444`, formalized in `Papers.arxiv_2404_05733.table1_product_to_sum`) uses $(n + m - 2k)x$, i.e., $(q_i + r_i - 2k)x$, whereas Eq. `(2)` (`arXiv.TeX:456`) and the definition of $t$ after Eq. `(*)` (`arXiv.TeX:584`) print $(q_i - r_i - 2k)x$. `Papers.arxiv_2404_05733.eq2_literal_sign_false` verifies that $(q - r - 2k)x$ fails for $(q, r) = (0, 3)$ at $x = \pi / 4 \in (0, \pi / 2)$ ($\sqrt{2}/2 \neq \sqrt{2}/4$), whereas $(q + r - 2k)x$ holds identically.
   - **Strictness, argument variable, and domain in Eq. `(*)`**: Eq. `(*)` (`arXiv.TeX:572-584`) writes strict inequalities `>` / `<` (whereas equality holds at $t = 0$ and at the radius endpoints $t = \pm\sqrt{(n+3)(n+4)}$ as stated in Lemma 1, `arXiv.TeX:504-565`), writes $T^{\cos,0}(x)$ / $T^{\sin,0}(x)$ instead of $T^{\cos,0}(t)$ / $T^{\sin,0}(t)$, and omits the sign condition $t \ge 0$ (for sine) and radius bound $|t| \le \sqrt{(n+3)(n+4)}$. `Papers.arxiv_2404_05733.eq_star_literal_strict_false` records counterexamples to the strict/unrestricted literal inequalities, while `Papers.arxiv_2404_05733.lemma1_mtp_tejlor` proves the exact non-strict Lemma 1 bounds used in Appendices A1–A7 and Sections 5–6.

3. **Numerical approximations**:
   - The Maple `fsolve` displays in Sections 3.1, 3.2, 3.5, and 3.6 (`arXiv.TeX:1069-1097, 1465-1490, 2096-2133, 2240-2280`) are verified by the certified rational enclosures `statement{1,2,5,6}_{p0,d0}_bounds`. In Section 3.2 (`arXiv.TeX:1475`), the displayed 12-digit approximation `0.000252341144` differs slightly in its last two digits from the true minimax parameter $p_0 \in (0.0002523411, 0.00025234115) \subset (0.00025234, 0.00025235)$ verified by `statement2_p0_bounds`.
   - Section 4 (`Conclusion`, `arXiv.TeX:2306-2346`) is prose commentary with no formal mathematical claims.

---

## Module Architecture

Root export: [`Papers/arxiv_2404_05733.lean`](Papers/arxiv_2404_05733/)
(`Papers.arxiv_2404_05733`), verifying all claims under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero external megatheorems.

### Reusable `PaperLib` Foundations

- [`PaperLib/Analysis/SpecialFunctions/TrigMaclaurinBounds.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/TrigMaclaurinBounds.lean):
  `Real.sinMaclaurinPoly`, `Real.cosMaclaurinPoly`, alternating Maclaurin bounds (`mtp_tejlor`,
  Lemma 1), endpoint equalities, strict interior bounds, and Table 1 trigonometric power-reduction
  identities.
- [`PaperLib/Analysis/Real/NikeExtrema.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Real/NikeExtrema.lean):
  Nike theorem (`nike_unique_zero_and_min`) and Second Nike theorem
  (`second_nike_unique_zero_and_min`) on `(0, c)`.
- [`PaperLib/Analysis/Real/StratifiedMinimax.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Real/StratifiedMinimax.lean):
  `Real.IsIncreasinglyStratified`, `Real.IsDecreasinglyStratified`, repaired minimax existence,
  uniqueness, and `sInf`/`sSup` and `ENNReal` minimax optimality theorems.
- [`PaperLib/Analysis/SpecialFunctions/ComplexSinc.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/ComplexSinc.lean):
  smoothness and iterated derivatives of `Real.sinc` at `0`.
- [`PaperLib/Analysis/MonotoneRatio/BernoulliSeries.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Calculus/MonotoneRatio/BernoulliSeries.lean):
  convergent Bernoulli scalar power-series representations for `x / sin x`, `x / tan x`, and
  `(x / sin x) ^ 2`.

### Paper Formalization Modules (`Papers/arxiv_2404_05733/`)

- [`Errata.lean`](Papers/arxiv_2404_05733/Errata.lean): Section 2 open-interval minimax refutations (`theorem7_literal_false`,
  `theorem7'_literal_false`, `stratifiedMinimax_repaired_nonvacuous`), repaired minimax wrappers
  (`theorem7_repaired`, `theorem7'_repaired`), Nike wrappers (`nike_theorem_of_zero`,
  `second_nike_theorem_of_zero`), and Section 2.2 MTP identities and typographical disproofs
  (`table1_product_to_sum`, `eq2_literal_sign_false`, `lemma1_mtp_tejlor`,
  `eq_star_literal_strict_false`).
- [`MtpAppendices.lean`](Papers/arxiv_2404_05733/MtpAppendices.lean): Appendix A1–A7 mixed trigonometric-polynomial
  positivity certificates `fA1_pos`–`fA7_pos`.
- [`MtpExtra.lean`](Papers/arxiv_2404_05733/MtpExtra.lean): MTP derivative-numerator positivity proofs (`f5_pos`, `f6_pos`),
  smooth extensions, endpoint limits, and higher-derivative Nike hypotheses (`phi5_iteratedDeriv_*`,
  `phi6_iteratedDeriv_*`) needed for Statements 5 and 6.
- [`WilkerCubeBounds.lean`](Papers/arxiv_2404_05733/WilkerCubeBounds.lean) &
  [`WilkerCubeMinimax.lean`](Papers/arxiv_2404_05733/WilkerCubeMinimax.lean): Lemmas 2–3, Statement 1 `(i)`–`(v)`, certified
  minimax brackets `p₀ ∈ (0.010004, 0.010005)` and `d₀ ∈ (0.0024209, 0.0024210)`, Proposition 1,
  and Mortici's Theorem 1 (`theorem1_mortici`).
- [`CusaHuygensBounds.lean`](Papers/arxiv_2404_05733/CusaHuygensBounds.lean) &
  [`CusaHuygensMinimax.lean`](Papers/arxiv_2404_05733/CusaHuygensMinimax.lean): Lemmas 4–5, Statement 2 `(i)`–`(v)`,
  certified minimax brackets `p₀ ∈ (0.00025234, 0.00025235)` and
  `d₀ ∈ (0.000014887, 0.000014888)`, Proposition 2, and Mortici's Theorem 2 (`theorem2_mortici`).
- [`TangentBounds.lean`](Papers/arxiv_2404_05733/TangentBounds.lean): Lemmas 6–9, Statements 3–4 `(i)`–`(iii)`, boundary
  blowup remarks (`phi3_B3_tendsto_atTop`, `phi4_B4_tendsto_atTop`), Propositions 3–4, and Mortici's
  Theorems 3–4 (`theorem3_mortici`, `theorem4_mortici`).
- [`Statement5Bounds.lean`](Papers/arxiv_2404_05733/Statement5Bounds.lean): Lemma 10, Statement 5 `(i)`–`(v)`, certified
  minimax brackets `p₀ ∈ (0.072425, 0.072426)` and `d₀ ∈ (0.026471, 0.026472)`, Proposition 5, and
  Mortici's Theorem 5 (`theorem5_mortici`).
- [`Statement6Bounds.lean`](Papers/arxiv_2404_05733/Statement6Bounds.lean): Lemma 11, Statement 6 `(i)`–`(v)`, certified
  minimax brackets `p₀ ∈ (0.0066982, 0.0066983)` and `d₀ ∈ (0.0029637, 0.0029638)`, Proposition 6,
  and Mortici's Theorem 6 (`theorem6_mortici`).
