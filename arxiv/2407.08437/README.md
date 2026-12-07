# Derivatives of Theta Functions as Traces of Partition Eisenstein Series (`arXiv:2407.08437`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *DERIVATIVES OF THETA FUNCTIONS AS TRACES OF PARTITION EISENSTEIN SERIES*
- **Author(s)**: TEWODROS AMDEBERHAN, KEN ONO, AJIT SINGH
- **Copyright**: Copyright © 2025 TEWODROS AMDEBERHAN, KEN ONO, AJIT SINGH (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.08437 (`arXiv:2407.08437v4`); DOI: https://doi.org/10.1017/nmj.2024.30; Nagoya Mathematical Journal (Rank #90)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of the compiled paper `main.tex` (`arXiv:2407.08437`, lines 1–780 up to `\end{document}`; trailing uncompiled draft lines 781–844 are excluded).

- **Axioms**: Every theorem, lemma, and identity is proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero megatheorems.
- **Generality**: Algebraic formal power series identities hold over an arbitrary commutative $\mathbb{Q}$-algebra `R` (`[CommRing R] [Algebra ℚ R]`), and infinite-product identities hold over any `[CommRing R] [Algebra ℚ R] [TopologicalSpace R] [T2Space R]` (in particular `ℂ`, `ℝ`, and `ℚ` with discrete topology). Analytic level-1 modular form reductions are proved on the upper half-plane via Mathlib's `ModularForm.qExpansion` and transferred universally to `R`.
- **Source Discrepancy Repairs**: Two minor printed typos in `Examples` (3) (`main.tex:337` printing `1/405` instead of `1/27` for $U_{14}$, and `main.tex:347` printing $E_{14} = E_2^4 E_6$ instead of $E_4^2 E_6$) are formally disproved under standard Lean axioms and repaired so that all reduced weight-14 formulas hold faithfully; see [Formalization Notes](#formalization-notes).

## Module Map

Root import: [../arxiv-2407.08437.lean](Papers/arxiv_2407_08437/) (`Papers.arxiv_2407_08437`).

1. [Defs.lean](Papers/arxiv_2407_08437/Defs.lean) — Core definitions (`qDeriv`, `partitionEisensteinSeries`, `partitionEisensteinTrace`, `phiU`, `phiV`, `ramanujanV`, `thetaCharSeries`, `generalizedR`, `lambertOddSeries`, `altLambertOddSeries`) and evaluation APIs, built atop `PaperLib` carriers `PowerSeries.{eisensteinSeriesQ, jacobiOddMomentSeries, jacobiCubeSeries, ramanujanUSeries}`.
2. [BernoulliSincPolya.lean](Papers/arxiv_2407_08437/BernoulliSincPolya.lean) — Section 3.1 (`\eqref{sinc}` over `PaperLib`'s `PowerSeries.sincSeries`: `sincSeries_mul_exp_bernoulli`, `cos_mul_exp_bernoulli_pair`) and Section 3.2 (`Lemma \ref{PolyaGenFunction}`: `polya_cycle_index_gen_fun`, `coeff_exp_subst_partition`, `polya_cycle_index_examples`).
3. [QSeriesTrig.lean](Papers/arxiv_2407_08437/QSeriesTrig.lean) — Formal trigonometric power series (`cosScaled`, `sinScaled`), product-to-sum identities, and complex exponential bridge (`expI`, `jtp_unit_shift`).
4. [ThetaGenFun.lean](Papers/arxiv_2407_08437/ThetaGenFun.lean) — Section 2 (`Lemma \ref{GenFunction}`: `genFunction_trig`, `genFunction_complex`), specializations `chiNeg4` and `chi12` (using `PowerSeries.jacobiCubeSeries` and `PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries`), and `Theorem \ref{GenFunctionRamanujan}` (`genFunctionRamanujan_U*`, `genFunctionRamanujan_V*`).
5. [QSeriesIdentities.lean](Papers/arxiv_2407_08437/QSeriesIdentities.lean) — Bilateral character reductions (`half_tsum_kronecker_neg_four_sin`, `half_tsum_kronecker_twelve_cos`) and `Lemma \ref{jacobi_plus}` (1) (`jacobi_plus_one`).
6. [PowerSeriesIdentities.lean](Papers/arxiv_2407_08437/PowerSeriesIdentities.lean) — Bivariate variable-swap isomorphism `coeffSwap` and `Lemma \ref{jacobi_plus}` (2) via the Quintuple Product Identity (`jacobi_plus_two_pentagonal`, `jacobi_plus_two`).
7. [PowerSeriesProducts.lean](Papers/arxiv_2407_08437/PowerSeriesProducts.lean) — `Theorem \ref{PowerSeriesIdentities}` (1)–(2) (`powerSeriesIdentities_one*`, `powerSeriesIdentities_two*`) and cleared-denominator infinite product identities.
8. [ModularIdentities.lean](Papers/arxiv_2407_08437/ModularIdentities.lean) — Explicit Bernoulli values $B_4, \dots, B_{14}$, analytic `qExpansion` bridges, Ramanujan's differential equations `\eqref{diffeq}` (`qDeriv_eisensteinSeriesQ_one`/`two`/`three`), level-1 reductions $E_8, E_{10}, E_{12}, E_{14}$, Case-1 disproof of $E_{14} = E_2^4 E_6$, and quasimodular weighted-degree polynomial structure (`partitionEisensteinTrace_eq_weighted_poly`, `adjoin_eisensteinSeriesQ_eq`).
9. [LambertExponentials.lean](Papers/arxiv_2407_08437/LambertExponentials.lean) — Lambert series identities `\eqref{Sj}` (`lambertOddSeries_eq`) and `\eqref{AA}` (`altLambertOddSeries_eq`), double-sum identities `\eqref{eq1}` and `\eqref{eq2}` (`eq2_cosDoubleSum`), and exponential generating function formulas (`uGenSeriesR_eq_sin_mul_exp`, `vGenSeriesR_eq_cos_mul_exp_pair`).
10. [MainTheorem.lean](Papers/arxiv_2407_08437/MainTheorem.lean) — Single-part relation `partitionEisensteinSeries_singleton` ($E_{(k^1)} = E_{2k}$), `Theorem \ref{MainTheorem}` (1)–(2) (`ramanujanU_eq_partitionEisensteinTrace`, `ramanujanV_eq_partitionEisensteinTrace`), and Ramanujan's weighted-homogeneous polynomial claims (`ramanujanU_eq_weighted_poly`, `ramanujanV_eq_weighted_poly`).
11. [Examples.lean](Papers/arxiv_2407_08437/Examples.lean) — Ramanujan's low-weight formulas ($U_2 = E_2$ via `PowerSeries.ramanujanUSeries_one_eq_eisensteinSeriesQ`, `ramanujanU_two`, `ramanujanU_three`, $V_0, V_2, V_4, V_6$), `Examples (1)` ($t = 3$), `Examples (2)` ($t = 4$), and `Examples (3)` ($t = 7$, weight $14$, including the Case-1 disproof `ramanujanU_seven_ne_printed_erratum`, repaired `ramanujanU_seven_eq`, `ramanujanV_seven_eq`, and reduced forms `ramanujanU_seven_reduced` and `ramanujanV_seven_reduced`).

## Paper-to-Lean Correspondence

| Compiled Source Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2407_08437.*` / `PaperLib`) |
| :--- | :--- |
| `\eqref{U}`, `\eqref{V}`, `\eqref{Eisenstein}`, `\eqref{PartitionTrace}`, `\eqref{phiu}`, `\eqref{phiv}` | `PowerSeries.ramanujanUSeries`, `ramanujanV`, `PowerSeries.eisensteinSeriesQ`, `partitionEisensteinSeries`, `partitionEisensteinTrace`, `phiU`, `phiV` |
| Lines 215–216 ($U_0, U_2, U_4, U_6$ & $V_0, V_2, V_4, V_6$) | `PowerSeries.ramanujanUSeries_zero`, `PowerSeries.ramanujanUSeries_one_eq_eisensteinSeriesQ`, `ramanujanU_two`, `ramanujanU_three`, `ramanujanV_zero`, `ramanujanV_one`, `ramanujanV_two`, `ramanujanV_three` |
| Lines 229–230 (Ramanujan polynomial claim) | `ramanujanU_eq_weighted_poly`, `ramanujanV_eq_weighted_poly` |
| `\eqref{diffeq}` & Line 244 ($\mathbb{C}[E_2, E_4, E_6] = \mathbb{C}[E_2, E_4, \dots]$) | `qDeriv_eisensteinSeriesQ_one`, `qDeriv_eisensteinSeriesQ_two`, `qDeriv_eisensteinSeriesQ_three`, `adjoin_eisensteinSeriesQ_eq` |
| `Theorem \ref{GenFunctionRamanujan}` (1)–(2) | `genFunctionRamanujan_U`, `genFunctionRamanujan_U_expand_eight`, `genFunctionRamanujan_V`, `genFunctionRamanujan_V_expand_twentyfour` |
| Line 282 ($E_{(k^1)} = E_{2k}$) | `partitionEisensteinSeries_singleton` |
| `Theorem \ref{MainTheorem}` (1)–(2) | `ramanujanU_eq_partitionEisensteinTrace`, `ramanujanV_eq_partitionEisensteinTrace` |
| `Examples` (1) ($t = 3$) | `phiU_three_values`, `partitionEisensteinTrace_three_phiU` |
| `Examples` (2) ($t = 4$) | `phiV_four_values`, `partitionEisensteinTrace_four_phiV` |
| `Examples` (3) ($t = 7$, weight $14$, with Errata 1–2) | `ramanujanU_seven_eq`, `ramanujanU_seven_ne_printed_erratum`, `ramanujanV_seven_eq`, `eisensteinSeriesQ_four_eq`–`seven_eq`, `eisensteinSeriesQ_seven_ne_E2_pow_four_mul_E6`, `ramanujanU_seven_reduced`, `ramanujanV_seven_reduced` |
| Section 2 (`\eqref{Rdef}`, `Lemma \ref{GenFunction}`) | `thetaCharSeries`, `generalizedR`, `genFunction_trig`, `genFunction_complex` |
| Sections 3.1–3.2 (`\eqref{sinc}`, `\eqref{CIF}`, `Lemma \ref{PolyaGenFunction}`, `Example`) | `sincSeries_mul_exp_bernoulli`, `polya_cycle_index_gen_fun`, `polya_cycle_index_examples` |
| Section 3.3 (`Lemma \ref{jacobi_plus}`, `Theorem \ref{PowerSeriesIdentities}`) | `jacobi_plus_one`, `jacobi_plus_two`, `powerSeriesIdentities_one`, `powerSeriesIdentities_two` |
| Section 3.3 (`\eqref{Sj}`, `\eqref{eq1}`, `\eqref{eq2}`, `\eqref{identity1}`, `\eqref{keyidentity}`, `\eqref{AA}`) | `lambertOddSeries_eq`, `eq2_cosDoubleSum`, `coeffSwap_uProd_eq_exp`, `uGenSeriesR_eq_sin_mul_exp`, `altLambertOddSeries_eq`, `vGenSeriesR_eq_cos_mul_exp_pair` |

## Formalization Notes

Source: Tewodros Amdeberhan, Ken Ono, and Ajit Singh, *Derivatives of theta functions as Traces of Partition Eisenstein series*, `arXiv:2407.08437` (Nagoya Math. J., 2025, DOI `10.1017/nmj.2024.30`), compiled LaTeX source `main.tex` lines 1–780 (stopping at `\end{document}`; trailing lines 781–844 after `\end{document}` are uncompiled draft text and excluded).

Two minor printed typographical discrepancies appear in `Examples` (3) (`main.tex:337` and `main.tex:347`). Both are local, repairable discrepancies whose corrected identities match the downstream reduced formulas printed in `main.tex:350–355`. Both printed forms are formally disproved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and repaired in Lean.

### 1. Prefactor of `U_{14}` in `Examples` (3) (`main.tex:337`, `arXiv:2407.08437`)

- **Printed statement**: Line 337 of `main.tex` prints
  $$U_{14} = \frac{1}{405}(25025 E_2^7 - 210210 E_2^5 E_4 + \cdots + 552960 E_{14}).$$
- **Discrepancy**: At $q = 0$, every normalized series satisfies $U_{14}(0) = 1$ and $E_{2k}(0) = 1$. The constant term of the inner integer-coefficient polynomial (`uFourteenPoly`) is $27$, so $\frac{1}{405} \cdot 27 = \frac{1}{15} \neq 1$. Direct evaluation from $\phi_U$ (`main.tex:295`) gives $\phi_U((1^7)) = 25025 / 27$, and dividing the reduced polynomial at `main.tex:351` by $27$ gives constant term $1$. Thus the true prefactor is $\frac{1}{27}$ rather than $\frac{1}{405}$ (note $405 = 15 \cdot 27$).
- **Formal disproofs (standard Lean axioms only)**:
  - `Papers.arxiv_2407_08437.ramanujanU_seven_ne_printed_erratum` in [Examples.lean](Papers/arxiv_2407_08437/Examples.lean): proves `PowerSeries.ramanujanUSeries R 7 ≠ C (algebraMap ℚ R (1 / 405 : ℚ)) * uFourteenPoly R` over every nontrivial commutative $\mathbb{Q}$-algebra `R`.
  - `Papers.arxiv_2407_08437.ramanujanU_seven_ne_printed_erratum_rat` in [Examples.lean](Papers/arxiv_2407_08437/Examples.lean): concrete non-vacuity witness over $\mathbb{Q}$.
- **Repaired formalization**:
  - `Papers.arxiv_2407_08437.ramanujanU_seven_eq` proves $U_{14} = \frac{1}{27} \cdot \text{uFourteenPoly}$, from which the printed reduced expression `Papers.arxiv_2407_08437.ramanujanU_seven_reduced` (`main.tex:350–352`) follows directly.

### 2. Level-1 reduction identity for `E_{14}` in `Examples` (3) (`main.tex:347`, `arXiv:2407.08437`)

- **Printed statement**: Line 347 of `main.tex` prints $E_{14} = E_2^4 E_6$ alongside $E_{12} = \frac{250}{691} E_6^2 + \frac{441}{691} E_4^3$, $E_{10} = E_4 E_6$, and $E_8 = E_4^2$.
- **Discrepancy**: Comparing coefficients of $q^1$ gives $-24$ on the left ($E_{14}(q) = 1 - 24 q - \cdots$ since $-28 / B_{14} = -28 / (7/6) = -24$) versus $4(-24) + (-504) = -600$ on the right ($E_2(q)^4 E_6(q) = 1 - 600 q + \cdots$). Moreover, $E_2$ is quasimodular rather than a level-1 modular form, whereas $\dim M_{14}(\mathrm{SL}_2(\mathbb{Z})) = 1$ forces $E_{14} = E_4^2 E_6$ (an apparent exponent typo replacing $E_4^2$ with $E_2^4$; indeed the reduced formulas for $U_{14}$ and $V_{14}$ on lines 350–355 use $E_{14} = E_4^2 E_6$).
- **Formal disproofs (standard Lean axioms only)**:
  - `Papers.arxiv_2407_08437.eisensteinSeriesQ_seven_ne_E2_pow_four_mul_E6` in [ModularIdentities.lean](Papers/arxiv_2407_08437/ModularIdentities.lean): proves `PowerSeries.eisensteinSeriesQ R 7 ≠ PowerSeries.eisensteinSeriesQ R 1 ^ 4 * PowerSeries.eisensteinSeriesQ R 3` over every nontrivial commutative $\mathbb{Q}$-algebra `R`.
  - `Papers.arxiv_2407_08437.eisensteinSeriesQ_seven_ne_E2_pow_four_mul_E6_rat` in [ModularIdentities.lean](Papers/arxiv_2407_08437/ModularIdentities.lean): concrete non-vacuity witness over $\mathbb{Q}$.
  - `Papers.arxiv_2407_08437.qExpansion_E14_ne_E2_pow_four_mul_E₆` in [ModularIdentities.lean](Papers/arxiv_2407_08437/ModularIdentities.lean): analytic upper-half-plane $q$-expansion disproof.
- **Repaired formalization and downstream formulas**:
  - `Papers.arxiv_2407_08437.eisensteinSeriesQ_seven_eq` proves $E_{14}(q) = E_4(q)^2 E_6(q)$, which yields both `Papers.arxiv_2407_08437.ramanujanU_seven_reduced` and `Papers.arxiv_2407_08437.ramanujanV_seven_reduced` (`main.tex:350–355`).
