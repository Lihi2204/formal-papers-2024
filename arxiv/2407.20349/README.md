# Legendre transforms for type $A_{n}$ and $B_{n}$ $\vee$-systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper:** Misha Feigin, Leo Kaminski, and Ian A. B. Strachan, *"Legendre transforms for type $A_{n}$ and $B_{n}$ $\vee$-systems"*, `arXiv:2407.20349v1` (`https://arxiv.org/abs/2407.20349`), J. Phys. A: Math. Theor. **57** (2024), DOI [`10.1088/1751-8121/ad8cb3`](https://doi.org/10.1088/1751-8121/ad8cb3).
- **Namespace:** `Papers.arxiv_2407_20349`
- **Root umbrella:** [Papers/arxiv_2407_20349.lean](Papers/arxiv_2407_20349/)

## Source & Attribution

- **Title:** Legendre transforms for type $A_{n}$ and $B_{n}$ $\vee$-systems
- **Authors:** Misha Feigin, Leo Kaminski, and Ian A. B. Strachan
- **Original copyright & provenance:** Original paper copyright (c) 2024 the author(s), available at `https://arxiv.org/abs/2407.20349` (`arXiv:2407.20349v1`) and published at DOI `https://doi.org/10.1088/1751-8121/ad8cb3`.
- **Source license:** Creative Commons Attribution 4.0 International (`CC BY 4.0`), `https://creativecommons.org/licenses/by/4.0/` (full legal code: `https://creativecommons.org/licenses/by/4.0/legalcode`), provided without warranties or representations of any kind (Section 5).
- **Modifications & non-endorsement:** This directory contains an AI-authored Lean 4 formalization and translation of the mathematical definitions, lemmas, propositions, theorems, remarks, and proofs from `main.tex` into `Mathlib`/`TauCeti`/`PaperLib` carriers, together with repaired formulations and machine-checked counterexamples for minor typographical discrepancies noted below. No endorsement by the original authors or publisher is implied.

## Overview & Module Structure

All paper declarations live inside `namespace Papers.arxiv_2407_20349`, building on reusable analytic and spectral primitives contributed to `PaperLib`:

- Reusable `PaperLib` modules:
  - `PaperLib.Analysis.SpecialFunctions.ComplexTrilogarithm`: holomorphic derivative of `TauCeti.Polylog.polylog 3` on `Complex.slitPlane` (`PaperLib/Analysis/SpecialFunctions/ComplexTrilogarithm.lean`).
  - `PaperLib.Analysis.SpecialFunctions.CothPotential`: the function $f(z) = \frac{1}{6} z^3 - \frac{1}{4}\operatorname{Li}_3(e^{-2z})$, its higher derivatives ($f'''(z) = \coth z$), and branch-cut quadratic differences across slit domains (`PaperLib/Analysis/SpecialFunctions/CothPotential.lean`).
  - `PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent`: addition and three-term cyclic $\coth$ identities (`PaperLib/Analysis/SpecialFunctions/HyperbolicCotangent.lean`).
  - `PaperLib.Combinatorics.SpectralGraph.JoinSpectrum`: matrix determinant and explicit Sherman–Morrison inverse formulas for rank-one perturbations of weighted diagonal matrices (`PaperLib/Combinatorics/SpectralGraph/JoinSpectrum.lean`).
- Paper modules in `Papers/arxiv_2407_20349/`:
  - [`PartialCalculus.lean`](Papers/arxiv_2407_20349/PartialCalculus.lean): componentwise partial derivatives (`TauCeti.partialDeriv`), second/third partial operators, Clairaut symmetry, affine/linear-equivalence chain rules, and third-derivative matrix pullbacks.
  - [`LegendreWDVV.lean`](Papers/arxiv_2407_20349/LegendreWDVV.lean): quadratic gauge polynomials (`quadPoly`), generalized WDVV invariance (`SatisfiesWDVVAt`, `SatisfiesWDVVOn`), Dubrovin's Legendre transformation $S_\gamma$ (`IsLegendreTransformOn`, `IsLegendreTransformModQuadOn`), and WDVV preservation (Section 1, Definition 1.1, Proposition 1.1).
  - [`A2Example.lean`](Papers/arxiv_2407_20349/A2Example.lean): explicit $A_2$ rational prepotential (`a2Potential`), Legendre transform $S_1(F)$ (`a2LegendrePotential`), metric, and WDVV verification (Section 1, Eqs. (1.4)–(1.5)).
  - [`TypeARationalCoords.lean`](Papers/arxiv_2407_20349/TypeARationalCoords.lean), [`TypeARationalTransform.lean`](Papers/arxiv_2407_20349/TypeARationalTransform.lean), [`TypeARationalWDVV.lean`](Papers/arxiv_2407_20349/TypeARationalWDVV.lean): multi-parameter $A_n$ rational prepotential, inverse metric, coordinate inversion, transformed second partials, explicit Legendre transform $\widehat{F}$, and WDVV proofs (Section 2, Lemmas 2.1–2.2, Theorem 2.3).
  - [`TypeBRationalCoords.lean`](Papers/arxiv_2407_20349/TypeBRationalCoords.lean), [`TypeBRationalTransform.lean`](Papers/arxiv_2407_20349/TypeBRationalTransform.lean), [`TypeBRationalWDVV.lean`](Papers/arxiv_2407_20349/TypeBRationalWDVV.lean): multi-parameter $B_n$ rational prepotential, inverse metric, coordinate inversion, transformed second partials, explicit Legendre transform $\widehat{F}$, and WDVV proofs (Section 3, Lemmas 3.1–3.2, Theorem 3.3).
  - [`CothAndThirdDeriv.lean`](Papers/arxiv_2407_20349/CothAndThirdDeriv.lean), [`TypeATrigonometricVV.lean`](Papers/arxiv_2407_20349/TypeATrigonometricVV.lean), [`TypeATrigonometricWDVV.lean`](Papers/arxiv_2407_20349/TypeATrigonometricWDVV.lean): multi-parameter trigonometric $A_n$ prepotential `anTrigPotential`, metric determinant/inverse, $F_i \eta^{-1} F_j$ antisymmetrization, generic necessary/sufficient WDVV condition (`anTrigWdvvPoly`), Remark ($b = -\frac{1}{2}aM$), and singular cases $b M + c = 0$ (Section 4, Theorem 4.1, Lemmas 4.2–4.6, Theorems 4.7–4.8).
  - [`ComparisonTypeAPoly.lean`](Papers/arxiv_2407_20349/ComparisonTypeAPoly.lean), [`ComparisonTypeA.lean`](Papers/arxiv_2407_20349/ComparisonTypeA.lean): identification of Legendre-transformed $A_n$ rational solutions with the trigonometric $A_n$ family up to quadratic gauge polynomials and unconditional WDVV transfer (Section 5.1, Theorem 5.1).
  - [`BCTrigonometric.lean`](Papers/arxiv_2407_20349/BCTrigonometric.lean), [`ComparisonTypeB.lean`](Papers/arxiv_2407_20349/ComparisonTypeB.lean), [`ComparisonTypeBInverse.lean`](Papers/arxiv_2407_20349/ComparisonTypeBInverse.lean): Alkadhem–Feigin $BC_{n-1}$ trigonometric prepotential `bcTrigPotential` and bidirectional comparison with $B_n$ rational Legendre transforms up to quadratic gauge terms (Section 5.2, Theorems 5.2–5.3).
  - [`SourceCounterexamples.lean`](Papers/arxiv_2407_20349/SourceCounterexamples.lean): explicit machine-checked counterexamples on canonical paper domains verifying each discrepancy listed in `## Formalization Notes`.

## Source-to-Lean Theorem Correspondence

| Paper item | Source location (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2407_20349` | Notes |
| --- | --- | --- | --- |
| Definition 1.1 ($S_\gamma$, Eq. (1.3)) | L105–113 | `IsLegendreTransformOn`, `IsLegendreTransformModQuadOn` | Both exact and mod-quadratic forms formalized |
| Proposition 1.1 (WDVV symmetry) | L120–122 | `satisfiesWDVVAt_of_isLegendreTransformOn`, `satisfiesWDVVOn_of_isLegendreTransformOn`, `satisfiesWDVVOn_of_isLegendreTransformModQuadOn` | Section 1 |
| $A_2$ example, Eqs. (1.4)–(1.5) | L135–149 | `a2Potential`, `a2Metric`, `a2LegendrePotential`, `satisfiesWDVVOn_a2Potential`, `isLegendreTransformModQuadOn_a2`, `satisfiesWDVVOn_a2LegendrePotential` | Repaired sign `- (hx 0) ^ 2 * hx 1` (see notes) |
| Section 2 setup, Eqs. (2.1)–(2.3) | L165–189 | `anRatPotential`, `anRatMetric`, `anRatInvMetric`, `anRatMetric_mul_anRatInvMetric` | Generic $k_i \neq 0$, $K + 1 \neq 0$ |
| Lemma 2.1, Eqs. (2.5)–(2.6) | L206–212 | `anRat_coord_inv`, `anRat_log_coord_gamma` | Verified on `anRatDomain γ` |
| Lemma 2.2 | L247–262 | `anRatPotential_secondPartial_gamma`, `anRatPotential_secondPartial_diag_ne`, `anRatPotential_secondPartial_offdiag_ne` | Modulo constant shifts |
| Theorem 2.3, Eq. (2.10) | L322–331 | `anRatLegendrePotential`, `isLegendreTransformModQuadOn_anRat`, `satisfiesWDVVOn_anRatLegendrePotential_image`, `satisfiesWDVVOn_anRatPotential_all` | Verified up to quadratic terms |
| Section 3 setup, Eqs. (3.1)–(3.3) | L340–353 | `bnRatPotential`, `bnRatMetric`, `bnRatInvMetric`, `bnRatMetric_mul_bnRatInvMetric` | Generic $k_i \neq 0$, $K \neq 0$ |
| Lemma 3.1, Eqs. (3.5)–(3.6) | L367–373 | `bnRat_coord_inv`, `bnRat_log_coord_gamma` | Repaired `Complex.tanh` for printed `coth` (see notes) |
| Lemma 3.2 | L411–428 | `bnRatPotential_secondPartial_gamma`, `bnRatPotential_secondPartial_diag_ne`, `bnRatPotential_secondPartial_offdiag` | Repaired `tanh` in proof; matches target formulas |
| Theorem 3.3, Eq. (3.9) | L491–500 | `bnRatLegendrePotential`, `isLegendreTransformModQuadOn_bnRat`, `satisfiesWDVVOn_bnRatLegendrePotential`, `satisfiesWDVVOn_bnRatPotential` | Verified up to quadratic terms |
| Theorem 4.1, Eqs. (4.1)–(4.4) | L511–529 | `anTrig_satisfiesWDVVOn`, `anTrig_wdvv_converse` | Both sufficiency (`n > 0`) and necessity (`n ≥ 3`) |
| Lemma 4.2 | L559–570 | `thirdPartial_anTrigPotential`, `thirdDerivMatrix_anTrigPotential` | Proof step Eq. (4.10) clarified |
| Lemma 4.3, Eq. (4.11) | L587–596 | `sum_anTrigV_eq`, `sum_thirdDerivMatrix_anTrigPotential_eq`, `anTrigEta` | Section 4 |
| Lemma 4.4, Eq. (4.13) | L624–633 | `anTrigEta_det`, `isUnit_anTrigEta_det_iff`, `anTrigEta_mul_anTrigInvEta`, `anTrigEta_inv_eq` | Clarified `b * M + c ≠ 0` hypothesis for inverse formula |
| Lemma 4.5, Eq. (4.22) | L693–702 | `anTrig_FBF_antisymm` | Section 4 |
| Lemma 4.6 | L744–751 | `anTrig_V_invQ_V_antisymm`, `anTrigLambda_antisymm` | Section 4 |
| Remark ($b = -\frac{1}{2}aM$) | L907–912 | `anTrigEta_diagonal_of_b_eq`, `anTrigWdvvPoly_iff_of_b_eq` | Diagonal metric and quadratic criterion |
| Theorem 4.7 | L917–926 | `anTrig_sc1_satisfiesWDVVOn`, `anTrig_sc1_converse` | Sufficiency and necessity (`n ≥ 3`) for `b M + c = 0` |
| Theorem 4.8 | L942–956 | `sum_anTrigScH_smul_thirdDerivMatrix_eq`, `anTrig_sc2_metric_eq` | Repaired with nonvanishing hypothesis on exponential sum |
| Theorem 5.1 | L988–1015 | `anRat_to_anTrig_eq_mod_quadPoly`, `anRat_to_anTrig_eq_mod_quadPoly_of_strip`, `satisfiesWDVVOn_anRatLegendrePotential`, `satisfiesWDVVOn_anRatPotential` | Up to quadratic terms; see `b M + c` note at L1079 |
| Theorem 5.2 | L1113–1141 | `b2bc_cond_ne_zero`, `b2bc_h_ne_zero`, `b2bc_lambda_ne_zero`, `bnRat_to_bcTrig_eq_mod_quadPoly` | Repaired to hold modulo quadratic terms |
| Theorem 5.3 | L1173–1195 | `bc2b_paramSum_eq`, `bc2bK0_ne_zero`, `bc2bK_ne_zero`, `bc2bR_ne_zero`, `bcTrig_to_bnRat_eq_mod_quadPoly` | Repaired with `r - 2q + 4s ≠ 0` and mod-quadratic equality |

## Formalization Notes

Every item compiled in `main.tex` (`arXiv:2407.20349v1`) is sound or admits a direct, sharp repair documented and proven alongside explicit counterexamples in [`SourceCounterexamples.lean`](Papers/arxiv_2407_20349/SourceCounterexamples.lean):

1. **Section 1, Eq. (1.5) (`main.tex:148`):** The printed $A_2$ Legendre transform contains $+(\hat{x}^1)^2\hat{x}^2$ instead of $-(\hat{x}^1)^2\hat{x}^2$. With the positive sign (`a2PrintedPotential`), `a2Printed_hessian_counterexample` shows that the $(0,1)$-second partial derivative disagrees with `a2LegendrePotential` at `(1, 1)` by $4$, and `a2Printed_wdvv_counterexample` shows that `SatisfiesWDVVAt a2PrintedPotential a2Metric` fails at `(0, log 2 / 3)`. All results in `A2Example.lean` use the corrected sign `- hx 0 ^ 2 * hx 1`.
2. **Section 3, Lemma 3.1 (`main.tex:367–403`) and Lemma 3.2 proof (`main.tex:454`):** The proof at line 394 rewrites $(e^{2u} - 1)/(e^{2u} + 1)$ as $\coth u$ rather than $\tanh u$, propagating $\coth$ into Eqs. (3.5)–(3.6) and line 454. At the domain witness `bnRatWitness 0` (`n = 2`), `bnRat_printed_coth_counterexample` proves that `(e^{2u} - 1)/(e^{2u} + 1) ≠ Complex.coth u`, `x 1 ≠ x 0 * Complex.coth u`, and `1 - Complex.coth u ^ 2 ≠ 1 - Complex.tanh u ^ 2`. Lemma 3.1 (`bnRat_coord_inv`, `bnRat_log_coord_gamma`) and Lemma 3.2 are formalized with `Complex.tanh`, after which the printed second-partial formulas of Lemma 3.2 hold verbatim.
3. **Section 4, Eq. (4.10) in Lemma 4.2 proof (`main.tex:581`):** The identity omits the factor $m_k$, printing $\delta_{krs} c$ instead of $\delta_{krs} m_k c$; `anTrig_cubic_sum_printed_counterexample` exhibits $n = 1, m_0 = 2, c = 1$ where the third partial equals $2 \neq 1$. Lemma 4.2 itself (`thirdPartial_anTrigPotential`) includes $m_k c$ and is verified as stated.
4. **Section 4, Lemma 4.4 (`main.tex:624–633`):** The statement assumes only non-singularity of $\eta$ and concludes Eq. (4.13) for $\eta^{-1}$ by inverting the diagonal matrix $A = (b M + c) \operatorname{diag}(m)$ (Eq. (4.16)). When $n = 1$, $\det \eta = (a M^2 + 3 b M + c) m_0$ can be nonzero even when $b M + c = 0$: `anTrig_det_nonsing_bM_add_c_zero_counterexample` exhibits $n = 1, m = ![1], a = 1, b = 1, c = -1$ with $\det \eta = 3 \neq 0$ and $b M + c = 0$. The formalization states `isUnit_anTrigEta_det_iff` (`a M^2 + 3 b M + c ≠ 0 ∧ (n = 1 ∨ b M + c ≠ 0)`) and supplies explicit hypotheses `b M + c ≠ 0` and `a M^2 + 3 b M + c ≠ 0` in `anTrigEta_inv_eq`.
5. **Section 4, Theorem 4.8 (`main.tex:942–956`):** Assuming only $b M + c = 0$, $b = \pm 1$, and $a M + 2b \neq 0$, the denominator factor $\sum_{q=1}^n m_q e^{2 b y_q}$ in $\kappa$ can vanish on the regular domain `anTrigDomain n`. Both `anTrig_sc2_kappa_zero_counterexample` and `anTrig_sc2_kappa_zero_counterexample'` witness this at $n = 2$, $a = b = 1$, $m = (1, -e^2)$, $y = (2, 1)$. The repaired theorem `anTrig_sc2_metric_eq` adds the explicit hypothesis `∑ q, m q * Complex.exp (2 * b * y q) ≠ 0`, under which $\kappa \neq 0$ and $Q = \kappa^{-1} \sum_k h_k F_k(y)$ holds.
6. **Section 5.1, `main.tex:1079` and Theorem 5.1 (`main.tex:988–1015`):**
   - At line 1079, the text states $b M + c = k_\gamma$ for the parameter formulas in Theorem 5.1, whereas the exact identity (`anRat2Trig_cond1`, `anRat2Trig_bM_add_c_ne_kGamma`) is $b M + c = -2 k_\gamma$ (which still guarantees $b M + c \neq 0$ whenever $k_\gamma \neq 0$).
   - Because Theorem 2.3 and the principal branch identity `cothPotential z - cothPotential (-z) = (π i / 2) z^2 + (π^2 / 6) z` (`PaperLib.Analysis.SpecialFunctions.CothPotential`) introduce quadratic branch jumps upon reversing signs in `f`, Theorem 5.1 holds modulo quadratic polynomials on connected open subsets of `anRat2TrigDomain k γ` (`anRat_to_anTrig_eq_mod_quadPoly`, explicitly computed on `anRat2TrigStrip` in `anRat_to_anTrig_eq_mod_quadPoly_of_strip`), whereas exact equality without a quadratic polynomial fails (`anRat2Trig_exact_eq_counterexample`, difference $i \pi^3 / 96 \neq 0$ at $n=2, k=![1,1], \gamma=0$).
7. **Section 5.2, Theorems 5.2 and 5.3 (`main.tex:1113–1195`):**
   - Because $f(z)$ and $\tilde{f}(z) = -f(-i z)$ differ from `-f(i z)` by a nonzero quadratic polynomial across coordinate domains, exact equality in the prepotential identities of Theorems 5.2 and 5.3 fails on their canonical domains (`b2bc_exact_eq_counterexample`, difference $-i\pi^3/54 \neq 0$; `bc2b_exact_eq_counterexample`, difference $-i\pi^3/4 \neq 0$). The repaired theorems `bnRat_to_bcTrig_eq_mod_quadPoly` and `bcTrig_to_bnRat_eq_mod_quadPoly` establish the exact comparison up to a complex quadratic polynomial on every connected open subset of `b2bcDomain` and `bc2bDomain`, preserving third derivatives and WDVV satisfaction.
   - In Theorem 5.3, the reconstructed $B_n$ parameter $k_0 = (r - 2q + 4s)/(2q)$ vanishes unless $r - 2q + 4s \neq 0$, even when all stated $BC_{n-1}$ conditions ($q \neq 0, q \neq 2s, h \neq 0, r + 8s + 2q(M-2) \neq 0, m_i \neq 0$) hold (`bc2bK0_vanishes_counterexample` at $q=1, r=2, s=0, m=![2]$). Adding `r - 2 * q + 4 * s ≠ 0` ensures `bc2bK0 q r s ≠ 0` (`bc2bK0_ne_zero`).
