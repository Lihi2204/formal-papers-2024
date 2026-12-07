# On Certain Harmonic Zeta Functions (`arXiv:2403.07123v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Mümün Can, Levent Kargın, Mehmet Cenkci, and Ayhan Dil, *"On certain harmonic zeta functions"* (`arXiv:2403.07123v1`, `C_H_Zeta.tex`).

## Source & Attribution

- **Title**: *On certain harmonic zeta functions*
- **Author(s)**: Mümün Can, Levent Kargın, Mehmet Cenkci, Ayhan Dil
- **Copyright**: Copyright © 2024 Mümün Can, Levent Kargın, Mehmet Cenkci, and Ayhan Dil (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.07123v1 (`arXiv:2403.07123v1`, submitted 2024-03-11); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the inline [Formalization Notes](#formalization-notes) section below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Canonical carriers**: Objects are built directly on upstream `Mathlib`, `TauCeti`, and `PaperLib` carriers, including `Harmonic.genHarmonic` and `Harmonic.oddHarmonic` (`PaperLib.NumberTheory.Harmonic.Defs`), `Harmonic.oddHarmonicEulerSum_one_two` and `Harmonic.tsum_genHarmonic_one_div_odd_pow_two` (`PaperLib.NumberTheory.Harmonic.OddEulerSum`), `riemannZeta` and `riemannZeta₀` (`Mathlib.NumberTheory.LSeries.RiemannZeta`, `Mathlib.NumberTheory.Harmonic.ZetaAsymp`), `HurwitzZeta.hurwitzZeta` (`Mathlib.NumberTheory.LSeries.HurwitzZeta`, `PaperLib.NumberTheory.LSeries.HurwitzIdentities.Multiplication`, `PaperLib.NumberTheory.LSeries.HurwitzZetaZero`), `Complex.hurwitzLerchPhi` (`PaperLib.NumberTheory.LSeries.HurwitzLerchContinuation`), `PaperLib.DirichletEta.dirichletEta` (`PaperLib.NumberTheory.LSeries.DirichletEta.Basic`), `Complex.polygamma` (`PaperLib.Analysis.SpecialFunctions.Polygamma`), `Complex.hasDerivAt_inv_Gamma_neg_nat` (`TauCeti.Analysis.SpecialFunctions.Gamma.Order`), and `Polynomial.bernoulli` / `_root_.bernoulli` (`Mathlib.NumberTheory.BernoulliPolynomials`).
- **Source coverage & explicit exclusions**:
  - Covers the compiled source `C_H_Zeta.tex` (`arXiv:2403.07123v1`, submitted 2024-03-11).
  - The cited background Eq. (4) from Alkan (2013) (`C_H_Zeta.tex`:296–319) expressing $\zeta_O(m)$ as $\mathbb{Q}(\pi)$-linear combinations of log-sine integrals $I_{v,\pi}, I_{2v+1,2\pi}, J_{v,\pi}, J_{2v+1,2\pi}$ — together with the prose observation combining Eq. (4) with Eqs. (10)–(12) (`C_H_Zeta.tex`:422–426) — is outside the formalization scope. The paper's own positive-integer reduction formulas Eqs. (10)–(12) are proved unconditionally (`etaH_nat_eq`, `zetaH_half_nat_eq`, `etaHMinus_nat_eq`).
  - Seven statement, numerical-table, and intermediate-proof discrepancies in the source preprint are repaired in the main theorems and accompanied by compiling counterexamples in `ErrataCounterexamples.lean` and `ErrataRemarkCounterexample.lean`; see [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

All declarations live in `namespace Papers.arxiv_2403_07123` across the modules in [Papers/arxiv_2403_07123/](Papers/arxiv_2403_07123/).

| Module | Paper sections / content | Key formalized results |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2403_07123/Defs.lean) | §1–§5 definitions | `shiftedHarmonic`, `skewHarmonic`, `shiftedSkewHarmonic`, `paramHarmonic`, `periodIndicator`, `periodicHarmonic`, `bernoulliLogCoeff`, `hurwitzZetaPos`, `hurwitzZetaReg`, `stieltjesConst`, `hankelIntegral`, `zetaA`, `zetaH3`, `zetaH`, `paramEulerSumPP`, `etaH`, `etaHMinus`, `zetaHMinus`, `zetaOdd`, `gammaA`, `gammaH`, `gammaHTilde`, `gammaHMinus`, `gammaO`, `dCoeff` |
| [HurwitzZetaPos.lean](Papers/arxiv_2403_07123/HurwitzZetaPos.lean) | §1–§3 Hurwitz zeta, $\gamma(m,a)$, $\Gamma(s)\zeta(s)$ Laurent series | Holomorphicity, shift laws, multiplication theorem, negative-integer Bernoulli evaluations for `hurwitzZetaPos`, `stieltjesConst 0 a = -Complex.polygamma 0 a`, Laurent expansions of `gammaMulZeta` and `gammaZetaLogDeriv` at $0, 1, 1 - 2j$ |
| [HankelIntegral.lean](Papers/arxiv_2403_07123/HankelIntegral.lean) | §2.2 Hankel contour $I(s,k)$, §3 $D_{n,k}$ & $i_{m,k}$ | Analyticity and power series of `hankelKernel`, $\varepsilon$-invariance and entirety of `hankelIntegral`, Mellin splice `hankelMellinTerm`, vanishing at positive integers, values at $-m$ |
| [AltHarmonicAnalytic.lean](Papers/arxiv_2403_07123/AltHarmonicAnalytic.lean) | §1, §4–§5 $\eta_H(s,a)$ & $\eta_{H^-}(s,a)$ | Entirety and Dirichlet series of `etaH`, `etaH_two_eq`, `etaH_zero_one`, `etaH_neg_two_mul_one`, Taylor series at $s = 1$ (`iteratedDeriv_etaH_one`), Mellin integrability and Dirichlet series for `etaHMinus` (Eq. (31)) |
| [HarmonicZetaMellin.lean](Papers/arxiv_2403_07123/HarmonicZetaMellin.lean) | §1, §5 regularized Mellin integrals for $\zeta_H(s,a,b)$ | Hurwitz–Lerch upper tail `upperMellinTail`, constant `tailConst a = -digamma a - γ`, Bernoulli kernel remainder bounds, Mellin representation of `zetaH3With` |
| [HarmonicZetaAnalytic.lean](Papers/arxiv_2403_07123/HarmonicZetaAnalytic.lean) | §1, §4–§5 analytic continuation & poles of $\zeta_H$ and $S_{1,s}^{++}$ | Meromorphic continuation `analyticOnNhd_zetaH3` / `analyticOnNhd_zetaH`, Dirichlet series `hasSum_zetaH` (Eq. (2)) / `hasSum_paramEulerSumPP` (Eq. (37)), shift Eq. (33), Laurent series Eq. (3) at $s = 1$, poles/residues at $0$ and $1 - 2j$, negative-even values, repaired `paramEulerSumPP_zero_zero_half` |
| [HankelContinuation.lean](Papers/arxiv_2403_07123/HankelContinuation.lean) | §1–§3 Prop. 1.1 / Thm. 1.2 setup, poles & Eq. (17) | Generating function Eq. (5), Dirichlet series `hasSum_zetaA`, analytic continuation `theorem_mteo1` (Thm. 1.2, Eq. (7)), poles and residues Eq. (16) at $1, 0, 1 - 2j$, Laurent expansion `hasSum_zetaA_laurent_at_one` (Eq. (17)) |
| [ZetaAValues.lean](Papers/arxiv_2403_07123/ZetaAValues.lean) | §3 Prop. 3.1, Eq. (21), Corollaries 3.3–3.5 | Closed-form $\gamma_{A(k)}(m)$ (Prop. 3.1 / Eq. (19), `proposition_ev1`), generating function Eq. (21) (`hasSum_bernoulliLogCoeff_generating`), Corollary 3.3 $\zeta_{A(k)}(-2m)$ (`zetaA_neg_two_mul`), Corollaries 3.4–3.5 Laurent expansions of $\zeta_{A(k)}$ at $s = 0$ and $s = 1 - 2j$ |
| [LimitAsymptotics.lean](Papers/arxiv_2403_07123/LimitAsymptotics.lean) | §3.1 Lemma 3.1, Lemma 3.3, Eq. (25) | Abel summation (Lemma 3.1, `abel_summation_formula`), exact sum identity `sum_Icc_periodicHarmonic_mul`, $O(\log x)$ error estimate (Lemma 3.3 / Eq. (25), `lemma_lemAnk`), integrability on $(1, \infty)$ |
| [LaurentValues.lean](Papers/arxiv_2403_07123/LaurentValues.lean) | §1–§4 Prop. 1.1, Corollaries 3.1–3.2, Corollary 4.1 | Multiplication law (Prop. 1.1 / Eq. (6), `proposition_raabe`), `sum_stieltjesConst_zero_div`, Corollary 3.1 / Eq. (18) (`corollary_hgRaabe`), repaired Corollary 3.2 (`corollary_ghm`) and Corollary 4.1 / Eq. (29) (`corollary_ghm1b2_1`) |
| [LimitFormula.lean](Papers/arxiv_2403_07123/LimitFormula.lean) | §3.1 Lemmas 3.2, 3.4, 3.5, Thm. 3.2 (Eq. (23)) | Lemma 3.2 (`zetaA_eq_integral_sum`), holomorphicity and repaired Taylor series (Lemma 3.4, `hasSum_asympAuxiliary_laurent` on $\|s - 1\| < 1$), weighted asymptotic (Lemma 3.5, `lemma_lem4`), limit formula (Thm. 3.2 / Eq. (23), `theorem_mteo2` / `theorem_mteo2_real`) |
| [HalfArgStieltjes.lean](Papers/arxiv_2403_07123/HalfArgStieltjes.lean) | §4 Prop. 4.1, Eqs. (31)–(36), $\zeta_{H^-}$ | Generating function for $H_n^-(a)$, half-argument functional laws Eqs. (32) and (34), Prop. 4.1 / Eq. (30) (`proposition_ghm1b2_2`), meromorphicity and Laurent series of `zetaHMinus`, repaired Eq. (35) (`gammaH_half_eq_gammaHMinus`) and Eq. (36) (`gammaHMinus_eq`) |
| [OddZetaAndSums.lean](Papers/arxiv_2403_07123/OddZetaAndSums.lean) | §1 Eqs. (10)–(12) & §5 Thm. 1.3, Corollaries 5.1–5.4, sums | Shift Eq. (38), Thm. 1.3 Eqs. (8)–(9) (`theorem_mteo3_paramEulerSumPP`, `theorem_mteo3_zetaOdd`), Eqs. (10)–(12), Corollaries 5.1–5.2 / Eqs. (39)–(40) (`hasSum_zetaOdd_laurent_at_one`, `hasSum_paramEulerSumPP_laurent_at_one`, `gammaO_eq`, `dCoeff_eq`), residues at $1 - 2m$, repaired Corollary 5.3 (`tendsto_paramEulerSumPP_zero`, `tendsto_zetaOdd_zero`), Corollary 5.4 (`zetaOdd_neg_two_mul`), weight-3 values `zetaOdd_two` & `paramEulerSumPP_two_zero_half`, and the four factorial series |
| [ErrataCounterexamples.lean](Papers/arxiv_2403_07123/ErrataCounterexamples.lean) | Errata 1–5 & 7 counterexamples | Disproofs on canonical carriers for Corollary 3.2, Corollary 4.1 / Eq. (29), Eqs. (35)–(36) & $\gamma_{H^-}(0)$ table, Corollary 5.3 & $\sum d_n/n!$, intermediate steps of Lemma 3.3, and Lemma 3.4 series divergence at $s = 3, k = 1$ |
| [ErrataRemarkCounterexample.lean](Papers/arxiv_2403_07123/ErrataRemarkCounterexample.lean) | Erratum 6 counterexample | Analytic proof `0 < Re(η_H'(1, 1))`, disproof of $\eta_H^{(1)}(1) = \gamma_{\widetilde{H}}(1)$, and nonzero shifts in Eqs. (39)–(40) at $n = 1$ |

## Formalization Notes

Discrepancies identified when formalizing Mümün Can, Levent Kargın, Mehmet Cenkci, and Ayhan Dil, *"On certain harmonic zeta functions"* (`C_H_Zeta.tex`, `arXiv:2403.07123v1`, submitted 2024-03-11). Each substantive item is accompanied by a compiling Lean 4 counterexample on the paper's canonical carriers and the corresponding repaired theorem.

### 1. Corollary 3.2 (`C_H_Zeta.tex`:937–949; cf. `[KDCC, Proposition 13]`)

- **Discrepancies in printed formula (`C_H_Zeta.tex`:941–946)**:
  1. Line 942 prints a product $+\gamma(m + 1) \frac{(-1)^m \psi^{(m+1)}(1)}{m + 1}$ instead of the difference $+\gamma(m + 1) - \frac{(-1)^m \psi^{(m+1)}(1)}{m + 1}$. Specializing Proposition 3.1 / Eq. (19) (`C_H_Zeta.tex`:855–867) at $k = 1$ ($\ln 1 = 0$) leaves only the $v = m$ term of the $\gamma(v + 1)$ sum ($+\gamma(m + 1)$) and the $v = 0$ term of the $\psi^{(v+1)}(1)$ sum ($-\frac{(-1)^m \psi^{(m+1)}(1)}{m + 1}$).
  2. Line 945 prints $-(-1)^{m-v}\psi^{(m-v)}(1)\gamma(v)$ inside $(-1)^m \sum_{v=0}^m \binom{m}{v}(\cdots)$, which makes the expanded coefficient $(-1)^{2m-v}\psi^{(m-v)}(1)\gamma(v) = (-1)^v\psi^{(m-v)}(1)\gamma(v)$ instead of $(-1)^m (-1)^v \psi^{(m-v)}(1)\gamma(v)$, affecting every odd $m$.
- **Lean counterexamples**:
  - `Papers.arxiv_2403_07123.erratum1_ghm_m0` (`ErrataCounterexamples.lean`): proves `ghmPrinted 0 ≠ gammaH 0 1` using `neg_eulerMascheroniConstant_le_stieltjesConst_one_re` ($-\gamma \le \operatorname{Re}(\gamma(1, 1))$).
  - `Papers.arxiv_2403_07123.erratum1_ghm_l945_m1` (`ErrataCounterexamples.lean`): after repairing line 942 to a difference (`ghmL942Fixed`), proves `ghmL942Fixed 1 ≠ gammaH 1 1`.
- **Repaired theorem**: `Papers.arxiv_2403_07123.corollary_ghm` (`LaurentValues.lean`).

### 2. Corollary 4.1 / Eq. (29) (`C_H_Zeta.tex`:1404–1415)

- **Discrepancy (`C_H_Zeta.tex`:1408)**: Prints $\frac{\ln 2}{n + 2}$ with a stray index $n$ instead of $\frac{\ln 2}{m + 2}$ (cf. Corollary 3.1 / Eq. (18) at L840 and Proposition 4.1 / Eq. (30) at L1423).
- **Lean counterexamples**:
  - `Papers.arxiv_2403_07123.erratum2_ghm1b2_1_stray_n` (`ErrataCounterexamples.lean`): proves `ghm1b2Printed 1 n ≠ gammaH 1 (1 / 2)` for every `n ≠ 1`.
  - `Papers.arxiv_2403_07123.erratum2_ghm1b2_1_m1_n0` (`ErrataCounterexamples.lean`): specialization at $m = 1, n = 0$.
- **Repaired theorem**: `Papers.arxiv_2403_07123.corollary_ghm1b2_1` (`LaurentValues.lean`).

### 3. Eqs. (35)–(36) and $\gamma_{H^-}(0)$ Table Entry (`C_H_Zeta.tex`:520, 1542–1547, 1581–1587)

- **Discrepancies**:
  - Eq. (35) (`C_H_Zeta.tex`:1543, citing `[KDCC, Proposition 12]`) prints $2(-1)^m \frac{\log^{m+1} 2}{m + 1}$ instead of $2(-1)^m \frac{\log^{m+2} 2}{m + 1}$, missing a factor of $\log 2$.
  - The inverted binomial-transform identity Eq. (36) (`C_H_Zeta.tex`:1586) carries over the same missing factor of $\log 2$, printing $-2(-1)^v \frac{\log^{v+1} 2}{v + 1}$ instead of $-2(-1)^v \frac{\log^{v+2} 2}{v + 1}$.
  - Because the numerical table for $\gamma_{H^-}(n)$ (`C_H_Zeta.tex`:520–563) is evaluated from Eq. (36), the tabulated entry $+0.42762775101889\ldots$ at $n = 0$ is shifted by $-\log 2(1 - \log 2)$ ($\approx -0.212694$) from the true value $\operatorname{Re}(\gamma_{H^-}(0)) \approx +0.6403219\ldots$ (and similarly for higher $n$).
- **Lean counterexamples**:
  - `Papers.arxiv_2403_07123.erratum3_eq8a_m0` (`ErrataCounterexamples.lean`): proves `eq8aPrinted 0 ≠ gammaH 0 (1 / 2)`.
  - `Papers.arxiv_2403_07123.erratum3_eq8b_m0` (`ErrataCounterexamples.lean`): proves `eq8bPrinted 0 ≠ gammaHMinus 0`.
  - `Papers.arxiv_2403_07123.erratum3_table_gammaHMinus_zero` (`ErrataCounterexamples.lean`): proves `(45 / 100 : ℝ) < (gammaHMinus 0).re` and `gammaHMinus 0 ≠ 42762775101889 / 10 ^ 14`.
- **Repaired theorems**: `Papers.arxiv_2403_07123.gammaH_half_eq_gammaHMinus` and `Papers.arxiv_2403_07123.gammaHMinus_eq` (`HalfArgStieltjes.lean`).

### 4. Corollary 5.3 and Factorial Sum for $d_n$ (`C_H_Zeta.tex`:1758–1783, 1816)

- **Discrepancies**:
  - In the proof of Corollary 5.3 (`C_H_Zeta.tex`:1781), $\zeta(0, 1/2)$ is stated as $1/2$ instead of $0$ (from $\zeta(0, a) = \frac{1}{2} - a$), yielding $S_{1,0}^{++}(0, 1/2) = 1$ on line 1761 in place of the true removable-singularity limit $\frac{1}{2}$. (The companion value $\zeta_O(0) = 0$ in Corollary 5.3 is exact.)
  - Evaluating Corollary 5.2 at $s = 0$ using the corrected limit $S_{1,0}^{++}(0, 1/2) = \frac{1}{2}$ yields $\sum_{n=0}^\infty \frac{d_n}{n!} = \gamma - \frac{1}{2}$ rather than $\gamma$ (`C_H_Zeta.tex`:1816).
- **Lean counterexamples**:
  - `Papers.arxiv_2403_07123.erratum4_cor0_paramEulerSumPP` and `Papers.arxiv_2403_07123.erratum4_cor0_limit` (`ErrataCounterexamples.lean`).
  - `Papers.arxiv_2403_07123.erratum4_dCoeff_factorial_sum` (`ErrataCounterexamples.lean`).
- **Repaired theorems**: `Papers.arxiv_2403_07123.paramEulerSumPP_zero_zero_half` (`HarmonicZetaAnalytic.lean`), `Papers.arxiv_2403_07123.tendsto_paramEulerSumPP_zero`, `Papers.arxiv_2403_07123.tendsto_zetaOdd_zero`, and `Papers.arxiv_2403_07123.hasSum_dCoeff_div_factorial` (`OddZetaAndSums.lean`).

### 5. Intermediate Proof Steps in Lemma 3.3 (`C_H_Zeta.tex`:1214–1248)

- **Discrepancies**: The statement of Lemma 3.3 (`C_H_Zeta.tex`:1182–1194) holds as written with its $O(\log x)$ remainder, while four intermediate algebraic steps in the proof contain discrepancies:
  - Line 1214 prints $N - j + f_{kN}(m)$ instead of $N - j + 1$ (for $m \in ((j - 1)k, jk]$, the last residue term contributes $1$ rather than $f_{kN}(m)$), and lines 1215–1216 and 1228 drop $H_{kN} - H_N / k$ and rewrite the sum inconsistently. At $k = 2, N = 1$, the true sum is $\frac{3}{2}$, while L1214, L1215–1216, and L1228 each evaluate to $\frac{1}{2}$.
  - Lines 1244–1245 give $\frac{3 - k}{2k} \log N + \frac{1}{2} + (\frac{1}{k} - 1)\gamma - \log k + \frac{1}{k}\sum_{m=1}^k \frac{m}{k}\gamma(0, \frac{m}{k}) + O(\frac{1}{N})$ in place of the true expansion $\frac{k + 1}{2k} \log N + \frac{1}{2k} + \frac{1}{k^2}\sum_{m=1}^k m\,\gamma(0, \frac{m}{k}) + O(\frac{1}{N})$, differing by $\frac{k - 1}{k}\log N$ (plus a constant), which exceeds $O(N^{-1})$ for $k \ge 2$.
- **Lean counterexamples**:
  - `Papers.arxiv_2403_07123.erratum5_lemAnk_finite_steps` (`ErrataCounterexamples.lean`): proves the true sum at $k = 2, N = 1$ equals `3 / 2` while `lemAnkPrintedL1214 2 1 = 1 / 2`, `lemAnkPrintedL1215 2 1 = 1 / 2`, and `lemAnkPrintedL1228 2 1 = 1 / 2`.
  - `Papers.arxiv_2403_07123.erratum5_lemAnk_l1244` (`ErrataCounterexamples.lean`): proves that at $k = 2$, the L1244–1245 expression fails to match the true sum within $O(N^{-1})$ for every additive constant $c$.
- **Repaired identity & lemma**: `Papers.arxiv_2403_07123.sum_Icc_periodicHarmonic_mul` and `Papers.arxiv_2403_07123.lemma_lemAnk` (`LimitAsymptotics.lean`).

### 6. Introductory Remark on $\eta_H^{(v)}(1)$ and Table of $\gamma_O(n), d_n$ (`C_H_Zeta.tex`:575–627)

- **Discrepancies**:
  - Line 625–626 states $\eta_H^{(v)}(1) = \gamma_{\widetilde{H}}(n)$ without the alternating factor $(-1)^v$ required by the Taylor expansion $\eta_H(s) = \sum_{m=0}^\infty (-1)^m \frac{\gamma_{\widetilde{H}}(m)}{m!} (s - 1)^m$ (`C_H_Zeta.tex`:1553–1564), so the exact identity is $\eta_H^{(v)}(1) = (-1)^v \gamma_{\widetilde{H}}(v)$.
  - Since $\operatorname{Re}(\eta_H'(1)) > 0$, we have $\gamma_{\widetilde{H}}(1) \neq 0$ and $\eta_H'(1) = -\gamma_{\widetilde{H}}(1) \neq \gamma_{\widetilde{H}}(1)$. Substituting $+\gamma_{\widetilde{H}}(v)$ in place of $\eta_H^{(v)}(1)$ into Eqs. (39) and (40) (Corollaries 5.1 and 5.2, which are themselves exact as stated) shifts $\gamma_O(1)$ by $2\gamma_{\widetilde{H}}(1)$ and $d_1$ by $-4\gamma_{\widetilde{H}}(1)$, matching the sign-inverted $n \ge 1$ values tabulated on lines 582–620.
- **Lean counterexamples**:
  - `Papers.arxiv_2403_07123.pos_deriv_etaH_one_re` (`ErrataRemarkCounterexample.lean`): proves `0 < (deriv (fun s : ℂ ↦ etaH s 1) 1).re`.
  - `Papers.arxiv_2403_07123.erratum6_remark_etaH_deriv_one` (`ErrataRemarkCounterexample.lean`): proves `iteratedDeriv 1 (fun s : ℂ ↦ etaH s 1) 1 ≠ gammaHTilde 1` and `gammaHTilde 1 ≠ 0`.
  - `Papers.arxiv_2403_07123.erratum6_table_one_shift` (`ErrataRemarkCounterexample.lean`): proves that substituting $+\gamma_{\widetilde{H}}(v)$ into Eqs. (39) and (40) at $n = 1$ disagrees with `gammaO 1` and `dCoeff 1`.
- **Exact theorems**: `Papers.arxiv_2403_07123.iteratedDeriv_etaH_one` (`AltHarmonicAnalytic.lean`), `Papers.arxiv_2403_07123.gammaO_eq`, and `Papers.arxiv_2403_07123.dCoeff_eq` (`OddZetaAndSums.lean`).

### 7. Lemma 3.4 Taylor-Series Domain (`C_H_Zeta.tex`:1268–1281)

- **Discrepancy (`C_H_Zeta.tex`:1274–1279)**: The compiled statement of Lemma 3.4 asserts that the Taylor series
  $$f(s, k) = \frac{1}{k} - \frac{\gamma}{k} - C_k + \sum_{m=0}^\infty (-1)^m \frac{\gamma_{A(k)}(m)}{m!} (s - 1)^m$$
  holds for all $\operatorname{Re}(s) > 0$. Although $f(s, k)$ itself is holomorphic on $\operatorname{Re}(s) > 0$, it agrees on $\operatorname{Re}(s) > 1$ with $\zeta_{A(k)}(s) - \frac{1}{k(s-1)^2} - \frac{\gamma}{k(s-1)} + (\frac{1}{k} - \frac{\gamma}{k} - C_k)$, and $\zeta_{A(k)}(s)$ has a simple pole at $s = 0$ with nonzero residue $\frac{1}{2}$ (`tendsto_zetaA_residue_zero_eq_half`). Consequently, the exact disk of convergence around $s = 1$ is $\|s - 1\| < 1$, and the power series diverges for $\|s - 1\| > 1$ within $\operatorname{Re}(s) > 0$ (for example at $s = 3$, $k = 1$). Note that $\|s - 1\| < 1$ covers the evaluation at $s = 1$ used in Eq. (27) and Theorem 3.2.
- **Lean counterexamples**:
  - `Papers.arxiv_2403_07123.erratum7_lem3_series_not_summable` (`ErrataCounterexamples.lean`): proves `¬ Summable (fun m : ℕ ↦ (-1 : ℂ) ^ m * gammaA 1 m / (m.factorial : ℂ) * ((3 : ℂ) - 1) ^ m)`.
  - `Papers.arxiv_2403_07123.erratum7_lem3_not_hasSum` (`ErrataCounterexamples.lean`): proves `(0 : ℝ) < (3 : ℂ).re` and `¬ HasSum ... (asympAuxiliary 3 1 - ((1 : ℂ) / 1 - γ / 1 - C_1))`.
- **Repaired theorem**: `Papers.arxiv_2403_07123.hasSum_asympAuxiliary_laurent` (`LimitFormula.lean`, stating the series on $\|s - 1\| < 1$).

### 8. Minor Proof-Body Notes (Statements Unaffected)

- **Eq. (28) remainder (`C_H_Zeta.tex`:1380)**: After specializing $u = -1$ in Lemma 3.5, the remainder is printed as $O(x^u \log^{m+1} x)$ rather than $O(x^{-1} \log^{m+1} x)$; the statements of Lemma 3.5 and Theorem 3.2 are unaffected (`lemma_lem4`, `theorem_mteo2` in `LimitFormula.lean`).
