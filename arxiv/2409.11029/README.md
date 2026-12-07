# New Identities for the Family of Zeta Function by Using Distributional Representations (`arXiv:2409.11029v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies identified while formalizing the compiled source `main.tex` (`arXiv:2409.11029v1`, lines 1–518).

### 1. Theorem 1 (Eq. (35), lines 316–321) — Constant-Term Offset (`-1`)

- **Compiled source statement**:
  $$\sum_{m=0}^\infty \frac{(-1)^m}{m!}\zeta(-m) = \frac{1}{e - 1}.$$
- **Note**: Using $\zeta(-m) = (-1)^m \frac{B_{m+1}}{m+1}$ for all $m \in \mathbb{N}$ (including $\zeta(0) = -\frac{1}{2} = (-1)^0 \frac{B_1}{1}$) and the exponential generating function $\sum_{k=0}^\infty \frac{B_k}{k!} = \frac{1}{e - 1}$ with $B_0 = 1$, shifting the summation index $k = m + 1$ yields
  $$\sum_{m=0}^\infty \frac{(-1)^m}{m!}\zeta(-m) = \sum_{m=0}^\infty \frac{B_{m+1}}{(m+1)!} = \frac{1}{e - 1} - B_0 = \frac{1}{e - 1} - 1 = \frac{2 - e}{e - 1} \approx -0.418023.$$
  In the paper's distributional derivation (Eqs. (27) and (36)), expanding $(1 - e^{-e^x})^{-1} = \sum_{n=0}^\infty e^{-n e^x}$ starts at $n = 0$ rather than $n = 1$, and evaluating the $n = 0, m = 0$ term via $0^0 = 1$ introduces a $+1$ contribution that corresponds to $\sum_{n=0}^\infty n^{-s}$ rather than $\zeta(s) = \sum_{n=1}^\infty n^{-s}$.
- **Formalized counterexample & repair** (`Papers/arxiv_2409_11029/ZetaIdentities.lean`):
  - Counterexample: `theorem_I_source_discrepancy`
  - Amended statements: `theorem_I_repaired`, `theorem_I_tsum_repaired`

### 2. Theorem 2 (Eq. (38), lines 338–344) — Regularization at Non-Positive Integers ($b > 0$)

- **Compiled source statement**:
  $$\sum_{m=0}^\infty \frac{(-1)^m}{m!}\zeta_b(-m) = 2\pi \frac{e^{-b}}{e - 1}.$$
- **Note**: On the convergent domain $b > 0$ of Eq. (8), the integral $\int_0^\infty \frac{t^{s-1} e^{-t - b/t}}{1 - e^{-t}}\,dt$ converges absolutely for all $s \in \mathbb{C}$ (`integrableOn_extendedHurwitzZeta_integrand` at $a = 1$) because $e^{-b/t}$ decays exponentially as $t \to 0^+$. Dividing by $\Gamma(s)$ (as in Eq. (10) at $a = 1$ and Eq. (23)) gives $\zeta_b(-m) = 0$ for every $m \in \mathbb{N}$ (`extendedRiemannZeta_neg_nat`) because $1/\Gamma(-m) = 0$, so the left-hand side is $0 \ne 2\pi \frac{e^{-b}}{e - 1}$ for every $b > 0$. (Notice also that the extra $2\pi$ factor in Eq. (38) comes from not dividing Eq. (40) by the $2\pi$ prefactor of Eq. (41).)
- **Formalized counterexample & repair** (`Papers/arxiv_2409_11029/ZetaIdentities.lean`):
  - Counterexample: `theorem_II_source_discrepancy` (guarded by `0 < b`)
  - Amended statement: `theorem_II_repaired` (guarded by `0 < b`)

### 3. Theorem 3 (Eq. (42), lines 366–371) — Constant-Term Offset (`-1`)

- **Compiled source statement**:
  $$\sum_{m=0}^\infty \frac{(-1)^m}{m!}\zeta(-m, q) = \frac{e^{1-q}}{e - 1}.$$
- **Note**: For every $q \in \mathbb{C}$ with $\operatorname{Re}(q) > 0$ (matching the half-plane of Eq. (9)) and every $m \in \mathbb{N}$ (including $m = 0$, where $\zeta(0, q) = \frac{1}{2} - q = -B_1(q)$), the complex-shift Hurwitz zeta function (`HurwitzZeta.complexHurwitzZeta`) satisfies $\zeta(-m, q) = -\frac{B_{m+1}(q)}{m+1}$. Using the Bernoulli polynomial exponential generating function $\sum_{k=0}^\infty B_k(q)\frac{(-1)^k}{k!} = \frac{e^{1-q}}{e - 1}$ with $B_0(q) = 1$, shifting $k = m + 1$ gives
  $$\sum_{m=0}^\infty \frac{(-1)^m}{m!}\zeta(-m, q) = \sum_{m=0}^\infty B_{m+1}(q)\frac{(-1)^{m+1}}{(m+1)!} = \frac{e^{1-q}}{e - 1} - 1.$$
  At $q = 1$, this reduces to Theorem 1 ($\frac{1}{e - 1} - 1$). On the fundamental domain $q \in (0, 1]$, `theorem_III_repaired_Ioc`, `theorem_III_tsum_repaired_Ioc`, and `theorem_III_source_discrepancy_Ioc` specialize the result to Mathlib's `UnitAddCircle`-indexed `HurwitzZeta.hurwitzZeta`.
- **Formalized counterexample & repair** (`Papers/arxiv_2409_11029/ZetaIdentities.lean`):
  - Counterexample: `theorem_III_source_discrepancy` (on $\operatorname{Re}(q) > 0$), `theorem_III_source_discrepancy_Ioc` (on $q \in (0, 1]$)
  - Amended statements: `theorem_III_repaired`, `theorem_III_tsum_repaired` (on $\operatorname{Re}(q) > 0$); `theorem_III_repaired_Ioc`, `theorem_III_tsum_repaired_Ioc` (on $q \in (0, 1]$)

### 4. Theorem 4 (Eq. (46), lines 393–397) — Vanishing at Non-Positive Integers ($b > 0$, $\operatorname{Re}(q) > 0$)

- **Compiled source statement**:
  $$\sum_{m=0}^\infty \frac{(-1)^m}{m!}\zeta_b(-m, q) = \frac{e^{1 - (q + b)}}{e - 1}.$$
- **Note**: As in Theorem 2, on the convergent domain $b > 0$ and $\operatorname{Re}(q) > 0$ of Eq. (10), the defining integral converges for all $s \in \mathbb{C}$ (`integrableOn_extendedHurwitzZeta_integrand`) while $1/\Gamma(-m) = 0$ for every $m \in \mathbb{N}$, so $\zeta_b(-m, q) = 0$ (`extendedHurwitzZeta_neg_nat`) and the sum equals $0 \ne \frac{e^{1 - (q + b)}}{e - 1}$.
- **Formalized counterexample & repair** (`Papers/arxiv_2409_11029/ZetaIdentities.lean`):
  - Counterexample: `theorem_IV_source_discrepancy` (guarded by `0 < b`, `0 < q.re`)
  - Amended statement: `theorem_IV_repaired` (guarded by `0 < b`, `0 < a.re`)

### 5. Theorem 6 (Eq. (48), lines 414–419) — Definition and Value of $\Lambda(-m)$

- **Compiled source statement**:
  $$\sum_{m=0}^\infty \frac{(-1)^m}{m!}\Lambda(-m) = \frac{e}{e^2 - 1}.$$
- **Note**:
  1. Equation (14) (line 173) defines $\Lambda(s) = 2(1 - 2^{1-s})\zeta(s) = 2\eta(s)$, which is twice the Dirichlet eta function rather than the standard Dirichlet lambda function $\lambda(s) = (1 - 2^{-s})\zeta(s) = \frac{1}{2}(\zeta(s) + \eta(s))$. Under Eq. (14)'s definition $\Lambda = 2\eta$, Theorem 5 implies
     $$\sum_{m=0}^\infty \frac{(-1)^m}{m!}\Lambda(-m) = \frac{2}{e + 1} = \frac{2(e - 1)}{e^2 - 1} \ne \frac{e}{e^2 - 1}.$$
  2. Even if $\Lambda$ is replaced by the standard Dirichlet lambda function $\lambda(s) = (1 - 2^{-s})\zeta(s)$, the $-1$ offset from $\zeta(-m)$ is halved rather than cancelled:
     $$\sum_{m=0}^\infty \frac{(-1)^m}{m!}\lambda(-m) = \frac{1}{2}\left(\left(\frac{1}{e - 1} - 1\right) + \frac{1}{e + 1}\right) = \frac{e}{e^2 - 1} - \frac{1}{2} \ne \frac{e}{e^2 - 1}.$$
- **Formalized counterexamples & repairs** (`Papers/arxiv_2409_11029/ZetaIdentities.lean`):
  - Counterexamples: `theorem_VI_paper_def_discrepancy`, `theorem_VI_standard_lambda_discrepancy`
  - Amended statements: `theorem_VI_paper_def_repaired`, `theorem_VI_standard_lambda_repaired`

### 6. Minor Notation/Sign Typos in Sections 2–3 (Eqs. (7)–(9), (30)–(33))

- **Eqs. (7)–(9) (lines 132–145)**: Equations (7) and (8) omit the prefactor $1/\Gamma(s)$ and write $(1 - e^t)^{-1}$ instead of $(1 - e^{-t})^{-1}$ (compare Eq. (10) at $a = 1$ and Eq. (25)); Eq. (9) retains $1/\Gamma(s)$ but likewise writes $1 - e^t$ instead of $1 - e^{-t}$. Formalized in `Papers/arxiv_2409_11029/ZetaFamily.lean` (`riemannZeta_eq_integral`, `hurwitzZetaIntegral_eq_complexHurwitzZeta`, `hurwitzZetaIntegral_eq_hurwitzZeta`, `sourceLiteralRiemannZeta`).
- **Eqs. (30)–(31) (lines 276–285)**: Both equations write $n!$ in the denominator where the expansion $e^{-q e^x} = \sum_{m=0}^\infty \frac{(-q)^m}{m!} e^{m x}$ requires $m!$ (while $n$ is the geometric-series index from $(1 - e^{-e^x})^{-1} = \sum_{n=0}^\infty e^{-n e^x}$). In `Papers/arxiv_2409_11029/FourierDistributions.lean`, `hurwitzDRPairing` and `extHurwitzDRPairing` record the literal formulas from Eqs. (30)–(31).
- **Eq. (32) (lines 288–292)**: Writes $(-z)^k m^k$ in the numerator where expanding $(1 - z e^{-e^x})^{-1} = \sum_{m=0}^\infty z^m e^{-m e^x} = \sum_{m=0}^\infty z^m \sum_{k=0}^\infty \frac{(-m)^k}{k!} e^{k x}$ gives $z^m (-m)^k$. In `Papers/arxiv_2409_11029/FourierDistributions.lean`, `lerchDRPairing` records the literal formula from Eq. (32).
- **Eq. (33) (lines 295–299)**: Repeats the summation index $m$ twice (`\sum_{m=0}^\infty \sum_{n=0}^\infty \sum_{k=0}^\infty \sum_{m=0}^\infty`) where the fourth index is $l$, as shown by the summand $(-a)^m (-b)^l z^n (-n)^k / (m! k! l!)$; in addition, the delta-function shift writes $\sigma + n + k - l$ where the $e^{-a e^x}$ expansion index is $m$, giving $\sigma + m + k - l$. Formalized with the corrected index $l$ in `Papers/arxiv_2409_11029/FourierDistributions.lean` (`extLerchDRPairing`).

## Source & Attribution

- **Title**: *New identities for the family of Zeta function by using distributional representations*
- **Author(s)**: Asghar Qadir, Aamina Jamshaid
- **Copyright**: Copyright © 2024 Asghar Qadir, Aamina Jamshaid (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.11029v1 (`arXiv:2409.11029v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all compiled sections (Sections 1–4, Eqs. (1)–(48)) of `main.tex` (`arXiv:2409.11029v1`, lines 1–518) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms:

- **Section 1 (Eqs. (1)–(6))**: Chaudhry–Zubair extended gamma function $\Gamma_b(s)$, its Fourier transform representation $\Gamma_b(\sigma + i\tau) = \mathcal{F}[f_\sigma^b(x); \tau]$, and distributional inner product pairings.
- **Section 2 (Eqs. (7)–(14))**: Integral representations and parameter specialization hierarchy for the Riemann zeta function $\zeta(s)$, extended Riemann zeta function $\zeta_b(s)$, Hurwitz zeta function $\zeta(s, a)$, extended Hurwitz zeta function $\zeta_b(s, a)$, Hurwitz–Lerch zeta function $\Phi(z, s, a)$, extended Hurwitz–Lerch zeta function $\Phi(z, s, a; b)$, Dirichlet eta function $\eta(s)$, and Dirichlet Lambda function $\Lambda(s)$, connected directly to `Complex.Gamma`, `riemannZeta`, `HurwitzZeta.complexHurwitzZeta`, `HurwitzZeta.hurwitzZeta`, `Complex.polylog`, `PaperLib.DirichletEta.dirichletEta` (`PaperLib.NumberTheory.LSeries.DirichletEta.Basic`), and `DirichletLambda.dirichletLambda` (`PaperLib.NumberTheory.LSeries.DirichletLambda`).
- **Section 3 (Eqs. (15)–(33))**: Exponential change of variables $t = e^x$, Fourier transform representations for all six zeta functions, and formal distributional inner product pairings.
- **Section 4 (Eqs. (34)–(48), Theorems 1–6)**: Convergent series evaluations of the distributional inner product pairings, rigorous Bernoulli exponential generating-function proofs of Theorem 5 ($\sum_{m=0}^\infty \frac{(-1)^m}{m!}\eta(-m) = \frac{1}{e+1}$) and the sharp amended versions of Theorems 1–4 and 6, together with compiling Lean counterexamples for the discrepancies in the source preprint (documented in `## Formalization Notes`).

## Module Structure

- [`Papers/arxiv_2409_11029/ZetaFamily.lean`](Papers/arxiv_2409_11029/ZetaFamily.lean): Extended gamma and zeta family definitions (Eqs. (1), (7)–(14)), Mellin integral identities (`riemannZeta_eq_integral`, `hurwitzZetaIntegral_eq_complexHurwitzZeta` on $\operatorname{Re}(q) > 0$, `hurwitzZetaIntegral_eq_hurwitzZeta` on $q \in (0, 1]$), polylogarithm bridge (`mul_hurwitzLerchZeta_one_eq_polylog`), parameter reductions, integrability (`integrableOn_extendedHurwitzZeta_integrand`, `integrableOn_extendedHurwitzLerchZeta_integrand`), and vanishing at non-positive integers on the convergent domains ($b > 0$, $\operatorname{Re}(a) > 0$, $\|z\| \le 1$).
- [`Papers/arxiv_2409_11029/FourierDistributions.lean`](Papers/arxiv_2409_11029/FourierDistributions.lean): Fourier transform convention and bridge to `Real.fourierIntegral` (`paperFourierTransform_eq_fourierIntegral`), FTR kernels and Fourier transform representations via $t = e^x$ (Eqs. (2), (5), (15)–(26)), distributional pairings (Eqs. (4), (6), (27)–(34)), and series evaluations (`zetaDRPairing_exp`, `zetaDRPairing_one`, `zetaDRPairing_eta_multiplier`, `extZetaDRPairing_one`).
- [`Papers/arxiv_2409_11029/ZetaIdentities.lean`](Papers/arxiv_2409_11029/ZetaIdentities.lean): Bernoulli generating series (`hasSum_bernoulli_one_pow_div_factorial`, `hasSum_bernoulli_two_pow_div_factorial`, `hasSum_aeval_bernoulli_neg_one_pow_div_factorial`), Hurwitz zeta values at all non-positive integers (`complexHurwitzZeta_zero_eq`, `complexHurwitzZeta_neg_nat_eq_bernoulli`, `hurwitzZeta_zero_eq`, `hurwitzZeta_neg_nat_eq_bernoulli`), Theorem 5 (`theorem_V`), amended Theorems 1–4 and 6 (`theorem_I_repaired`, `theorem_II_repaired`, `theorem_III_repaired`, `theorem_III_repaired_Ioc`, `theorem_IV_repaired`, `theorem_VI_paper_def_repaired`, `theorem_VI_standard_lambda_repaired`), and source discrepancy counterexamples.
- `## Formalization Notes`: Detailed mathematical analysis and references to compiling Lean counterexamples for discrepancies in `arXiv:2409.11029v1`.

## Key Results

| Source Reference | Lean Declaration | Statement Summary |
| --- | --- | --- |
| Eq. (1) | `extendedGamma`, `extendedGamma_zero_eq_Gamma` | $\Gamma_b(s) = \int_0^\infty t^{s-1} e^{-t - b/t}\,dt$; $\Gamma_0(s) = \Gamma(s)$ for $\operatorname{Re}(s) > 0$ |
| Eqs. (7), (9), (11) | `riemannZeta_eq_integral`, `hurwitzZetaIntegral_eq_complexHurwitzZeta`, `hurwitzZetaIntegral_eq_hurwitzZeta`, `mul_hurwitzLerchZeta_one_eq_polylog` | Mellin integral identities for $\zeta(s)$, $\zeta(s, a)$ ($\operatorname{Re}(a) > 0$ and $a \in (0, 1]$), and $z\Phi(z, s, 1) = \operatorname{Li}_s(z)$ |
| Eqs. (2), (5), (15)–(25) | `gamma_eq_paperFourierTransform`, `extendedGamma_eq_paperFourierTransform`, `extendedHurwitzLerchZeta_eq_paperFourierTransform`, `hurwitzLerchZeta_eq_paperFourierTransform`, `extendedHurwitzZeta_eq_paperFourierTransform`, `hurwitzZetaIntegral_eq_paperFourierTransform`, `extendedRiemannZeta_eq_paperFourierTransform`, `riemannZeta_eq_paperFourierTransform` | Fourier transform representations under $t = e^x$ |
| Eqs. (34), (36), (40), (47) | `zetaDRPairing_exp`, `zetaDRPairing_one`, `zetaDRPairing_eta_multiplier`, `extZetaDRPairing_one` | $\langle \zeta(s), \Gamma(s) e^{-cs} \rangle_{\mathrm{DR}} = \frac{2\pi}{e^{e^c}-1}$, $\langle \zeta(s), \Gamma(s)(1 - 2^{1-s}) \rangle_{\mathrm{DR}} = \frac{2\pi}{e+1}$ |
| Theorem 1 (Eq. (35)) | `theorem_I_repaired`, `theorem_I_source_discrepancy` | $\sum_{m=0}^\infty \frac{(-1)^m}{m!}\zeta(-m) = \frac{1}{e-1} - 1 = \frac{2-e}{e-1}$ |
| Theorem 2 (Eq. (38)) | `theorem_II_repaired`, `theorem_II_source_discrepancy` | For $b > 0$, $\zeta_b(-m) = 0$ for all $m \in \mathbb{N}$, so $\sum_{m=0}^\infty \frac{(-1)^m}{m!}\zeta_b(-m) = 0$ |
| Theorem 3 (Eq. (42)) | `theorem_III_repaired`, `theorem_III_source_discrepancy`, `theorem_III_repaired_Ioc`, `theorem_III_source_discrepancy_Ioc` | For $\operatorname{Re}(q) > 0$ (and $q \in (0, 1]$), $\sum_{m=0}^\infty \frac{(-1)^m}{m!}\zeta(-m, q) = \frac{e^{1-q}}{e-1} - 1$ |
| Theorem 4 (Eq. (46)) | `theorem_IV_repaired`, `theorem_IV_source_discrepancy` | For $b > 0$ and $\operatorname{Re}(a) > 0$, $\zeta_b(-m, a) = 0$ for all $m \in \mathbb{N}$, so $\sum_{m=0}^\infty \frac{(-1)^m}{m!}\zeta_b(-m, a) = 0$ |
| Theorem 5 (Eq. (47)) | `theorem_V`, `theorem_V_tsum` | $\sum_{m=0}^\infty \frac{(-1)^m}{m!}\eta(-m) = \frac{1}{e+1}$ (holds verbatim) |
| Theorem 6 (Eq. (48)) | `theorem_VI_paper_def_repaired`, `theorem_VI_standard_lambda_repaired`, `theorem_VI_paper_def_discrepancy`, `theorem_VI_standard_lambda_discrepancy` | $\sum_{m=0}^\infty \frac{(-1)^m}{m!}\Lambda(-m) = \frac{2}{e+1}$ (for $\Lambda = 2\eta$), or $\frac{e}{e^2-1} - \frac{1}{2}$ (for standard $\lambda$) |
