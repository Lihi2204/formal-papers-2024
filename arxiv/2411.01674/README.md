# Bohr-Type Inequalities for Integral Operators and Fourier Transform on Shifted Disks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **arXiv:2411.01674v1**: *Bohr type inequality for certain integral operators and Fourier transform on shifted disks*, by Vasudevarao Allu, Raju Biswas, and Rajib Mandal.

## Formalization Notes

The notes below document three typographical or sign discrepancies in displayed inequalities (each accompanied by a compiling counterexample on genuine bounded analytic functions satisfying all standing and local assumptions of the paper, together with the proved sharp amended statement) as well as one minor theorem cross-reference note in Remark 2.1, identified in the compiled LaTeX source `Allu-Biswas-Mandal.tex` of *Bohr type inequality for certain integral operators and Fourier transform on shifted disks* by Vasudevarao Allu, Raju Biswas, and Rajib Mandal (`arXiv:2411.01674v1`).

### 1. Exponent in the Inner Denominator of Theorem 2.3

- **Source location**: `Allu-Biswas-Mandal.tex`, Section 2, Theorem 2.3 (lines 209–212), and Section 3, Proof of Theorem 2.3 (lines 295 and 308), in `arXiv:2411.01674v1`.
- **Note**: For $0 \le \gamma < 1$ and $f(z) = \sum_{n=0}^\infty a_n \left(z + \frac{\gamma}{1 - \gamma}\right)^n \in \mathcal{B}(\Omega_\gamma)$, the majorant inequality in Theorem 2.3 is printed with $(1 - \gamma)^n$ rather than $(1 - \gamma)^k$ in the inner sum:
  $$\sum_{n=0}^\infty \left(\sum_{k=0}^n \frac{|a_k|}{(1 - \gamma)^n}\right) \rho^n \le \frac{1}{1 - \rho} \quad \text{for} \quad |\gamma + (1 - \gamma) z| = \rho \le \frac{1}{3}.$$
  Both the upper-bound estimate in the proof (lines 295–297, which extracts the $k = 0$ term as $a \rho^n$ and bounds each $1 \le k \le n$ summand by $1 - a^2$ via Lemma 2.2) and the sharpness calculation on $A_k = a^{k-1}(1 - a^2)(1 - \gamma)^k$ (lines 308–309) evaluate $\frac{|a_k|}{(1 - \gamma)^k}$, matching the normalized shifted-disk coordinate $w = \gamma + (1 - \gamma) z$ used in Theorem 2.1 (line 197).
- **Lean counterexample**: `Papers.arxiv_2411_01674.printedTheoremThree_counterexample` (and more generally `Papers.arxiv_2411_01674.hasSum_printedDftSeries_const_one_gt` for all $\gamma \in (0, 1)$ and $0 < \rho < \min(1/3, 1 - \gamma)$) in `Papers/arxiv_2411_01674/DiscreteFourierTransform.lean`. Taking $\gamma = 1/2 \in [0, 1)$, the constant function $f(z) = 1 \in \mathcal{B}(\Omega_{1/2})$ ($a_0 = 1$ and $a_k = 0$ for $k \ge 1$), and $z = -1/2 \in \Omega_{1/2}$ so that $|\gamma + (1 - \gamma) z| = \rho = 1/4 \le 1/3$, the printed series converges to $\sum_{n=0}^\infty (1/2)^n = 2$, whereas $\frac{1}{1 - \rho} = \frac{4}{3} < 2$.
- **Formalized statement**: Replacing $(1 - \gamma)^n$ by $(1 - \gamma)^k$ yields the sharp inequality $\sum_{n=0}^\infty \left(\sum_{k=0}^n \frac{|a_k|}{(1 - \gamma)^k}\right) \rho^n \le \frac{1}{1 - \rho}$ for $|\gamma + (1 - \gamma) z| = \rho \le 1/3$, proved with optimality of $1/3$ in `Papers.arxiv_2411_01674.shiftedDftMajorant_le_inv_one_sub`, `Papers.arxiv_2411_01674.shiftedDftMajorant_norm_le_inv_one_sub`, and `Papers.arxiv_2411_01674.exists_inv_one_sub_lt_shiftedDftMajorant`.

### 2. Modulus Bars Inside the Cesàro Series Display in Section 1

- **Source location**: `Allu-Biswas-Mandal.tex`, Section 1, line 127, in `arXiv:2411.01674v1`.
- **Note**: Immediately after defining $\mathcal{C}f(z) = \sum_{n=0}^\infty \frac{1}{n + 1}\left(\sum_{k=0}^n a_k\right) z^n$ on line 125, the displayed inequality on line 127 writes
  $$|\mathcal{C}f(z)| = \left|\sum_{n=0}^\infty \frac{1}{n + 1}\left(\sum_{k=0}^n |a_k|\right) z^n\right| \le \frac{1}{\rho}\log\frac{1}{1 - \rho} \quad \text{for} \quad |z| = \rho,$$
  inserting modulus bars around $a_k$ inside the inner sum. For $z = \rho \in (R, 1)$ on the positive real axis, the middle expression coincides with the Cesàro majorant $\mathcal{C}_f(\rho)$, which exceeds $\frac{1}{\rho}\log\frac{1}{1 - \rho}$ for extremal functions in $\mathcal{B}(\mathbb{D})$ by the sharpness half of Theorem B.
- **Lean counterexample**: `Papers.arxiv_2411_01674.exists_norm_cesaroMajorant_series_gt` in `Papers/arxiv_2411_01674/CesaroOperator.lean` proves that for every $\rho \in (R, 1)$, there exists $f \in \mathcal{B}(\mathbb{D})$ with $z = \rho \in \mathbb{D}$ ($|z| = \rho$) for which $\left|\sum_{n=0}^\infty \frac{1}{n + 1}\left(\sum_{k=0}^n |a_k|\right) z^n\right| > \frac{1}{\rho}\log\frac{1}{1 - \rho}$.
- **Formalized statement**: With $a_k$ (without inner modulus bars, matching line 125), $|\mathcal{C}f(z)| \le \frac{1}{\rho}\log\frac{1}{1 - \rho}$ holds for every $f \in \mathcal{B}(\mathbb{D})$ and every $z \in \mathbb{D}$ with $|z| = \rho > 0$, proved in `Papers.arxiv_2411_01674.norm_cesaroIntegral_le` and `Papers.arxiv_2411_01674.norm_cesaroSeries_le`.

### 3. Sign of $(1 + \beta)$ in the Bernardi Operator Norm Display in Section 1

- **Source location**: `Allu-Biswas-Mandal.tex`, Section 1, lines 135–139, in `arXiv:2411.01674v1`.
- **Note**: After defining $\mathcal{L}_\beta f(z) = (1 + \beta)\sum_{n=m}^\infty \frac{a_n}{\beta + n} z^n$ under the standing condition $\beta > -m$ for an integer $m \ge 0$ (lines 135–136), line 137 states that for $f \in \mathcal{B}(\mathbb{D})$ and $|z| = \rho \in [0, 1)$,
  $$|\mathcal{L}_\beta f(z)| = \left|(1 + \beta)\sum_{n=m}^\infty \frac{a_n}{\beta + n} z^n\right| \le (1 + \beta)\frac{\rho^m}{m + \beta},$$
  without absolute-value bars on $(1 + \beta)$. When $m \ge 2$ and $-m < \beta < -1$, $1 + \beta < 0$ while $m + \beta > 0$, making the right-hand side strictly negative for $\rho \in (0, 1)$.
- **Lean counterexample**: `Papers.arxiv_2411_01674.exists_norm_bernardiSeries_gt_of_lt_neg_one` in `Papers/arxiv_2411_01674/BernardiOperator.lean` exhibits $f(w) = w^m \in \mathcal{B}(\mathbb{D})$ for any $m \in \mathbb{N}$, $-(m : \mathbb{R}) < \beta < -1$, and $\rho \in (0, 1)$ at $z = \rho \in \mathbb{D}$, where $|\mathcal{L}_\beta f(z)| = |1 + \beta|\frac{\rho^m}{m + \beta} > 0 > (1 + \beta)\frac{\rho^m}{m + \beta}$.
- **Formalized statement**: The normalized bound $\left|\sum_{n=m}^\infty \frac{a_n}{\beta + n} z^n\right| \le \frac{\rho^m}{m + \beta}$ on line 139 holds for all $\beta > -m$ (`Papers.arxiv_2411_01674.norm_bernardiNormalizedSeries_le`), giving $|\mathcal{L}_\beta f(z)| \le |1 + \beta|\frac{\rho^m}{m + \beta}$ for all $\beta > -m$ (`Papers.arxiv_2411_01674.norm_bernardiSeries_le_abs`) and $|\mathcal{L}_\beta f(z)| \le (1 + \beta)\frac{\rho^m}{m + \beta}$ whenever $\beta \ge -1$ (`Papers.arxiv_2411_01674.norm_bernardiSeries_le`).

### 4. Theorem Cross-Reference in Remark 2.1

- **Source location**: `Allu-Biswas-Mandal.tex`, Section 2, Remark 2.1 (lines 200–201), in `arXiv:2411.01674v1`.
- **Note**: Remark 2.1 notes that setting $\gamma = 0$ in Theorem 2.1 recovers "Theorem A"; the unit-disk Cesàro Bohr inequality obtained by specializing Theorem 2.1 at $\gamma = 0$ is Theorem B (formalized directly from Theorem 2.1 at $\gamma = 0$ in `Papers.arxiv_2411_01674.cesaroMajorant_le_of_mem_unitDisk` in `Papers/arxiv_2411_01674/CesaroOperator.lean`).

## Source & Attribution

- **Title**: *Bohr type inequality for certain integral operators and Fourier transform on shifted disks*
- **Authors / Creators**: Vasudevarao Allu, Raju Biswas, and Rajib Mandal
- **Source**: [arXiv:2411.01674v1](https://arxiv.org/abs/2411.01674v1) (`https://arxiv.org/abs/2411.01674v1`, submitted 2024-11-03); published in *Analysis and Mathematical Physics* 16 (2026), article no. 15, DOI [10.1007/s13324-026-01163-0](https://doi.org/10.1007/s13324-026-01163-0)
- **Copyright**: Copyright © 2024 Vasudevarao Allu, Raju Biswas, and Rajib Mandal (retained under the source license)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of the CC BY 4.0 license.
- **Modification / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2411_01674.lean` and `Papers/arxiv_2411_01674/*.lean`) together with `README.md` constitute an AI-generated formalization in Lean 4 adapted from the source preprint `arXiv:2411.01674v1`.
- **Non-Endorsement Notice**: Nothing in this formalization implies endorsement by the original authors or licensors.

## Mathematical Scope

This formalization covers all sections (Sections 1–3) of `arXiv:2411.01674v1` unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero imported megatheorems, and zero unformalized theorem statements.

For $\gamma \in [0, 1)$, let

$$\Omega_\gamma = \left\{z \in \mathbb{C} : \left|z + \frac{\gamma}{1 - \gamma}\right| < \frac{1}{1 - \gamma}\right\}$$

denote the shifted open disk containing the open unit disk $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$, and let $\mathcal{B}(\Omega_\gamma)$ denote the family of holomorphic functions $f : \Omega_\gamma \to \overline{\mathbb{D}}$. Expanding $f(z) = \sum_{n=0}^\infty a_n \left(z + \frac{\gamma}{1 - \gamma}\right)^n$ on $\Omega_\gamma$ and setting $\rho = |\gamma + (1 - \gamma) z| < 1$, the formalization establishes:

1. **Shifted-disk geometry, Wiener's inequality, and Ruscheweyh's higher-order Schwarz–Pick bound** (Section 1, Eq. (1.1); Section 2, Lemma 2.1 and Lemma 2.2): holomorphic affine bijections between $\Omega_\gamma$ and $\mathbb{D}$, existence and uniqueness of Taylor expansions on disks, Ruscheweyh's derivative bound $|f^{(n)}(\alpha)| / n! \le (1 - |f(\alpha)|^2) / ((1 - |\alpha|)^{n-1}(1 - |\alpha|^2))$ on $\mathcal{B}(\mathbb{D})$, and the shifted-disk coefficient bound $|a_n| \le (1 - \gamma)^n (1 - |a_0|^2)$ for $n \ge 1$.
2. **Classical Bohr, Rogosinski, Bohr–Rogosinski, and shifted-disk Bohr radii** (Section 1, Theorem A; Section 2, $R_{\Omega_\gamma}$): the classical Bohr inequality $M_f(\rho) \le 1$ for $0 \le \rho \le 1/3$ with $B_{\mathbb{D}} = 1/3$, the origin-centered shifted Bohr radius $B_{\Omega_\gamma} = (1 + \gamma) / (3 + \gamma)$, Rogosinski's partial-sum radius $1/2$, the Bohr–Rogosinski inequality $|S_N(z)| \le R_N^f(z)$ with $N = 1$ radius $\sqrt{5} - 2$, and the shifted-disk Bohr radius $R_{\Omega_\gamma} = 1/3$.
3. **Sharp Bohr-type inequalities for the Cesàro operator** (Section 1, Theorems B and D; Sections 2–3, Theorem 2.1): equivalence of the power-series and integral forms of $\mathcal{C}f(z)$, existence and uniqueness of the positive root $R_\gamma \in (0, 1)$ of $(3 + \gamma)(1 - x)\log\frac{1}{1 - x} = 2x$ and $\rho_0 = R = R_0 \in (0.53358, 0.53360)$ solving $3(1 - \rho)\log(1 - \rho) + 2\rho = 0$, the sharp shifted-disk bound $\mathcal{C}_f(\rho) \le \frac{1}{\rho}\log\frac{1}{1 - \rho}$ for $0 < \rho \le \rho_0$, and optimality of $\rho_0$ and $R_\gamma$ via extremal Möbius compositions. (In Remark 2.1, the specialization of Theorem 2.1 at $\gamma = 0$ recovers Theorem B.)
4. **Sharp Bohr-type inequalities for the Bernardi integral operator** (Section 1, Eq. (1.3), Theorems C and E; Sections 2–3, Theorem 2.2): radial integral and power-series equivalence for $\mathcal{L}_\beta f(z)$, existence and uniqueness of the roots $R(\beta), R_{\gamma, \beta}, \rho_1 \in (0, 1)$, the sharp shifted-disk bound $\sum_{n=0}^\infty \frac{|a_n|}{(n + \beta)(1 - \gamma)^n}\rho^n \le \frac{1}{\beta}$ for $\beta > 0$ and $\rho \le \rho_1$, and optimality of $R(\beta)$, $R_{\gamma, \beta}$, and $\rho_1$.
5. **Sharp Bohr-type inequalities for the discrete Fourier transform** (Section 1, Theorem F; Sections 2–3, Theorem 2.3 and Remark 2.2): the discrete Fourier transform on Taylor coefficients, the sharp shifted-disk bound $\sum_{n=0}^\infty \left(\sum_{k=0}^n \frac{|a_k|}{(1 - \gamma)^k}\right)\rho^n \le \frac{1}{1 - \rho}$ for $\rho \le 1/3$ (correcting a typographical exponent $(1 - \gamma)^n \to (1 - \gamma)^k$; see `## Formalization Notes`), optimality of $1/3$, and recovery of Theorem F at $\gamma = 0$.

## Module Map

| Module | Source Coverage (`Allu-Biswas-Mandal.tex`) | Key Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2411_01674/Preliminaries.lean` | §1 (Eq. (1.1)), §2 (Lemmas 2.1–2.2), §3 (Eq. (3.1)) | $\mathcal{B}(\Omega)$, Taylor coefficients, shifted disks $\Omega_\gamma$, Wiener's inequality, Ruscheweyh's Lemma 2.1, Lemma 2.2, extremal Möbius maps |
| `Papers/arxiv_2411_01674/BohrRogosinski.lean` | §1 (Theorem A, Rogosinski & Bohr–Rogosinski sums), §2 ($R_{\Omega_\gamma}$) | Theorem A and sharpness, $B_{\mathbb{D}} = 1/3$, $B_{\Omega_\gamma} = (1+\gamma)/(3+\gamma)$, Rogosinski radius $1/2$, $R_{\Omega_\gamma} = 1/3$ |
| `Papers/arxiv_2411_01674/CesaroOperator.lean` | §1 (Theorems B, D), §2–3 (Theorem 2.1, Remark 2.1, Eqs. (3.2)–(3.3)) | $\mathcal{C}f(z)$ integral/series identity, unique roots $R_\gamma$ and $\rho_0 \in (0.53358, 0.53360)$, Theorems B, D, and 2.1 with sharpness |
| `Papers/arxiv_2411_01674/BernardiOperator.lean` | §1 (Eq. (1.3), Theorems C, E), §2–3 (Theorem 2.2, Eq. (3.4)) | $\mathcal{L}_\beta f(z)$ integral/series identity, unique roots $R(\beta), R_{\gamma,\beta}, \rho_1$, Theorems C, E, and 2.2 with sharpness |
| `Papers/arxiv_2411_01674/DiscreteFourierTransform.lean` | §1 (Theorem F), §2–3 (Theorem 2.3, Remark 2.2) | $\mathcal{F}[f](z)$ and majorants, Theorem F, Theorem 2.3 (repaired) with sharpness, counterexample to printed $(1-\gamma)^n$ exponent |
| `Papers/arxiv_2411_01674.lean` | Full paper (`arXiv:2411.01674v1`) | Top-level entry point re-exporting all five modules |
