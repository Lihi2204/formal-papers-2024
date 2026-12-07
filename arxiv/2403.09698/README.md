# New Generalizations of Morrie's Law and the Euler Product Formula

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Carlos A. Pérez Aparicio, *"New Generalizations of Morrie's Law and the Euler Product Formula"* (`arXiv:2403.09698v2`).

## Formalization Notes

The notes below record the mathematical discrepancies encountered when formalizing Carlos A. Pérez Aparicio, *"New Generalizations of Morrie's Law and the Euler Product Formula"* (`arXiv:2403.09698v2`, `main.tex`), together with formal Lean 4 counterexamples and amended statements.

---

### 1. Double Gamma Infinite Product — Section 3, Equation (11)

#### Printed Source Statement

In Section 3 (`main.tex`, lines 107–111), for $q > 2$ ($q \in \mathbb{Z}$) and $z \in \mathbb{C}$, the preprint states without proof:

$$\prod_{k=0}^{\infty} \prod_{k_1=1}^{q} \frac{\Gamma\!\left(\frac{k_1}{q}\right)^2}{\Gamma\!\left(\frac{k_1 - \frac{q^{-k} z}{\pi}}{q}\right)\Gamma\!\left(\frac{\frac{z q^{-k}}{\pi} + k_1}{q}\right)} = \frac{\sin(z)}{z}.$$

#### Mathematical Analysis

By Gauss's multiplication formula (`Complex.prod_range_Gamma_add_div` in `PaperLib/Analysis/SpecialFunctions/GammaMultiplication.lean`), for every integer $q \ge 1$ and $w \in \mathbb{C}$,

$$\prod_{k_1=1}^{q} \frac{\Gamma(k_1 / q)^2}{\Gamma((k_1 - w)/q)\,\Gamma((k_1 + w)/q)} = \frac{1}{\Gamma(1 - w)\,\Gamma(1 + w)} = \mathrm{sinc}(\pi w)$$

(`Complex.prod_Icc_Gamma_sub_mul_Gamma_add`). Setting $w = q^{-k} z / \pi$ shows that for each $k \in \mathbb{N}$ the inner finite product over $1 \le k_1 \le q$ evaluates to $\mathrm{sinc}(q^{-k} z)$, rather than the telescoping quotient $\frac{\mathrm{sinc}(q^{-k} z)}{\mathrm{sinc}(q^{-k-1} z)}$ of Equation (9). Consequently, the outer infinite product converges to

$$\prod_{k=0}^{\infty} \mathrm{sinc}(q^{-k} z),$$

which differs from $\frac{\sin(z)}{z} = \mathrm{sinc}(z)$ whenever $\prod_{k=1}^{\infty} \mathrm{sinc}(q^{-k} z) \ne 1$.

#### Formal Counterexample and Repair

- **Exact evaluation**: `gammaOuterProd_hasProd_complex`, `gammaOuterProd_complex`, `gammaOuterProd_hasProd_real`, and `gammaOuterProd_real` in `Papers/arxiv_2403_09698/GammaAndFiniteProducts.lean` prove that the outer product equals $\prod_{k=0}^{\infty} \mathrm{sinc}(q^{-k} z)$ for every $q \ge 2$ and $z \in \mathbb{C}$ (and $x \in \mathbb{R}$).
- **Counterexample (`not_gammaOuterProd_eq_sin_div`)**: At $q = 3$ and $z = \pi / 2$ (where $q > 2$, $z \ne 0$, and every Gamma denominator argument $(k_1 \pm 3^{-k}/2)/3$ avoids nonpositive integers so all denominators are nonzero), the $k = 0$ factor is $\mathrm{sinc}(\pi / 2) = 2 / \pi$, the $k = 1$ factor is $\mathrm{sinc}(\pi / 6) = 3 / \pi$, and every factor with $k \ge 2$ satisfies $0 \le \mathrm{sinc}(3^{-k} \pi / 2) \le 1$. Thus the infinite product is at most $(2 / \pi)(3 / \pi) = 6 / \pi^2 < 2 / \pi = \sin(\pi / 2) / (\pi / 2)$.
- **Amended statement (`gammaRatioSincProd_hasProd_complex`, `gammaRatioSincProd_complex`, `gammaRatioSincProd_hasProd_real`, `gammaRatioSincProd_real`)**: Taking the ratio of the $k$-th inner Gamma block to the $(k + 1)$-th inner Gamma block yields $\frac{\mathrm{sinc}(q^{-k} z)}{\mathrm{sinc}(q^{-k-1} z)}$, which telescopes to $\frac{\sin(z)}{z}$ for every $q \ge 2$, $z \ne 0$, and $\sin(z q^{-k-1}) \ne 0$ ($\forall k \in \mathbb{N}$).

---

### 2. Finite Fractional Trigonometric Product — Section 3, Equations (12) and (14)

#### Printed Source Statement

In Section 3 (`main.tex`, lines 113–134), for integers $m, n \gg 0$, $q \in \mathbb{Z}$, and $z \in \mathbb{C}$, Equation (12) prints:

$$\prod_{k=m}^{n-1} q^{q^{-k-1}(k(-q)+k+1)} z^{-\left((q-1) q^{-k-1}\right)} \cos^{q^{-k}}(z q^k) \tan^{q^{-k}}(z q^k) \cot^{q^{-k-1}}(z q^{k+1})$$
$$= q^{n q^{-n} - m q^{-m}} z^{q^{-n} - q^{-m}} \cos^{q^{-m}}(z q^m) \tan^{q^{-m}}(z q^m) \cos^{-q^{-n}}(z q^n) \cot^{q^{-n}}(z q^n),$$

whereas Equation (14) in the immediately following inductive proof prints the step multiplier with $\csc^{q^{-n-1}}(z q^{n+1})$ instead of $\cot^{q^{-n-1}}(z q^{n+1})$:

$$q^{q^{-n-1}(n(-q)+n+1)} z^{-\left((q-1) q^{-n-1}\right)} \cos^{q^{-n}}(z q^n) \tan^{q^{-n}}(z q^n) \csc^{q^{-n-1}}(z q^{n+1}).$$

(Additionally, the surrounding proof text on lines 125 and 133 refers to Equation (12) as "(11)".)

#### Mathematical Analysis

1. **Printed $\cot$ vs. $\csc$ in the product factor**: On positive real trigonometric arguments, $\cos(u)\tan(u) = \sin(u)$ and $\cos(v)^{-1}\cot(v) = \csc(v) = \sin(v)^{-1}$, so the right-hand side of Equation (12) telescopes products whose $k$-th trigonometric factor is $\sin(z q^k)^{q^{-k}} \csc(z q^{k+1})^{q^{-k-1}}$. Printing $\cot^{q^{-k-1}}(z q^{k+1})$ instead of $\csc^{q^{-k-1}}(z q^{k+1})$ introduces an extraneous factor $\prod_{k=m}^{n-1} \cos(z q^{k+1})^{q^{-k-1}} \ne 1$.
2. **Branch-cut condition for complex fractional powers**: Even with $\csc^{q^{-k-1}}(z q^{k+1})$, under principal-branch complex powers $w^s = \exp(s \operatorname{Log} w)$ the identity $(u v)^s = u^s v^s$ can fail by a root-of-unity factor when arguments cross the branch cut $(-\infty, 0]$.

#### Formal Counterexamples and Repair

- **Counterexamples to printed Equation (12) (`not_finiteFractionalCotProd_real`, `not_finiteFractionalCotProd_complex`)**: At $q = 3, m = 1, n = 2$, and $z = \pi / 36$ (so $q > 2, m > 0, z > 0$, and $z q^k \in \{\pi / 12, \pi / 4\} \subset (0, \pi / 2)$, keeping every trigonometric base strictly positive), the single-factor product differs from the right-hand side by $\cos(\pi / 4)^{1/9} = (\sqrt{2}/2)^{1/9} < 1$.
- **Counterexample to unrestricted complex principal-branch `cpow` (`not_finiteFractionalCscProd_complex_unrestricted`)**: Even with $\csc^{q^{-k-1}}(z q^{k+1})$, at $q = 3, m = 1, n = 3$, and $z = \pi / 12$ (where $z q^k \in \{\pi / 4, 3\pi / 4, 9\pi / 4\}$ has $\cos(z q^k) \ne 0$ and $\sin(z q^k) \ne 0$ for all $1 \le k \le 3$), at $k = 2$ we have $\cos(3\pi / 4) = -\sqrt{2}/2 < 0$ and $\tan(3\pi / 4) = -1 < 0$. Consequently $\cos(3\pi / 4)^{1/9} \tan(3\pi / 4)^{1/9} = e^{2\pi i / 9} \sin(3\pi / 4)^{1/9}$, and the left-hand side differs from the right-hand side by $e^{2\pi i / 9} \ne 1$.
- **Amended inductive step and finite product theorems**:
  - Over `ℝ`: `finiteFractionalCscProd_step_real`, `finiteFractionalCscProd_real`, and `finiteFractionalCscProd_real_of_lt_pi_div_two` prove Equation (14) and the amended Equation (12) (with $\csc^{q^{-k-1}}(z q^{k+1})$) for $q > 0, m \le n, z > 0$, and $\cos(z q^k) > 0, \sin(z q^k) > 0$ on $[m, n]$ (in particular whenever $q \ge 1, m \ge 0, z > 0$, and $z q^n < \pi / 2$).
  - Over `ℂ`: `finiteFractionalCscProd_step_complex`, `finiteFractionalCscProd_complex`, and `finiteFractionalCscProd_complex_of_real_pos` prove Equation (14) and the amended Equation (12) under principal-branch complex powers whenever $q > 0, m \le n, z \ne 0$, and $\operatorname{Re}(\cos(z q^k)) > 0, \operatorname{Re}(\sin(z q^k)) > 0$ on $[m, n]$.

---

### 3. Formalization Conventions

- **Explicit nonvanishing hypotheses**: Where the preprint writes $\csc(\theta)$ or $\tan(\theta)$ (e.g., Equations (3), (4), (8), (9), and the amended Equation (11) ratio), explicit hypotheses $\sin(\theta) \ne 0$ or $\cos(\theta) \ne 0$ are included so that division and inversion never invoke totalized zero values.
- **Table 1 notation**: In Example 1 / Table 1 (`main.tex`, lines 135–155), the entries in Column 1 (`Product ∞`, written with a trailing `..`) are the $k = 0$ factors of Equation (8) at $q = 4$ and $w = \pi / (2n)$ (`table1LeadingFactor`), while Column 2 (`z`) gives the exact radical values of $\frac{2n \sin(\pi / (2n))}{\pi}$, which equal the full infinite product of Equation (8) at $q = 4, w = \pi / (2n)$. Both the eight radical identities (`table1_row1_col1`–`table1_row4_col2`) and the four full infinite product evaluations (`table1_row1_infinite_prod`–`table1_row4_infinite_prod`) are formalized.

## Source & Attribution

- **Title**: *New Generalizations of Morrie's Law and the Euler Product Formula*
- **Author(s)**: Carlos A. Pérez Aparicio
- **Copyright**: Copyright © 2024 Carlos A. Pérez Aparicio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.09698 (`arXiv:2403.09698v2`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

All results of `arXiv:2403.09698v2` (Sections 1–3, Equations (1)–(15), Viète's formula, and Example 1 / Table 1) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no external axioms. Every trigonometric, infinite-product, and Gamma-function identity is proved directly on `ℂ` and `ℝ` (with explicit nonvanishing hypotheses where denominators $\sin(\cdot)$ or $\cos(\cdot)$ appear), and two compiled-source discrepancies in Section 3 are formally disproved via explicit counterexamples and proved in amended form (see `## Formalization Notes`):

1. **Section 1 — Morrie's Law, Euler's Sinc Product, and Viète's Formula** ([`Papers/arxiv_2403_09698/MorrieAndEuler.lean`](Papers/arxiv_2403_09698/MorrieAndEuler.lean)):
   - Multiplicative and rational forms of Morrie's cosine product identity (Equation (1)) over `ℂ` and `ℝ` (`morrieLaw_complex`, `morrieLaw_real`), and the cosecant form (Equation (4): `morrieLaw_csc_complex`, `morrieLaw_csc_real`).
   - Euler's infinite cosine product $\prod_{k=0}^\infty \cos(2^{-k-1} z) = \mathrm{sinc}(z)$ (Equation (2)) proved unconditionally across all of `ℂ` and `ℝ` (`hasProd_cos_two_zpow_complex`, `eulerSincProd_complex`, `hasProd_cos_two_zpow_real`, `eulerSincProd_real`), together with Viète's infinite product for $2/\pi$ at $z = \pi/2$ (`vieteFormula_hasProd`, `vieteFormula`).

2. **Section 2 — Generalized Telescoping $q$-Sine-Cosecant Products** ([`Papers/arxiv_2403_09698/MorrieAndEuler.lean`](Papers/arxiv_2403_09698/MorrieAndEuler.lean)):
   - Telescoping identity $\prod_{k=m}^{n-1} q \sin(z q^k)\csc(z q^{k+1}) = q^{n-m}\sin(z q^m)\csc(z q^n)$ over `ℤ` and `ℕ` index ranges on `ℂ` and `ℝ` (Equation (3): `genMorrieLaw_int_complex`, `genMorrieLaw_nat_complex`, `genMorrieLaw_int_real`, `genMorrieLaw_nat_real`), the $n \to n + 1$ inductive step (Equations (5)–(7): `genMorrieLaw_succ_complex`, `genMorrieLaw_succ_real`), and the $q = 2, m = 0$ specialization (`genMorrieLaw_two_zero_complex`).

3. **Section 3 — Infinite Trigonometric and Cosine-Sum Products for Sinc** ([`Papers/arxiv_2403_09698/SincProducts.lean`](Papers/arxiv_2403_09698/SincProducts.lean)):
   - Exponential-trigonometric infinite product for $\sin(z)/z$ with integer base $q \ge 2$ over `ℂ` and `ℝ` (Equation (8): `qTrigSincProd_hasProd_complex`, `qTrigSincProd_complex`, `qTrigSincProd_hasProd_real`, `qTrigSincProd_real`), together with its base-3 specialization (Example 2 / Equation (15): `qTrigSincProd_three_complex`, `qTrigSincProd_three_real`).
   - Telescoping $q$-sine-cosecant infinite product $\prod_{k=0}^\infty \frac{\sin(z q^{-k})\csc(z q^{-k-1})}{q} = \frac{\sin(z)}{z}$ (Equation (9): `qSinCscSincProd_hasProd_complex`, `qSinCscSincProd_complex`, `qSinCscSincProd_hasProd_real`, `qSinCscSincProd_real`).
   - Finite cosine-sum infinite product $\prod_{k=0}^\infty \frac{1}{q}\sum_{n=1}^q \cos\!\left(\frac{(2n-1)z}{(2q)^{k+1}}\right) = \mathrm{sinc}(z)$ for all $q \ge 1$ across all of `ℂ` and `ℝ` (Equation (10): `hasProd_qCosSum_complex`, `qCosSumSincProd_complex`, `hasProd_qCosSum_real`, `qCosSumSincProd_real`).

4. **Section 3 — Double Gamma Product, Finite Fractional Products, and Table 1** ([`Papers/arxiv_2403_09698/GammaAndFiniteProducts.lean`](Papers/arxiv_2403_09698/GammaAndFiniteProducts.lean), [`Papers/arxiv_2403_09698.lean`](Papers/arxiv_2403_09698/Umbrella.lean), and [`PaperLib/Analysis/SpecialFunctions/GammaMultiplication.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/GammaMultiplication.lean)):
   - **Equation (11) (Double Gamma product)**: Using Gauss's multiplication formula (`Complex.prod_range_Gamma_add_div` and `Complex.prod_Icc_Gamma_sub_mul_Gamma_add`), the inner product over $1 \le k_1 \le q$ evaluates to $\mathrm{sinc}(q^{-k} z)$, so the double product evaluates to $\prod_{k=0}^\infty \mathrm{sinc}(q^{-k} z)$ (`gammaOuterProd_complex`, `gammaOuterProd_real`). A counterexample at $q = 3, z = \pi/2$ (`not_gammaOuterProd_eq_sin_div`) proves that the printed equality with $\sin(z)/z$ does not hold, and the repaired telescoping ratio of consecutive inner Gamma blocks is proved to converge to $\sin(z)/z$ (`gammaRatioSincProd_complex`, `gammaRatioSincProd_real`).
   - **Equations (12)–(14) (Finite fractional products)**: Equation (13) is restated (`genMorrieLaw_restated_complex`, `genMorrieLaw_restated_real`). The printed Equation (12) containing $\cot^{q^{-k-1}}(z q^{k+1})$ is disproved at $q = 3, m = 1, n = 2, z = \pi/36$ (`not_finiteFractionalCotProd_real`, `not_finiteFractionalCotProd_complex`). Even with $\csc^{q^{-k-1}}(z q^{k+1})$ (matching Equation (14) in the preprint's proof), an explicit counterexample at $q = 3, m = 1, n = 3, z = \pi/12$ (`not_finiteFractionalCscProd_complex_unrestricted`) demonstrates that principal-branch complex powers require branch-cut compatibility. Both the inductive step (Equation (14)) and the repaired $\csc$ finite fractional product are proved over `ℝ` (`finiteFractionalCscProd_real`, `finiteFractionalCscProd_real_of_lt_pi_div_two`) and over `ℂ` under positive-real-part trigonometric conditions (`finiteFractionalCscProd_complex`, `finiteFractionalCscProd_complex_of_real_pos`).
   - **Example 1 / Table 1 (Nested radical evaluations)**: All eight radical expressions in Table 1 ($n \in \{4, 5, 2, 3\}$ at $w = \pi/(2n)$, evaluating both the $k = 0$ factor `table1LeadingFactor w` in Column 1 and $\frac{2n\sin(\pi/(2n))}{\pi}$ in Column 2) are proved in `table1_row1_col1`–`table1_row4_col2`, and the corresponding four full infinite product evaluations at $q = 4$ are proved in `table1_row1_infinite_prod`–`table1_row4_infinite_prod`.

## Module Map

| Source Section / Equation | Lean Module | Key Declarations (`Papers.arxiv_2403_09698.*`) |
|:--- |:--- |:--- |
| Sec. 1, Eq. (1) | [`MorrieAndEuler.lean`](Papers/arxiv_2403_09698/MorrieAndEuler.lean) | `sin_mul_morrieLaw_complex`, `morrieLaw_complex`, `morrieLaw_real` |
| Sec. 1, Eq. (2) & Viète | [`MorrieAndEuler.lean`](Papers/arxiv_2403_09698/MorrieAndEuler.lean) | `hasProd_cos_two_zpow_complex`, `eulerSincProd_complex`, `vieteFormula` |
| Sec. 2, Eqs. (3)–(7) | [`MorrieAndEuler.lean`](Papers/arxiv_2403_09698/MorrieAndEuler.lean) | `genMorrieLaw_int_complex`, `genMorrieLaw_succ_complex`, `morrieLaw_csc_complex` |
| Sec. 3, Eq. (8) & Eq. (15) | [`SincProducts.lean`](Papers/arxiv_2403_09698/SincProducts.lean) | `qTrigSincProd_complex`, `qTrigSincProd_real`, `qTrigSincProd_three_complex` |
| Sec. 3, Eq. (9) | [`SincProducts.lean`](Papers/arxiv_2403_09698/SincProducts.lean) | `qSinCscSincProd_complex`, `qSinCscSincProd_real` |
| Sec. 3, Eq. (10) | [`SincProducts.lean`](Papers/arxiv_2403_09698/SincProducts.lean) | `hasProd_qCosSum_complex`, `qCosSumSincProd_complex`, `qCosSumSincProd_real` |
| Gauss mult. & Gamma ratio | [`GammaMultiplication.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/GammaMultiplication.lean) | `Complex.prod_range_Gamma_add_div`, `Complex.prod_Icc_Gamma_sub_mul_Gamma_add` |
| Sec. 3, Eq. (11) | [`GammaAndFiniteProducts.lean`](Papers/arxiv_2403_09698/GammaAndFiniteProducts.lean) | `gammaOuterProd_complex`, `not_gammaOuterProd_eq_sin_div`, `gammaRatioSincProd_complex` |
| Sec. 3, Eqs. (12)–(14) | [`GammaAndFiniteProducts.lean`](Papers/arxiv_2403_09698/GammaAndFiniteProducts.lean) | `not_finiteFractionalCotProd_real`, `not_finiteFractionalCscProd_complex_unrestricted`, `finiteFractionalCscProd_real`, `finiteFractionalCscProd_complex` |
| Sec. 3, Example 1 / Table 1 | [`GammaAndFiniteProducts.lean`](Papers/arxiv_2403_09698/GammaAndFiniteProducts.lean), [`arxiv-2403.09698.lean`](Papers/arxiv_2403_09698/Umbrella.lean) | `table1LeadingFactor`, `table1_row1_col1`–`table1_row4_col2`, `table1_row1_infinite_prod`–`table1_row4_infinite_prod` |
