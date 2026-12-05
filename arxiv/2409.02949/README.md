# Alternative Proof of the Puiseux Representation of the Exponential Integral

Formalization in Lean 4 of Glenn Bruda's *"An alternative proof of the Puiseux representation of the exponential integral"* (`arXiv:2409.02949v1`). All declarations live inside `namespace Papers.arxiv_2409_02949` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

## Formalization Notes

### 1. Convergence Hypotheses in Lemma 1 (`arXiv:2409.02949v1`, Section 2, Lines 190–208)

#### Statement in Source

In `main.tex` (`\label{lem1}`, lines 190–196), Lemma 1 is stated as:

> Suppose $f$ is analytic at $x \in \mathbb{R}$ and $1$. Then
> $$\int_1^x f(t)\,dt = \sum_{n \ge 0} (-1)^n g^{(n)}(x)\left(\frac{x^n}{n!}(\log|x| - H_n)\right) + \sum_{n \ge 0} \frac{(-1)^n H_n g^{(n)}(1)}{n!},$$
> where $g(x) = x f(x)$.

The proof states that *"Since $f$ is analytic at $x \in \mathbb{R}$ and $1$, the series converge."*

#### Note

1. **Divergence under local analyticity**: Real analyticity of $f$ merely at the two endpoints $x$ and $1$ does not prevent $f$ from having singularities in the complex plane within distance $|x|$ of $x$ or within distance $1$ of $1$ (in particular, a pole at $t = 0$ when $f(t) = g(t)/t$, or a pole at $t = 2$ at distance $1$ from $1$). Indeed, the power series $\sum_{n \ge 0} \frac{(-1)^n H_n g^{(n)}(1)}{n!}$ evaluates the Taylor series of $g$ around $1$ at $t = 0$ (weighted by $H_n \sim \log n$), which requires radius of convergence $> 1$ around $1$; similarly, $\sum_{n \ge 0} (-1)^n g^{(n)}(x) \frac{x^n}{n!}$ evaluates the Taylor series of $g$ around $x$ at $t = 0$, which requires radius of convergence $> |x|$ around $x$.
2. **Non-zero endpoint $x \ne 0$**: Because $\log|x|$ appears in the formula, $x \ne 0$ is tacitly assumed (and in the application to Theorem 1, $x > 0$ so that the interval between $1$ and $x$ does not cross the singularity of $1/t$ at $t = 0$).

#### Counterexample

Take $f(t) = (t - 2)^{-1}$ and $x = 1/2 \ne 0$, so $g(t) = t(t - 2)^{-1} = 1 + 2(t - 2)^{-1}$ near $t = 1$. Then $f$ is real-analytic at both $x = 1/2$ and $1$, yet for every $n \ge 1$,
$$g^{(n)}(1) = 2 \cdot (-1)^n n! \, (1 - 2)^{-(n+1)} = -2\,n!,$$
so the $n$-th term of the second series is
$$\frac{(-1)^n H_n g^{(n)}(1)}{n!} = 2(-1)^{n+1} H_n,$$
whose absolute value $2 H_n \ge 2$ does not tend to $0$ as $n \to \infty$. Thus the second series diverges.

This counterexample is formalized and verified in `Papers/arxiv_2409_02949/Series.lean` as `Papers.arxiv_2409_02949.lem1_counterexample`.

#### Repair Formalized

In `Papers/arxiv_2409_02949/Series.lean`, Lemma 1 is formalized with the sharp global hypothesis used in Theorem 1 (where $f(t) = e^t$ is entire):

- `Papers.arxiv_2409_02949.integral_div_eq_sum_iteratedDeriv_add_remainder` proves the exact $N$-step repeated integration-by-parts identity with explicit integral remainder for any $C^{N+1}$ function $g$ and $x > 0$.
- `Papers.arxiv_2409_02949.integral_div_eq_tsum_iteratedDeriv_of_entire` and `Papers.arxiv_2409_02949.integral_eq_tsum_iteratedDeriv_of_entire` assume that $f : \mathbb{R} \to \mathbb{R}$ extends to an entire holomorphic function $F : \mathbb{C} \to \mathbb{C}$ (`Differentiable ℂ F` with `F t = f t` for $t \in \mathbb{R}$) and $x > 0$, proving via Cauchy's derivative estimates that the remainder vanishes as $N \to \infty$ and both infinite series converge to $\int_1^x f(t)\,dt$.

## Source & Attribution

- **Title**: *An alternative proof of the Puiseux representation of the exponential integral*
- **Author(s)**: Glenn Bruda
- **Copyright**: Copyright © 2024 Glenn Bruda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.02949 (`arXiv:2409.02949v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The formalization covers every definition, lemma, theorem, and Section 1 identity in `arXiv:2409.02949v1`, following the paper's integration-by-parts, binomial harmonic-number convolution, and dominated-convergence arguments rather than differentiating Euler's gamma function at $1$:

1. **Cauchy Principal Value, Exponential Integral, and Harmonic Numbers (`Defs.lean`)**:
   - Defines the symmetric Cauchy principal value $\dashint_a^b f(t)\,dt$ (`HasCauchyPV`, `cauchyPV`) for extended real endpoints $a, b \in \overline{\mathbb{R}}$ (`EReal`) around an interior singularity $c \in (a, b)$.
   - Defines $\mathrm{Ei}(x) = \dashint_{-\infty}^x \frac{e^t}{t}\,dt$ (`ei`) for $x \in \mathbb{R}^\times$, establishes $\mathrm{Ei}(x) = \int_{-\infty}^x \frac{e^t}{t}\,dt$ for $x < 0$ (`ei_of_neg`), proves agreement with `Real.cauchyExpIntegral` on $\mathbb{R}^\times$ (`ei_eq_cauchyExpIntegral`), and defines the real harmonic numbers $H_n = \sum_{k=1}^n 1/k$ (`harmonicNum`).
2. **Binomial Harmonic-Number Convolution and Amended Lemma 1 (`Series.lean`)**:
   - Proves Euler's integral representation $H_n = \int_0^1 \frac{1 - t^n}{1 - t}\,dt$ (`harmonicNum_eq_integral`) and the alternating binomial identity $\sum_{k=0}^n \binom{n}{k} H_k (-1)^{k+1} = 1/n$ for $n > 0$ (`sum_choose_mul_harmonicNum`).
   - Proves the Cauchy-product series convolution $e^x \sum_{n=0}^\infty \frac{(-1)^{n+1} H_n x^n}{n!} = \sum_{n=0}^\infty \frac{x^{n+1}}{(n+1)(n+1)!}$ (`exp_mul_tsum_harmonicNum_eq`).
   - Proves $N$-step repeated integration by parts with explicit remainder (`integral_div_eq_sum_iteratedDeriv_add_remainder`) and the infinite-series identity of Lemma 1 (`integral_eq_tsum_iteratedDeriv_of_entire`) under the amended hypothesis that $f$ extends to an entire holomorphic function on $\mathbb{C}$ with $x > 0$ (see `## Formalization Notes` for a counterexample under local real analyticity alone, `lem1_counterexample`).
3. **Euler–Mascheroni Integral, Lemma 2, and Theorem 1 (`Puiseux.lean`)**:
   - Proves $\int_0^1 \frac{1 - e^{-t} - e^{-1/t}}{t}\,dt = \gamma$ (`integral_one_sub_exp_neg_sub_exp_neg_inv_div`) and $\gamma = \int_0^1 \frac{1 - e^{-t}}{t}\,dt + \mathrm{Ei}(-1)$ (`eulerMascheroniConstant_eq_integral_add_ei_neg_one`).
   - Proves Lemma 2: $\int_0^1 \frac{1 - e^{1-t}}{1-t}\,dt = \gamma - \mathrm{Ei}(1)$ (`integral_one_sub_exp_one_sub_div`).
   - Justifies the dominated-convergence series–integral interchange $e \sum_{n=0}^\infty \frac{(-1)^n H_n}{n!} = \gamma - \mathrm{Ei}(1)$ (`exp_mul_tsum_harmonicNum_one_eq`) and proves Theorem 1 (`ei_puiseux_representation`):
     $$\mathrm{Ei}(x) = \gamma + \log|x| + \sum_{n=0}^\infty \frac{x^{n+1}}{(n+1)(n+1)!} \qquad (x \in \mathbb{R}^\times),$$
     along with the Section 1 identities for $\mathrm{Ei}(1)$ (`ei_one`), $\mathrm{Ei}(x) - \mathrm{Ei}(1) = \int_1^x \frac{e^t}{t}\,dt$ (`ei_sub_ei_one_eq_integral`), and $\mathrm{li}(x) = \mathrm{Ei}(\log x)$ (`pvLogIntegral_eq_ei_log`).

## Module Map

| File | Summary |
|:--- |:--- |
| [`Papers/arxiv_2409_02949.lean`](Papers/arxiv_2409_02949/) | Root export module re-exporting `.Defs`, `.Series`, and `.Puiseux`. |
| [`Papers/arxiv_2409_02949/Defs.lean`](Papers/arxiv_2409_02949/Defs.lean) | Symmetric Cauchy principal value on `EReal`, exponential integral `ei`, negative-argument reduction, bridge to `Real.cauchyExpIntegral`, and harmonic numbers `harmonicNum`. |
| [`Papers/arxiv_2409_02949/Series.lean`](Papers/arxiv_2409_02949/Series.lean) | Integral representation of $H_n$, binomial harmonic sum, Cauchy series convolution, $N$-step integration by parts, amended Lemma 1 for entire functions, and `lem1_counterexample`. |
| [`Papers/arxiv_2409_02949/Puiseux.lean`](Papers/arxiv_2409_02949/Puiseux.lean) | Euler–Mascheroni integral identity, Lemma 2, dominated-convergence interchange, Theorem 1 (Puiseux representation of $\mathrm{Ei}(x)$ for all $x \ne 0$), and Section 1 identities. |
| `## Formalization Notes` | Mathematical note on the convergence hypotheses of Lemma 1 in `arXiv:2409.02949v1`, with a formal counterexample and amended statement. |

## Paper-to-Lean Correspondence

| Paper Location (`arXiv:2409.02949v1`) | Mathematical Statement | Lean Declaration(s) |
|:--- |:--- |:--- |
| Section 1, Eq. (2) (`main.tex:120`) | $\mathrm{Ei}(x) - \mathrm{Ei}(1) = \int_1^x \frac{e^t}{t}\,dt$ ($x > 0$) | `ei_sub_ei_one_eq_integral` |
| Section 1, Eq. (3) (`main.tex:124`) | $\mathrm{Ei}(1) = \gamma + \sum_{n \ge 1} \frac{1}{n(n!)}$ | `ei_one` |
| Section 1, Eq. (6) (`main.tex:138`) | $\mathrm{li}(x) = \mathrm{Ei}(\log x)$ ($x > 0, x \ne 1$) | `pvLogIntegral_eq_ei_log` |
| Section 1, Definition 1 (`main.tex:144–150`) | Cauchy principal value $\dashint_a^b f(t)\,dt$ ($a, b \in \overline{\mathbb{R}}, c \in (a,b)$) | `HasCauchyPV`, `cauchyPV` |
| Section 1, Definition 2 (`main.tex:154–159`) | Exponential integral $\mathrm{Ei}(x) = \dashint_{-\infty}^x \frac{e^t}{t}\,dt$ ($x \in \mathbb{R}^\times$) | `ei`, `ei_of_pos`, `ei_eq_cauchyExpIntegral` |
| Section 1, Remark (`main.tex:161–166`) | $\mathrm{Ei}(x) = \int_{-\infty}^x \frac{e^t}{t}\,dt$ for $x < 0$ | `ei_of_neg` |
| Section 1, Eq. (11) (`main.tex:178`) | $\int_0^1 \frac{1 - e^{-t} - e^{-1/t}}{t}\,dt = \gamma$ | `integral_one_sub_exp_neg_sub_exp_neg_inv_div` |
| Section 2, Definition 3 (`main.tex:186–188`) | Harmonic numbers $H_n = \sum_{k=1}^n 1/k$ | `harmonicNum`, `harmonicNum_eq_sum_Icc` |
| Section 2, Lemma 1 (`main.tex:190–208`) | Repeated integration by parts for $\int_1^x f(t)\,dt$ (repaired for entire $f$ and $x > 0$; see `## Formalization Notes`) | `integral_div_eq_sum_iteratedDeriv_add_remainder`, `integral_eq_tsum_iteratedDeriv_of_entire`, `lem1_counterexample` |
| Section 2, Lemma 2 (`main.tex:210–240`) | $\int_0^1 \frac{1 - e^{1-t}}{1-t}\,dt = \gamma - \mathrm{Ei}(1)$ | `eulerMascheroniConstant_eq_integral_add_ei_neg_one`, `integral_one_sub_exp_one_sub_div` |
| Section 2, Theorem 1 (`main.tex:242–283`) | $\mathrm{Ei}(x) = \gamma + \log|x| + \sum_{n \ge 1} \frac{x^n}{n(n!)}$ for all $x \in \mathbb{R}^\times$ | `sum_choose_mul_harmonicNum`, `exp_mul_tsum_harmonicNum_eq`, `ei_sub_ei_one_eq_series`, `exp_mul_tsum_harmonicNum_one_eq`, `ei_puiseux_representation` |
