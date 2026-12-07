# Alternative Proof of the Puiseux Representation of the Exponential Integral

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Glenn Bruda's *"An alternative proof of the Puiseux representation of the exponential integral"* (`arXiv:2409.02949v1`). All declarations live inside `namespace Papers.arxiv_2409_02949` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

## Formalization Notes

### 1. Convergence Hypotheses in Lemma 1 (`arXiv:2409.02949v1`, Section 2, Lines 190–208)

#### Statement in Source

In `main.tex` (Lemma 1, lines 190–196), the paper states:

> Suppose $f$ is analytic at $x \in \mathbb{R}$ and $1$. Then
> $$\int_1^x f(t)\,dt = \sum_{n \ge 0} (-1)^n g^{(n)}(x)\left(\frac{x^n}{n!}(\log|x| - H_n)\right) + \sum_{n \ge 0} \frac{(-1)^n H_n g^{(n)}(1)}{n!},$$
> where $g(x) = x f(x)$.

The proof states that *"Since $f$ is analytic at $x \in \mathbb{R}$ and $1$, the series converge."*

#### Note

1. **Divergence under local analyticity**: Real analyticity of $f$ merely at the two endpoints $x$ and $1$ does not prevent $f$ from having singularities in the complex plane within distance $|x|$ of $x$ or within distance $1$ of $1$ (in particular, a pole at $t = 0$ when $f(t) = g(t)/t$, or a pole at $t = 2$ at distance $1$ from $1$). Indeed, the power series $\sum_{n \ge 0} \frac{(-1)^n H_n g^{(n)}(1)}{n!}$ evaluates the Taylor series of $g$ around $1$ at $t = 0$ (weighted by $H_n \sim \log n$), which requires radius of convergence $\ge 1$ around $1$ (and may diverge on the boundary of convergence, e.g., for a simple pole at distance $1$); similarly, $\sum_{n \ge 0} (-1)^n g^{(n)}(x) \frac{x^n}{n!}$ evaluates the Taylor series of $g$ around $x$ at $t = 0$, which requires radius of convergence $\ge |x|$ around $x$.
2. **Non-zero endpoint $x \ne 0$**: Because $\log|x|$ appears in the formula, $x \ne 0$ is tacitly assumed, and when $x < 0$ the integral of $g(t)/t$ between $1$ and $x$ crosses the simple pole at $t = 0$ (see Note 2 below).

#### Counterexample

Take $f(t) = (t - 2)^{-1}$ and $x = 1/2 \ne 0$, so $g(t) = t(t - 2)^{-1} = 1 + 2(t - 2)^{-1}$ near $t = 1$. Then $f$ is real-analytic at both $x = 1/2$ and $1$, yet for every $n \ge 1$,
$$g^{(n)}(1) = 2 \cdot (-1)^n n! \, (1 - 2)^{-(n+1)} = -2\,n!,$$
so the $n$-th term of the second series is
$$\frac{(-1)^n H_n g^{(n)}(1)}{n!} = 2(-1)^{n+1} H_n,$$
whose absolute value $2 H_n \ge 2$ does not tend to $0$ as $n \to \infty$. Thus the second series diverges.

This counterexample is formalized and verified in `Papers/arxiv_2409_02949/Series.lean` as `Papers.arxiv_2409_02949.lem1_counterexample`.

#### Repair Formalized

In `Papers/arxiv_2409_02949/Series.lean`, Lemma 1 is formalized with the sharp global hypothesis used in Theorem 1 (where $g(t) = e^t$ is entire):

- `Papers.arxiv_2409_02949.integral_div_eq_sum_iteratedDeriv_add_remainder` proves the exact $N$-step repeated integration-by-parts identity with explicit integral remainder for any $C^{N+1}$ function $g$ and $x > 0$.
- `Papers.arxiv_2409_02949.integral_div_eq_tsum_iteratedDeriv_of_entire` and `Papers.arxiv_2409_02949.integral_eq_tsum_iteratedDeriv_of_entire` assume that $g$ (respectively $f$) extends to an entire holomorphic function on $\mathbb{C}$ and $x > 0$, proving via Cauchy's derivative estimates that the remainder vanishes as $N \to \infty$ and both infinite series converge to $\int_1^x f(t)\,dt$.
- `Papers.arxiv_2409_02949.tendsto_neg_cauchyPVApprox_div_eq_sum_iteratedDeriv_add_remainder`, `Papers.arxiv_2409_02949.hasCauchyPV_div_neg_tsum_iteratedDeriv_of_entire`, and `Papers.arxiv_2409_02949.cauchyPV_div_eq_tsum_iteratedDeriv_of_entire` establish the symmetric Cauchy principal-value counterpart for $x < 0$ around the pole at $t = 0$, proving $-\dashint_x^1 \frac{g(t)}{t}\,dt$ equals the same two series.

### 2. Pole-Crossing Singularity at $t = 0$ in Section 1 and Theorem 1 (`arXiv:2409.02949v1`, Lines 120 and 253)

#### Statement in Source

In `main.tex` (Section 1, Eq. (1), line 120) and at the start of the proof of Theorem 1 (`main.tex`, line 253), the paper writes:

$$\mathrm{Ei}(x) - \mathrm{Ei}(1) = \int_1^x \frac{e^t}{t}\,dt,$$

and applies Lemma 1 to $f(t) = e^t / t$ without restricting $x$ to $(0, \infty)$.

#### Note and Repair Formalized

For $x > 0$, the interval between $1$ and $x$ avoids $t = 0$ and the identity holds as an ordinary convergent Riemann/Bochner integral (`ei_sub_ei_one_eq_integral`). For $x < 0$, however, the interval $[x, 1]$ crosses the simple pole of $e^t/t$ at $t = 0$, so $\int_1^x \frac{e^t}{t}\,dt$ does not exist as an ordinary Lebesgue/Bochner integral (and Mathlib's totalized `intervalIntegral` returns `0`).

In `Papers/arxiv_2409_02949/Puiseux.lean`, this step is repaired using the paper's Cauchy principal value:

- `Papers.arxiv_2409_02949.ei_sub_ei_one_eq_neg_cauchyPV` proves that for every $x < 0$,
  $$\mathrm{Ei}(x) - \mathrm{Ei}(1) = -\dashint_x^1 \frac{e^t}{t}\,dt.$$
- Combining `ei_sub_ei_one_eq_integral` ($x > 0$) and `ei_sub_ei_one_eq_neg_cauchyPV` ($x < 0$) with the repaired Lemma 1 (`integral_div_eq_tsum_iteratedDeriv_of_entire` and `cauchyPV_div_eq_tsum_iteratedDeriv_of_entire`), `ei_sub_ei_one_eq_series` and `ei_puiseux_representation` execute Bruda's repeated integration-by-parts, binomial harmonic-number convolution, Lemma 2, and dominated-convergence proof directly for **all** $x \in \mathbb{R}^\times$, without differentiating Euler's gamma function at $1$ or invoking any pre-proved external series identity.

### 3. Domain and Singularity Clarifications for Section 1 Identities (`arXiv:2409.02949v1`, Lines 130, 134, and 138)

- **Goodwin–Staton integral (`main.tex`, Eq. (3), line 130)**: The formula
  $$\int_0^\infty \frac{e^{-t^2}}{t+x}\,dt = e^{-x^2}\sqrt{\pi}\int_0^x e^{t^2}\,dt - \frac{1}{2}e^{-x^2}\mathrm{Ei}(x^2)$$
  requires $x > 0$ so that $t + x > 0$ on $(0, \infty)$ (at $x = 0$ the integral diverges logarithmically at $t = 0$ and $\mathrm{Ei}(0)$ is undefined). It is formalized for all $x > 0$ as `goodwinStaton_integral`.
- **Ramanujan–Soldner constant and logarithmic integral (`main.tex`, Eqs. (4)–(5), lines 134 and 138)**: The paper writes $\mathrm{li}(x) := \int_\mu^x \frac{1}{\log t}\,dt = \mathrm{Ei}(\log x)$ without specifying domain cases around the pole of $(\log t)^{-1}$ at $t = 1$. In `Puiseux.lean`, the Ramanujan–Soldner constant $\mu > 1$ is uniquely characterized by $\mathrm{Ei}(\log \mu) = 0$ (`existsUnique_ramanujanSoldner`, `ramanujanSoldner`). For $x > 1$, the integral avoids $t = 1$ and `integral_ramanujanSoldner_inv_log_eq_ei_log` proves $\int_\mu^x \frac{dt}{\log t} = \mathrm{Ei}(\log x)$ as an ordinary interval integral; for $0 < x < 1$, the interval crosses $t = 1$ and `hasCauchyPV_ramanujanSoldner_inv_log_of_lt_one` proves the symmetric Cauchy principal-value counterpart $\dashint_x^\mu \frac{dt}{\log t} = -\mathrm{Ei}(\log x)$, matching `Real.pvLogIntegral` (`pvLogIntegral_eq_ei_log`).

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
   - Proves $N$-step repeated integration by parts with explicit remainder (`integral_div_eq_sum_iteratedDeriv_add_remainder`) and the infinite-series identity of Lemma 1 for functions extending to entire holomorphic functions on $\mathbb{C}$—both for $x > 0$ (`integral_div_eq_tsum_iteratedDeriv_of_entire`, `integral_eq_tsum_iteratedDeriv_of_entire`) and as a Cauchy principal value around $t = 0$ for $x < 0$ (`cauchyPV_div_eq_tsum_iteratedDeriv_of_entire`)—together with an explicit counterexample under local real analyticity alone (`lem1_counterexample`).
3. **Euler–Mascheroni Integral, Lemma 2, Theorem 1, and Section 1 Identities (`Puiseux.lean`)**:
   - Proves $\int_0^1 \frac{1 - e^{-t} - e^{-1/t}}{t}\,dt = \gamma$ (`integral_one_sub_exp_neg_sub_exp_neg_inv_div`) and $\gamma = \int_0^1 \frac{1 - e^{-t}}{t}\,dt + \mathrm{Ei}(-1)$ (`eulerMascheroniConstant_eq_integral_add_ei_neg_one`).
   - Proves Lemma 2: $\int_0^1 \frac{1 - e^{1-t}}{1-t}\,dt = \gamma - \mathrm{Ei}(1)$ (`integral_one_sub_exp_one_sub_div`).
   - Justifies the dominated-convergence series–integral interchange $e \sum_{n=0}^\infty \frac{(-1)^n H_n}{n!} = \gamma - \mathrm{Ei}(1)$ (`exp_mul_tsum_harmonicNum_one_eq`) and proves Theorem 1 (`ei_puiseux_representation`) directly via Bruda's argument for all $x \in \mathbb{R}^\times$:
     $$\mathrm{Ei}(x) = \gamma + \log|x| + \sum_{n=0}^\infty \frac{x^{n+1}}{(n+1)(n+1)!} \qquad (x \in \mathbb{R}^\times).$$
   - Proves all Section 1 identities: $\mathrm{Ei}(x) - \mathrm{Ei}(1) = \int_1^x \frac{e^t}{t}\,dt$ (`ei_sub_ei_one_eq_integral` for $x > 0$, `ei_sub_ei_one_eq_neg_cauchyPV` for $x < 0$), $\mathrm{Ei}(1)$ (`ei_one`), the Goodwin–Staton integral (`goodwinStaton_integral`), the Ramanujan–Soldner constant $\mu > 1$ (`existsUnique_ramanujanSoldner`, `ramanujanSoldner`), $\int_\mu^x \frac{dt}{\log t} = \mathrm{Ei}(\log x)$ (`integral_ramanujanSoldner_inv_log_eq_ei_log` for $x > 1$ and `hasCauchyPV_ramanujanSoldner_inv_log_of_lt_one` for $0 < x < 1$), and $\mathrm{li}(x) = \mathrm{Ei}(\log x)$ (`pvLogIntegral_eq_ei_log`).

## Module Map

| File | Summary |
|:--- |:--- |
| [`Papers/arxiv_2409_02949/Defs.lean`](Papers/arxiv_2409_02949/Defs.lean) | Symmetric Cauchy principal value on `EReal`, exponential integral `ei`, negative-argument reduction, bridge to `Real.cauchyExpIntegral`, and harmonic numbers `harmonicNum`. |
| [`Papers/arxiv_2409_02949/Series.lean`](Papers/arxiv_2409_02949/Series.lean) | Integral representation of $H_n$, binomial harmonic sum, Cauchy series convolution, $N$-step integration by parts, amended Lemma 1 for entire functions ($x > 0$ and Cauchy-PV $x < 0$), and `lem1_counterexample`. |
| [`Papers/arxiv_2409_02949/Puiseux.lean`](Papers/arxiv_2409_02949/Puiseux.lean) | Euler–Mascheroni integral identity, Lemma 2, dominated-convergence interchange, Theorem 1 (Puiseux representation of $\mathrm{Ei}(x)$ for all $x \ne 0$), Goodwin–Staton integral, Ramanujan–Soldner constant, and Section 1 identities. |
| `## Formalization Notes` | Mathematical notes on Lemma 1 convergence (`lem1_counterexample`), the $t = 0$ pole-crossing in Eq. (1) / Theorem 1, and Section 1 domains. |

## Paper-to-Lean Correspondence

| Paper Location (`arXiv:2409.02949v1`) | Mathematical Statement | Lean Declaration(s) |
|:--- |:--- |:--- |
| Section 1, Eq. (1) (`main.tex:120`) | $\mathrm{Ei}(x) - \mathrm{Ei}(1) = \int_1^x \frac{e^t}{t}\,dt$ ($x > 0$; Cauchy PV for $x < 0$) | `ei_sub_ei_one_eq_integral`, `ei_sub_ei_one_eq_neg_cauchyPV` |
| Section 1, Eq. (2) (`main.tex:124`) | $\mathrm{Ei}(1) = \gamma + \sum_{n \ge 1} \frac{1}{n(n!)}$ | `ei_one` |
| Section 1, Eq. (3) (`main.tex:130`) | Goodwin–Staton integral for $x > 0$ | `goodwinStaton_integral` |
| Section 1, Eqs. (4)–(5) (`main.tex:134, 138`) | Ramanujan–Soldner constant $\mu > 1$ and $\mathrm{li}(x) = \int_\mu^x \frac{dt}{\log t} = \mathrm{Ei}(\log x)$ | `existsUnique_ramanujanSoldner`, `ramanujanSoldner`, `ramanujanSoldner_gt_one`, `ei_log_ramanujanSoldner`, `ramanujanSoldner_unique`, `integral_ramanujanSoldner_inv_log_eq_ei_log`, `hasCauchyPV_ramanujanSoldner_inv_log_of_lt_one`, `pvLogIntegral_eq_ei_log` |
| Section 1, Definition 1 (`main.tex:144–150`) | Cauchy principal value $\dashint_a^b f(t)\,dt$ ($a, b \in \overline{\mathbb{R}}, c \in (a,b)$) | `cauchyPVUpper`, `cauchyPVLower`, `cauchyPVApprox`, `HasCauchyPV`, `cauchyPV` |
| Section 1, Definition 2 (`main.tex:154–159`) | Exponential integral $\mathrm{Ei}(x) = \dashint_{-\infty}^x \frac{e^t}{t}\,dt$ ($x \in \mathbb{R}^\times$) | `ei`, `ei_of_pos`, `hasCauchyPV_exp_div_of_pos`, `ei_eq_cauchyExpIntegral` |
| Section 1, Remark 1 (`main.tex:161–166`) | $\mathrm{Ei}(x) = \int_{-\infty}^x \frac{e^t}{t}\,dt$ for $x < 0$ | `ei_of_neg`, `ei_eq_neg_expIntegralE1_neg` |
| Section 1, Eq. (9) (`main.tex:169–171`) | Puiseux representation of $\mathrm{Ei}(x)$ for $x \in \mathbb{R}^\times$ | `ei_puiseux_representation` |
| Section 1, Eq. (10) (`main.tex:177–179`) | $\int_0^1 \frac{1 - e^{-t} - e^{-1/t}}{t}\,dt = \gamma$ | `integral_one_sub_exp_neg_sub_exp_neg_inv_div` |
| Section 2, Definition 3 (`main.tex:186–188`) | Harmonic numbers $H_n = \sum_{k=1}^n 1/k$ | `harmonicNum`, `harmonicNum_eq_sum_Icc` |
| Section 2, Lemma 1 (`main.tex:190–208`) | Repeated integration by parts for $\int_1^x f(t)\,dt$ (repaired for entire $f$ with $x > 0$, and as a Cauchy PV for entire $g$ with $x < 0$; see `## Formalization Notes`) | `integral_div_eq_sum_iteratedDeriv_add_remainder`, `integral_div_eq_tsum_iteratedDeriv_of_entire`, `integral_eq_tsum_iteratedDeriv_of_entire`, `cauchyPV_div_eq_tsum_iteratedDeriv_of_entire`, `lem1_counterexample` |
| Section 2, Lemma 2 (`main.tex:210–240`) | $\int_0^1 \frac{1 - e^{1-t}}{1-t}\,dt = \gamma - \mathrm{Ei}(1)$ | `eulerMascheroniConstant_eq_integral_add_ei_neg_one`, `integral_one_sub_exp_one_sub_div` |
| Section 2, Theorem 1 (`main.tex:242–283`) | $\mathrm{Ei}(x) = \gamma + \log|x| + \sum_{n \ge 1} \frac{x^n}{n(n!)}$ for all $x \in \mathbb{R}^\times$ | `harmonicNum_eq_integral`, `sum_choose_mul_harmonicNum`, `exp_mul_tsum_harmonicNum_eq`, `ei_sub_ei_one_eq_series`, `exp_mul_tsum_harmonicNum_one_eq`, `ei_puiseux_representation` |
