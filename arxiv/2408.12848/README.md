# Numerical Radius Inequalities via Orlicz Function (`arXiv:2408.12848v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, preliminary lemmas, propositions, theorems, remarks, and corollaries in *Numerical Radius Inequalities via Orlicz function* (`arXiv:2408.12848v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` Hilbert space bounded-operator carriers (`E →L[ℂ] E`).

## Formalization Notes

The following discrepancies and domain guards were identified while formalizing Pintu Bhunia and Raj Kumar Nayak, *Numerical Radius Inequalities via Orlicz function* (`arXiv:2408.12848v1`, `main.tex`). Both mathematical discrepancies include compiling Lean 4 counterexamples on genuine Hilbert space operators and real functions, together with the corrected statements proved in the formalization.

### 1. Convexity Parameter Range in Example 1.2(iii)

- **Source location**: Section 1, Example 1.2(iii) (`main.tex`, line 108, `arXiv:2408.12848v1`).
- **Source statement**: Lists $\phi(t) = t^p \log(1 + t)$ as an Orlicz function for all $p > 0$.
- **Note**: An Orlicz function is required by Definition 1.1 to be convex on $[0, \infty)$. Differentiating $\phi(t) = t^p \log(1 + t)$ twice for $t > 0$ gives
  $$\phi''(t) = p(p - 1) t^{p - 2} \log(1 + t) + \frac{2 p t^{p - 1}}{1 + t} - \frac{t^p}{(1 + t)^2}.$$
  More directly, for any $0 < p < 1$, convexity on $[0, \infty)$ with $\phi(0) = 0$ would imply $\log 2 = \phi(1) \le \phi(t) / t = t^{p - 1} \log(1 + t)$ for all $t \ge 1$, contradicting $t^{p - 1} \log(1 + t) \to 0$ as $t \to \infty$. Convexity holds for all $p \ge 1$.
- **Counterexample**: For every $p \in (0, 1)$, convexity on $[0, \infty)$ fails (`Papers.arxiv_2408_12848.errata_ex12_rpowMulLogOneAdd_not_convex_of_Ioo`), and explicitly for $p = 1/2$, midpoint convexity fails on $[0, \infty)$ at $t_1 = 0$ and $t_2 = 20$:
  $$\phi(10) = \sqrt{10} \log 11 > \frac{1}{2}\sqrt{20} \log 21 = \frac{\phi(0) + \phi(20)}{2}.$$
  This is proved in `Papers.arxiv_2408_12848.errata_ex12_rpowMulLogOneAdd_not_convex_half` (`Papers/arxiv_2408_12848/PowerNilpotentBounds.lean`).
- **Amended formalization**: `Papers.arxiv_2408_12848.OrliczFunction.rpowMulLogOneAdd` (`Papers/arxiv_2408_12848/OrliczPrelims.lean`) constructs the Orlicz function $\phi(t) = t^p \log(1 + t)$ under the sharp hypothesis $1 \le p$.

### 2. Typographical Stray `w` in Theorem 2.17

- **Source location**: Section 2, Theorem 2.17 (second displayed inequality in `main.tex`, line 381, `arXiv:2408.12848v1`).
- **Source statement**: Prints
  $$\phi(w^2(T)) \le \frac{\alpha}{2} \phi(w(T^2)) + w \left\| \frac{\alpha}{4} \phi(|T^*|^2) + \left(1 - \frac{3\alpha}{4}\right) \phi(|T|^2) \right\|$$
  with a stray symbol `w` immediately preceding the operator norm.
- **Note**: In the proof of Theorem 2.17 (lines 396–401 of `main.tex`), the second inequality is obtained from the first displayed inequality by replacing $T$ with $T^*$, which produces the norm term without a multiplicative factor $w(T)$ (since $w(T^*) = w(T)$ and $w((T^*)^2) = w(T^2)$). With an extra factor $w(T)$ multiplying the norm, the printed inequality fails whenever $0 < w(T) < 1$ and $\phi(t) = t$.
- **Counterexample**: On $\mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`) with $T = \frac{1}{2} I$, $\phi(t) = t$ (`OrliczFunction.id`), and $\alpha = 0$, we have $w(T) = \frac{1}{2}$, $\phi(w^2(T)) = \frac{1}{4}$, and $\||T|^2\| = \frac{1}{4}$, so the printed right-hand side evaluates to $\frac{1}{2} \cdot \frac{1}{4} = \frac{1}{8} < \frac{1}{4}$. This is proved in `Papers.arxiv_2408_12848.errata_th3_stray_w_counterexample` (`Papers/arxiv_2408_12848/PowerNilpotentBounds.lean`).
- **Amended formalization**: `Papers.arxiv_2408_12848.orlicz_numericalRadius_sq_le_convex_combination_second` (`Papers/arxiv_2408_12848/OperatorBounds.lean`) formalizes the intended inequality without the stray factor `w`:
  $$\phi(w^2(T)) \le \frac{\alpha}{2} \phi(w(T^2)) + \left\| \frac{\alpha}{4} \phi(|T^*|^2) + \left(1 - \frac{3\alpha}{4}\right) \phi(|T|^2) \right\|.$$

### 3. Standard Functional-Calculus Continuity and Positive-Integer Domain

- **Lemmas 2.2 and 2.5 (`main.tex`, lines 135 and 160)**: `norm_cfc_half_add_le`, `operator_jensen_interval`, and `operator_jensen_nonneg` (`Papers/arxiv_2408_12848/OrliczPrelims.lean`) include the standard `ContinuousOn` hypothesis required to evaluate Mathlib's continuous functional calculus `cfc`, which is automatically satisfied by all Orlicz and power functions used in the paper.
- **Theorem 2.28 (`main.tex`, lines 565–571)**: `orlicz_numericalRadius_pow_le` (`Papers/arxiv_2408_12848/PowerNilpotentBounds.lean`) is stated for all positive integers `1 ≤ n` (matching the source convention $\mathbb{N} = \{1, 2, \dots\}$; at $n = 0$ on the zero space $\{0\}$, $\phi(w^0(T)) = \phi(1) > 0 = \phi(w(I))$ would fail).

## Source & Attribution

- **Title**: *Numerical Radius Inequalities via Orlicz function*
- **Author(s)**: Pintu Bhunia, Raj Kumar Nayak
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2408.12848 (`arXiv:2408.12848v1`); arXiv math.FA (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All declarations live inside `namespace Papers.arxiv_2408_12848` and are proved under standard Lean axioms without external axioms or conjectures:

- **Orlicz function foundations (Section 1)**: Defines `OrliczFunction` ($\phi : [0, \infty) \to [0, \infty)$ continuous, convex, increasing, $\phi(0) = 0$, $\phi(t) > 0$ for $t > 0$, $\lim_{t \to \infty} \phi(t) = \infty$), constructs its continuous strictly increasing inverse $\phi^{-1}$ (`OrliczFunction.inv`), defines sub-multiplicativity (`OrliczFunction.IsSubmultiplicative`), and constructs the concrete Orlicz functions $\phi(t) = t^p$ ($p \ge 1$), $\phi(t) = t$, $\phi(t) = e^t - 1$, $\phi(t) = e^{t^2} - 1$, and $\phi(t) = t^p \log(1 + t)$ ($p \ge 1$; see `## Formalization Notes` regarding $0 < p < 1$).
- **Preliminary operator inequalities (Section 2, Lemmas 2.1–2.6)**: Proves unit-vector McCarthy inequality, convexity norm bounds for positive operators, Kato's generalized mixed Schwarz inequality, unit-vector Buzano inequality, operator Jensen inequality for continuous convex functions, and a refined Cauchy–Schwarz inequality.
- **Orlicz–Buzano, Kittaneh, and product bounds (Section 2, Propositions 2.7–2.8, Theorem 2.9, Corollaries 2.10–2.13)**: Proves the Orlicz–Buzano inequality and its logarithmic-exponential refinements, Kittaneh's bound $w(T) \le \frac{1}{2}(\|T\| + \|T^2\|^{1/2})$ together with its Orlicz and exponential extensions, Dragomir's product inequality, and general Orlicz/power numerical radius bounds for operator products $T^* S$.
- **General operator numerical radius bounds (Section 2, Theorems 2.14–2.26)**: Proves mixed-modulus Orlicz bounds, Bhunia–Paul convex-combination Orlicz bounds (with the typographical correction documented in `## Formalization Notes`), Cartesian-type decomposition bounds, and minimum-of-moduli bounds with their power and exponential specializations.
- **Multi-vector Buzano, power, and nilpotent bounds (Section 2, Lemma 2.27, Theorem 2.28, Corollaries 2.29–2.30)**: Proves the $n$-vector Buzano extension, the Orlicz bound on $\phi(w^n(T))$ via $n$-step induction, logarithmic-exponential power and nilpotent numerical radius bounds, and a strict-improvement witness for the $2 \times 2$ Jordan shift (`exists_nilpotent_strict_bound_finTwo`).

## Section-to-Module Mapping

| Paper Section / Results | Lean Module | Key Declarations (`Papers.arxiv_2408_12848.*`) |
|:--- |:--- |:--- |
| Section 1: Definition 1.1, Example 1.2 | `Papers/arxiv_2408_12848/OrliczPrelims.lean` | `OrliczFunction`, `OrliczFunction.inv`, `OrliczFunction.IsSubmultiplicative`, `OrliczFunction.rpow`, `OrliczFunction.expSubOne`, `OrliczFunction.expSqSubOne`, `OrliczFunction.rpowMulLogOneAdd` |
| Section 2: Lemmas 2.1–2.6 | `Papers/arxiv_2408_12848/OrliczPrelims.lean` | `mccarthy_unit_vector`, `norm_cfc_half_add_le`, `norm_rpow_half_add_le`, `kato_mixed_schwarz`, `buzano_unit_vector`, `operator_jensen_interval`, `operator_jensen_nonneg`, `refined_cauchy_schwarz` |
| Section 2: Propositions 2.7–2.8, Eq. (1.1), Theorem 2.9, Corollaries 2.10–2.13 | `Papers/arxiv_2408_12848/ProductBounds.lean` | `orlicz_buzano`, `exp_buzano`, `exp_sq_buzano`, `kittaneh_numericalRadius_le_half_opNorm_add_sqrt_sq`, `orlicz_numericalRadius_le_half_opNorm_add_sqrt_sq`, `exp_numericalRadius_le`, `dragomir_product_numericalRadius_le`, `orlicz_numericalRadius_adjoint_comp_sq_le`, `rpow_numericalRadius_adjoint_comp_sq_le`, `numericalRadius_adjoint_comp_sq_le_third`, `numericalRadius_adjoint_comp_sq_le_param`, `rpow_numericalRadius_adjoint_comp_sq_le_param` |
| Section 2: Theorems 2.14, 2.17, 2.18, 2.20, 2.22, 2.24; Remark 2.23; Corollaries 2.15–2.16, 2.19, 2.21, 2.25–2.26 | `Papers/arxiv_2408_12848/OperatorBounds.lean` | `orlicz_numericalRadius_sq_le_general_mixed`, `numericalRadius_sq_le_general_mixed`, `numericalRadius_sq_le_third_modulus`, `orlicz_numericalRadius_sq_le_convex_combination_first`, `orlicz_numericalRadius_sq_le_convex_combination_second`, `orlicz_numericalRadius_sq_le_mixed_convex_first`, `orlicz_numericalRadius_sq_le_mixed_convex_second`, `orlicz_numericalRadius_sq_le_half_opNorm_sq_add`, `orlicz_numericalRadius_sq_le_modulus_add_I_mul`, `orlicz_numericalRadius_le_half_opNorm_modulus_add`, `orlicz_numericalRadius_sq_le_min_half`, `rpow_numericalRadius_sq_le_min_half`, `orlicz_numericalRadius_sq_le_min_half_outside`, `exp_numericalRadius_sq_le_sq`, `exp_numericalRadius_sq_le_modulus_prod`, `exp_numericalRadius_pow_four_le` |
| Section 2: Lemma 2.27, Theorem 2.28, Corollaries 2.29–2.30, Witnesses & Formalization notes | `Papers/arxiv_2408_12848/PowerNilpotentBounds.lean` | `extended_buzano`, `orlicz_numericalRadius_pow_le`, `exp_numericalRadius_le_rpow_log`, `exp_numericalRadius_le_sqrt_log`, `nilpotent_numericalRadius_le`, `exists_nilpotent_strict_bound_finTwo`, `errata_th3_stray_w_counterexample`, `errata_ex12_rpowMulLogOneAdd_not_convex_half`, `errata_ex12_rpowMulLogOneAdd_not_convex_of_Ioo` |

## Building

```bash
lake build
```
