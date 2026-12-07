# Reformulating $\varepsilon$-$\delta$ Limits in a Pedagogically Cleaner Way

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2403.09641v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor statement and calculation discrepancies encountered while formalizing
Joel Q. L. Chang, *Reformulating $\epsilon$-$\delta$ Limits in a Pedagogically Cleaner Way*,
`arXiv:2403.09641v1` (`outline.tex` / `outline_raw.tex`). Each item cites the exact location in
`arXiv:2403.09641v1`, explains the mathematical point neutrally, references a compiling
counterexample on the paper's intended carriers, and points to the amended theorem proved in
`Papers/arxiv_2403_09641/`.

---

### 1. Exponent in Solution (i) to Example 1 (`eg: polynomial`, `outline_raw.tex:79–85`, `arXiv:2403.09641v1`)

- **Source statement**: In proving $\lim_{t \to 0} (t^2 + 5t) = 0$ for
  $\lim_{x \to 1} (x^2 + 3x) = 4$, Solution (i) sets
  $\delta = \min\{(\varepsilon/2)^{1/2}, (\varepsilon/10)^{1/2}\}$ and concludes
  $\delta^2 + 5\delta \le \frac{\varepsilon}{2} + \frac{\varepsilon}{2} = \varepsilon$.
- **Note**: In the general Appendix root formula
  $\delta = \min\{(\varepsilon / (n |b_j|))^{1/j} : b_j \neq 0\}$ (`outline_raw.tex:526`), the
  linear $j = 1$ term ($b_1 = 5$, $n = 2$) carries exponent $1/1 = 1$, giving $\varepsilon/10$
  rather than $(\varepsilon/10)^{1/2}$. When $0 < \varepsilon < 1/10$,
  $(\varepsilon/10)^{1/2} > \varepsilon/10$; for instance, at $\varepsilon = 1/10$ and $t = 1/20$,
  one has $0 < |t| < \min\{(\varepsilon/2)^{1/2}, (\varepsilon/10)^{1/2}\} = 1/10$, whereas
  $|(1 + t)^2 + 3(1 + t) - 4| = t^2 + 5t = \frac{101}{400} > \frac{1}{10} = \varepsilon$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2403_09641.not_example_quad_paper_delta_one`
    (`Papers/arxiv_2403_09641/PolynomialsAndRationals.lean`).
  - Amended bound (with $\delta = \min\{(\varepsilon/2)^{1/2}, \varepsilon/10\}$) and limit:
    `Papers.arxiv_2403_09641.example_quad_repaired_delta_one_bound`,
    `Papers.arxiv_2403_09641.example_quad_delta_two_bound`, and
    `Papers.arxiv_2403_09641.hasEpsDeltaLimit_example_quad`.

---

### 2. Non-Constancy in the Appendix Polynomial $\delta$-Formulas (`thm: polynomial_cty`, `outline_raw.tex:522–534`, `arXiv:2403.09641v1`)

- **Source statement**: In the Appendix proof of `thm: polynomial_cty`, for a nonzero polynomial
  $p(x) = \sum_{k=0}^n a_k x^k$, the proof writes $p(c + t) - p(c) = \sum_{j=1}^n b_j t^j$ and
  states on line 531 that $\sum_{j=1}^n |b_j|$ "is positive since $p(x)$ is a nonzero polynomial",
  using $\square = \min\{1, \varepsilon / \sum_{j=1}^n |b_j|\}$ (and in (i),
  $\square = \min\{(\varepsilon / (n |b_j|))^{1/j} : b_j \neq 0\}$).
- **Note**: A nonzero constant polynomial $p(x) = a_0 \neq 0$ has degree $n = 0$, so the sum
  $\sum_{j=1}^0 |b_j|$ is empty and equals $0$ (and $\{j \in \{1, \dots, n\} : b_j \neq 0\}$ is
  empty). Positivity of $\sum_{j=1}^n |b_j|$ holds precisely when $p$ is non-constant
  ($\deg p \ge 1$), in which case $b_n = a_n \neq 0$. Meanwhile, $\lim_{x \to c} p(x) = p(c)$
  itself holds trivially for constant polynomials (including $p = 0$) as well.
- **Counterexample and formalization**:
  - Counterexample for nonzero constant polynomials:
    `Papers.arxiv_2403_09641.exists_nonzero_poly_sum_abs_polyShiftCoeff_eq_zero`
    (`Papers/arxiv_2403_09641/PolynomialsAndRationals.lean`).
  - Repaired positivity and explicit $\delta$-bounds under `0 < p.natDegree`, plus unconditional
    continuity for all $p \in \mathbb{R}[X]$:
    `Papers.arxiv_2403_09641.sum_abs_polyShiftCoeff_pos_of_natDegree_pos`,
    `Papers.arxiv_2403_09641.abs_polynomial_eval_add_sub_lt_of_lt_polyDeltaLinear`,
    `Papers.arxiv_2403_09641.abs_polynomial_eval_add_sub_lt_of_lt_polyDeltaRoot`, and
    `Papers.arxiv_2403_09641.hasEpsDeltaLimit_polynomial_eval`.

---

### 3. Reciprocal Step in Example 2 (`eg: rational_limit`, `outline_raw.tex:108, 121–129`, `arXiv:2403.09641v1`)

- **Source statement**: In proving $\lim_{x \to 2} \frac{x + 1}{(x - 1)(x^2 + 1)} = \frac{3}{5}$,
  line 108 contains a display typo $-\frac{2}{5}$ for $-\frac{3}{5}$ (subsequently written as
  $-\frac{3}{5}$ on lines 111, 116, and 126), and line 121 deduces from $|1 + t| > \frac{1}{2}$ on
  $0 < |t| < \delta \le \frac{1}{2}$ that $\frac{1}{|1 + t|} < \frac{1}{2}$.
- **Note**: Taking reciprocals in $|1 + t| > \frac{1}{2}$ reverses the inequality to
  $\frac{1}{|1 + t|} < 2$; in fact, for every $t$ with $|t| < \frac{1}{2}$, $|1 + t| < \frac{3}{2}$
  implies $\frac{1}{|1 + t|} > \frac{2}{3} > \frac{1}{2}$. With the loose factor bounds
  $\frac{1}{|1 + t|} < 2$, $\frac{1}{(2 + t)^2 + 1} \le 1$, and $22 + 15|t| + 3|t|^2 < 40$, the
  product bound on line 128 yields $\delta = \min\{1/2, \varepsilon/16\}$; at the same time, using
  $(2 + t)^2 + 1 > \frac{13}{4}$ on $|t| < \frac{1}{2}$ confirms that the threshold
  $\delta = \min\{1/2, \varepsilon/4\}$ stated on line 119 still satisfies the $\varepsilon$-bound.
- **Counterexample and formalization**:
  - Disproof of the intermediate inequality $\frac{1}{|1 + t|} < \frac{1}{2}$ on $|t| < 1/2$:
    `Papers.arxiv_2403_09641.inv_abs_one_add_gt_two_thirds` and
    `Papers.arxiv_2403_09641.not_inv_abs_one_add_lt_half`
    (`Papers/arxiv_2403_09641/PolynomialsAndRationals.lean`).
  - Repaired reciprocal step and both valid $\delta$-bounds:
    `Papers.arxiv_2403_09641.inv_abs_one_add_lt_two`,
    `Papers.arxiv_2403_09641.example_rational_factor_delta_bound`,
    `Papers.arxiv_2403_09641.example_rational_paper_delta_bound`, and
    `Papers.arxiv_2403_09641.hasEpsDeltaLimit_exampleRational`.

---

### 4. Numerator Coefficient in Example 3 (`eg: limits_at_infinity`, `outline_raw.tex:398–413`, `arXiv:2403.09641v1`)

- **Source statement**: In proving $\lim_{x \to \infty} \frac{2x + 1}{3x - 4} = \frac{2}{3}$ via
  $x = 1/t$, lines 398–400 simplify $\frac{2(1/t) + 1}{3(1/t) - 4} - \frac{2}{3}$ to
  $\frac{7t}{3(3 - 4t)}$ and line 406 chooses $\delta = \min\{3/8, 9\varepsilon/14\}$.
- **Note**: Combining numerators in
  $\frac{2 + t}{3 - 4t} - \frac{2}{3} = \frac{3(2 + t) - 2(3 - 4t)}{3(3 - 4t)}$ gives
  $3t - (-8t) = 11t$ rather than $7t$, so
  $\frac{2(1/t) + 1}{3(1/t) - 4} - \frac{2}{3} = \frac{11t}{3(3 - 4t)}$. For $\varepsilon = 1/2$
  and $t = 8/25$, one has $0 < t < \min\{3/8, 9\varepsilon/14\} = 9/28$, yet
  $\left|\frac{2(1/t) + 1}{3(1/t) - 4} - \frac{2}{3}\right| = \frac{88}{129} > \frac{1}{2}$.
  Replacing $9\varepsilon/14$ by $9\varepsilon/22$ restores the exact bound and establishes the
  limit $\frac{2}{3}$.
- **Counterexample and formalization**:
  - Counterexample to the unadjusted threshold:
    `Papers.arxiv_2403_09641.not_exampleAtTopFun_inv_bound_unadjusted`
    (`Papers/arxiv_2403_09641/InfinityAndSpaces.lean`).
  - Repaired algebraic identity, $\delta$-bound, and limit at $+\infty$:
    `Papers.arxiv_2403_09641.exampleAtTopFun_inv_sub`,
    `Papers.arxiv_2403_09641.abs_exampleAtTopFun_inv_sub`,
    `Papers.arxiv_2403_09641.exampleAtTopFun_inv_bound`, and
    `Papers.arxiv_2403_09641.hasLimitAtTop_exampleAtTopFun`.

---

### 5. Continuous Linearity in the Fréchet Derivative Definition (Section 7, `outline_raw.tex:431–434`, `arXiv:2403.09641v1`)

- **Source statement**: For a map $f : V \to W$ between real normed spaces and $v$ in an open set
  $U \subset V$, the Fréchet derivative at $v$ is defined as "the unique map $f'(v) : V \to W$ such
  that $\lim_{\|u\|_V \to 0} \frac{\|f(v + u) - f(v) - (f'(v))(u)\|_W}{\|u\|_V} = 0$."
- **Note**: Without restricting $f'(v)$ to continuous linear maps $V \to_{L[\mathbb{R}]} W$
  (or linear maps in finite dimensions), any higher-order perturbation $L(u) = f'(v)(u) + o(\|u\|)$
  satisfies the same quotient limit. On $V = W = \mathbb{R}$ with $U = \mathbb{R}$, $f = 0$, and
  $v = 0$, both $L_1(u) = 0$ and $L_2(u) = u^2$ satisfy the quotient limit while $L_1 \neq L_2$.
  Restricting $f'(v)$ to `V →L[ℝ] W` recovers `HasFDerivAt` and uniqueness.
- **Counterexample and formalization**:
  - Counterexample over arbitrary maps $V \to W$:
    `Papers.arxiv_2403_09641.exists_ne_maps_hasFrechetQuotientLimit`
    (`Papers/arxiv_2403_09641/InfinityAndSpaces.lean`).
  - Repaired equivalence with `HasFDerivAt` / `HasFDerivWithinAt` and uniqueness on `V →L[ℝ] W`:
    `Papers.arxiv_2403_09641.hasFDerivAt_iff_hasFrechetQuotientLimit`,
    `Papers.arxiv_2403_09641.hasFDerivWithinAt_iff_hasFrechetQuotientLimit_of_isOpen`, and
    `Papers.arxiv_2403_09641.hasFrechetQuotientLimit_unique_continuousLinearMap`.

---

### 6. Separation ($T_0$ / $T_1$) and Punctured Neighborhoods in Topological Vector Spaces (Section 7, `outline_raw.tex:441–465`, `arXiv:2403.09641v1`)

- **Source statement**: Line 441 states that "topological vector spaces are completely regular, they
  are Hausdorff, and limits therein are unique", and lines 443–453 define $\lim_{t \to 0} f(t) = 0$
  via $\forall V \in \mathcal{N}(0_Y),\ \exists U \in \mathcal{N}(0_X) : f(U) \subseteq V$ and prove
  equivalence with $\forall V \in \mathcal{N}(L),\ \exists U \in \mathcal{N}(c) : f(U) \subseteq V$.
- **Note**: Under the definition on lines 436–439 (a vector space equipped with a topology
  making addition and scalar multiplication continuous, without a separation axiom), a topological
  vector space is regular (`RegularSpace`) and uniformizable, hence completely regular, but is
  Hausdorff (`T2Space`) only when $T_0$ (equivalently $T_1$): $\mathbb{R}$ equipped with the
  indiscrete topology $\top$ is a topological vector space over $\mathbb{R}$ that is not Hausdorff
  and in which a constant map converges to every $L \in \mathbb{R}$. Under `[T0Space Y]`, a
  topological vector space is $T_3$ and Hausdorff, so limits along non-trivial filters are unique.
  In addition, the unpunctured neighborhood condition $f(U) \subseteq V$ characterizes filter
  convergence along $\mathcal{N}(c)$ (requiring $f(c) = L$ when $Y$ is $T_1$), whereas classical
  punctured limits correspond to $f(U \setminus \{c\}) \subseteq V$; both the unpunctured
  equivalence proved in lines 450–465 and its punctured counterpart are formalized.
- **Counterexample and formalization**:
  - Indiscrete TVS counterexample to Hausdorffness and limit uniqueness:
    `Papers.arxiv_2403_09641.exists_tvs_not_t2Space_and_nonunique_limit`
    (`Papers/arxiv_2403_09641/InfinityAndSpaces.lean`).
  - Hausdorffness and limit uniqueness under $T_0$, plus both unpunctured and punctured origin-shift
    equivalences:
    `Papers.arxiv_2403_09641.regularSpace_of_tvs`,
    `Papers.arxiv_2403_09641.t3Space_of_tvs_t0Space`,
    `Papers.arxiv_2403_09641.t2Space_of_tvs_t0Space`,
    `Papers.arxiv_2403_09641.HasShiftedNhdsLimit.unique`,
    `Papers.arxiv_2403_09641.hasShiftedNhdsLimit_iff_nhds`, and
    `Papers.arxiv_2403_09641.hasPuncturedShiftedNhdsLimit_iff_nhds`.

## Source & Attribution

- **Title**: *Reformulating $\epsilon$-$\delta$ Limits in a Pedagogically Cleaner Way*
- **Author(s)**: Joel Q. L. Chang
- **Copyright**: Copyright © 2023 Joel Q. L. Chang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.09641 (`arXiv:2403.09641v1`); arXiv math.HO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, theorems, corollaries, lemmas, and worked pedagogical
examples in the compiled source (`outline.tex` / `outline_raw.tex`) of `arXiv:2403.09641v1` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems
or conditional conjecture hypotheses. All paper-specific declarations are placed inside
`namespace Papers.arxiv_2403_09641` and modeled on Mathlib carriers (`Set ℝ`, `Filter.Tendsto`,
`Polynomial ℝ`, `Real.sin`, `NormedSpace ℝ V`, `V →L[ℝ] W`, and topological modules over
topological fields).

Minor calculation and statement discrepancies in `arXiv:2403.09641v1`—together with compiling
counterexamples on the intended carriers and amended theorems—are recorded in
`## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2403.09641v1`) | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| Section 1: Introduction (`def: vanilla_epsilon_delta`) | `Papers/arxiv_2403_09641/Reformulation.lean` | Classical punctured-neighborhood $\varepsilon$-$\delta$ limit `HasEpsDeltaLimit` on subsets $A \subseteq \mathbb{R}$ and equivalence with `Filter.Tendsto` along `Filter.comap Subtype.val (𝓝[≠] c)` (`hasEpsDeltaLimit_iff_tendsto`, `hasEpsDeltaLimit_univ_iff_tendsto`). |
| Section 2: The Reformulation (`def: zero_limit`, `thm: novel_epsilon_delta`) | `Papers/arxiv_2403_09641/Reformulation.lean` | Centered-at-zero "fizzle function" predicate `IsFizzle`, absolute-value equivalence `isFizzle_iff_abs`, translated domain `shiftedDom`, shifted error `shiftedError`, and affine-shift equivalences `hasEpsDeltaLimit_iff_shifted_zero` and `hasEpsDeltaLimit_iff_isFizzle`. |
| Section 3: Common Pedagogical Examples (`thm: polynomial_cty`, `eg: polynomial`, `thm: rational_functions`, `eg: rational_limit`) | `Papers/arxiv_2403_09641/PolynomialsAndRationals.lean` | Continuity of arbitrary real polynomials (`hasEpsDeltaLimit_polynomial_eval`) and rational functions with $q(c) \neq 0$ (`hasEpsDeltaLimit_rational_divOn`, `hasEpsDeltaLimit_rational_eval`), plus worked quadratic and rational examples with explicit $\delta$-bounds. |
| Section 4: Implementing the Limit Theorems (`thm: baby_example` – `thm: squeeze_theorem`) | `Papers/arxiv_2403_09641/Reformulation.lean` | Centered-at-zero $\varepsilon$-$\delta$ proofs for the identity (`isFizzle_id`), sum (`IsFizzle.add`), scalar multiple (`IsFizzle.const_smul`), product (`IsFizzle.mul`), sine at $0$ (`isFizzle_sin`), reciprocal with limit $1$ (`hasEpsDeltaLimit_recip_zero_one`, `hasEpsDeltaLimit_inv_zero_one`), and squeeze theorem (`IsFizzle.squeeze`). |
| Section 5: Generalising the Limit Theorems (`cor: baby_example` – `cor: limit_of_quotient`) | `Papers/arxiv_2403_09641/Reformulation.lean`, `Papers/arxiv_2403_09641/PolynomialsAndRationals.lean` | Algebraic derivation of general limit laws at $c \in \mathbb{R}$ (`HasEpsDeltaLimit.add`, `const_smul`, `sub`, `mul`, `squeeze`, `divOn`, `div`), polynomial continuity corollary, and continuity of $\sin$ (`sin_add_sub_sin`, `hasEpsDeltaLimit_sin`). |
| Section 6: Reformulating Infinity-Related Limits (`def: limits_at_infinity`, `thm: equiv_limits_at_infinity`, `eg: limits_at_infinity`) | `Papers/arxiv_2403_09641/InfinityAndSpaces.lean` | Classical limit at $+\infty$ (`HasLimitAtTop`), right-hand zero limit (`HasRightZeroLimit`), reciprocal equivalence $x = 1/t$ (`hasLimitAtTop_iff_hasRightZeroLimit`), algebraic limit laws at $+\infty$, and worked rational limit $\lim_{x \to \infty} \frac{2x+1}{3x-4} = \frac{2}{3}$. |
| Section 7: Further Applications | `Papers/arxiv_2403_09641/InfinityAndSpaces.lean` | Centered-at-zero one-dimensional derivative equivalence (`hasDerivAt_iff_isFizzle_quotient`), normed-space Fréchet quotient limit (`HasFrechetQuotientLimit`, `hasFDerivAt_iff_hasFrechetQuotientLimit`, uniqueness on $V \to_{L[\mathbb{R}]} W$, multivariable $\mathbb{R}^2$ example), and topological vector space origin-shift neighborhood limits (`HasOriginNhdsLimit`, `HasShiftedNhdsLimit`, `hasShiftedNhdsLimit_iff_nhds`, `HasPuncturedShiftedNhdsLimit`). |
| Section 8: Appendix (`sec: appendix`, `thm: continuity_positivity`) | `Papers/arxiv_2403_09641/Reformulation.lean`, `Papers/arxiv_2403_09641/PolynomialsAndRationals.lean` | Scalar-multiple zero-limit proof, binomial expansion $p(c+t) - p(c) = \sum_{j=1}^n b_j t^j$ (`polynomial_eval_add_sub_eq_sum_polyShiftCoeff`), both explicit polynomial $\delta$-constructions (`polyDeltaRoot`, `polyDeltaLinear`), punctured-neighborhood polynomial lower bound (`exists_pos_lower_bound_polynomial_eval_add`), and direct algebraic rational limit bound (`abs_rational_eval_add_sub_le`). |
| Umbrella Re-export | `Papers/arxiv_2403_09641.lean` | Re-exports `Reformulation`, `PolynomialsAndRationals`, and `InfinityAndSpaces`. |
