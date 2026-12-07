# On the discrete analogues of Appell function $F_4$ (`arXiv:2402.18931v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the compiled theorems and identities from Ravi Dwivedi and Vivek Sahai,
*On the discrete analogues of Appell function $F_4$* (`arXiv:2402.18931v2`).

## Formalization Notes

All entries below refer exclusively to compiled material in `main.tex`
(`arXiv:2402.18931v2`). Uncompiled `%`-commented draft lines in `main.tex` are excluded.

### Statement Discrepancies with Compiling Counterexamples

#### 1. Absolute Convergence on Horn's Domain for Non-Terminating Discrete Parameters
- **Source location:** `arXiv:2402.18931v2`, Section 2 (`lines 186–205`) and Section 6 (`line 632`).
- **Discrepancy:** The preprint states that $\mathcal{F}_4^{(1)}$ and $\mathcal{F}_4^{(2)}$ converge
  absolutely on $\sqrt{\lvert x\rvert} + \sqrt{\lvert y\rvert} < 1$ for all $k, k_1, k_2 \in \mathbb{N}$
  and $t, t_1, t_2 \in \mathbb{C}$. When $k_1 \ge 1$ and $t_1 \notin \mathbb{N}$ (or $k \ge 1$ and
  $t \notin \mathbb{N}$) with $a, b \notin -\mathbb{N}$, the numerator factor $(-t_1)_{mk_1}$ (resp.
  $(-t)_{(m+n)k}$) grows factorially rather than decaying exponentially, so the series diverges at
  nonzero points inside Horn's domain.
- **Counterexamples (`Defs.lean`):**
  - `Papers.arxiv_2402_18931.tenth_zero_mem_hornDomain` verifies $(1 / 10, 0)$ lies strictly inside
    $\sqrt{\lvert x\rvert} + \sqrt{\lvert y\rvert} < 1$.
  - `Papers.arxiv_2402_18931.not_tendsto_zero_discreteAppellF4₁_term_at_half` and
    `Papers.arxiv_2402_18931.not_summable_discreteAppellF4₁_at_half` show divergence of $\mathcal{F}_4^{(1)}$
    at $(a, b, c_1, c_2, t_1, t_2, k_1, k_2, x, y) = (1, 1, 1, 1, 1/2, 0, 1, 0, 1/10, 0)$.
  - `Papers.arxiv_2402_18931.not_summable_discreteAppellF4₂_at_half` shows divergence of $\mathcal{F}_4^{(2)}$
    at $(a, b, c_1, c_2, t, k, x, y) = (1, 1, 1, 1, 1/2, 1, 1/10, 0)$.
- **Amended statements (`Defs.lean`):** `Papers.arxiv_2402_18931.summable_discreteAppellF4₁_zero_zero` and
  `Papers.arxiv_2402_18931.summable_discreteAppellF4₂_zero` establish Horn-domain absolute convergence for
  $(k_1, k_2) = (0, 0)$ and $k = 0$; `Papers.arxiv_2402_18931.summable_discreteAppellF4₁_of_terminating` and
  `Papers.arxiv_2402_18931.summable_discreteAppellF4₂_of_terminating` establish global summability on
  $\mathbb{C}^2$ in all terminating polynomial regimes.

#### 2. Euler–Gamma Integral Representations for $\mathcal{F}_4^{(1)}$
- **Source location:** `arXiv:2402.18931v2`, Section 2 (`lines 309–321`, Eqs. `(2.18)` and `(2.20)`).
- **Discrepancy:** The preprint states the integral formulas for arbitrary complex $a, b, t_1, t_2$
  and writes distinct step parameters $k_1, k_2$ on the left-hand side alongside a common $k$ on the
  right-hand side. For non-terminating parameters such as $t_1 = 1/2$, the Kampé de Fériet series in
  the integrand diverges as soon as $u$ is sufficiently large (e.g. $u = 20$ even at $(x, y) = (1/10, 0)$
  inside Horn's domain), and convergence of the Gamma moment integrals requires $\operatorname{Re}(a) > 0$
  (resp. $\operatorname{Re}(b) > 0$) and $k_1 = k_2 = k \neq 0$.
- **Counterexample (`DifferenceEquations.lean`):**
  `Papers.arxiv_2402_18931.not_summable_integral_kernel_at_half` proves the integrand series diverges at
  $(a, b, c_1, c_2, t_1, t_2, k, x, y, u) = (1, 1, 1, 1, 1/2, 0, 1, 1/10, 0, 20)$.
- **Amended statements (`DifferenceEquations.lean`):**
  `Papers.arxiv_2402_18931.integrableOn_discreteAppellF4₁_kernel_fst`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_eq_integral_fst`,
  `Papers.arxiv_2402_18931.integrableOn_discreteAppellF4₁_kernel_snd`, and
  `Papers.arxiv_2402_18931.discreteAppellF4₁_eq_integral_snd` prove integrability and the exact integral
  identities under $k_1 = k_2 = k \neq 0$, $\operatorname{Re}(a) > 0$ (resp. $\operatorname{Re}(b) > 0$),
  and terminating parameters ($t_1, t_2 \in \mathbb{N}$ or $b \in -\mathbb{N}$, resp. $a \in -\mathbb{N}$).

#### 3. Higher-Order Differential Formulas: $(\theta)^r$ and $(\phi)^r$ versus $x^r \partial_x^r$ and $y^r \partial_y^r$
- **Source location:** `arXiv:2402.18931v2`, Section 3 (`lines 340–343`) and Section 6.1
  (`lines 700–703`, `lines 715–718`).
- **Discrepancy:** The preprint states the $r$-th order differential identities using the iterated
  Euler operators $(\theta)^r = (x \frac{\partial}{\partial x})^r$ and
  $(\phi)^r = (y \frac{\partial}{\partial y})^r$. These agree with $x^r \frac{\partial^r}{\partial x^r}$
  and $y^r \frac{\partial^r}{\partial y^r}$ for $r = 1$, but differ for $r \ge 2$: for a linear term in
  $x$, $(x \frac{\partial}{\partial x})^2 (x) = x$, whereas the right-hand side vanishes when $t_1 = 1, k_1 = 1$
  (or $t = 1, k = 1$).
- **Counterexamples (`DifferentialFormulas.lean`):**
  - `Papers.arxiv_2402_18931.quarter_zero_mem_hornDomain` witnesses $(1/4, 0)$ lies inside Horn's domain.
  - `Papers.arxiv_2402_18931.not_iterEuler_sq_discreteAppellF4₁_eq_at_quarter` and
    `Papers.arxiv_2402_18931.not_iterEuler_sq_discreteAppellF4₁_eq` refute the $r = 2$ $(\theta)^2$ identity at
    $(a, b, c_1, c_2, t_1, t_2, k_1, k_2, x, y) = (1, 1, 1, 1, 1, 1, 1, 1, 1/4, 0)$ (and at $x = 1$).
  - `Papers.arxiv_2402_18931.not_iterEuler_sq_discreteAppellF4₂_eq_at_quarter` and
    `Papers.arxiv_2402_18931.not_iterEuler_sq_discreteAppellF4₂_eq` refute the corresponding $r = 2$ $(\theta)^2$
    identity for $\mathcal{F}_4^{(2)}$ at $(1, 1, 1, 1, 1, 1, 1/4, 0)$ (and at $x = 1$).
- **Amended statements (`DifferentialFormulas.lean`):**
  `Papers.arxiv_2402_18931.discreteAppellF4₁Series_X_pow_mul_pderiv_iter_{fst,snd}`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_pow_mul_iteratedDeriv_{fst,snd}`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂Series_X_pow_mul_pderiv_iter_{fst,snd}`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_pow_mul_iteratedDeriv_{fst,snd}`, and the `k = 1`
  specializations `discreteAppellF4₂_one_pow_mul_iteratedDeriv_{fst,snd}` prove the all-$r$
  formulas with $x^r \frac{\partial^r}{\partial x^r}$ and $y^r \frac{\partial^r}{\partial y^r}$, while
  `discreteAppellF4₁_mul_deriv_{fst,snd}` and `discreteAppellF4₂_mul_deriv_{fst,snd}` preserve the
  $r = 1$ Euler identities.

#### 4. Argument Signs in the $k = 1$ Reduction of $\mathcal{F}_4^{(2)}$
- **Source location:** `arXiv:2402.18931v2`, Section 6 (`lines 644–650`).
- **Discrepancy:** The preprint writes $F^{3:0,0}_{0:1,1}(\dots; x, y)$ without negating $(x, y)$,
  omitting the factor $(-1)^{m+n}$ from the definition of $\mathcal{F}_4^{(2)}$ at $k = 1$.
- **Counterexample (`Defs.lean`):**
  `Papers.arxiv_2402_18931.discreteAppellF4₂_one_ne_kampeDeFeriet_at_quarter` proves the unnegated equality
  fails at $(a, b, c_1, c_2, t, x, y) = (1, 1, 1, 1, 1, 1/4, 0)$ inside Horn's domain ($5/4 \neq 3/4$).
- **Amended statement (`Defs.lean`):** `Papers.arxiv_2402_18931.discreteAppellF4₂_one_eq_kampeDeFeriet`
  establishes the identity with negated arguments `(-x)` and `(-y)`.

#### 5. Prefactor Exponent $(-1)^{k_1}$ in the $b - s$ Recursion for $\mathcal{F}_4^{(1)}$
- **Source location:** `arXiv:2402.18931v2`, Section 5 (`line 496`).
- **Discrepancy:** The second sum coefficient in the $b - s$ recursion for $\mathcal{F}_4^{(1)}$ writes
  $(-1)^{k_1}$ instead of $(-1)^{k_2}$ alongside $(-t_2)_{k_2} a y / c_2$.
- **Counterexample (`RecursionRelations.lean`):**
  `Papers.arxiv_2402_18931.discreteAppellF4₁_b_sub_one_unrepaired_ne` refutes the formula with $(-1)^{k_1}$
  at $k_1 = 0, k_2 = 1, s = 1, a = b = c_1 = c_2 = t_1 = t_2 = 1, x = 0, y = 1/10$ inside Horn's domain.
- **Amended statements (`RecursionRelations.lean`):**
  `Papers.arxiv_2402_18931.discreteAppellF4₁Series_b_sub` and `Papers.arxiv_2402_18931.discreteAppellF4₁_b_sub`.

#### 6. Spurious $y$-Sum in the $c_1 - s$ Recursions for $\mathcal{F}_4^{(1)}$ and $\mathcal{F}_4^{(2)}$
- **Source location:** `arXiv:2402.18931v2`, Section 5 (`line 500`) and Section 6.2 (`line 776`).
- **Discrepancy:** Both $c_1 - s$ recursion formulas include an extra $y$-sum term proportional to
  $y / ((c_1 - r)(c_1 - r + 1))$ in addition to the $x$-sum. Shifting $c_1$ alters only $(c_1)_m$,
  producing solely the $x$-sum.
- **Counterexamples (`RecursionRelations.lean`):**
  `Papers.arxiv_2402_18931.discreteAppellF4₁_c₁_sub_one_with_y_sum_ne` and
  `Papers.arxiv_2402_18931.discreteAppellF4₂_c₁_sub_one_with_y_sum_ne` refute the formulas with the extra
  $y$-sum at $(a, b, c_1, c_2, x, y) = (2, 2, 2, 1, 0, 1/10)$ inside Horn's domain ($s = 1, k_1 = k_2 = 0$
  resp. $k = 0$).
- **Amended statements (`RecursionRelations.lean`):**
  `Papers.arxiv_2402_18931.discreteAppellF4₁Series_c₁_sub`, `Papers.arxiv_2402_18931.discreteAppellF4₁_c₁_sub`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂Series_c₁_sub`, and `Papers.arxiv_2402_18931.discreteAppellF4₂_c₁_sub`.

#### 7. Operator Variable in the $(a - 1, c_2 + 1)$ Differential Recursion
- **Source location:** `arXiv:2402.18931v2`, Section 5 (`line 562`) and Section 6.2 (`line 803`).
- **Discrepancy:** Writes $(c_1 + \phi)$ instead of $(c_2 + \phi)$ in the second term of the
  $(a - 1, c_2 + 1)$ differential recursion relation.
- **Counterexamples (`ContiguousDifferential.lean`, `AnalyticDifferential.lean`):**
  `Papers.arxiv_2402_18931.discreteAppellF4₁Series_a_sub_c₂_add_literal_ne`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_a_sub_c₂_add_literal_ne_at_zero`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂Series_a_sub_c₂_add_literal_ne`, and
  `Papers.arxiv_2402_18931.discreteAppellF4₂_a_sub_c₂_add_literal_ne_at_zero` refute the literal formula at
  $(a, b, c_1, c_2, t_1, t_2, k_1, k_2) = (2, 1, 2, 3, 1, 1, 1, 1)$ (resp. $(t, k) = (1, 1)$).
- **Amended statements (`ContiguousDifferential.lean`, `AnalyticDifferential.lean`):**
  `Papers.arxiv_2402_18931.discreteAppellF4₁Series_a_sub_c₂_add`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_a_sub_c₂_add`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂Series_a_sub_c₂_add`, and
  `Papers.arxiv_2402_18931.discreteAppellF4₂_a_sub_c₂_add`.

#### 8. Operator Variable in the $(c_1 - 1, c_2 - 1)$ and $(c_1 - 1, c_2 + 1)$ Differential Recursions
- **Source location:** `arXiv:2402.18931v2`, Section 5 (`lines 573–574`) and Section 6.2
  (`lines 814–815`).
- **Discrepancy:** Writes $(c_1 + \phi - 1)$ instead of $(c_1 + \theta - 1)$ in both the
  $(c_1 - 1, c_2 - 1)$ and $(c_1 - 1, c_2 + 1)$ differential recursion relations.
- **Counterexamples (`ContiguousDifferential.lean`):**
  `Papers.arxiv_2402_18931.discreteAppellF4₁Series_c₁_sub_c₂_sub_literal_ne`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁Series_c₁_sub_c₂_add_literal_ne`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂Series_c₁_sub_c₂_sub_literal_ne`, and
  `Papers.arxiv_2402_18931.discreteAppellF4₂Series_c₁_sub_c₂_add_literal_ne` refute the literal equations at
  $(a, b, c_1, c_2, t_1, t_2, k_1, k_2) = (1, 1, 2, 3, 1, 1, 1, 1)$ (resp. $(t, k) = (1, 1)$).
- **Amended statements (`ContiguousDifferential.lean`, `AnalyticDifferential.lean`):**
  `Papers.arxiv_2402_18931.discreteAppellF4₁Series_c₁_sub_c₂_sub`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁Series_c₁_sub_c₂_add`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_c₁_sub_c₂_sub`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_c₁_sub_c₂_add`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂Series_c₁_sub_c₂_sub`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂Series_c₁_sub_c₂_add`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_c₁_sub_c₂_sub`, and
  `Papers.arxiv_2402_18931.discreteAppellF4₂_c₁_sub_c₂_add`.

### Additional Typographical & Notation Notes

- **Duplicated $(a + 1, c_2 - 1)$ pair omitting $(a - 1, c_2 - 1)$ (`lines 559` and `800`):**
  Section 5 (`line 559`) and Section 6.2 (`line 800`) repeat `lines 556` and `797` (`(a + 1, c_2 - 1)`)
  where the $(a - 1, c_2 - 1)$ differential recursion belongs. The omitted $(a - 1, c_2 - 1)$ pair
  is formalized in `ContiguousDifferential.lean` and `AnalyticDifferential.lean` as
  `Papers.arxiv_2402_18931.discreteAppellF4₁Series_a_sub_c₂_sub`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_a_sub_c₂_sub`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂Series_a_sub_c₂_sub`, and
  `Papers.arxiv_2402_18931.discreteAppellF4₂_a_sub_c₂_sub`.
- **Subscript omission in the $\mathcal{F}_4^{(2)}$ difference-differential equation (`line 655`):**
  Writes $(\frac{1}{k}\Theta + b)$ without the subscript $t$ matching $\Theta_t$ in the adjacent factor;
  formalized with $\Theta_t$ in `Papers.arxiv_2402_18931.discreteAppellF4₂Series_diffEq_snd` and
  `Papers.arxiv_2402_18931.discreteAppellF4₂_diffEq_snd` (`DifferenceEquations.lean`).
- **Parameter arity typo in the $b - s$ recursion for $\mathcal{F}_4^{(2)}$ (`line 771`):**
  Writes $\mathcal{F}_4^{(2)}(a + 1, b - r; c_1 + 1, c_2; t_1 - k, t_2, k, x, y)$ with nine arguments
  (`t_1 - k, t_2`) instead of the eight-argument signature `(t - k, k, x, y)` of $\mathcal{F}_4^{(2)}$;
  formalized with `t - k` in `Papers.arxiv_2402_18931.discreteAppellF4₂Series_b_sub` and
  `Papers.arxiv_2402_18931.discreteAppellF4₂_b_sub` (`RecursionRelations.lean`).
- **Matrix formatting (`line 314`):** Omits `-` in the second row of the $F^{1:k;k}_{0:1;1}$ matrix
  display (`: & c_1 ; & c_2`); normalized to `-` in `DifferenceEquations.lean`.

## Source & Attribution

- **Title:** On the discrete analogues of Appell function $F_4$
- **Authors:** Ravi Dwivedi and Vivek Sahai
- **Source:** [arXiv:2402.18931v2](https://arxiv.org/abs/2402.18931) (2024-02-29)
- **Copyright:** Copyright © 2024 Ravi Dwivedi and Vivek Sahai (retained under the license).
- **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Warranty disclaimer:** Distributed without warranties under Section 5 of the CC BY 4.0 license.
- **Adaptation notice:** These Lean 4 modules, and `README.md` are an AI-generated
  formalization adapted from the source preprint.
- **Non-endorsement:** No endorsement by the original authors is implied.

## Formalization Scope

This formalization is proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s, zero external pillars, and zero unproved hypotheses:

- **Formal bivariate power series (`MvPowerSeries (Fin 2) ℂ`):** Every difference, differential,
  difference-differential, contiguous, and parameter-shift recursion identity holds unconditionally
  away from Pochhammer denominator poles (`c₁, c₂ ∉ -ℕ`).
- **Analytic functions (`ℂ → ℂ → ℂ` and `Complex.slitPlane`):** Classical absolute convergence on
  Horn's domain $\sqrt{\lvert x\rvert} + \sqrt{\lvert y\rvert} < 1$ is proved at `(k₁, k₂) = (0, 0)`
  and `k = 0` (`Defs.lean`). Difference and difference-differential equations
  (`DifferenceEquations.lean`), forward-difference formulas, differential and `Complex.slitPlane`
  shift formulas (`DifferentialFormulas.lean`), and finite-sum parameter-shift recursions
  (`RecursionRelations.lean`) hold globally across the terminating polynomial regimes (`t₁, t₂ ∈ ℕ`
  with `k₁, k₂ ≠ 0`, `t ∈ ℕ` with `k ≠ 0`, or `a, b ∈ -ℕ` with the required shift/step bounds).
  Euler–Gamma integral representations (`DifferenceEquations.lean`) hold for `k₁ = k₂ = k ≠ 0`
  under `0 < a.re` with `t₁, t₂ ∈ ℕ` or `b ∈ -ℕ` (`fst`), and under `0 < b.re` with `t₁, t₂ ∈ ℕ`
  or `a ∈ -ℕ` (`snd`). Analytic differential contiguous relations (`AnalyticDifferential.lean`)
  hold globally across all terminating polynomial regimes (`t₁, t₂ ∈ ℕ` with `k₁, k₂ ≠ 0`,
  `t ∈ ℕ` with `k ≠ 0`, and `a ∈ -ℕ` or `b ∈ -ℕ` with the required shift bounds) as well as in the
  classical `(k₁, k₂) = (0, 0)` / `k = 0` Appell $F_4$ regime on Horn's convergence domain
  $\sqrt{\lvert x\rvert} + \sqrt{\lvert y\rvert} < 1$ (away from denominator poles `c₁, c₂ ∉ -ℕ`).
  Analytic difference and mixed difference-differential contiguous relations
  (`ContiguousDifference.lean`, `MixedContiguous.lean`) hold globally across both the `t`-terminating
  polynomial regimes (`t₁, t₂ ∈ ℕ` with `k₁, k₂ ≠ 0` and `t ∈ ℕ` with `k ≠ 0`) and the
  upper-parameter polynomial regimes (`a ∈ -ℕ` or `b ∈ -ℕ` with the required shift bounds).
  For non-terminating parameters with `k₁ ≥ 1` or `k ≥ 1`, the series and integral kernels diverge
  at nonzero points inside Horn's domain (witnessed by compiling counterexamples in `Defs.lean` and
  `DifferenceEquations.lean`; see `## Formalization Notes`).
- **Compiled TeX scope:** Only compiled material in `main.tex`
  (`arXiv:2402.18931v2`) is formalized; `%`-commented draft blocks (such as lines 67–142, 233–308,
  368–382, 422–476, 657–687, 735–752, and 855–860) are excluded.

## Module Structure

Supporting general theory lives in two reusable modules under
`PaperLib.Analysis.SpecialFunctions.Hypergeometric`:

- `Appell`: Kampé de Fériet bivariate hypergeometric coefficients, formal series, complex functions,
  termination lemmas, classical Appell $F_4$ reductions, and Horn's convergence theorem.
- `DiscreteEuler`: Backward shift, discrete Euler operator $\theta_{\Delta}$, coordinatewise Euler
  operators on `MvPowerSeries`, Pochhammer step-splitting, and Euler–Gamma moment integrals.

The paper-specific modules under `Papers.arxiv_2402_18931` live in
[Papers/arxiv_2402_18931/](Papers/arxiv_2402_18931/):

| Source section (`main.tex`) | Lean module | Contents |
|:--- |:--- |:--- |
| Sec. 1 (`lines 44–63`), Sec. 2 (`lines 146–205`), Sec. 6 (`lines 632–650`) | [Defs.lean](Papers/arxiv_2402_18931/Defs.lean) | `discreteAppellF4₁`, `discreteAppellF4₂`, formal series, reductions, termination, convergence & divergence |
| Sec. 2 (`lines 207–232`, `309–326`), Sec. 6 (`lines 651–656`) | [DifferenceEquations.lean](Papers/arxiv_2402_18931/DifferenceEquations.lean) | Discrete Euler eigen-identity, difference & difference-differential equations, Euler–Gamma integrals |
| Sec. 3 (`lines 330–400`), Sec. 6.1 (`lines 688–734`) | [DifferentialFormulas.lean](Papers/arxiv_2402_18931/DifferentialFormulas.lean) | Forward-difference formulas, $r=1$ Euler and repaired $x^r \partial_x^r$ formulas, $r=2$ counterexamples, `slitPlane` fractional-power derivatives |
| Sec. 5 (`lines 539–577`), Sec. 6.2 (`lines 780–818`, `826–829`) | [ContiguousDifferential.lean](Papers/arxiv_2402_18931/ContiguousDifferential.lean) | Bivariate Euler-operator infrastructure, all 8 simple & 28 pairwise formal differential recursions, and formal counterexamples |
| — (supporting infrastructure) | [HornDifferential.lean](Papers/arxiv_2402_18931/HornDifferential.lean) | Horn-domain absolute convergence (`HornMajorized`), termwise bivariate Euler differentiation `bivEulerOp`, and two-regime analytic transfer helpers |
| Sec. 5 (`lines 539–577`), Sec. 6.2 (`lines 780–818`, `826–829`) | [AnalyticDifferential.lean](Papers/arxiv_2402_18931/AnalyticDifferential.lean) | Terminating (`t₁, t₂ ∈ ℕ` / `t ∈ ℕ` / `a, b ∈ -ℕ`) and `(k₁, k₂) = (0, 0)` / `k = 0` Horn-domain analytic realizations of all 8 simple & all 28 pairwise differential recursions for $\mathcal{F}_4^{(1)}$ and $\mathcal{F}_4^{(2)}$ |
| Sec. 5 (`lines 581–628`) | [ContiguousDifference.lean](Papers/arxiv_2402_18931/ContiguousDifference.lean) | Simple discrete-Euler relations and all 28 pairwise formal & terminating (`t₁, t₂ ∈ ℕ` and `a, b ∈ -ℕ`) difference recursions for $\mathcal{F}_4^{(1)}$ |
| Sec. 6.2 (`lines 822–854`) | [MixedContiguous.lean](Papers/arxiv_2402_18931/MixedContiguous.lean) | Simple $t$-difference relations and all 22 pairwise formal & terminating (`t ∈ ℕ` and `a, b ∈ -ℕ`) difference-differential recursions for $\mathcal{F}_4^{(2)}$ |
| Sec. 5 (`lines 478–502`), Sec. 6.2 (`lines 755–777`) | [RecursionRelations.lean](Papers/arxiv_2402_18931/RecursionRelations.lean) | Finite-sum parameter-shift recursions for $a \pm s$, $b \pm s$, and $c_1 - s$, formalization notes counterexamples, and positive witnesses |

## Main Results

- **Core definitions and classical reductions (`Defs.lean`):**
  `Papers.arxiv_2402_18931.discreteAppellF4₁`, `Papers.arxiv_2402_18931.discreteAppellF4₂`, symmetries (`_symm`,
  `_swap`), Kampé de Fériet and Appell $F_4$ reductions (`discreteAppellF4₁_zero_zero_eq_appellF4`,
  `discreteAppellF4₁_one_zero_eq_kampeDeFeriet`, `discreteAppellF4₁_zero_one_eq_kampeDeFeriet`,
  `discreteAppellF4₁_one_one_eq_kampeDeFeriet`, `discreteAppellF4₁_eq_kampeDeFeriet_split`,
  `discreteAppellF4₂_zero_eq_appellF4`, `discreteAppellF4₂_one_eq_kampeDeFeriet`), and convergence/divergence
  theorems with counterexample `discreteAppellF4₂_one_ne_kampeDeFeriet_at_quarter`.
- **Difference equations & Euler–Gamma integrals (`DifferenceEquations.lean`):**
  Formal and terminating analytic difference equations `discreteAppellF4₁_diffEq_{fst,snd}`,
  difference-differential equations `discreteAppellF4₂_diffEq_{fst,snd}`, Euler–Gamma integral
  representations `discreteAppellF4₁_eq_integral_{fst,snd}`, positive witnesses
  `discreteAppellF4₁_diffEq_witness`, `discreteAppellF4₂_diffEq_witness`,
  `discreteAppellF4₁_eq_integral_witness`, and divergence witness `not_summable_integral_kernel_at_half`.
- **Differential & difference formulas (`DifferentialFormulas.lean`):**
  Iterated forward-difference identities `discreteAppellF4₁_fwdDiff_iter_{fst,snd}`, first-order
  and repaired $r$-th order differential formulas (`discreteAppellF4₁_pow_mul_iteratedDeriv_{fst,snd}`,
  `discreteAppellF4₂_pow_mul_iteratedDeriv_{fst,snd}`), fractional-power shift identities on
  `Complex.slitPlane`, Horn-domain `r = 2` counterexamples, and positive witnesses
  `discreteAppellF4₁_diffFormulas_witness` and `discreteAppellF4₂_diffFormulas_witness`.
- **Contiguous and recursion relations (`ContiguousDifferential.lean`, `HornDifferential.lean`,
  `AnalyticDifferential.lean`, `ContiguousDifference.lean`, `MixedContiguous.lean`,
  `RecursionRelations.lean`):** Formal and analytic coverage of all 28 differential pairs (both
  $\mathcal{F}_4^{(1)}$ and $\mathcal{F}_4^{(2)}$, across terminating polynomial regimes and
  `(k₁, k₂) = (0, 0)` / `k = 0` on Horn's domain), all 28 difference pairs ($\mathcal{F}_4^{(1)}$
  for `t₁, t₂ ∈ ℕ` and `a, b ∈ -ℕ`), all 22 difference-differential pairs ($\mathcal{F}_4^{(2)}$
  for `t ∈ ℕ` and `a, b ∈ -ℕ`), and all 10 parameter-shift recursions, with explicit non-vacuity
  witnesses across regimes (`discreteAppellF4₁_diff_witness`, `discreteAppellF4₂_diff_witness`,
  `discreteAppellF4₁_diff_neg_nat_witness`, `discreteAppellF4₂_diff_neg_nat_witness`,
  `discreteAppellF4₁_diff_horn_witness`, `discreteAppellF4₂_diff_horn_witness`,
  `discreteAppellF4₁_disc_witness`, `discreteAppellF4₁_disc_neg_nat_witness`,
  `discreteAppellF4₂_disc_witness`, `discreteAppellF4₂_disc_neg_nat_witness`,
  `discreteAppellF4₁_recursion_witness`, `discreteAppellF4₂_recursion_witness`, and
  `discreteAppellF4₁_c₁_sub_witness`).

See `## Formalization Notes` for all compiled-source discrepancies, compiling Lean counterexamples,
and amended theorems.
