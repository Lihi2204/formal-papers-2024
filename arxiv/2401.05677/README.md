# Formalization of `arXiv:2401.05677v1`

Lean 4 formalization of Ravi Dwivedi and Vivek Sahai,
*On the discrete analogues of Appell function $F_1$* (`arXiv:2401.05677v1`).

## Source & Attribution

- **Title**: *On the discrete analogues of Appell function $F_1$*
- **Author(s)**: Ravi Dwivedi, Vivek Sahai
- **Copyright**: Copyright © 2024 Ravi Dwivedi, Vivek Sahai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.05677 (`arXiv:2401.05677v1`); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, theorem, and identity across Sections 2–8 of `main.tex` is formalized inside `namespace Papers.arxiv_2401_05677` and proved with zero `sorry`s purely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Three local mathematical discrepancies in the source preprint are documented in [Formalization Notes](#formalization-notes), each accompanied by formally verified counterexamples and sharp repaired theorems:
1. **Convergence domain** (`main.tex:186–207`): the double series for $\mathcal{F}_1^{(1)}$ (and $\mathcal{F}_1^{(2)}$) diverges for general $t_1, t_2 \in \mathbb{C}$ when $k_1, k_2 \ge 1$ even for $|x|, |y| < 1$; sharp convergence holds in the terminating discrete regime ($t_1, t_2 \in \mathbb{N}$ with $k_1, k_2 \ge 1$, or $a \in -\mathbb{N}$, or $b_1, b_2 \in -\mathbb{N}$) for all $x, y \in \mathbb{C}$, and in the classical case $k_1 = k_2 = 0$ for $|x|, |y| < 1$. All downstream identities in Sections 3–7 are proved under these sharp convergence hypotheses.
2. **Iterated Euler operators** (`main.tex:436–439`, `main.tex:873–876`): the formulas stated with $(\theta)^r, (\phi)^r$ fail for $r \ge 2$; sharp repairs hold literally for $r = 1$ and for all $r \in \mathbb{N}$ via $x^r \partial_x^r, y^r \partial_y^r$ (and $\partial_x^r, \partial_y^r$).
3. **Difference-differential equations for $\mathcal{F}_1^{(2)}$** (`main.tex:790–791`): eqs. (7.6) and (7.7) contain an extraneous factor $k$ for $k \ge 2$; sharp repairs drop this factor, while eq. (7.8) (`main.tex:799`) holds literally.

The prose-only Section 8 (Conclusion) carries no additional theorem obligations beyond the two specializations of $\mathcal{F}_1^{(1)}$ (`k₁ = k₂ = k` and `t₁ = t₂ = t`), both formalized in `BasicProperties.lean`.

## Module Map

- `Papers/arxiv_2401_05677.lean` — Public umbrella re-exporting all six submodules.
- `Papers/arxiv_2401_05677/Defs.lean` — Pochhammer identities (Section 2, eqs. 2.6–2.10 & 2.19), discrete hypergeometric and Appell $F_3$ definitions alongside canonical upstream `Mathlib`/`PaperLib` hypergeometric, Appell, Kampé de Fériet, and difference-operator imports, discrete Appell functions $\mathcal{F}_1^{(1)}, \mathcal{F}_1^{(2)}$, discrete Humbert functions $\phi_j^{(1)}, \phi_j^{(2)}$ ($j = 1, 2, 3$), Euler operator, and finite-sum reductions.
- `Papers/arxiv_2401_05677/BasicProperties.lean` — Special cases of $\mathcal{F}_1^{(1)}$ and $\mathcal{F}_1^{(2)}$ (Sections 3, 7, 8), convergence counterexamples and sharp convergence theorems, difference equations for $\mathcal{F}_1^{(1)}$, difference-differential equations for $\mathcal{F}_1^{(2)}$ (counterexamples and sharp repairs), and all six degeneration limits to discrete Humbert functions.
- `Papers/arxiv_2401_05677/Integrals.lean` — Beta, Dirichlet-simplex, and Gamma building blocks; Theorem 3.1 (Euler and simplex integral representations) and all five Gamma integrals for $\mathcal{F}_1^{(1)}$; all six integral representations for $\mathcal{F}_1^{(2)}$ (Section 7.1).
- `Papers/arxiv_2401_05677/DiffAndSums.lean` — Forward-difference and differential formulas for $\mathcal{F}_1^{(1)}$ (Section 4) and $\mathcal{F}_1^{(2)}$ (Section 7.2), including counterexamples and sharp repairs for iterated Euler operators; all finite and infinite summation formulas in Section 5 (Theorem 5.1) and Section 7.3 (Theorem 7.1).
- `Papers/arxiv_2401_05677/Recursions1.lean` — Section 6 for $\mathcal{F}_1^{(1)}$: Theorem 6.1 finite-sum recursion formulas (including symmetric $b_2 \pm s$), 8 basic differential relations and all 28 differential recursion relations, and 8 basic difference relations and all 28 difference recursion relations.
- `Papers/arxiv_2401_05677/Recursions2.lean` — Section 7.3 for $\mathcal{F}_1^{(2)}$: finite-sum recursion formulas (including symmetric $b_2 \pm s$), 8 basic differential relations and all 28 differential recursion relations, and 8 basic difference-differential relations and all 22 difference-differential recursion relations.

## Formalization Notes

This section records mathematical discrepancies found in the compiled LaTeX source
`main.tex` (`arXiv:2401.05677v1`, Ravi Dwivedi and Vivek Sahai,
*On the discrete analogues of Appell function $F_1$*), together with formally verified
counterexamples and sharp repaired statements proved under standard Lean axioms.

### 1. Convergence of $\mathcal{F}_1^{(1)}$ and $\mathcal{F}_1^{(2)}$ for non-integer discrete parameters

- **Source location**: Section 3, `main.tex:186–207` (`arXiv:2401.05677v1`).
- **Discrepancy**: After applying Stirling's asymptotic estimate to the general term
  $\mathcal{A}_{m,n} x^m y^n$ of $\mathcal{F}_1^{(1)}$ (`main.tex:205`), the text concludes
  (`main.tex:207`) that for arbitrary $k_1, k_2 \in \mathbb{N}$, $t_1, t_2 \in \mathbb{C}$, and
  $|x| < 1, |y| < 1$, $|\mathcal{A}_{m,n} x^m y^n| \to 0$ as $m, n \to \infty$ and hence the
  double series converges absolutely. However, in the bound at `main.tex:205` the numerator factor
  $(m k_1)^{m k_1 - t_1 - 1/2}$ grows super-exponentially relative to $e^{m k_1}$ whenever
  $k_1 \ge 1$. Consequently, whenever $k_1 \ge 1$, $t_1 \notin \mathbb{N}$, $a, b_1 \notin -\mathbb{N}$,
  and $x \ne 0$, the terms along $n = 0$ grow like $(m k_1)! |x|^m \to \infty$ and the series
  diverges even for $|x| < 1, |y| < 1$ (and analogously for $\mathcal{F}_1^{(2)}$ when $k \ge 1$,
  $t \notin \mathbb{N}$). Similarly, in the Gamma integral representations involving $\Gamma(-t_1)$,
  $\Gamma(-t_2)$, and $\Gamma(-t)$ (`main.tex:379–388`, `main.tex:839–842`), the condition
  $\Re(-t_i) > 0$ implies $t_i \notin \mathbb{N}$, so convergence in the discrete regime requires
  termination via $b_i \in -\mathbb{N}$ or $a \in -\mathbb{N}$.
- **Formal counterexamples**:
  - `Papers.arxiv_2401_05677.discreteAppell1_not_summable_counterexample`
    ($a = b_1 = b_2 = c = 1$, $t_1 = t_2 = -1$, $k_1 = k_2 = 1$, $x = y = 1/2$: the $(m, 0)$ term
    has norm $m! / 2^m$, so the series is not summable).
  - `Papers.arxiv_2401_05677.discreteAppell2_not_summable_counterexample`
    (analogous counterexample for $\mathcal{F}_1^{(2)}$ at $a = b_1 = b_2 = c = 1$, $t = -1$,
    $k = 1$, $x = y = 1/2$).
- **Sharp repair**:
  - In the terminating discrete regime ($t_1, t_2 \in \mathbb{N}$ with $k_1, k_2 \ge 1$ for
    $\mathcal{F}_1^{(1)}$; $t \in \mathbb{N}$ with $k \ge 1$ for $\mathcal{F}_1^{(2)}$), the
    series has finite support and converges absolutely for all $x, y \in \mathbb{C}$
    (`Papers.arxiv_2401_05677.discreteAppell1_summable_of_nat`,
    `Papers.arxiv_2401_05677.discreteAppell2_summable_of_nat`).
  - The series also terminates and converges for all $t_1, t_2, t, x, y \in \mathbb{C}$ when
    $a \in -\mathbb{N}$ or $b_1, b_2 \in -\mathbb{N}$
    (`Papers.arxiv_2401_05677.discreteAppell1_summable_of_neg_nat_a`,
    `Papers.arxiv_2401_05677.discreteAppell1_summable_of_neg_nat_b`,
    `Papers.arxiv_2401_05677.discreteAppell2_summable_of_neg_nat_a`), which also yields the
    exact domain of validity for the $\Gamma(-t_1)$, $\Gamma(-t_2)$, and $\Gamma(-t)$ integrals
    (`Papers.arxiv_2401_05677.discreteAppell1_gamma_neg_t1`,
    `Papers.arxiv_2401_05677.discreteAppell1_gamma_neg_t2`,
    `Papers.arxiv_2401_05677.discreteAppell2_gamma_neg_t`).
  - When $k_1 = k_2 = 0$ (resp. $k = 0$), $\mathcal{F}_1^{(1)}$ (resp. $\mathcal{F}_1^{(2)}$) reduces
    to the classical Appell function $F_1$ and converges absolutely for $|x| < 1, |y| < 1$ and
    $c \notin -\mathbb{N}$
    (`Papers.arxiv_2401_05677.discreteAppell1_summable_of_zero_zero`,
    `Papers.arxiv_2401_05677.discreteAppell2_summable_of_zero`).

### 2. Iterated Euler operators $(\theta)^r, (\phi)^r$ versus $x^r \partial_x^r, y^r \partial_y^r$

- **Source location**: Section 4, `main.tex:436–439` (for $\mathcal{F}_1^{(1)}$), and Section 7.2,
  `main.tex:873–876` (for $\mathcal{F}_1^{(2)}$), `arXiv:2401.05677v1`.
- **Discrepancy**: With $\theta = x \frac{\partial}{\partial x}$ and
  $\phi = y \frac{\partial}{\partial y}$ (`main.tex:424`), the formulas state
  $$(\theta)^r \mathcal{F}_1^{(1)} = \frac{(-1)^{r k_1} (a)_r (b_1)_r (-t_1)_{r k_1} x^r}{(c)_r} \mathcal{F}_1^{(1)}(a+r, b_1+r, b_2; c+r; t_1 - r k_1, t_2, k_1, k_2, x, y)$$
  (and analogously for $(\phi)^r$ and for $\mathcal{F}_1^{(2)}$). For $r \ge 2$, $\theta^r$ acts
  on $x^m$ as $m^r x^m$, whereas the right-hand side equals $x^r \left(\frac{\partial}{\partial x}\right)^r \mathcal{F}_1^{(1)}$, which acts on $x^m$ as $m(m-1)\cdots(m-r+1) x^m$. Notably, in
  the proof of Section 5 (`main.tex:548–550`), the paper itself uses the ordinary partial derivative
  $\left(\frac{\partial}{\partial x}\right)^s \mathcal{F}_1^{(1)}$ (without the factor $x^s$),
  which is exact.
- **Formal counterexamples**:
  - `Papers.arxiv_2401_05677.discreteAppell1_theta_iter_counterexample` and
    `Papers.arxiv_2401_05677.discreteAppell1_phi_iter_counterexample` (at $r = 2$,
    $a = b_1 = b_2 = c = 1$, $t_1 = 2, t_2 = 0$ [resp. $t_1 = 0, t_2 = 2$], $k_1 = k_2 = 1$,
    $x = 1/2, y = 0$ [resp. $x = 0, y = 1/2$]: both sides terminate with $t_i - 2 = 0 \in \mathbb{N}$
    and LHS $= 3 \ne 1 =$ RHS).
  - `Papers.arxiv_2401_05677.discreteAppell2_theta_iter_counterexample` and
    `Papers.arxiv_2401_05677.discreteAppell2_phi_iter_counterexample` (analogous counterexamples
    for $\mathcal{F}_1^{(2)}$ at $r = 2, t = 2, k = 1$, where $t - 2 = 0 \in \mathbb{N}$ and
    LHS $= 3 \ne 1 =$ RHS).
- **Sharp repair**:
  - The stated formulas hold literally for $r = 1$
    (`Papers.arxiv_2401_05677.discreteAppell1_theta_one`,
    `Papers.arxiv_2401_05677.discreteAppell1_phi_one`,
    `Papers.arxiv_2401_05677.discreteAppell2_theta_one`,
    `Papers.arxiv_2401_05677.discreteAppell2_phi_one`).
  - For arbitrary $r \in \mathbb{N}$, the right-hand sides equal $x^r (\partial/\partial x)^r$ and
    $y^r (\partial/\partial y)^r$ (equivalently $(\partial/\partial x)^r$ and
    $(\partial/\partial y)^r$ without $x^r, y^r$):
    `Papers.arxiv_2401_05677.discreteAppell1_iteratedDeriv_x`,
    `Papers.arxiv_2401_05677.discreteAppell1_iteratedDeriv_y`,
    `Papers.arxiv_2401_05677.discreteAppell1_x_pow_iteratedDeriv_x`,
    `Papers.arxiv_2401_05677.discreteAppell1_y_pow_iteratedDeriv_y`, and the corresponding
    `discreteAppell2_*` theorems.

### 3. Extraneous factor $k$ in the difference-differential equations for $\mathcal{F}_1^{(2)}$

- **Source location**: Section 7, eqs. (7.6) and (7.7), `main.tex:790–791`
  (`arXiv:2401.05677v1`).
- **Discrepancy**: Equations (7.6) and (7.7) state
  $$\left[\theta \left(\frac{1}{k}\Theta_t + c - 1\right) - k (-1)^k (-t)_k x \rho_t^k \left(\frac{1}{k}\Theta_t + a\right)(b_1 + \theta)\right] \mathcal{F}_1^{(2)} = 0$$
  and the symmetric equation in $(y, b_2, \phi)$. Because $\theta$ multiplies the $(m, n)$-th term
  by $m$ (rather than $m k$ as $\Theta_{t_1}$ does for $\mathcal{F}_1^{(1)}$ in `main.tex:236–242`),
  the factor $k$ in front of $(-1)^k (-t)_k x \rho_t^k$ is extraneous for all $k \ge 2$. Note that
  the derived differential equation (7.8) (`main.tex:799`) cancels this factor and holds
  literally.
- **Formal counterexamples**:
  - `Papers.arxiv_2401_05677.discreteAppell2_diffEq_one_literal_counterexample`
    ($a = b_1 = b_2 = c = 1$, $t = 2$, $k = 2$, $x = 1/2$, $y = 0$: literal LHS $= -1 \ne 0$).
  - `Papers.arxiv_2401_05677.discreteAppell2_diffEq_two_literal_counterexample`
    ($a = b_1 = b_2 = c = 1$, $t = 2$, $k = 2$, $x = 0$, $y = 1/2$: literal LHS $= -1 \ne 0$).
- **Sharp repair**: Removing the extraneous factor $k$ yields exact identities for all $k \ge 1$
  and $t \in \mathbb{N}$ (`Papers.arxiv_2401_05677.discreteAppell2_diffEq_one`,
  `Papers.arxiv_2401_05677.discreteAppell2_diffEq_two`), from which the literal differential
  equation (7.8) holds (`Papers.arxiv_2401_05677.discreteAppell2_diffEq_three`).
