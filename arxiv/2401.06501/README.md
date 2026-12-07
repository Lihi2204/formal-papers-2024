# Formalization of `arXiv:2401.06501v1`: *On the discrete analogues of Appell function $F_2$*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete, `sorry`-free Lean 4 formalization of every compiled definition, construction, theorem,
formula, and recursion relation in Ravi Dwivedi and Vivek Sahai, *On the discrete analogues of
Appell function $F_2$* (`arXiv:2401.06501v1`), proving algebraic difference, differential,
summation, and recursion laws across all valid polynomial-terminating branches ($t_1, t_2, t \in
\mathbb{N}$, $a \in -\mathbb{N}$, $b_1, b_2 \in -\mathbb{N}$, mixed cases, and $k_1, k_2, k = 0$)
as well as convergent analytic domains ($\lvert x\rvert + \lvert y\rvert < 1$ and shifted/diagonal
disks), resolving six printed statement discrepancies via explicit counterexamples and adjusted
formulations in [Formalization Notes](#formalization-notes), and working strictly inside
`namespace Papers.arxiv_2401_06501` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

This section records mathematical statement discrepancies and minor typographical slips observed
while formalizing Ravi Dwivedi and Vivek Sahai, *On the discrete analogues of Appell function
$F_2$* (`arXiv:2401.06501v1`, `main.tex`). All claims cited below
refer to compiled equations and theorems in `arXiv:2401.06501v1`; `%`-commented source blocks
(`main.tex` lines 164–185, 315–318, 456–472, 654–657, 697–701, 839–866) are excluded from the
compiled paper and from formalization.

### Statement Discrepancies (with Formalized Counterexamples and Repairs)

1. **Convergence domain for non-terminating complex parameters $t_1, t_2, t$**
   - **Location**: `arXiv:2401.06501v1`, Section 2 (Eq. (2.9), `main.tex` line 137) and Section 6
     (`main.tex` line 618).
   - **Note**: The paper concludes that $\mathcal{F}_2^{(1)}$ and $\mathcal{F}_2^{(2)}$
     converge absolutely for all $t_1, t_2, t \in \mathbb{C}$ and $k_1, k_2, k \in \mathbb{N}$
     whenever $\lvert x\rvert + \lvert y\rvert < 1$. In the preceding asymptotic step
     (Eq. (2.9), `main.tex` line 135), the Stirling factor $(m k_1)^{m k_1 - t_1 - 1/2} e^{-m k_1}$ diverges
     super-exponentially like $(m k_1)!$ whenever $k_1 \ge 1$ and $t_1 \notin \mathbb{N}$ (and
     similarly for $t_2$ when $k_2 \ge 1$, or $t$ when $k \ge 1$), overpowering
     $(\lvert x\rvert + \lvert y\rvert)^{m + n}$ for any $x \neq 0$ or $y \neq 0$.
   - **Counterexamples**: Proved under all standing assumptions
     ($\operatorname{Re}(c_1) = \operatorname{Re}(c_2) = 1$, $a = b_1 = b_2 = c_1 = c_2 = 1$,
     $k_1 = k_2 = k = 1$, $t_1 = t = -1$, $t_2 = 0$, $x = y = 1/4$ with
     $\lvert x\rvert + \lvert y\rvert = 1/2 < 1$) in
     `Papers.arxiv_2401_06501.counterexample_discreteAppellF2₁_convergence` and
     `Papers.arxiv_2401_06501.counterexample_discreteAppellF2₂_convergence`
     (`Papers/arxiv_2401_06501/ConvergenceAndLimits.lean`).
   - **Formalization**: Convergence holds whenever $k_1 = 0$ or $t_1 \in \mathbb{N}$ (and $k_2 = 0$ or
     $t_2 \in \mathbb{N}$) for $\mathcal{F}_2^{(1)}$, and whenever $k = 0$ or $t \in \mathbb{N}$
     for $\mathcal{F}_2^{(2)}$, on $\lvert x\rvert + \lvert y\rvert < 1$ (and everywhere on
     $\mathbb{C}^2$ when the series terminates into a finite sum); see
     `summable_norm_discreteAppellF2₁Term` and `summable_norm_discreteAppellF2₂Term`.

2. **Spurious factor $k$ in Section 6 difference-differential equations**
   - **Location**: `arXiv:2401.06501v1`, Section 6, Eqs. (6.6)–(6.7) (`main.tex` lines 649 and 652).
   - **Note**: The two difference-differential equations for $\mathcal{F}_2^{(2)}$ are
     printed with a leading factor $k$ in front of
     $(-1)^k (-t)_k x \rho_t^k (\frac{1}{k}\Theta_t + a)(\theta + b_1)$ and
     $(-1)^k (-t)_k y \rho_t^k (\frac{1}{k}\Theta_t + a)(\phi + b_2)$. Unlike $\Theta_{t_1}$ in
     Section 2.1 (Eq. (2.12), `main.tex` line 157, which produces a factor $(m + 1) k_1$), the differential
     operators $\theta = x\,\partial/\partial x$ and $\phi = y\,\partial/\partial y$ produce
     $m + 1$ and $n + 1$ without $k$, while $\frac{1}{k}\Theta_t$ already divides out $k$.
   - **Counterexamples**: At $a = b_1 = b_2 = c_1 = c_2 = 1$, $t = 2$, $k = 2$, and
     $(x, y) = (1/4, 0)$ (resp. $(0, 1/4)$, both with $\lvert x\rvert + \lvert y\rvert = 1/4 < 1$),
     the printed expressions evaluate to $-1/2 \neq 0$; proved in
     `Papers.arxiv_2401_06501.discreteAppellF2₂_printed_eq_first_counterexample` and
     `Papers.arxiv_2401_06501.discreteAppellF2₂_printed_eq_second_counterexample`
     (`Papers/arxiv_2401_06501/DifferenceEquations.lean`).
   - **Formalization**: Omitting the extraneous factor $k$ yields the exact identities
     `discreteAppellF2₂_diff_difference_eq_first` and
     `discreteAppellF2₂_diff_difference_eq_second`.

3. **Omitted integrability, real-part, and convergence conditions in Beta/Gamma integrals**
   - **Location**: `arXiv:2401.06501v1`, Theorem 2.1 (Eq. (2.14), `main.tex` lines 190–203),
     Section 2.2 (Eqs. (2.21)–(2.25), `main.tex` lines 252–284), and Theorem 6.1
     (Eqs. (6.8)–(6.10), `main.tex` lines 660–691).
   - **Note**:
     - The Euler Beta double-integral representations omit $0 < \operatorname{Re}(b_i) <
       \operatorname{Re}(c_i)$ ($i = 1, 2$), as well as conditions ensuring the inner
       Kampé de Fériet series converges on $[0, 1]^2$. When $\operatorname{Re}(b_1) \le 0$, the
       Beta kernel $u^{b_1 - 1} (1 - u)^{c_1 - b_1 - 1}$ fails to be integrable on $[0, 1]$
       (`Papers.arxiv_2401_06501.not_intervalIntegrable_beta_kernel_neg_half` at $b_1 = -1/2$,
       $c_1 = 1$).
     - The Laplace-Gamma integrals omit the Gamma convergence requirements
       $\operatorname{Re}(a) > 0$, $\operatorname{Re}(b_i) > 0$, $\operatorname{Re}(-t_i) > 0$,
       $\operatorname{Re}(-t) > 0$, and the hypergeometric convergence conditions on the
       integrands over $(0, \infty)$. In particular, for the $t_1$-, $t_2$-, and $t$-Gamma
       integrals (Eqs. (2.24)–(2.25) and (6.10), `main.tex` lines 274–284 and 687–690), the integrand evaluates a
       ${}_1 F_1$-like Kampé de Fériet series at $(-u)^{k_1} x$ or $(-v)^k x$ over
       $u \in (0, \infty)$; when $a \notin -\mathbb{N}$ and $x \neq 0$, this integrand diverges
       for large $u$ even when $\lvert x\rvert + \lvert y\rvert < 1$
       (`Papers.arxiv_2401_06501.not_summable_kampeDeFeriet_gamma_t₁_integrand` at
       $a = b_1 = b_2 = c_1 = c_2 = 1$, $t_1 = -1$, $t_2 = 0$, $k_1 = k_2 = 1$, $x = 1/4$,
       $y = 0$, for every $u > 4$).
   - **Formalization**: Formalized in `Papers/arxiv_2401_06501/IntegralRepresentations.lean` under
     the natural real-part hypotheses and polynomial termination hypotheses ($t_1, t_2, t \in
     \mathbb{N}$ for Beta and $a, b_1, b_2$-Gamma integrals; $a \in -\mathbb{N}$ with
     $\operatorname{Re}(-t_i) > 0$ or $\operatorname{Re}(-t) > 0$ for the $t_1, t_2, t$-Gamma
     integrals), and extended in `Papers/arxiv_2401_06501/IntegralRepresentationsBranches.lean`
     to all remaining valid terminating branches ($a \in -\mathbb{N}$, $b_1, b_2 \in -\mathbb{N}$,
     and mixed $b_1 \in -\mathbb{N} \land t_2 \in \mathbb{N}$ / $t_1 \in \mathbb{N} \land b_2 \in
     -\mathbb{N}$), zero-step branches ($k_1, k_2, k = 0$), and convergent analytic branches on
     $\lvert x\rvert + \lvert y\rvert < 1$.

4. **Iterated Euler operators $\theta^r, \phi^r$ versus $x^r (\partial/\partial x)^r, y^r (\partial/\partial y)^r$**
   - **Location**: `arXiv:2401.06501v1`, Section 3 (Theorem 3.1, Eqs. (3.3)–(3.4), `main.tex` lines 319–324)
     and Section 6.2 (Eq. (6.11), `main.tex` lines 702–705).
   - **Note**: Using $\theta = x\,\partial/\partial x$ and $\phi = y\,\partial/\partial y$
     (`main.tex` line 306), the printed identities for $(\theta)^r$ and $(\phi)^r$ actually equal
     the action of $x^r (\partial/\partial x)^r$ and $y^r (\partial/\partial y)^r$, respectively.
     They hold for $r = 1$ (`discreteAppellF2₁_eulerThetaX`, `discreteAppellF2₁_eulerPhiY`,
     `discreteAppellF2₂_eulerThetaX`, `discreteAppellF2₂_eulerPhiY`), but fail for $r \ge 2$ since
     $\theta^2 = x^2 (\partial/\partial x)^2 + x\,\partial/\partial x$.
   - **Counterexamples**: Proved for $r = 2$ at $a = b_1 = b_2 = c_1 = c_2 = 1$,
     $t_1 = t_2 = t = 2$, $k_1 = k_2 = k = 1$, $x = y = 1/4$ (where the shifted right-hand side
     lies at $t_1 - 2 = t_2 - 2 = t - 2 = 0 \in \mathbb{N}$ so both sides are terminating
     polynomials, yielding $45/16 \neq 13/16$ for $\mathcal{F}_2^{(1)}$ and $5/4 \neq 1/4$ for
     $\mathcal{F}_2^{(2)}$) in
     `discreteAppellF2₁_eulerThetaX_sq_counterexample`,
     `discreteAppellF2₁_eulerPhiY_sq_counterexample`,
     `discreteAppellF2₂_eulerThetaX_sq_counterexample`, and
     `discreteAppellF2₂_eulerPhiY_sq_counterexample`
     (`Papers/arxiv_2401_06501/DifferentialFormulas.lean`).
   - **Formalization**: Formalized both the exact $r = 1$ Euler-operator formulas and the all-order
     $x^r (\partial/\partial x)^r$ and $y^r (\partial/\partial y)^r$ formulas
     (`discreteAppellF2₁_mul_pow_iteratedDeriv_x`, etc.) in `DifferentialFormulas.lean`, and
     extended (together with weighted complex-power derivatives under `Complex.slitPlane`) across
     $a \in -\mathbb{N}$, $b_1, b_2 \in -\mathbb{N}$, mixed, zero-step, and analytic domains
     ($\lvert x\rvert + \lvert y\rvert < 1$ and diagonal $\lvert x\rvert + \lvert xy\rvert < 1$,
     $\lvert xy\rvert + \lvert y\rvert < 1$) in `DifferentialFormulasBranches.lean`,
     `DifferentialFormulasAnalyticBranches.lean`, and `DifferentialFormulasSecondBranches.lean`.

5. **Omitted convergence condition $\lvert z\rvert < 1$ in infinite generating-function sums**
   - **Location**: `arXiv:2401.06501v1`, Section 4 (Theorem 4.1, Eqs. (4.3)–(4.5), `main.tex`
     lines 371–376) and Section 6.3 (Theorem 6.2, Eqs. (6.18)–(6.20), `main.tex` lines 729–734).
   - **Note**: The six infinite summation formulas apply the binomial expansion
     $(1 - z)^{-w} = \sum_{r = 0}^\infty \frac{(w)_r}{r!} z^r$, which requires $\lvert z\rvert < 1$
     when $w \notin -\mathbb{N}$.
   - **Counterexamples**: At $a = b_1 = b_2 = c_1 = c_2 = 1$, $t_1 = t_2 = t = 0$,
     $k_1 = k_2 = k = 1$, $x = y = 0$, and $z = 2$, all six series reduce to $\sum_{r = 0}^\infty
     2^r$ and diverge; proved in
     `not_summable_discreteAppellF2₁_shift_{a,b₁,b₂}_at_two` and
     `not_summable_discreteAppellF2₂_shift_{a,b₁,b₂}_at_two`
     (`Papers/arxiv_2401_06501/SummationFormulas.lean`).
   - **Formalization**: Proved as `HasSum` and `tsum` identities under `‖z‖ < 1` in
     `SummationFormulas.lean`, and extended across $a \in -\mathbb{N}$, $b_1, b_2 \in -\mathbb{N}$,
     mixed, zero-step, and shifted analytic domains in `SummationFormulasBranches.lean` and
     `SummationFormulasSecondBranches.lean`.

6. **Spurious $y$-sum in the $c_1 - s$ multi-step contiguous recursions**
   - **Location**: `arXiv:2401.06501v1`, Section 5 (Theorem 5.1, Eq. (5.5), `main.tex`
     lines 434–437) and Section 6.4 (Eq. (6.21), `main.tex` lines 754–757).
   - **Note**: The fifth multi-step recursion shifts $c_1$ to $c_1 - s$ and prints an extra
     $y$-sum involving $(-1)^k (-t_2)_k a b_2 y$ (or $(-1)^k (-t)_k a b_2 y$) divided by
     $(c_1 - r)(c_1 - r + 1)$. Because $(c_1)_m$ depends only on the summation index $m$ of $x^m$,
     the shift $\mathcal{F}_2^{(i)}(c_1 - 1) - \mathcal{F}_2^{(i)}(c_1)$ vanishes at $x = 0$,
     whereas the extra $y$-sum does not vanish at $x = 0, y \neq 0$.
   - **Counterexamples**: At $s = 1$, $a = b_1 = b_2 = c_2 = t_1 = t_2 = t = k = 1$, $c_1 = 3$,
     $x = 0$, $y = 1/4$ (with $\lvert x\rvert + \lvert y\rvert = 1/4 < 1$), LHS is $5/4$ while the
     printed RHS is $31/24$; proved in
     `discreteAppellF2₁_printed_recursion_sub_c₁_counterexample`
     (`Papers/arxiv_2401_06501/DifferentialRecursionsFirst.lean`) and
     `discreteAppellF2₂_printed_recursion_sub_c₁_counterexample`
     (`Papers/arxiv_2401_06501/DifferentialRecursionsSecond.lean`).
   - **Formalization**: Omitting the spurious $y$-sum gives the exact identities
     `discreteAppellF2₁_recursion_sub_c₁` and `discreteAppellF2₂_recursion_sub_c₁` (extended to
     $a \in -\mathbb{N}$, $b_1, b_2 \in -\mathbb{N}$, and $\lvert x\rvert + \lvert y\rvert < 1$ in
     the `DifferentialRecursions*Branches.lean` companions).

### Minor Typographical Slips in Compiled Source

- **Section 2 (Eq. (2.6), `main.tex` line 117)**: The displayed expansion of $\lvert \mathcal{A}_{m, n} x^m
  y^n \rvert$ writes $(-t_1)_{mk} (-t_2)_{nk}$ for $(-1)^{m k_1} (-t_1)_{m k_1} (-1)^{n k_2}
  (-t_2)_{n k_2}$ (missing sign factors and subscripts on $k_1, k_2$).
- **Section 2.2 (Eq. (2.17), `main.tex` line 233)**: Inside the proof of Theorem 2.1, the
  displayed integrand writes $(u y)^n$ instead of $(v y)^n$ and $m!, n!$ instead of $m! \, n!$.
- **Section 3 (Eqs. (3.11)–(3.12), `main.tex` lines 348, 352–356)**: The proof of Eq. (3.1)
  (Theorem 3.1) writes $c$ for $c_1$ on line 348; the proof of Eq. (3.5) (Theorem 3.1) writes a
  single $k$ for $k_1, k_2$ and $(m + n)k$ for $m k_1 + n k_2$, and drops the shifts in
  $(-t_1)_{mk}$ on lines 354–356.
- **Section 4 (Theorem 4.1, Eq. (4.2) and proof Eqs. (4.6), (4.10), `main.tex` lines 370, 384, 411)**:
  Eq. (4.2) (line 370) prints $\mathcal{F}_1^{(1)}$ for $\mathcal{F}_2^{(1)}$; Eq. (4.6) (line 384)
  prints $(1 - b_1 + s)_{r - s}$ for $(1 - b_1 - r)_{r - s}$ (used correctly on line 386);
  Eq. (4.10) (line 411) prints $k$ for $k_1, k_2$.
- **Section 5 (Theorem 5.1, Eqs. (5.1)–(5.5), and Eq. (5.74), `main.tex` lines 420–437, 556)**:
  Eqs. (5.1)–(5.5) (lines 420–437) use a single $k$ in place of $k_1, k_2$ starting from line 421
  (Eq. (5.1)), while line 420 states $k_1, k_2$ (our formalization keeps general $k_1, k_2$ for
  Eqs. (5.1)–(5.2) and $k_1$ for Eqs. (5.3)–(5.5)); Eq. (5.74) (line 556) prints
  $\mathcal{F}_1^{(1)}(b_2 - 1)$ for $\mathcal{F}_2^{(1)}(b_2 - 1)$.
- **Section 6 (Eqs. (6.4)–(6.5), `main.tex` lines 641, 645)**: The right-hand sides of the confluence limits of
  $\mathcal{F}_2^{(2)}$ print $\psi_1^{(1)}$ and $\psi_2^{(1)}$ instead of the functions
  $\psi_1^{(2)}$ and $\psi_2^{(2)}$ defined in Eq. (6.3) (lines 633–638).
- **Section 6.3 (Theorem 6.2, Eqs. (6.17) and (6.20), `main.tex` lines 724, 726, 734)**:
  Eq. (6.17) (lines 724 and 726) retains copy-paste variables $(-t_1)_{sk}$, $t_2$, and
  $(-t_2)_{sk}$ instead of $(-t)_{sk}$ and omitting $t_2$ in $\mathcal{F}_2^{(2)}$; Eq. (6.20)
  (line 734) prints $\mathcal{F}_2^{(1)}$ (with 9 arguments) instead of $\mathcal{F}_2^{(2)}$.
- **Section 6.4 (Eq. (6.79), `main.tex` line 824)**: The third combined difference-differential recursion
  prints $\mathcal{F}_1^{(1)}(b_2 - 1)$ instead of $\mathcal{F}_2^{(2)}(b_2 - 1)$.

## Source & Attribution

- **Title**: *On the discrete analogues of Appell function $F_2$*
- **Author(s)**: Ravi Dwivedi, Vivek Sahai
- **Copyright**: Copyright © 2024 Ravi Dwivedi, Vivek Sahai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.06501 (`arXiv:2401.06501`, formalized version
  `arXiv:2401.06501v1`, dated `2024-01-12`); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  (including Formalization Notes) are an AI-generated mathematical formalization adapted from the source
  preprint. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Scope

The formalization covers all compiled sections (Sections 1–7) of
`main.tex` under standard Lean axioms, built directly on canonical
shared carriers: `Hypergeometric.appellF2` and `Hypergeometric.summable_norm_appellF2Term` from
`PaperLib.Analysis.SpecialFunctions.Appell`; `Hypergeometric.kampeDeFeriet` from
`PaperLib.Analysis.SpecialFunctions.Hypergeometric.Appell`; `DiscreteDiff.backShift`,
`DiscreteDiff.discreteTheta`, `DiscreteDiff.fwdDiff_neg_one_pow_ascPochhammer`,
`Hypergeometric.ascPochhammer_eval_mul_nat`, `Complex.Gamma_add_nat_eq_Gamma_mul_ascPochhammer`,
`Complex.integrableOn_exp_neg_mul_cpow_mul_pow`, and
`Complex.integral_exp_neg_mul_cpow_mul_pow_eq` from
`PaperLib.Analysis.SpecialFunctions.Hypergeometric.DiscreteEuler`; `fwdDiff` from
`Mathlib.Algebra.Group.ForwardDiff`; plus `Polynomial.ascPochhammer`, `Complex.Gamma`,
`Complex.betaIntegral`, `deriv`, and `iteratedDeriv`. Algebraic difference, differential,
summation, and recursion theorems are proved on the polynomial-terminating discrete parameter
domain $t_1, t_2, t \in \mathbb{N}$ with positive steps $k_1, k_2, k \ge 1$ and extended across
all remaining valid branches: arbitrary complex $t_1, t_2, t$ on the terminating hypergeometric
branches $a \in -\mathbb{N}$ and $b_1, b_2 \in -\mathbb{N}$ (plus mixed $b_1 \in -\mathbb{N}
\land t_2 \in \mathbb{N}$ and $t_1 \in \mathbb{N} \land b_2 \in -\mathbb{N}$), zero-step
branches $k_1, k_2, k = 0$, and convergent analytic domains ($\lvert x\rvert + \lvert y\rvert < 1$,
shifted binomial disks $\lvert z\rvert < 1$, and diagonal domains $\lvert x\rvert + \lvert xy\rvert < 1$,
$\lvert xy\rvert + \lvert y\rvert < 1$, with `Complex.slitPlane` for principal-branch complex
powers). Six statement discrepancies in the compiled
preprint—concerning the convergence domain for non-terminating $t_1, t_2, t$, a spurious factor $k$
in Section 6 difference-differential equations, omitted integrability and convergence hypotheses in
Euler Beta and Laplace-Gamma integrals, the distinction between $\theta^r, \phi^r$ and
$x^r (\partial/\partial x)^r, y^r (\partial/\partial y)^r$ for $r \ge 2$, the condition
$\lvert z\rvert < 1$ on infinite generating-function sums, and a spurious $y$-sum in the
$c_1 - s$ multi-step recursions—are formalized via both explicit counterexamples under all
standing paper hypotheses and amended theorems; see [Formalization Notes](#formalization-notes). Commented-out LaTeX
draft blocks excluded from the compiled paper are not part of the formalization.

## Module Structure

- **`Papers/arxiv_2401_06501/Defs.lean`**: Pochhammer splitting helpers (using
  `Hypergeometric.ascPochhammer_eval_mul_nat`), list-indexed Kampé de Fériet adapter, definitions of
  `discreteAppellF2₁`, `discreteAppellF2₂`, `discreteAppellF2₃`, and the discrete Humbert
  functions $\psi_1^{(1)}, \psi_2^{(1)}, \psi_1^{(2)}, \psi_2^{(2)}$, plus special-value
  reductions to `Hypergeometric.appellF2` and `kampeDeFeriet`.
- **`Papers/arxiv_2401_06501/Operators.lean`**: Differential Euler operators ($\theta, \phi$),
  shifted operators, lattice locality and iteration lemmas for canonical `fwdDiff`,
  `DiscreteDiff.backShift`, and `DiscreteDiff.discreteTheta`, finite-sum termination reductions for
  $t_1, t_2, t \in \mathbb{N}$ and $a \in -\mathbb{N}$, and bivariate polynomial differentiation
  lemmas.
- **`Papers/arxiv_2401_06501/ConvergenceAndLimits.lean`**: Classical $\lvert x\rvert + \lvert y\rvert < 1$
  absolute convergence (`Summable`), divergence counterexamples at $t = -1$, and Humbert confluence
  limits as $\varepsilon \to 0$.
- **`Papers/arxiv_2401_06501/BranchHelpers.lean`**: Box-polynomial truncation identities for
  $b_1, b_2 \in -\mathbb{N}$ and mixed parameters, plus univariate and bivariate power-series
  analytic calculus and operator-commutation helpers on $\lvert x\rvert + \lvert y\rvert < 1$ and
  diagonal domains.
- **`Papers/arxiv_2401_06501/DifferenceEquations.lean`**: Section 2.1 difference equations for
  `discreteAppellF2₁`, repaired Section 6 difference-differential equations for `discreteAppellF2₂`,
  and `k = 2` counterexamples to the printed equations.
- **`Papers/arxiv_2401_06501/IntegralRepresentations.lean`**: Euler Beta double-integral and
  Laplace-Gamma single-integral representations for `discreteAppellF2₁` and `discreteAppellF2₂`,
  along with counterexamples witnessing the omitted integrability and hypergeometric convergence
  hypotheses.
- **`Papers/arxiv_2401_06501/IntegralRepresentationsHelpers.lean`**: Shared dominated-convergence,
  Fubini/integral-series interchange, and parameter-splitting helpers for Beta and Laplace-Gamma
  integrals.
- **`Papers/arxiv_2401_06501/IntegralRepresentationsBranches.lean`**: Terminating ($a \in -\mathbb{N}$,
  $b_1, b_2 \in -\mathbb{N}$, mixed), zero-step ($k_1, k_2, k = 0$), and convergent analytic
  ($\lvert x\rvert + \lvert y\rvert < 1$) companions for all Euler Beta and Laplace-Gamma integrals
  in Sections 2.2 and 6.1.
- **`Papers/arxiv_2401_06501/DifferentialFormulas.lean`**: Higher-order forward-difference
  formulas in $t_1, t_2$, first-order $(\theta, \phi)$ identities, repaired all-order
  $x^r (\partial/\partial x)^r$ and $y^r (\partial/\partial y)^r$ formulas with $r = 2$
  counterexamples, and weighted $r$-th derivative identities.
- **`Papers/arxiv_2401_06501/DifferentialFormulasBranches.lean`**: Terminating ($a \in -\mathbb{N}$,
  $b_1, b_2 \in -\mathbb{N}$, mixed) companions for Section 3 difference-differential and weighted
  derivative formulas of `discreteAppellF2₁`.
- **`Papers/arxiv_2401_06501/DifferentialFormulasAnalyticBranches.lean`**: Zero-step ($k_i = 0$) and
  convergent analytic ($\lvert x\rvert + \lvert y\rvert < 1$ and diagonal domains) companions for
  Section 3 formulas of `discreteAppellF2₁`.
- **`Papers/arxiv_2401_06501/DifferentialFormulasSecondBranches.lean`**: Terminating ($a \in -\mathbb{N}$,
  $b_1, b_2 \in -\mathbb{N}$), zero-step ($k = 0$), and convergent analytic companions for Section
  6.2 differential formulas of `discreteAppellF2₂`.
- **`Papers/arxiv_2401_06501/SummationFormulas.lean`**: Finite Chu-Vandermonde shift summation
  formulas and infinite generating-function sums on `‖z‖ < 1`, plus `z = 2` divergence
  counterexamples.
- **`Papers/arxiv_2401_06501/SummationFormulasBranches.lean`**: Section 4 summation companions for
  `discreteAppellF2₁` across $a \in -\mathbb{N}$, $b_1, b_2 \in -\mathbb{N}$, mixed cases,
  $k_1, k_2 = 0$, and shifted analytic domains.
- **`Papers/arxiv_2401_06501/SummationFormulasSecondBranches.lean`**: Section 6.3 summation
  companions for `discreteAppellF2₂` across $a \in -\mathbb{N}$, $b_1, b_2 \in -\mathbb{N}$,
  $k = 0$, and shifted analytic domains.
- **`Papers/arxiv_2401_06501/DifferentialRecursionsFirst.lean`**: Section 5 multi-step contiguous
  recursions for `discreteAppellF2₁` (with `c₁ - s` counterexample and repair), 10 first-order
  $(\theta, \phi)$ relations, and all 45 combined differential recursion relations.
- **`Papers/arxiv_2401_06501/DifferentialRecursionsFirstBranches.lean`**: Terminating ($a \in -\mathbb{N}$,
  $b_1, b_2 \in -\mathbb{N}$, arbitrary $t_1, t_2 \in \mathbb{C}$, $k_1, k_2 \in \mathbb{N}$)
  companions for the 5 multi-step and 10 first-order differential relations of `discreteAppellF2₁`.
- **`Papers/arxiv_2401_06501/DifferentialRecursionsFirstCombinedBranches.lean`**: Terminating
  ($a \in -\mathbb{N}$ and $b_1, b_2 \in -\mathbb{N}$) companions for all 45 combined differential
  recursions of `discreteAppellF2₁`.
- **`Papers/arxiv_2401_06501/DifferentialRecursionsFirstAnalyticBranches.lean`**: Zero-step
  ($k_i = 0$) and convergent analytic ($\lvert x\rvert + \lvert y\rvert < 1$) companions for all 5
  multi-step, 10 first-order, and 45 combined differential recursions of `discreteAppellF2₁`.
- **`Papers/arxiv_2401_06501/DifferenceRecursionsFirst.lean`**: Section 5 first-order and all 45
  combined $(\Theta_{t_1}, \Theta_{t_2})$ difference recursion relations for `discreteAppellF2₁`.
- **`Papers/arxiv_2401_06501/DifferenceRecursionsFirstBranches.lean`**: Section 5 $(\Theta_{t_1},
  \Theta_{t_2})$ first-order relations on $a \in -\mathbb{N}$ and $b_1, b_2 \in -\mathbb{N}$, plus
  all 45 combined difference recursions on $a \in -\mathbb{N}$.
- **`Papers/arxiv_2401_06501/DifferenceRecursionsFirstCombinedBranches.lean`**: Section 5 combined
  $(\Theta_{t_1}, \Theta_{t_2})$ difference recursions (45 formulas) on $b_1, b_2 \in -\mathbb{N}$.
- **`Papers/arxiv_2401_06501/DifferentialRecursionsSecond.lean`**: Section 6.4 multi-step
  contiguous recursions for `discreteAppellF2₂` (with `c₁ - s` counterexample and repair), 10
  first-order $(\theta, \phi)$ relations, and all 45 combined differential recursion relations.
- **`Papers/arxiv_2401_06501/DifferentialRecursionsSecondBranches.lean`**: Terminating ($a \in -\mathbb{N}$,
  $b_1, b_2 \in -\mathbb{N}$, arbitrary $t \in \mathbb{C}$, $k \in \mathbb{N}$) companions for the
  5 multi-step and 10 first-order differential relations of `discreteAppellF2₂`.
- **`Papers/arxiv_2401_06501/DifferentialRecursionsSecondCombinedBranches.lean`**: Terminating
  ($a \in -\mathbb{N}$ and $b_1, b_2 \in -\mathbb{N}$) companions for all 45 combined differential
  recursions of `discreteAppellF2₂`.
- **`Papers/arxiv_2401_06501/DifferentialRecursionsSecondAnalyticBranches.lean`**: Zero-step
  ($k = 0$) and convergent analytic ($\lvert x\rvert + \lvert y\rvert < 1$) companions for all 5
  multi-step, 10 first-order, and 45 combined differential recursions of `discreteAppellF2₂`.
- **`Papers/arxiv_2401_06501/DifferenceRecursionsSecond.lean`**: Section 6.4 first-order and all 17
  compiled $(\Theta_t, \theta, \phi)$ difference-differential recursion relations for
  `discreteAppellF2₂`.
- **`Papers/arxiv_2401_06501/DifferenceRecursionsSecondBranches.lean`**: Section 6.4 first-order
  and all 17 compiled $(\Theta_t, \theta, \phi)$ difference-differential recursions on both
  $a \in -\mathbb{N}$ and $b_1, b_2 \in -\mathbb{N}$ for `discreteAppellF2₂`.

## Verification

- Built library `Papers_arxiv_2401_06501` cleanly across all 28 modules with zero `sorry`s and
  zero warnings.
- Verified that all declarations depend strictly on standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`) using `lake exe axioms`.
- Verified `lake exe runLinter --no-build`, `lake exe module-system`, and `pre_commit.py` pass
  cleanly across all 28 modules.
