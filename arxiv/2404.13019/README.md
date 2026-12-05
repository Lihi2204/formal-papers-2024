# An Elementary Tauberian Proof of the Prime Number Theorem (`arXiv:2404.13019v1`)

This directory contains a Lean 4 formalization of Philippe Angot, *"An elementary Tauberian proof of
the Prime Number Theorem"* (`arXiv:2404.13019v1`), proved in Lean with standard axioms (`propext`,
`Classical.choice`, `Quot.sound`) and zero additional axioms or unproven hypotheses.

## Formalization Notes

### Source Statement and Proof Notes (`arXiv:2404.13019v1`)

This document records three mathematical notes encountered while formalizing Philippe Angot, *"An
elementary Tauberian proof of the Prime Number Theorem"* (`arXiv:2404.13019v1`, compiled source
`crmath_pnt_psd.tex`).

### 1. Pointwise vs. Uniform Interval Slow Decrease (`arXiv:2404.13019v1`, Section 2.1, Proposition 1, lines 440–480)

- **Source location**: `crmath_pnt_psd.tex` (`arXiv:2404.13019v1`),
  Section 2.1, Proposition 1, lines 440–446 and proof lines 469–480:
  > *"The 'slow decrease' property (6) of a function $u : [0, +\infty[ \to \mathbb{R}$ is
  > equivalent to the following one:*
  > $$\lim_{\lambda \to 1^+} \liminf_{x \to +\infty} \left(\inf_{x \le s \le \lambda x} \big(u(s) - u(x)\big)\right) \ge 0.\text{"}$$
- **Mathematical note**: The negation dualities (6) $\Leftrightarrow$ (8)
  and (7) $\Leftrightarrow$ (9), together with Schmidt's
  uniform-to-pointwise implication (7) $\Rightarrow$ (6), hold
  unconditionally for all $u : \mathbb{R} \to \mathbb{R}$. In the converse argument on lines
  469–480, however, the inequality $u(\lambda x_n) - u(x_n) \ge \inf_{x_n \le s \le \lambda x_n}
  (u(s) - u(x_n))$ bounds the interval infimum from above rather than from below (and selects
  $(x_n)$ independently of $\lambda$). Adding narrow downward-and-recovery spikes of logarithmic
  width $\asymp (k + 2)^{-1}$ and depth $1$ yields a continuous, nonnegative, locally integrable
  function $u$ on $[0, +\infty)$ whose pointwise lower limit `slowDecreaseLiminf u` converges to
  $0$ as $\lambda \to 1^+$ while its uniform interval lower limit `uniformSlowDecreaseLiminf u`
  converges to $-1$.
- **Lean counterexample and adjusted formulation** (`Papers/arxiv_2404_13019/SlowDecrease.lean` and
  `Papers/arxiv_2404_13019/LaplaceTauberian.lean`):
  - Counterexample satisfying continuity, nonnegativity, and local integrability on $[0, +\infty)$:
    `Papers.arxiv_2404_13019.exists_continuous_nonneg_isSlowlyDecreasingAtTop_not_uniform`.
  - Unconditional valid directions:
    `Papers.arxiv_2404_13019.isSlowlyDecreasingAtTop_iff_limsup_le_zero`,
    `Papers.arxiv_2404_13019.isUniformlySlowlyDecreasingAtTop_iff_limsup_le_zero`, and
    `Papers.arxiv_2404_13019.IsUniformlySlowlyDecreasingAtTop.isSlowlyDecreasingAtTop`.
  - Sharp repaired equivalence under controlled right-endpoint upper oscillation:
    `Papers.arxiv_2404_13019.isSlowlyDecreasingAtTop_iff_uniform_of_right_oscillation`.
  - Downstream impact: Lemma 2 and Theorem 1
    nevertheless hold unconditionally under Definition 1's pointwise
    condition `Papers.arxiv_2404_13019.IsSlowlyDecreasingAtTop u`, proved via a Seneta
    measure-overlap lemma producing uniform lower oscillation on shifted subintervals
    $[\lambda_1 x, \lambda_2 x]$ with $1 < \lambda_1 < \lambda_2$
    (`Papers.arxiv_2404_13019.IsSlowlyDecreasingAtTop.exists_uniform_sub_ge_Icc`).

### 2. Constant-Shift Reduction in the Proof of Theorem 1 (`arXiv:2404.13019v1`, Section 2.1, lines 749–756)

- **Source location**: `crmath_pnt_psd.tex` (`arXiv:2404.13019v1`),
  Section 2.1, proof of Theorem 1, lines 749–756:
  > *"by replacing $u(x)$ by $u(x) - \ell$ in (24) if necessary and using
  > (27), it suffices to study the case with $\ell = 0$ without loss of
  > generality. Accordingly, let now $\ell = 0$. With the positivity of $u$, Lemma 1
  > ensures with (25) that $\sigma(x) \to 0$ when
  > $x \to +\infty$."*
- **Mathematical note**: The statement of Theorem 1 holds unconditionally as written. In the proof,
  when $\ell > 0$, assuming $u(x) \ge 0$ yields $u(x) - \ell \ge -\ell$ rather than
  $u(x) - \ell \ge 0$, so neither the nonnegativity hypothesis of Lemma 1
  nor its single-cutoff inequality $0 \le T(t) \le e f(t)$
  holds for the shifted integrand $u - \ell$ (for example, for the monotone step function
  $u = \mathbf{1}_{(1, +\infty)}$ with $\ell = 1$ and $t = 1$, $u$ satisfies every hypothesis of
  Theorem 1 while $T_{u - 1}(1) = -1 < 0$ and $e f_{u - 1}(1) = 1 - e < -1 = T_{u - 1}(1)$;
  moreover, Lemma 1 itself fails without a lower bound on the integrand, as shown by
  $v(x) = x \cos x$).
- **Lean counterexample, sharpness witness, and unconditional proof**
  (`Papers/arxiv_2404_13019/LaplaceTauberian.lean`):
  - Counterexample satisfying every hypothesis of Theorem 1 for which the shifted function
    $u - \ell$ violates both nonnegativity and Lemma 1's cutoff inequality $0 \le T(t) \le e f(t)$:
    `Papers.arxiv_2404_13019.exists_isSlowlyDecreasingAtTop_shift_violates_cutoff_bound`.
  - Sign-changing sharpness witness for Lemma 1 without a lower bound:
    `Papers.arxiv_2404_13019.exists_continuous_abelLaplaceMean_tendsto_zero_not_cesaroMean`.
  - Unconditional Abel–Laplace-to-Cesàro convergence for $u \ge 0$ (via Karamata's one-sided
    polynomial approximation) and full unconditional Theorem 1 under the paper's exact hypotheses:
    `Papers.arxiv_2404_13019.tendsto_cesaroMean_of_tendsto_abelLaplaceMean` and
    `Papers.arxiv_2404_13019.tendsto_of_tendsto_abelLaplaceMean_of_isSlowlyDecreasingAtTop`.

### 3. Exponential Change of Variables and Slow Decrease (`arXiv:2404.13019v1`, Section 3, line 986 and Corollary 1, lines 995–1016)

- **Source location**: `crmath_pnt_psd.tex` (`arXiv:2404.13019v1`),
  Section 3, line 986 and Corollary 1, lines 995–1016:
  > *"Moreover, the positive function $\varphi : x \mapsto e^{-x} \alpha(x) = e^{-x} \psi(e^x)$ is
  > slowly decreasing as the function $x \mapsto \psi(x) / x$ from Lemma 3,
  > since the exponential $x \mapsto e^x$ is increasing."*
- **Mathematical note**: In Definition 1, slow decrease of $\varphi(x) = u(e^x)$
  tests multiplicative dilations $x \mapsto \lambda x$ ($\lambda \to 1^+$), which under $v = e^x$
  correspond to power dilations $v \mapsto v^\lambda$ rather than linear dilations
  $v \mapsto \lambda v$ (whereas linear dilations $v \mapsto \lambda v$ correspond to additive
  shifts $x \mapsto x + \log \lambda$). Consequently, monotonicity of $x \mapsto e^x$ and slow
  decrease of $v \mapsto F(v) / v$ for a monotone nondecreasing function $F$ satisfying
  $0 \le F(v) \le C v$ (the hypotheses used in Lemma 3) do not in general imply slow decrease of
  $x \mapsto e^{-x} F(e^x)$ (applied in Theorem 2 and Corollary 1),
  as demonstrated by the dyadic exponential staircase
  $F(v) = \mathbf{1}_{[e, +\infty)}(v) \exp\bigl(2^{\lfloor \log_2 \lfloor \log v \rfloor_+ \rfloor}\bigr)$.
- **Lean counterexample, sharp characterization, and unconditional Chebyshev results**
  (`Papers/arxiv_2404_13019/ChebyshevSlowDecrease.lean` and
  `Papers/arxiv_2404_13019/PrimeNumberTheorem.lean`):
  - Dyadic staircase counterexample satisfying monotonicity, vanishing on $(-\infty, 1]$,
    $0 \le F(v) \le v$ for $v \ge 1$, convergent Laplace transform on $(1, +\infty)$, and uniform
    slow decrease of $v \mapsto F(v) / v$, while `slowDecreaseLiminf` of
    $x \mapsto e^{-x} F(e^x)$ tends to $-1 < 0$ as $\lambda \to 1^+$:
    `Papers.arxiv_2404_13019.exists_monotone_linear_bdd_div_self_sdi_not_comp_exp_sdi`.
  - Exact power-dilation characterization of
    `Papers.arxiv_2404_13019.IsSlowlyDecreasingAtTop (u ∘ Real.exp)` and resulting elementary
    real-axis Tauberian deductions and equivalences for $\psi(x) \sim x$ (and Section 4's boundary
    non-vanishing $\zeta(z) \ne 0$ for $\mathrm{Re}\,z = 1$, $z \ne 1$):
    `Papers.arxiv_2404_13019.slowDecreaseLiminf_comp_exp`,
    `Papers.arxiv_2404_13019.isSlowlyDecreasingAtTop_comp_exp_iff`,
    `Papers.arxiv_2404_13019.isEquivalent_psi_id_of_isSlowlyDecreasingAtTop_exp_neg_mul_psiExp`,
    `Papers.arxiv_2404_13019.isEquivalent_psi_id_iff_isSlowlyDecreasingAtTop_exp_neg_mul_psiExp`,
    `Papers.arxiv_2404_13019.isEquivalent_psi_id_iff_powerSlowDecrease_psi_div_self`, and
    `Papers.arxiv_2404_13019.ne_zero_on_re_eq_one_of_isSlowlyDecreasingAtTop_exp_neg_mul_psiExp`.
  - Unconditional slow decrease of $x \mapsto e^{-x} \psi(e^x)$, unconditional Prime Number Theorem
    statements for $\psi(x)$ and $\pi(\lfloor x \rfloor_+)$, and unconditional boundary
    non-vanishing of $\zeta(z)$ on $\{z \in \mathbb{C} : \mathrm{Re}\,z = 1\} \setminus \{1\}$ in
    Lean with standard axioms:
    `Papers.arxiv_2404_13019.isSlowlyDecreasingAtTop_exp_neg_mul_psiExp`,
    `Papers.arxiv_2404_13019.isEquivalent_psi_id`,
    `Papers.arxiv_2404_13019.isEquivalent_primeCounting_div_log`, and
    `Papers.arxiv_2404_13019.ne_zero_on_re_eq_one`.

## Source & Attribution

- **Title**: An elementary Tauberian proof of the Prime Number Theorem
- **Author**: Philippe Angot
- **Copyright**: Copyright © 2024 Philippe Angot (retained under the source license)
- **Source**: <https://arxiv.org/abs/2404.13019> (formalized version: `arXiv:2404.13019v1`, 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical summary <https://creativecommons.org/licenses/by/4.0/>, full legal code <https://creativecommons.org/licenses/by/4.0/legalcode>
- **Disclaimer of Warranties**: The original source work is provided on an "as-is" and "as-available" basis without warranties or conditions of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2404_13019/` (together with `Papers/arxiv_2404_13019.lean`, and `README.md`) constitute an AI-generated formalization adapted from `arXiv:2404.13019v1`, translating the mathematical definitions, statements, and proofs into machine-checked Lean 4 code. No endorsement by, or affiliation with, the original author or copyright holder is implied.

## Mathematical Scope

Every definition, proposition, lemma, theorem, corollary, and numbered identity in Sections 1–4 of
`arXiv:2404.13019v1` is formalized in Lean with standard axioms (`propext`, `Classical.choice`,
`Quot.sound`), together with formalization notes and sharp characterizations documented in
[Formalization Notes](#formalization-notes). Because the exponential change-of-variables step in Section 3 (line 986)
does not follow from monotonicity of $x \mapsto e^x$ and slow decrease of $v \mapsto \psi(v) / v$
alone (`## Formalization Notes` §3), `PrimeNumberTheorem.lean` formalizes the paper's elementary real-axis
Tauberian deduction of $\psi(x) \sim x$, $\pi(\lfloor x \rfloor_+) \sim x / \log x$,
$\psi(y) - \psi(x) = (y - x) + o(y)$ ($y \ge x \to +\infty$), and Section 4's boundary
non-vanishing $\zeta(z) \ne 0$ ($\mathrm{Re}\,z = 1$, $z \ne 1$) explicitly from slow decrease of
$x \mapsto e^{-x} \psi(e^x)$ (yielding exact real-axis Tauberian equivalences), and also
instantiates the unconditional Prime Number Theorem, slow decrease of $x \mapsto e^{-x} \psi(e^x)$,
and boundary non-vanishing of $\zeta(z)$ on $\{z \in \mathbb{C} : \mathrm{Re}\,z = 1\} \setminus \{1\}$
in Lean with standard axioms:

1. **Prime-counting functions and Chebyshev equivalence (Section 1)**:
   - Prime-power characterization of von Mangoldt's function $\Lambda(n)$, finite-sum formulas for
     $\pi(\lfloor x \rfloor_+) = \sum_{p \le x} 1$ and
     $\psi(x) = \sum_{n \le x} \Lambda(n) = \sum_{p^k \le x} \log p$, and elementary Chebyshev
     linear/$O$-bounds $\psi(x) \le C x$, $\psi(x) = O(x)$, and
     $\pi(\lfloor x \rfloor_+) = O(x / \log x)$.
   - Elementary Abel-summation proof (splitting at $\sqrt{x}$ without appealing to the Prime Number
     Theorem) that $\pi(\lfloor x \rfloor_+) / (x / \log x) - \psi(x) / x \to 0$ as $x \to +\infty$,
     yielding the equivalence $\pi(\lfloor x \rfloor_+) \sim c x / \log x \iff \psi(x) \sim c x$ for
     every $c \ne 0$.

2. **Slow decrease and real-axis Abel–Laplace / Wiener–Ikehara Tauberian theorems (Section 2)**:
   - Pointwise slow decrease (`Papers.arxiv_2404_13019.IsSlowlyDecreasingAtTop`, Definition 1) and Schmidt's
     uniform interval slow decrease (`Papers.arxiv_2404_13019.IsUniformlySlowlyDecreasingAtTop`, Proposition 1)
     valued in `EReal`, negation dualities between `liminf` and `limsup` forms, unconditional proof
     that uniform slow decrease implies pointwise slow decrease, a continuous nonnegative locally
     integrable counterexample to the converse, and a sharp repaired equivalence under controlled
     right-endpoint upper oscillation.
   - Cutoff kernel truncation bound and Tauberian implication from $f(0^+) = 0$ to $\sigma(x) \to 0$
     for nonnegative locally integrable $u$ (Lemma 1), paired with the smooth sign-changing
     sharpness witness $v(x) = x \cos x$.
   - Unconditional Cesàro Tauberian inversion under pointwise slow decrease (Lemma 2), proved via a
     Seneta measure-overlap uniform lower-oscillation lemma on shifted dilation subintervals
     $[\lambda_1 x, \lambda_2 x]$ ($1 < \lambda_1 < \lambda_2$), and unconditional Abel–Laplace
     Tauberian inversion for nonnegative locally integrable slowly decreasing functions (Theorem 1)
     combining Karamata's polynomial-squeeze theorem with Lemma 2 (paired with a step-function
     counterexample showing that shifting $u$ by $\ell > 0$ violates Lemma 1's cutoff inequality).
   - Unconditional generalized Wiener–Ikehara theorem on the real axis (Theorem 2): if $\alpha \ge
     0$ is locally integrable on $[0, +\infty)$, $g(s) = \int_0^{+\infty} \alpha(x) e^{-s x}\,dx$
     converges for $s > \mu$ with $\lim_{s \to \mu^+} \bigl(g(s) - A / (s - \mu)\bigr) = \ell$, and
     $x \mapsto e^{-\mu x} \alpha(x)$ is slowly decreasing, then $e^{-\mu x} \alpha(x) \to A$ (and
     $\alpha(x) \sim A e^{\mu x}$ when $A \ne 0$).

3. **Real-axis $\zeta(s)$ asymptotics, Chebyshev slow decrease, and Tauberian synthesis (Sections
   3–4)**:
   - Elementary slow decrease of $x \mapsto \psi(x) / x$ from monotonicity of $\psi$ and $\psi(x)
     \le C x$ (Lemma 3).
   - Real-axis Dirichlet series `Papers.arxiv_2404_13019.realZeta`, Euler product over ordered primes $p_k$,
     series-integral bounds $(s - 1)^{-1} \le \zeta(s) \le 1 + (s - 1)^{-1}$, Laurent expansion
     $\zeta(s) = (s - 1)^{-1} + \gamma + O(s - 1)$ as $s \to 1^+$, logarithmic derivative series
     $-\zeta'(s) / \zeta(s) = \sum_{n=1}^{+\infty} \Lambda(n) n^{-s}$, Laplace–Mellin identity
     $g(s) = -\zeta'(s) / (s \zeta(s))$ for $\alpha(x) = \psi(e^x)$, and pole residue limit
     $\lim_{s \to 1^+} \bigl(g(s) - (s - 1)^{-1}\bigr) = -(1 + \gamma)$.
   - Direct real-axis Tauberian deduction of $e^{-x} \psi(e^x) \to 1$, $\psi(x) \sim x$, and
     $\pi(\lfloor x \rfloor_+) \sim x / \log x$ from slow decrease of $x \mapsto e^{-x} \psi(e^x)$,
     exact power-dilation characterization of `Papers.arxiv_2404_13019.IsSlowlyDecreasingAtTop (u ∘ Real.exp)` paired with
     a dyadic exponential staircase counterexample showing that slow decrease of $v \mapsto F(v)/v$
     for monotone linearly bounded $F$ does not in general imply slow decrease of $x \mapsto e^{-x}
     F(e^x)$, ordered-pair asymptotic $\psi(y) - \psi(x) = (y - x) + o(y)$ as $y \ge x \to +\infty$
     (Corollary 1), direct deduction of $\zeta(z) \ne 0$ on
     $\{z \in \mathbb{C} : \mathrm{Re}\,z = 1\} \setminus \{1\}$ from $\psi(x) \sim x$ (Section 4),
     and unconditional instantiations in Lean with standard axioms.

## Module Mapping

| Source section (`arXiv:2404.13019v1`) | Lean module | Key formalized declarations |
|:--- |:--- |:--- |
| Section 2.1 (Def. 1, Footnote 2, Prop. 1) | `SlowDecrease.lean` | `Papers.arxiv_2404_13019.slowDecreaseLiminf`, `Papers.arxiv_2404_13019.IsSlowlyDecreasingAtTop`, `Papers.arxiv_2404_13019.uniformSlowDecreaseLiminf`, `Papers.arxiv_2404_13019.IsUniformlySlowlyDecreasingAtTop`, `Papers.arxiv_2404_13019.IsUniformlySlowlyDecreasingAtTop.isSlowlyDecreasingAtTop`, `Papers.arxiv_2404_13019.exists_continuous_nonneg_isSlowlyDecreasingAtTop_not_uniform`, `Papers.arxiv_2404_13019.isSlowlyDecreasingAtTop_iff_uniform_of_right_oscillation` |
| Section 2.1 (Lemmas 1–2, Thm. 1); Section 2.2 (Thm. 2) | `LaplaceTauberian.lean` | `Papers.arxiv_2404_13019.cesaroMean`, `Papers.arxiv_2404_13019.abelLaplaceMean`, `Papers.arxiv_2404_13019.laplaceCutoffKernel`, `Papers.arxiv_2404_13019.tendsto_cesaroMean_zero_of_abelLaplaceMean_zero`, `Papers.arxiv_2404_13019.IsSlowlyDecreasingAtTop.exists_uniform_sub_ge_Icc`, `Papers.arxiv_2404_13019.tendsto_of_tendsto_cesaroMean_of_isSlowlyDecreasingAtTop`, `Papers.arxiv_2404_13019.tendsto_of_tendsto_abelLaplaceMean_of_isSlowlyDecreasingAtTop`, `Papers.arxiv_2404_13019.exists_isSlowlyDecreasingAtTop_shift_violates_cutoff_bound`, `Papers.arxiv_2404_13019.realLaplace`, `Papers.arxiv_2404_13019.tendsto_exp_neg_mul_of_realLaplace_pole`, `Papers.arxiv_2404_13019.isEquivalent_of_realLaplace_pole` |
| Section 1; Section 3 ($\zeta(s)$ and $g(s)$ analysis) | `ZetaReal.lean` | `Papers.arxiv_2404_13019.primeCounting_floor_eq_sum_prime_Icc`, `Papers.arxiv_2404_13019.psi_eq_sum_vonMangoldt_Icc_one`, `Papers.arxiv_2404_13019.exists_pos_psi_le_mul_self`, `Papers.arxiv_2404_13019.isBigO_psi_id_atTop`, `Papers.arxiv_2404_13019.isBigO_primeCounting_div_log_atTop`, `Papers.arxiv_2404_13019.tendsto_primeCounting_div_x_div_log_sub_psi_div`, `Papers.arxiv_2404_13019.isEquivalent_primeCounting_div_log_iff_isEquivalent_psi_id`, `Papers.arxiv_2404_13019.realZeta`, `Papers.arxiv_2404_13019.realZeta_eq_tprod_nth_prime`, `Papers.arxiv_2404_13019.isBigO_realZeta_sub_one_div_sub_eulerMascheroni`, `Papers.arxiv_2404_13019.psiExp`, `Papers.arxiv_2404_13019.psiLaplace`, `Papers.arxiv_2404_13019.psiLaplace_eq_neg_deriv_realZeta_div`, `Papers.arxiv_2404_13019.tendsto_psiLaplace_sub_one_div` |
| Section 3 (Lemma 3, line 986 analysis, Cor. 1 filter) | `ChebyshevSlowDecrease.lean` | `Papers.arxiv_2404_13019.psi_div_sub_psi_div`, `Papers.arxiv_2404_13019.isSlowlyDecreasingAtTop_psi_div_self`, `Papers.arxiv_2404_13019.powerSlowDecreaseLiminf`, `Papers.arxiv_2404_13019.isSlowlyDecreasingAtTop_comp_exp_iff`, `Papers.arxiv_2404_13019.exists_monotone_linear_bdd_div_self_sdi_not_comp_exp_sdi`, `Papers.arxiv_2404_13019.atTopOrderedPair`, `Papers.arxiv_2404_13019.eventually_atTopOrderedPair`, `Papers.arxiv_2404_13019.isLittleO_sub_sub_of_isEquivalent_id` |
| Section 1 (PNT); Section 3 (Tauberian synthesis, Cor. 1); Section 4 | `PrimeNumberTheorem.lean` | `Papers.arxiv_2404_13019.psiLaplace_eq_realLaplace`, `Papers.arxiv_2404_13019.tendsto_exp_neg_mul_psiExp_of_isSlowlyDecreasingAtTop`, `Papers.arxiv_2404_13019.isEquivalent_psi_id_of_isSlowlyDecreasingAtTop_exp_neg_mul_psiExp`, `Papers.arxiv_2404_13019.isEquivalent_primeCounting_div_log_of_isSlowlyDecreasingAtTop_exp_neg_mul_psiExp`, `Papers.arxiv_2404_13019.isEquivalent_psi_id_iff_isSlowlyDecreasingAtTop_exp_neg_mul_psiExp`, `Papers.arxiv_2404_13019.isEquivalent_psi_id_iff_powerSlowDecrease_psi_div_self`, `Papers.arxiv_2404_13019.ne_zero_on_re_eq_one_of_isEquivalent_psi_id`, `Papers.arxiv_2404_13019.isEquivalent_primeCounting_div_log`, `Papers.arxiv_2404_13019.isEquivalent_psi_id`, `Papers.arxiv_2404_13019.isSlowlyDecreasingAtTop_exp_neg_mul_psiExp`, `Papers.arxiv_2404_13019.isLittleO_psi_sub_psi_sub`, `Papers.arxiv_2404_13019.ne_zero_on_re_eq_one`, `Papers.arxiv_2404_13019.differentiableAt_and_ne_zero_on_re_eq_one`, `Papers.arxiv_2404_13019.psiExp_realLaplace_tauberian_joint_witness` |

See [Formalization Notes](#formalization-notes) for formalization notes on Proposition 1, the proof reduction in
Theorem 1, and the exponential change-of-variables step in Section 3.
