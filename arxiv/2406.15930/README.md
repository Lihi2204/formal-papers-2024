# Irrationality of the Deformed Euler Numbers $\mathrm{e}_{s,t,u}$

Lean 4 formalization of Ronald Orozco López, *Irrationality of the Deformed Euler Numbers
$\mathrm{e}_{s,t,u}$* (`arXiv:2406.15930`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero additional axioms and zero `sorry`s.

## Formalization Notes

The following notes record discrepancies observed while formalizing the compiled source
`main.tex` (`arXiv:2406.15930`). Each note cites the exact
compiled location and pairs a compiling counterexample satisfying the paper's standing assumptions
with the formalized repair.

### 1. Elliptic Sine Formula, Fibotorial, and Fibonomial Geometric Base (Section 2.1, L126–129, L263–270)

* **Compiled source:** With $a = s^2$, $b = -4t$, and $\Delta = s^2 + 4t < 0$, the elliptic displays
  write $(b / 4)^n$ in $\{n\}_{\sqrt{a}, -b/4}$ (`main.tex` L127), $(b / 4)^{\binom{n+1}{2}}$ in
  $\{n\}_{\sqrt{a}, -b/4}!$ (`main.tex` L265), and $(b / 4)^{k(n-k)}$ in the elliptic Fibonomials
  (`main.tex` L269).
* **Mathematical note:** The characteristic roots in the elliptic regime have modulus
  $\sqrt{b / 4} = \sqrt{-t}$ rather than $b / 4 = -t$, so the geometric base is $\sqrt{-t}$ (and
  in the normalized term formula `(2 / √(b - a)) * (√(b / 4))^n * sin(n θ)` the factor
  $\sqrt{-t}^{n-1} \cdot (\sqrt{b - a}/(2\sqrt{-t}))^{-1}$ simplifies to
  $(2 / \sqrt{b - a}) (\sqrt{b / 4})^n$).
* **Counterexample & repair:** At $(s, t) = (1, -2)$ ($a = 1$, $b = 8$) and $n = 1$,
  `counterexample_elliptic_exponent_one_neg_two` (`GeneralizedFibonacci.lean`) proves that
  $\{1\}_{1,-2} = 1$ differs from $(2 / \sqrt{7}) \cdot 2^1 \cdot \sin\theta$. The corrected
  identities are proved in `genFib_elliptic_eq_sin`, `genFibFactorial_elliptic`, and
  `fibonomial_elliptic`.

### 2. Parabolic Strict Monotonicity Threshold (Section 2.1, L246)

* **Compiled source:** Taking $t < 0$ in `eqn_fibo_dege`, the text states that
  $\lvert \{n\}_{\pm 2\sqrt{a}, -a} \rvert$ with $a = -t > 0$ is strictly increasing.
* **Mathematical note:** $\lvert \{n\}_{\pm 2\sqrt{a}, -a} \rvert = n \cdot a^{(n-1)/2}$ is strictly
  increasing on $\mathbb{N}$ if and only if $a \ge 1$; for $0 < a < 1$ the exponential decay
  eventually decreases terms below $1$.
* **Counterexample & repair:** `counterexample_parabolic_strictMono_one_sixteenth`
  (`EulerEstimates.lean`) witnesses the failure at $a = 1 / 16 > 0$, and
  `strictMono_abs_genFib_parabolic_iff` / `strictMono_abs_genFib_neg_parabolic_iff`
  (`DeformedExponential.lean`) prove the sharp $a \ge 1$ equivalence.

### 3. Small-Index Thresholds in `lemma_prop_nst` (Section 2.1, L198–206)

* **Compiled source:** For $s, t \in \mathbb{Z}$ with $s \ne 0$, $\Delta > 0$, and $\lvert q \rvert \ne 1$,
  Lemma 2 (`lemma_prop_nst`) asserts: (1) $\{n\}_{\lvert s \rvert, t}$ is strictly increasing;
  (2) if $\lvert s \rvert + t > 1$ with $\lvert s \rvert \ge 1$, then
  $\{n + 1\}_{\lvert s \rvert, t} > \{n\}_{\lvert s \rvert, t} + 1$ for all $n \ge 2$; and
  (3) under the same hypotheses, $n \le \{n\}_{\lvert s \rvert, t}$.
* **Mathematical note:** For $\lvert s \rvert = 1$ and $t = 1$ (Fibonacci numbers), all stated
  hypotheses hold ($\Delta = 5 > 0$, $\lvert q \rvert \ne 1$, $\lvert s \rvert + t = 2 > 1$), yet
  $\{1\}_{1,1} = \{2\}_{1,1} = 1$ fails strict increase at $n = 1$;
  $\{3\}_{1,1} = 2 = \{2\}_{1,1} + 1$ and $\{4\}_{1,1} = 3 = \{3\}_{1,1} + 1$ fail part (2) at
  $n = 2, 3$; and $\{n\}_{1,1} < n$ for $n = 2, 3, 4$ fails part (3).
* **Counterexample & repair:** `counterexample_lemma_prop_nst_fib` (`Fibotorials.lean`) proves
  every small-index failure at $(s, t) = (1, 1)$. Sharp thresholds valid across all integer
  hyperbolic parameters are proved in `strictMono_genFib_abs_of_two_le` ($\lvert s \rvert \ge 2$),
  `strictMonoOn_genFib_abs` (monotone on $\mathbb{N}$ and strictly increasing on $[2, \infty)$),
  `genFib_abs_add_one_lt_succ` ($n \ge 4$, matching the proof's $n \ge 5$ case split for
  $\lvert s \rvert = 1$), `le_genFib_abs_of_five_le` ($n \ge 5$), and `lt_genFib_abs_of_six_le`
  ($n \ge 6$).

### 4. Disjunction Overlap in Theorem 1 Part 3 (`theo_exp_conv`, Section 2.2, L306)

* **Compiled source:** Theorem 1 Part 3 (`theo_exp_conv`) states that $\exp_{s,t}(z, u)$ converges
  only in $z = 0$ when either $u > \lvert \varphi_{s,t} \rvert$ or $u > \lvert \varphi'_{s,t} \rvert$.
* **Mathematical note:** Without specifying the corresponding $\lvert q \rvert$-regime, when
  $0 < \lvert q \rvert < 1$ and $\lvert \varphi'_{s,t} \rvert < u < \lvert \varphi_{s,t} \rvert$, the
  point $(q, u)$ lies in $E_1$ so $\exp_{s,t}(z, u)$ is entire rather than convergent only at $0$.
* **Counterexample & repair:** `counterexample_theo_exp_conv_part3_or` (`DeformedExponential.lean`)
  exhibits $(s, t) = (1, 1)$ and $u = 1$, where $\lvert \varphi'_{1,1} \rvert < 1$ yet
  $\exp_{1,1}(z, 1)$ is entire and summable at $z = 1$. The sharp criterion is
  $\max(\lvert \varphi_{s,t} \rvert, \lvert \varphi'_{s,t} \rvert) < \lVert u \rVert$
  (`summable_deformedExpTerm_iff_eq_zero_of_gt_max` and `gt_max_iff_qRatio_gt`).

### 5. Regime Swap Between $E_{12}^*$ and $E_{21}^*$ (Section 3.1, L379–385)

* **Compiled source:** $E_{12}^*$ intersects $E_1$ ($0 < \lvert q \rvert < 1$) with
  $(t, s) \in (-\infty, -1) \times (t - 1, -2\sqrt{-t}]$, while $E_{21}^*$ intersects $E_2$
  ($\lvert q \rvert > 1$) with $(t, s) \in (-\infty, -1) \times [2\sqrt{-t}, 1 - t)$.
* **Mathematical note:** For $t < 0$, $0 < \lvert q \rvert < 1$ requires $s > 0$ and
  $\lvert q \rvert > 1$ requires $s < 0$, so both literal sets $E_{12}^*$ and $E_{21}^*$ are empty.
* **Counterexample & repair:** `paramSetE12Star_eq_empty` and `paramSetE21Star_eq_empty`
  (`EulerNumbers.lean`) prove emptiness of the literal definitions, while
  `nonempty_swapped_paramSetE12Star` and `nonempty_swapped_paramSetE21Star` prove that swapping
  $E_1 \leftrightarrow E_2$ makes both regimes nonempty with $\lvert \varphi_{s,t} \rvert > 1$ and
  $\lvert \varphi'_{s,t} \rvert > 1$.

### 6. Section 3.2 Theorem 3 and Decimal Estimates (Section 3.2, L454–493)

* **Compiled source:** Theorem 3 assumes $\varphi_{s,t} > 1$ and states
  $2 + \frac{1}{s} + h(s,t) < \mathrm{e}_{s,t} < 2 + \frac{1}{s} + h(s,t) + \frac{1}{\{7\}_{s,t}!}\frac{1}{\{8\}_{s,t} - 1}$
  with $h(s,t) = \frac{1}{\{3\}_{s,t}!} + \frac{1}{\{4\}_{s,t}} + \frac{1}{\{5\}_{s,t}} + \frac{1}{\{6\}_{s,t}!}$,
  followed by four decimal intervals for $\mathrm{e}_F, \mathrm{e}_P, \mathrm{e}_J, \mathrm{e}_M$.
* **Mathematical notes:**
  1. The terms $\{4\}_{s,t}$ and $\{5\}_{s,t}$ in $h(s, t)$ omit factorials, making the unfactored
     sum exceed $\mathrm{e}_F$ at $(1, 1)$.
  2. In the upper bound proof (`main.tex` L481), $\frac{1}{\{7\}_{s,t}!}$ is rewritten as
     $\frac{1}{\{8\}_{s,t}!}$, dropping a factor $\{8\}_{s,t}$; the true geometric bound is
     $\frac{\{8\}_{s,t}}{\{7\}_{s,t}! (\{8\}_{s,t} - 1)}$.
  3. Assuming only $\varphi_{s,t} > 1$ without $s > 0$ allows negative parameters such as
     $(s, t) = (-1, 3)$, where $\{8\}_{-1,3} = -217 < 0$ and the lower bound fails even with the
     repaired $h(s,t)$.
  4. Because of the missing factor $\{8\}_{s,t}$ (and omitting the $\{7\}_{s,t}!^{-1}$ shift), the
     four decimal upper bounds `3.70418`, `2.6086247948`, `3.406355918`, and `2.3842310162` lie
     below the actual constants.
* **Counterexamples & repair:** Verified in `counterexample_theorem3_fib`,
  `counterexample_decimal_upper_bounds`, and `counterexample_theorem3_neg_s`
  (`EulerEstimates.lean`). Repaired symbolic bounds and verified decimal brackets are proved in
  `eulerST_bounds_of_gt_eight`, `eulerST_bounds_int`, `eulerFib_bounds`, `eulerPell_bounds`,
  `eulerJacobsthal_bounds`, and `eulerMersenne_bounds`.

### 7. Non-Integer Rational $u$ Proof Step in Section 4 (`theo_e_irra`, `theo_e_inv_irra`, Corollary 1, L500–585)

* **Compiled source:** Theorems 4 (`theo_e_irra`) and 5 (`theo_e_inv_irra`) assume $u \in \mathbb{Q}$
  with $u > 1$; for $u = n / m$ with $\gcd(n, m) = 1$, their proofs claim that if
  $m^{\binom{q+1}{2}} \nmid \{q\}_{s,t}! (\mathrm{e}_{s,t,u^{-1}} - s_q)$ (and analogously at
  index $2n - 1$ for Theorem 5), then the product with $u^{\binom{q+1}{2}} \{q\}_{s,t}!$ (or
  $u^{\binom{2n-1}{2}} \{2n - 1\}_{s,t}! q$) is larger than $1$. Corollary 1 applies these to
  $(a u)^{-1}$ for $a, u \in \mathbb{Q}$ with $\lvert a u \rvert > 1$.
* **Mathematical notes:**
  1. In Theorem 4, Eq. (`eqn_esti_e`) gives $u^{\binom{q+1}{2}} \{q\}_{s,t}! q (\mathrm{e}_{s,t,u^{-1}} - s_q) < q / \{q\}_{s,t} < 1$,
     so removing $q$ leaves the quantity strictly inside $(0, 1)$, contradicting the claim that it is
     larger than $1$; multiplying instead by $n^{\binom{q}{2}} \{q\}_{s,t}!$ to clear denominators
     in $s_q$ causes the remainder term to diverge to $+\infty$ when $m \ge 2$ and $q \to \infty$
     (and similarly in Theorem 5 when multiplying by $n^{\binom{2n-1}{2}} \{2n - 1\}_{s,t}!$).
  2. When $u \in \mathbb{Z}$ with $\lvert u \rvert \ge 1$ (including all integers $\lvert u \rvert > 1$
     and $u = 1$), the denominator-clearing proof goes through completely, establishing
     `irrational_deformedEuler_inv_int` and `irrational_deformedEulerInv_inv_int`, and hence
     `irrational_deformedEuler_scale_rat` and `irrational_deformedEulerInv_scale_rat` whenever
     $a, u \in \mathbb{Q}$ satisfy $a \ne 0$, $\lvert a u \rvert \ge 1$, and $a u \in \mathbb{Z}$
     (covering non-integer rationals such as $a = 4/3, u = 3/2$).
* **Counterexamples & repair:** `counterexample_theo_e_irra_proof_step` and
  `counterexample_theo_e_inv_irra_proof_step` (`Irrationality.lean`) refute the proof bounds for
  $(s, t) = (1, 1)$ and $u = 3/2$ while proving divergence of the denominator-cleared remainder.
  The sound integer and rational-product irrationality theorems are proved in
  `irrational_deformedEuler_inv_int`, `irrational_deformedEulerInv_inv_int`, `theo_e_irra`,
  `theo_e_inv_irra`, `irrational_deformedEuler_scale_rat`, and
  `irrational_deformedEulerInv_scale_rat`.

## Source & Attribution

- **Title**: *Irrationality of the Deformed Euler Numbers ${\rm e}_{s,t,u}$*
- **Author(s)**: Ronald Orozco López
- **Copyright**: Copyright © 2024 Ronald Orozco López (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.15930 (`arXiv:2406.15930`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, lemmas, theorems, and corollaries in
`main.tex` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`).

Where the compiled preprint contains hypotheses, formulas, or proof steps that require adjustment
under the paper's standing assumptions, the formalized theorems state the mathematically sound
hypotheses/formulas and every discrepancy is documented alongside a compiling counterexample in
[Formalization Notes](#formalization-notes). In particular:

- **Main irrationality theorems (`theo_e_irra`, `theo_e_inv_irra`) and Corollary 1**: proved for all
  nonzero integers $s, t \in \mathbb{Z}$ with $s^2 + 4t \ge 0$ and all integers $u \in \mathbb{Z}$
  with $|u| \ge 1$ (`irrational_deformedEuler_inv_int`, `irrational_deformedEulerInv_inv_int`),
  including the unweighted constants $\mathrm{e}_{s,t}$, $\mathrm{e}_F$, $\mathrm{e}_P$,
  $\mathrm{e}_J$, and $\mathrm{e}_M$ at $u = 1$, and extended via $(a \cdot s, a^2 \cdot t)$
  scaling to all nonzero rationals $a, u \in \mathbb{Q}$ with $a \cdot u \in \mathbb{Z}$ and
  $|a \cdot u| \ge 1$ (`irrational_deformedEuler_scale_rat`,
  `irrational_deformedEulerInv_scale_rat`). The non-integer rational case $u \in \mathbb{Q} \setminus \mathbb{Z}$
  is noted in `## Formalization Notes` because the paper's divisibility/lower-bound argument at `q` terms fails
  for $m \ge 2$ (witnessed by `counterexample_theo_e_irra_proof_step` and
  `counterexample_theo_e_inv_irra_proof_step`).
- **Analytical estimates for $\mathrm{e}_{s,t}$**: proved using the repaired middle sum
  `eulerMidSumCorr` ($1/\{3\}_{s,t}! + 1/\{4\}_{s,t}! + 1/\{5\}_{s,t}! + 1/\{6\}_{s,t}!$) and
  true geometric upper bound $\{8\}_{s,t} / (\{7\}_{s,t}! (\{8\}_{s,t} - 1))$ under $s > 0$, yielding
  verified decimal brackets for $\mathrm{e}_F$, $\mathrm{e}_P$, $\mathrm{e}_J$, and $\mathrm{e}_M$
  in `EulerEstimates.lean`.

## Module Architecture

Built on canonical `LinearRecurrence.horadam`, `Nat.fib`, `Nat.pell`, `Nat.jacobsthal`, `mersenne`,
`QAnalogue.qInt`, `QAnalogue.qFactorial`, and `Irrational`, all declarations reside in
`namespace Papers.arxiv_2406_15930` across seven modules exported by [`../arxiv_2406_15930.lean`](Papers/arxiv_2406_15930/):

| Module | Contents |
|:--- |:--- |
| [`GeneralizedFibonacci.lean`](Papers/arxiv_2406_15930/GeneralizedFibonacci.lean) | Generalized $(s,t)$-Fibonacci sequence `{n}_{s,t}`, characteristic roots `φ_{s,t}, φ'_{s,t}`, Binet, scaling, alternating, `q`-integer, parabolic, and elliptic identities, and `lem_abs_nst` (`|{n}_{s,t}| = {n}_{|s|,t}`). |
| [`Fibotorials.lean`](Papers/arxiv_2406_15930/Fibotorials.lean) | Hyperbolic integer monotonicity and linear growth bounds (`lemma_prop_nst`), generalized fibotorials `{n}_{s,t}!`, and $(s,t)$-Fibonomial coefficients across $\Delta > 0$, $\Delta = 0$, and $\Delta < 0$. |
| [`DeformedExponential.lean`](Papers/arxiv_2406_15930/DeformedExponential.lean) | Parabolic quotient limits, sharp parabolic strict monotonicity (`1 ≤ a`), deformed $(s,t)$-exponential `exp_{s,t}(z, u)`, convergence regimes `E_1, E_2, D_1, D_2`, and Theorem 1 (`theo_exp_conv`). |
| [`STDerivative.lean`](Papers/arxiv_2406_15930/STDerivative.lean) | Parabolic convergence dichotomy (Theorem 2), the $(s,t)$-derivative `D_{s,t}`, Proposition 1 (`eqn_def_exp`) in both hyperbolic and parabolic regimes, and the classical pantograph limit $q \to 1$. |
| [`EulerNumbers.lean`](Papers/arxiv_2406_15930/EulerNumbers.lean) | Deformed Euler $(s,t)$-numbers $\mathrm{e}_{s,t,u}$ and $\mathrm{e}_{s,t,u}^{-1}$, parameter regimes $E_{ij}^*$ and $D_{ij}^*$, classical specializations, and $\varphi$-deformed Euler numbers. |
| [`EulerEstimates.lean`](Papers/arxiv_2406_15930/EulerEstimates.lean) | Analytical bracketing for $\mathrm{e}_{s,t}$ (Section 3.2), verified decimal brackets for $\mathrm{e}_F, \mathrm{e}_P, \mathrm{e}_J, \mathrm{e}_M$, and counterexamples. |
| [`Irrationality.lean`](Papers/arxiv_2406_15930/Irrationality.lean) | Partial-sum remainder bounds, irrationality of $\mathrm{e}_{s,t,u^{-1}}$ and $\mathrm{e}_{s,t,u^{-1}}^{-1}$ for $u \in \mathbb{Z}$ ($|u| \ge 1$), scaling identities, rational scaling corollaries, and counterexamples. |
