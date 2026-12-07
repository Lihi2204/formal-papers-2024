# Hook Length Biases for Self-Conjugate Partitions and Partitions with Distinct Odd Parts

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Catherine H. Cossaboom, *Hook length biases for self-conjugate
partitions and partitions with distinct odd parts*, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies found while formalizing the compiled source
`main.tex` (Catherine H. Cossaboom, *Hook length biases for self-conjugate partitions and
partitions with distinct odd parts*, `arXiv:2406.18480v1`, 2024; published DOI
`10.1016/j.jnt.2025.02.002`).

All main theorems of the paper — Theorem 1.2 (resolving Conjecture 1.1), Theorem 1.3, Theorem 1.4,
Corollary 4.9, Equation (14), Theorem 5.1, and Corollary 5.2 — hold verbatim as stated. Each
intermediate discrepancy below is accompanied by a compiling Lean 4 counterexample on the paper's
canonical objects and the corresponding amended theorem proved under standard Lean axioms.

---

### 1. Generating-Function Formulas for $B_t^*(q)$, $L_t^*(q)$, and Equation (8) (Section 2 & Section 4.3)

**Source locations**: `main.tex`, Theorem 2.2 (L266–278; proof L488–496), Equation (7)
(L648–649), and Equation (8) (L653).

**Discrepancies**:
1. In the statement of Theorem 2.2 (L268–269, L274–275), the finite $q$-Pochhammer denominators
   inside the inner sums are printed as $(-q^{m+1}; q^2)_{\dots}$ and
   $(-q^{m+2}; q^2)_{\dots}$, whereas the proof (L488–496) and the definition of $F_{a,b,c}(q)$
   (L519) use $(-q^{2m+1}; q^2)_{\dots}$ and $(-q^{2m+3}; q^2)_{\dots}$.
2. In both the statement and proof (L268, L269, L274; L488, L489, L495), three of the four leading
   $q$-exponents contain linear-term slips:
   - even $t$, first sum: printed $q^{t + 4k^2 + 4k}$, exact $q^{t + 4k^2 + 2k}$;
   - even $t$, second sum: printed $q^{t + 4k^2 + 4k + 1}$, exact $q^{t + 4k^2 + 2k + 1}$;
   - odd $t$, first sum: printed $q^{t + 4k^2 - 4k}$, exact $q^{t + 4k^2 - 2k}$.
   (The fourth exponent $q^{t + 4k^2 + 6k + 3}$ in Theorem 2.2 at L275 and L496 is exact, while
   Equation (7) at L649 prints $q^{t + k^2 + 6k + 3}$.)
3. In Equation (7) (L648–649), two of the four $q$-binomial factors carry index slips:
   - even $t$, first sum (L648): printed $\binom{(t-2k-2)/2}{2k}_{q^2}$ instead of
     $\binom{(t-2k-2)/2}{2k+1}_{q^2}$;
   - odd $t$, second sum (L649): printed $\binom{(t-2k-2)/2}{2k}_{q^2}$ (non-integral upper index
     for odd $t$ and lower index $2k$) instead of $\binom{(t-2k-3)/2}{2k+1}_{q^2}$.
4. In Equation (8) (L653), the identity is printed as a finite sum
   $\sum_{j=0}^n \binom{n+j-1}{j}_{q^2} (-q^{2m+1})^j$ instead of the infinite series
   $\sum_{j=0}^\infty$ (which is what L655 immediately applies).

**Lean counterexamples** (`Papers/arxiv_2406_18480/ErrataGenerating.lean`):
- `bgenfun_odd_denom_shift_counterexample` ($t = 1$, mismatch at $[q^5]$: true $b_1^*(5) = 1$,
  printed gives $0$).
- `bgenfun_odd_exponent_counterexample` ($t = 7$, mismatch at $[q^7]$: true $1$, printed $2$).
- `bgenfun_even_first_exponent_counterexample` ($t = 10$, mismatch at $[q^{16}]$).
- `bgenfun_even_second_exponent_counterexample` ($t = 8$, mismatch at $[q^{15}]$).
- `lt_odd_second_sum_exponent_counterexample` ($t = 11$, mismatch at $[q^{21}]$).
- `lt_even_first_qbinom_counterexample` ($t = 6, k = 0$, mismatch at $[q^8]$).
- `lt_odd_second_qbinom_counterexample` ($t = 7, k = 0$, $2 \nmid 5$ and mismatch at $[q^{12}]$).
- `andrewslike_finite_sum_counterexample` ($m = 0, n = 1, q = 1/2$: LHS $2/3 \ne 1/2$ printed RHS).

**Amended theorems** (`Papers/arxiv_2406_18480/GeneratingFunctions.lean`,
`PaperLib/Analysis/QCalculus/QBinomial.lean`):
`oddDistinctHookGenFun_eq_even`, `oddDistinctHookGenFun_eq_odd`,
`oddDistinctHookRatio_eq_even`, `oddDistinctHookRatio_eq_odd`,
`oddDistinctHookSeries_eq_even`, `oddDistinctHookSeries_eq_odd`, and
`QCalculus.tsum_qPochhammer_add_div_self_mul_pow`.

---

### 2. Odd-$t$ Laurent Expansion of $A_t^*(q) / (-q; q^2)_\infty$ (Section 3.1)

**Source location**: `main.tex`, Equation (4) (L515, in the proof of Proposition 3.1).

**Discrepancy**: For odd $t$, the expansion of $K_t(e^{-z}) = A_t^*(e^{-z}) / (-e^{-z}; e^{-2z})_\infty$
omits the quadratic term $-\frac{t^2}{16} z^2$ arising from
$\frac{e^{-t z}}{(1 + e^{-t z})^2} = \frac{1}{4} - \frac{t^2 z^2}{16} + \frac{t^4 z^4}{96} + O(z^6)$.

**Lean counterexample** (`Papers/arxiv_2406_18480/ErrataGenerating.lean`):
- `laur_odd_missing_quadratic_term` ($t = 1$: the difference divided by $z^2$ tends to $-1/16 \ne 0$
  as $z = r \to 0^+$, disproving the printed $O(z^6)$ remainder).

**Amended theorem** (`Papers/arxiv_2406_18480/GeneratingAsymptotics.lean`):
`scHookRatio_laurent_odd` (alongside `scHookRatio_laurent_even`, which holds verbatim).

---

### 3. Right Half-Plane Domain of Asymptotics for $F_{a,b,c}(e^{-z})$ and $B_t^*(e^{-z})$ (Section 3)

**Source locations**: `main.tex`, Proposition 3.2 (L507–509) and Proposition 3.4 for
$F_{a,b,c}(e^{-z})$ (L540–542).

**Discrepancy**: Both propositions state their asymptotics as $z \to 0$ with unrestricted
$\mathrm{Re}(z) > 0$. However, the factors $(-e^{-(2m+b)z}; e^{-2z})_c$ vanish on the imaginary
axis at $z = i \pi / (2m + b)$, causing poles to accumulate at $0$ along the imaginary axis;
approaching $0$ tangentially to the imaginary axis makes $|z F_{a,b,c}(e^{-z})|$ and
$|z L_t(e^{-z})|$ unbounded. The asymptotics hold uniformly inside every Stolz sector
$R_\Delta = \{z \in \mathbb{C} \mid \mathrm{Re}(z) > 0,\ |\mathrm{Im}(z)| \le \Delta \mathrm{Re}(z)\}$
(which is the domain actually needed in Section 4).

**Lean counterexamples** (`Papers/arxiv_2406_18480/ErrataAnalytic.lean`):
- `tendsto_norm_rhpPoleSeq_mul_Fabc_atTop`, `fabc_rhp_isEquivalent_counterexample`
  ($(a, b, c) = (2, 3, 1)$ along $z_n = 2^{-(2n+1)^3}/(2n+1) + i \pi / (2n+1) \to 0$).
- `tendsto_norm_rhpPoleSeq_mul_oddDistinctHookRatio_atTop`,
  `btAsymptotics_rhp_isEquivalent_counterexample` ($t = 2$ along the same sequence).

**Amended theorems** (`Papers/arxiv_2406_18480/GeneratingAsymptotics.lean`):
`z_mul_Fabc_sub_hookBetaIntegral_isBigO`, `Fabc_isEquivalent`,
`z_mul_oddDistinctHookRatio_sub_betaStar_isBigO`, `oddDistinctHookRatio_isEquivalent`,
`oddDistinctHookGenFun_isEquivalent`.

---

### 4. Near-Rationality Denominator and Minor-Arc Bound for $L_t(e^{-z})$ (Section 4.3)

**Source locations**: `main.tex`, Proposition 4.5 (L633–640; proof L682–692) and Lemma 4.6
(L694–698; proof L717).

**Discrepancies**:
1. In Proposition 4.5 (L637, L682–692), the non-rational tail denominator is printed as
   $1 - q^{2j + \alpha}$ instead of $1 - q^{2(j + \alpha)}$ (dropping the factor of $2$ on
   $\alpha$ between L670 and L682). With the repaired leading exponents from Section 2, the
   prefactor exponent $K$ equals $2\alpha$ for every $t$ with $3 \nmid t$, where
   $\alpha = \lceil t / 3 \rceil$.
2. In Lemma 4.6 (L694–698, L717), the proof states $1 / |z|^2 \ge 1 / (\delta^2 x^2)$ outside
   $R_\Delta$ (the inequality points the other way since $|z| > \delta x$ outside $R_\Delta$),
   and the stated bound $|L_t(e^{-z})| \ll |z|^{-C}$ fails outside $R_\Delta$ as $z \to 0$ because
   of the imaginary-axis pole sequence above. The valid minor-arc bound used by Wright's circle
   method is $|L_t(e^{-z})| \le C x^{-c}$ for $0 < x \le 1$.

**Lean counterexamples** (`Papers/arxiv_2406_18480/ErrataAnalytic.lean`):
- `nearlyrational_denom_counterexample` ($t = 1$: no $K \in \mathbb{N}$ and rational function
  $P(q)/Q(q)$ holomorphic on $|q| < 1$ match $L_1(q)$ with denominator $1 - q^{2j+1}$).
- `lh3_reversed_norm_ineq_counterexample` ($\Delta = 1$, $z = 1 + 2i$: $1/|z|^2 = 1/5 < 1/2$).
- `lh3_minor_arc_isBigO_counterexample` ($t = 2$, $\Delta = 1$: $L_2(e^{-z})$ is not
  $O(|z|^{-C})$ outside $R_1$ for any $C \in \mathbb{R}$).

**Amended theorems** (`Papers/arxiv_2406_18480/MinorArcBounds.lean`):
`oddDistinctHookRatio_rational_of_dvd`, `oddDistinctHookRatio_nearly_rational`,
`oddDistinctHookRatio_minor_arc_bound` (and `scHookRatio_minor_arc_bound` for the global minor-arc
bound on $K_t$ alongside `scHookRatio_isBigO_inv_norm` for the local Lemma 4.3 bound).

---

### 5. Modular Transformation and Arc Bounds for $\xi(q) = (-q; q^2)_\infty$ (Section 4.4)

**Source locations**: `main.tex`, Equation (11) (L723), Proposition 4.7 (L726–728), and
Proposition 4.8 (L753–757).

**Discrepancies**:
1. In Equation (11) (L723), the partition-function ratio
   $\mathcal{P}(q^2)^2 / (\mathcal{P}(q)\mathcal{P}(q^4))$ is the reciprocal of
   $\xi(q) = (-q; q^2)_\infty = (q^2; q^2)_\infty^2 / ((q; q)_\infty (q^4; q^4)_\infty)$, and the
   exponential prefactor is printed as $\exp(\pi^2 / (24 z) + z / 12)$ rather than
   $\exp(\pi^2 / (24 z) - z / 24)$.
2. Proposition 4.7 (L726–728) inherits $+ z / 12$ in $\Psi(z)$ instead of $- z / 24$, which causes
   the bound $|\xi(e^{-z}) - \Psi(z)| < 214 |\Psi(z) e^{-\pi^2/z}|$ to fail (e.g. at $\Delta = 1$,
   $z = 1$). With $\Psi(z) = \exp(\pi^2 / (24 z) - z / 24)$, the bound holds for every $\Delta > 0$
   and $0 < \mathrm{Re}(z) < 2 \pi^2 / (1 + \Delta^2)$.
3. In Proposition 4.8 (L753–757), the signs in
   $\varepsilon = -\frac{\pi^2}{24}(1 - \delta^{-2}) + \frac{5}{4k}$ are reversed (making
   $\varepsilon < 0$ for large $k$ or e.g. $\Delta = 2, k = 4$), allowing $\Delta = 0$ permits
   $y = 0$ where $|\xi(e^{-x})| = \xi(|e^{-x}|)$ cannot decay exponentially as $e^{-\varepsilon/x}$
   for $\varepsilon > 0$, and the concluding claim (L756) that $\varepsilon$ can be taken
   arbitrarily close to $\frac{\pi^2}{24}(1 - \delta^{-2})$ (after correcting the sign) fails
   whenever $\Delta > \sqrt{3}$: along the minor-arc ray $z = x + i \pi / 2$ ($x \to 0^+$),
   $|\xi(e^{-z})|^2 = \xi(e^{-2x})$ yields
   $|\xi(e^{-z})| / \xi(|e^{-z}|) \asymp \exp(-\pi^2 / (32 x))$, whereas
   $\frac{\pi^2}{24}(1 - \delta^{-2}) > \frac{\pi^2}{32}$ for $\Delta > \sqrt{3}$. For every
   $\Delta > 0$, a positive $\varepsilon(\Delta) > 0$ exists yielding
   $|\xi(e^{-z})| \le \xi(|e^{-z}|) e^{-\varepsilon / x}$ on $\Delta x \le |y| \le \pi$.

**Lean counterexamples** (`Papers/arxiv_2406_18480/ErrataBeta.lean`):
- `modular_printed_counterexample` ($z = \pi$).
- `xiH2_printed_counterexample` ($\Delta = 1 > 0.62$, $z = 1$).
- `xiH4_eps_nonpos_counterexample` ($\Delta = 2$, $k = 4$: printed $\varepsilon < 0$).
- `xiH4_delta_zero_counterexample` ($\Delta = 0$, $k = 4$, $z = 1/16$).
- `xiH4_limiting_eps_counterexample` (every $\Delta > \sqrt{3}$ and every $\varepsilon > \pi^2/32$,
  along $z = x + i\pi/2$ as $x \to 0^+$).

**Amended theorems** (`Papers/arxiv_2406_18480/XiModularBounds.lean`):
`qPochhammerInf_neg_sq_eq_ratio`, `xi_eq_eta_quotient`, `xi_modular_transformation`,
`xi_major_arc_bound`, `xi_major_arc_isBigO`, `xi_minor_arc_bound`, `xi_minor_arc_exp_bound`.

---

### 6. Parameterized Sums $S_{r,s}(t)$ and Binomial Identity Equation (17) (Section 5)

**Source locations**: `main.tex`, Proposition 5.3 (L855–859), Lemma 5.4 / Equation (17)
(L889–894), and Proposition 5.5 (L926–935).

**Discrepancies**:
1. In Equation (17) (L893), the exponent in $(-1)^{n-1/2}$ is printed without parentheses around
   $(n - 1) / 2$ (unlike Theorem 5.1, L957, and L965, which write $(-1)^{(n-1)/2}$).
2. In Proposition 5.3 (L857–858) and Proposition 5.5 (L926–935), the $6 \mid (t - 2r + s)$ branch
   requires $0 \le t - 2r + s$, and Proposition 5.5 requires $r \in \{1, 2\}$ (the only values
   appearing in Equation (15)); for $r \ge 3$ the upper limit $x + 3\lfloor(r-1)/2\rfloor$ includes
   extra terms absent from $S_{r,s}(t)$.

**Lean counterexamples** (`Papers/arxiv_2406_18480/ErrataBeta.lean`):
- `oddeq_unparenthesized_exponent_counterexample` ($n = 1$: real LHS $= 1$, literal complex RHS
  has imaginary part $1/5 \ne 0$).
- `srst_and_almostthetheorem_neg_diff_counterexample` ($t = 2, r = 4, s = 0$: $t - 2r + s = -6$).
- `almostthetheorem_r_ge_three_counterexample` ($t = 5, r = 3, s = 1$: $S_{3,1}(5)$ differs from
  $Q_{3,1}(5) + \frac{1}{2}\int_{1/2}^1 (1-x)^2 x^{-1}\,dx$ by $1/48$).

**Amended theorems** (`Papers/arxiv_2406_18480/BetaEval.lean`):
`betaStarSum_eq_of_not_dvd`, `betaStarSum_eq_of_dvd`, `binomidentity_even`, `binomidentity_odd`,
`betaStarSum_eq_Q_of_not_dvd`, `betaStarSum_eq_Q_add_integral_of_dvd`, `betaStar_eq_even`,
`betaStar_eq_odd`.

---

### 7. Step-6 Recurrences, Fluctuation Bounds, Tail Sums, and Numerical Value for $\beta_{21}^*$ (Section 6)

**Source locations**: `main.tex`, Section 6 (L980, L985, L987, L990–991, L993, L999, L1003, and
L1006).

**Discrepancies**:
1. In L980, the third term of $f_2(n)$ prints $+ \mathbbm{1}_{2 \mid n} \frac{(-1)^{(n-1)/2}}{4(n+3/2)2^n}$
   instead of $- \mathbbm{1}_{2 \mid (n-1)} \frac{(-1)^{(n-1)/2}}{4(n+3/2)2^n}$ (matching Theorem
   5.1).
2. The step-6 recurrences in L985 and L987 omit both the overall factor $\frac{1}{2}$ on the
   $f_1, f_2, f_3$ increments and the subtraction of $f_3(t - 6)$.
3. The second fluctuation inequality in Section 6 (L990–991) fails at $n = 6$:
   $f_1(6) + f_2(3) = 5/128 > 1/128$; for all $n \ge 7$, the stronger inequality
   $f_1(n) + f_2(n - 3) \le 0$ holds.
4. In the $f_3(t)$ integral bound in Section 6 (L993), the middle integrand is printed as
   $((1/2)^{t/3} - 1)/x$ instead of $(1/2)^{t/3 - 1}/x$ (which is negative for $t \ge 1$).
5. In the tail upper bounds (L999 and L1006), the final sum is printed as
   $\sum_{n \ge t'} \frac{2 \ln 2}{2^{t/3}}$ with fixed $t$ instead of the summation index $n$
   ($\sum_{n \ge t'} \frac{2 \ln 2}{2^{n/3}}$), yielding a non-summable constant series.
6. In L1003, the decimal value $0.30472711\dots$ attributed to $\beta_{21}^*$ is in fact
   $\beta_{19}^* < 0.30473$, whereas $\beta_{21}^* > 0.30485$. (Both remain well below $1/2$.)

**Lean counterexamples** (`Papers/arxiv_2406_18480/ErrataBeta.lean`):
- `betaStepF2_printed_indicator_counterexample` ($n = 1$: $-1/4$ vs $-1/5$).
- `betaStar_printed_recurrence_counterexample` ($t = 8$ even and $t = 7$ odd).
- `bound2_at_six_counterexample` ($n = 6$: $5/128 > 1/128$).
- `bound3_at_one_counterexample` ($t = 1$: $f_3(1) = \ln 2 > 0 > \int_{1/2}^1 ((1/2)^{1/3}-1)/x\,dx$).
- `section6_tail_fixed_t_not_summable` (for every $t \in \mathbb{N}$, the constant term
  $(2 \ln 2) / 2^{t/3} > 0$ is not summable, whereas $(2 \ln 2) / 2^{n/3}$ is summable).
- `betaStar_nineteen_and_twentyone_bounds` ($\beta_{19}^* < 30473/100000$ and
  $30485/100000 < \beta_{21}^*$).

**Amended theorems** (`Papers/arxiv_2406_18480/BetaBounds.lean`):
`betaStar_recurrence_even`, `betaStar_recurrence_odd`, `betaStepF1_add_betaStepF2_le_paper`,
`betaStepF1_add_betaStepF2_sub_three_nonpos`, `betaStepF3_le`, `betaStar_lt_half`.

---

### 8. Intermediate Evaluations in the Proof of Theorem 1.4 (Section 7)

**Source locations**: `main.tex`, L1071 ($g_2(2)$) and L1112 (hypergeometric combination).

**Discrepancies**:
1. In L1071, the closed form for $g_2(2)$ is printed with a leading plus sign:
   $+\frac{1}{6}(\ln(5/4) - \ln(\sqrt{13}/4) + \sqrt{3}\arctan(\sqrt{3}/7)) > 0$, whereas the
   defining series $g_2(2) = \sum_{n \equiv 2 \pmod 3,\, 2 \mid n} (-1)^{n/2} / (n \cdot 2^n)$
   begins with $-1/8$ and is strictly negative (equal to the negative of the printed expression).
2. In L1112, in the intermediate equality
   $-\frac{1}{6}\,{}_2F_1(\frac{1}{4}, 1; \frac{5}{4}; -\frac{1}{64}) + \frac{1}{144}\,{}_2F_1(\frac{3}{4}, 1; \frac{7}{4}; -\frac{1}{64}) = (2i)\cot^{-1}(2+2i) + 2\coth^{-1}(2+2i) = -\frac{1}{6}\ln(13/5)$,
   the middle expression omits the factor $-\frac{1}{6}$ (its real part is $+\ln(13/5) > 0$,
   whereas the right-hand side is $-\frac{1}{6}\ln(13/5) < 0$).

The final value $G(k) = \frac{1}{3}\ln(5/2)$ and Theorem 1.4 hold verbatim.

**Lean counterexamples** (`Papers/arxiv_2406_18480/ErrataBeta.lean`):
- `betaLimitG2_two_sign_counterexample` ($g_2(2) < 0 <$ printed L1071 expression).
- `hypergeom_cot_coth_sign_counterexample` (at $w = 2 + 2i$,
  $\mathrm{Re}((2i)\cot^{-1}(w) + 2\coth^{-1}(w)) = \ln(13/5) > 0 > -\frac{1}{6}\ln(13/5)$).

**Amended theorems** (`Papers/arxiv_2406_18480/BetaLimit.lean`):
`betaLimitG_eq_third_log`, `tendsto_two_mul_betaStar`, `tendsto_gammaStar`.

---

### 9. Section 1 Limit Variable and Numerical Table Entry for $\gamma_{1000}^*$ (Section 1)

**Source locations**: `main.tex`, L205 (prose remark after Theorem 1.3) and Figure 2 (L228).

**Discrepancies**:
1. In L205, the prose writes $a_t^*(n) / b_t^*(n) \to 1 / (2 \beta_t^*)$ "as $t \to \infty$"
   instead of "as $n \to \infty$". For any fixed $n \in \mathbb{N}$ and all $t > n$, both
   $a_t^*(n)$ and $b_t^*(n)$ vanish identically.
2. In Figure 2 (L228), the numerical entry for $t = 1000$ is printed as
   $\gamma_{1000}^* = 1.6366790000\dots$, whereas the true value is
   $\gamma_{1000}^* = 1.6370336619\dots > 1.6370$.

**Lean counterexamples** (`Papers/arxiv_2406_18480/ErrataBeta.lean`):
- `ratio_limit_in_t_counterexample` (for every $n \in \mathbb{N}$ and every $t > n$,
  $a_t^*(n) = 0$ and $b_t^*(n) = 0$).
- `gammaStar_thousand_counterexample` ($\gamma_{1000}^* > 16370 / 10000$, ruling out
  $1.6366790000\dots$).

**Amended theorems** (`Papers/arxiv_2406_18480/MainAsymptotics.lean`, `BetaLimit.lean`):
`tendsto_hookCount_ratio`, `tendsto_gammaStar`.

## Source & Attribution

- **Title**: *Hook length biases for self-conjugate partitions and partitions with distinct odd parts*
- **Author(s)**: Catherine H. Cossaboom
- **Copyright**: Copyright © 2024 Catherine H. Cossaboom (`arXiv:2406.18480v1`, retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.18480 (`arXiv:2406.18480v1`, submitted 2024-06-26); published version DOI: https://doi.org/10.1016/j.jnt.2025.02.002 (*Journal of Number Theory*, 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All definitions, intermediate propositions, lemmas, corollaries, and main theorems of Sections 1–7
of `main.tex` are formalized under standard Lean axioms with zero
`sorry`s and zero custom axioms, built on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`YoungDiagram`, `Nat.Partition`, `PowerSeries`, `TauCeti.qPochhammer`,
`TauCeti.qPochhammerInf`, `ModularForm.eta`, `Asymptotics.wrightCircleMethod`, and
`Asymptotics.tsum_shifted_eq_sector_euler_maclaurin`).

All headline results of the paper hold verbatim as stated:

- **Theorem 1.2 (resolving Conjecture 1.1)**: for every integer
  $t \ge 2$, the total number of $t$-hooks among self-conjugate partitions of $n$, $a_t^*(n)$,
  eventually dominates the total number of $t$-hooks among partitions of $n$ into distinct odd
  parts, $b_t^*(n)$, and $a_t^*(n) / b_t^*(n) \to \gamma_t^* = 1 / (2 \beta_t^*) > 1$ as
  $n \to \infty$ (`Papers.arxiv_2406_18480.theorem1`).
- **Theorem 1.3**: for all $t \ge 1$,
  $$a_t^*(n) \sim \frac{\sqrt[4]{3}}{2 \pi \sqrt[4]{2}\, n^{1/4}} e^{\pi \sqrt{n/6}}, \qquad
    b_t^*(n) \sim \beta_t^* \frac{\sqrt[4]{3}}{\pi \sqrt[4]{2}\, n^{1/4}} e^{\pi \sqrt{n/6}},$$
  with $\beta_t^* \in \mathbb{Q}(\log 2)$, $\beta_t^* \in \mathbb{Q} \iff 3 \mid t$, and
  $\beta_t^* < 1/2$ for all $t \ge 2$ (`Papers.arxiv_2406_18480.theorem2`).
- **Theorem 1.4**: as $t \to \infty$,
  $$\gamma_t^* \to \frac{3}{2 \ln(5/2)}$$
  (`Papers.arxiv_2406_18480.tendsto_gammaStar`).
- **Corollary 4.9 & Equation (14)**: total partition count asymptotic and
  average $t$-hook count asymptotics in $\mathcal{SC}(n)$ and $\mathcal{DO}(n)$
  (`card_selfConjugates_isEquivalent`, `avgSCHookCount_isEquivalent`,
  `avgOddDistinctHookCount_isEquivalent`).

Intermediate formula and domain discrepancies encountered in Sections 2–7 are documented with
compiling Lean counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1–2 (Conjecture 1.1, Theorem 2.1, defs) | `Papers/arxiv_2406_18480/HookDefs.lean` | `oddDistinctHookCount`, `xi`, `scHookGenFun`, `oddDistinctHookGenFun`, `betaStar`, `gammaStar`, `HookBiasConjecture`, `scHookGenFun_eq_even`, `scHookGenFun_eq_odd` |
| Section 2 (Theorem 2.2, 4-region proof) | `Papers/arxiv_2406_18480/GeneratingFunctions.lean` | `Fabc`, `FabcSeries`, `oddDistinctArmLegCoarmGenFun_even`, `oddDistinctArmLegCoarmGenFun_odd`, `oddDistinctHookGenFun_eq_even`, `oddDistinctHookGenFun_eq_odd`, `oddDistinctHookSeries_eq_even`, `oddDistinctHookSeries_eq_odd` |
| Section 3 & 4.2–4.3 (Propositions 3.1–3.4, Equation (4), Lemmas 4.2 & 4.4) | `Papers/arxiv_2406_18480/GeneratingAsymptotics.lean` | `scHookRatio_laurent_even`, `scHookRatio_laurent_odd`, `scHookGenFun_isEquivalent`, `sector_euler_maclaurin_cdh`, `Fabc_isEquivalent`, `oddDistinctHookGenFun_isEquivalent`, `scHookRatio_isEquivalent`, `oddDistinctHookRatio_isEquivalent` |
| Section 4.2–4.3 (Lemma 4.3, Proposition 4.5, Lemma 4.6) | `Papers/arxiv_2406_18480/MinorArcBounds.lean` | `scHookRatio_isBigO_inv_norm`, `scHookRatio_minor_arc_bound`, `oddDistinctHookRatio_rational_of_dvd`, `oddDistinctHookRatio_nearly_rational`, `oddDistinctHookRatio_minor_arc_bound` |
| Section 4.4 (Equation (11), Propositions 4.7–4.8) | `Papers/arxiv_2406_18480/XiModularBounds.lean` | `xiPsi`, `xi_eq_eta_quotient`, `xi_modular_transformation`, `xi_major_arc_bound`, `xi_major_arc_isBigO`, `xi_minor_arc_bound`, `xi_minor_arc_exp_bound` |
| Section 4.1, 4.5, 4.6 (Theorems 1.2–1.3, Corollary 4.9, Equation (14)) | `Papers/arxiv_2406_18480/MainAsymptotics.lean` | `card_selfConjugates_isEquivalent`, `scHookCount_isEquivalent`, `oddDistinctHookCount_isEquivalent`, `theorem2`, `theorem1`, `avgSCHookCount_isEquivalent`, `avgOddDistinctHookCount_isEquivalent` |
| Section 5 (Theorem 5.1, Corollary 5.2, Proposition 5.3, Lemma 5.4, Proposition 5.5) | `Papers/arxiv_2406_18480/BetaEval.lean` | `betaStarSum_eq_of_not_dvd`, `betaStarSum_eq_of_dvd`, `binomidentity_even`, `binomidentity_odd`, `betaStar_eq_even`, `betaStar_eq_odd`, `betaStar_mem_adjoin_log_two`, `betaStar_mem_rat_iff` |
| Section 6 (fluctuation bounds, Theorem 1.3(3)) | `Papers/arxiv_2406_18480/BetaBounds.lean` | `betaStepF1`, `betaStepF2`, `betaStepF3`, `betaStar_recurrence_even`, `betaStar_recurrence_odd`, `betaStepF1_add_betaStepF2_le_paper`, `betaStepF1_add_betaStepF2_sub_three_nonpos`, `betaStar_lt_half` |
| Section 7 (Theorem 1.4) | `Papers/arxiv_2406_18480/BetaLimit.lean` | `betaLimitG1`–`betaLimitG6`, `betaLimitG`, `betaLimitG_eq_third_log`, `tendsto_two_mul_betaStar`, `tendsto_gammaStar` |
| Companion formalization notes counterexamples | `Papers/arxiv_2406_18480/ErrataGenerating.lean`, `ErrataAnalytic.lean`, `ErrataBeta.lean` | Compiling counterexamples for all discrepancies listed in `## Formalization Notes` |
| Umbrella export | `Papers/arxiv_2406_18480.lean` | Publicly re-exports all modules in `Papers.arxiv_2406_18480` |

### Reusable Background Modules

This formalization also uses the following paper-independent library modules in `PaperLib/`:

- `PaperLib/Combinatorics/Young/SelfConjugateHooks.lean`: Frobenius-diagonal bijection for
  self-conjugate Young diagrams, shifted Maya symmetry, Sylvester's bijection, abacus hook-count
  formula, and the Amdeberhan–Andrews–Ono–Singh formal generating series for $t$-hooks in
  self-conjugate partitions.
- `PaperLib/Analysis/Asymptotics/WrightCircleMethod/{Saddle,Theorem,Witness}.lean`: Wright's
  all-orders saddle-point contour expansion, Wright's circle method, and its exponential-pole
  benchmark witness.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2406_18480
lake exe axioms --module Papers.arxiv_2406_18480
```
