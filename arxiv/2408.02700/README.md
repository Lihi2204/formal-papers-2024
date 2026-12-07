# Inventory Problems and the Parametric Measure $m_\lambda$ (`arXiv:2408.02700`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Irina Georgescu's paper on multi-item
risk-neutral fuzzy inventory optimization under the Yang–Iwamura parametric measure $m_\lambda$.

## Formalization Notes

The notes below record mathematical statement and calculation discrepancies identified during the
Lean 4 formalization of:

- **Author**: Irina Georgescu
- **Title**: *Inventory problems and the parametric measure $m_{\lambda}$*
- **Source**: `arXiv:2408.02700v1` (`math.OC`, `2024-08-04`, https://arxiv.org/abs/2408.02700;
  `manuscript.tex`)

Routine domain and regularity conditions standard in possibility theory and real analysis (such as
nonempty universe when normalizing a possibility distribution, measurability or finite Choquet
tail integrability `IsParametricIntegrable`, strict positivity $h_i > 0$ of unit holding costs so
the quadratic objective is strictly concave, and explicit division/logarithm positivity guards) are
made explicit in Lean signatures without being counted as source discrepancies below. Each item
below concerns a statement or numerical entry in the compiled manuscript whose literal reading
admits a counterexample under the paper's standing assumptions, paired with its compiling Lean
disproof and amended theorem.

---

### 1. Distribution-Induced Necessity Formula in Section 2, Eqs. (2.4)–(2.5) and (2.7)–(2.8)

- **Source location**: `manuscript.tex`, Section 2, lines 156–170 (`arXiv:2408.02700`),
  Equations (2.4), (2.5), (2.7), and (2.8).
- **Note**: On line 138, the manuscript defines the dual necessity measure associated with a
  possibility measure $\mathrm{Pos}$ by $\mathrm{Nec}(A) = 1 - \mathrm{Pos}(A^c)$, satisfying
  $(\mathrm{Nec1})$ $\mathrm{Nec}(\emptyset) = 0$, $\mathrm{Nec}(X) = 1$, and $(\mathrm{Nec2})$
  $\mathrm{Nec}(\bigcap_i A_i) = \inf_i \mathrm{Nec}(A_i)$. When $\mathrm{Pos}(A) = \sup_{x \in A}
  \mu(x)$ is induced by a normalized possibility distribution $\mu : X \to [0, 1]$, lines 156–170
  write:
  $$\mathrm{Nec}(A) = \inf_{x \in A} \mu(x), \qquad
    m_\lambda(A) = \lambda \sup_{x \in A} \mu(x) + (1 - \lambda) \inf_{x \in A} \mu(x),$$
  and similarly $\mathrm{Nec}(\xi \in A) = \inf_{x \in A} \mu(x)$ and $m_\lambda(\xi \in A) =
  \lambda \sup_{x \in A} \mu(x) + (1 - \lambda) \inf_{x \in A} \mu(x)$ in Eqs. (2.7)–(2.8).
  Evaluating $\mathrm{Nec}(A) = 1 - \mathrm{Pos}(A^c)$ gives instead
  $$\mathrm{Nec}(A) = 1 - \sup_{x \in A^c} \mu(x)$$
  (equivalently $\inf_{x \in A^c} (1 - \mu(x))$ for $A \neq X$). By contrast, $\inf_{x \in A}
  \mu(x)$ vanishes on $A = X = \mathbb{R}$ (and on $\{x \le 4\}$) for any compactly supported
  trapezoidal distribution such as $\mu = (1, 2, 3, 4)$, giving $0 \neq 1 = \mathrm{Nec}(X)$ and
  yielding $m_\lambda(X) = \lambda \neq 1$ whenever $\lambda < 1$. Note that Section 3 onward
  implicitly uses the true complement-dual definition $\mathrm{Nec}(A) = 1 - \sup_{x \in A^c}
  \mu(x)$ when deriving trapezoidal cumulative $m_\lambda$-distributions and expectations.
- **Lean counterexamples**:
  `Papers.arxiv_2408_02700.not_necessity_ofDistribution_eq_sInf_self` and
  `Papers.arxiv_2408_02700.not_necessity_fuzzyVar_eq_sInf_self` in
  `Papers/arxiv_2408_02700/Preliminaries.lean`.
- **Lean amended statements**:
  `Papers.arxiv_2408_02700.necessity_ofDistribution_eq_one_sub_sSup_compl`,
  `Papers.arxiv_2408_02700.parametricMeasure_ofDistribution_eq_compl`,
  `Papers.arxiv_2408_02700.necessity_fuzzyVar_eq_one_sub_sSup_compl`, and
  `Papers.arxiv_2408_02700.parametricMeasure_fuzzyVar_eq_compl` in
  `Papers/arxiv_2408_02700/Preliminaries.lean`.

---

### 2. Possibilistic Independence Hypothesis in Proposition 3.1, Eq. (3.3)

- **Source location**: `manuscript.tex`, Section 3, Proposition 3.1, lines 189–195
  (`arXiv:2408.02700`), citing Dzouche et al. (2020).
- **Note**: Proposition 3.1 states that for any two fuzzy variables $\xi_1, \xi_2$ with
  finite $m_\lambda$-expectations, $E_\lambda(\xi_1 + \xi_2) = E_\lambda(\xi_1) + E_\lambda(\xi_2)$
  (Eq. 3.3), without assuming possibilistic independence of $\xi_1$ and $\xi_2$. Unlike
  probabilistic expectation, the Choquet integral $E_\lambda$ with respect to the non-additive
  capacity $m_\lambda$ is additive on arbitrary pairs only if they are comonotonic or possibilistically
  independent (in Dzouche et al., Proposition 2, independence in the sense of Liu is assumed). Taking
  $\xi_1(x) = x$ on $X = \mathbb{R}$ under $\mu = (1, 2, 3, 4)$ and $\xi_2(x) = -x$ shows that for
  every $\lambda \in [0, 1] \setminus \{1/2\}$, $\xi_1 + \xi_2 = 0$ has $E_\lambda(\xi_1 + \xi_2) =
  0$, whereas
  $$E_\lambda(\xi_1) + E_\lambda(\xi_2) = \left((1 - \lambda)\tfrac{3}{2} + \lambda\tfrac{7}{2}\right)
    - \left(\lambda\tfrac{3}{2} + (1 - \lambda)\tfrac{7}{2}\right) = 2(2\lambda - 1) \neq 0.$$
  (At $\lambda = 1/2$, $E_{1/2}(\xi + (-\xi)) = E_{1/2}(\xi) + E_{1/2}(-\xi)$ holds by self-duality
  of $\mathrm{Cred}$, while non-comonotonic dependent pairs such as $\mathbf{1}_{[0,1]}$ and
  $\mathbf{1}_{[1,2]}$ on $[0, 3]$ under $\mu \equiv 1$ give $E_{1/2}(\xi_1 + \xi_2) = 1/2 \neq 1 =
  E_{1/2}(\xi_1) + E_{1/2}(\xi_2)$.)
- **Lean counterexample**:
  `Papers.arxiv_2408_02700.exists_not_parametricExpectation_add_without_indep` (plus
  `Papers.arxiv_2408_02700.exists_not_parametricExpectation_smul_neg` illustrating why $\alpha \ge 0$ in
  Eq. 3.4 cannot be extended to $\alpha < 0$ when $\lambda \neq 1/2$) in
  `Papers/arxiv_2408_02700/Preliminaries.lean`.
- **Lean amended statement**:
  `Papers.arxiv_2408_02700.parametricExpectation_add_smul_indep` in
  `Papers/arxiv_2408_02700/Preliminaries.lean` (built on the general Choquet sup-convolution
  linearity theorem `ProbabilityTheory.parametricExpectation_add` in
  `PaperLib/Probability/Possibility/QuantileLinearity.lean`).

---

### 3. Strict Positivity $E_\lambda(\xi) > 0$ at the Boundary $\lambda = 0$ in Lemma 3.2

- **Source location**: `manuscript.tex`, Section 3, Lemma 3.2, lines 197–199
  (`arXiv:2408.02700`).
- **Note**: For fixed $\lambda \in [0, 1]$ (line 175), Lemma 3.2 states: "If $\xi > 0$ then
  $E_\lambda(\xi) = \int_0^\infty m_\lambda(\xi \ge r)\,dr$ and $E_\lambda(\xi) > 0$." While the
  integral reduction holds for all $\lambda \in [0, 1]$ and strict positivity $E_\lambda(\xi) > 0$
  holds for every $\lambda \in (0, 1]$, at $\lambda = 0$ one has $m_0 = \mathrm{Nec}$. On $X =
  \mathbb{R}$ with the normalized constant distribution $\mu \equiv 1$ and the bounded strictly
  positive fuzzy variable $\xi(x) = 1 / (1 + x^2) > 0$, every level set $\{\xi \ge r\}$ ($r > 0$)
   is bounded, so its complement is nonempty and $\mathrm{Pos}(\xi < r) = 1$, giving
  $m_0(\xi \ge r) = \mathrm{Nec}(\xi \ge r) = 0$ for all $r > 0$ and hence $E_0(\xi) = 0$.
  Strict positivity across all $\lambda \in [0, 1]$ (including $\lambda = 0$) is restored whenever
  $\mathrm{Pos}(\xi < c) < 1$ for some $c > 0$ — which holds automatically in Section 5 for
  reciprocal trapezoidal demands $1 / D$ because $D$ has compact support $[r_1, r_4] \subset
  (0, \infty)$, so $m_0(1 / D \ge r) = 1$ on $[0, 1/r_4]$ and $E_0(1 / D) \ge 1 / r_4 > 0$.
- **Lean counterexample**:
  `Papers.arxiv_2408_02700.exists_pos_fuzzyVar_parametricExpectation_zero_eq_zero` in
  `Papers/arxiv_2408_02700/Preliminaries.lean`.
- **Lean amended statements**:
  `Papers.arxiv_2408_02700.parametricExpectation_pos_of_pos_of_param_pos` (for $0 < \lambda \le 1$) and
  `Papers.arxiv_2408_02700.parametricExpectation_pos_of_bounded_away_zero` (for all $0 \le \lambda \le 1$,
  specialized to trapezoidal reciprocals in
  `ProbabilityTheory.parametricExpectation_inv_trapezoidal_pos`).

---

### 4. Right-Hand Ramp Expression in Trapezoidal Membership Eq. (3.5)

- **Source location**: `manuscript.tex`, Section 3, Equation (3.5), line 207
  (`arXiv:2408.02700`).
- **Note**: Equation (3.5) prints the third branch ($r_3 \le x \le r_4$) of the trapezoidal
  membership function $\mu_\xi(x)$ as $\frac{x - r_3}{r_4 - r_3}$, which increases from $0$ at
  $x = r_3$ (conflicting with the core branch $\mu_\xi(r_3) = 1$ when $r_3 < r_4$) to $1$ at
  $x = r_4$. As shown later in Remark 5.4 (`manuscript.tex`, line 459, $1 - \frac{x - b}{\beta} =
  \frac{b + \beta - x}{\beta}$) and in Liu (2007, p. 73), the standard right-hand ramp is
  $\frac{r_4 - x}{r_4 - r_3}$.
- **Lean counterexample & amended formula**:
  `Papers.arxiv_2408_02700.trapezoidalRightRamp_discrepancy` in
  `Papers/arxiv_2408_02700/Preliminaries.lean` and `FuzzySet.generalTrapezoidalMembership` in
  `PaperLib/Probability/Possibility/Trapezoidal.lean`.

---

### 5. Numerator Constant on $[r_3, r_4]$ in Lemma 3.3, Eq. (3.6)

- **Source location**: `manuscript.tex`, Section 3, Lemma 3.3, Equation (3.6), line 220
  (`arXiv:2408.02700`).
- **Note**: On the interval $r_3 \le x \le r_4$, Equation (3.6) writes
  $$m_\lambda(\xi \le x) = \frac{\lambda(r_4 - x) + x - r_1}{r_4 - r_3}.$$
  With $r_1 < r_2 \le r_3 < r_4$, evaluating at $x = r_4$ gives $(r_4 - r_1) / (r_4 - r_3) > 1$,
  exceeding the unit-interval bound $m_\lambda(\xi \le x) \le 1$. Because $\mathrm{Pos}(\xi \le x)
  = 1$ and $\mathrm{Nec}(\xi \le x) = 1 - \frac{r_4 - x}{r_4 - r_3} = \frac{x - r_3}{r_4 - r_3}$ on
  $[r_3, r_4]$, the numerator has $r_3$ rather than $r_1$:
  $$m_\lambda(\xi \le x) = \frac{\lambda(r_4 - x) + x - r_3}{r_4 - r_3}.$$
  Note that the proof of Proposition 5.1 (`manuscript.tex`, line 386) already uses the corrected
  constant $r_3$.
- **Lean counterexample**:
  `Papers.arxiv_2408_02700.trapezoidalCDF_numerator_discrepancy` in
  `Papers/arxiv_2408_02700/Preliminaries.lean`.
- **Lean amended statement**:
  `Papers.arxiv_2408_02700.parametricMeasure_Iic_trapezoidal_real` in
  `Papers/arxiv_2408_02700/Preliminaries.lean`.

---

### 6. Choquet Parameter Reflection $\lambda \mapsto 1 - \lambda$ Between Problem (4.3) and Eq. (4.5)

- **Source location**: `manuscript.tex`, Section 4, lines 291–323 (`arXiv:2408.02700`),
  Problem (4.3) and Equations (4.5)–(4.6).
- **Note**: Problem (4.3) maximizes $E_\lambda(\pi(\vec{x}, \vec{D}))$, where
  $\pi(\vec{x}, \vec{D}) = \sum_{i=1}^n \left(d_i x_i - c_i - \frac{h_i x_i^2}{2}\frac{1}{D_i}\right)$.
  Lines 313–316 invoke Proposition 3.1 to rewrite $E_\lambda(\pi(\vec{x}, \vec{D}))$ as Eq. (4.5):
  $$\sum_{i=1}^n \left[d_i x_i - c_i - \frac{h_i x_i^2}{2} E_\lambda\!\left(\frac{1}{D_i}\right)\right].$$
  However, Proposition 3.1 Eq. (3.4) applies only to non-negative scalar multipliers $\alpha \ge 0$,
  whereas the coefficient $-\frac{h_i x_i^2}{2}$ multiplying $\frac{1}{D_i}$ is negative whenever
  $h_i > 0$ and $x_i > 0$. By Choquet reflection duality of $m_\lambda = \lambda\,\mathrm{Pos} +
  (1 - \lambda)\,\mathrm{Nec}$, negation exchanges $\mathrm{Pos}$ and $\mathrm{Nec}$ and therefore
  reflects $\lambda \mapsto 1 - \lambda$:
  $$E_\lambda(-c\,\eta) = -c\,E_{1-\lambda}(\eta) \qquad (c \ge 0).$$
  Consequently, for mutually possibilistically independent demands $D_1, \dots, D_n$, the exact
  expected total profit is
  $$E_\lambda(\pi(\vec{x}, \vec{D})) = \sum_{i=1}^n \left[d_i x_i - c_i -
    \frac{h_i x_i^2}{2} E_{1-\lambda}\!\left(\frac{1}{D_i}\right)\right],$$
  which agrees with Eq. (4.5) at $\lambda = 1/2$ (the credibilistic case Eqs. 4.4 and 4.7), but
  strictly differs for every $\lambda \in [0, 1] \setminus \{1/2\}$ on non-degenerate trapezoidal
  demands. Because Proposition 4.4, Section 5, Section 6, and Section 8 analyze the reduced
  separable Problem (4.6) directly, the formalization models both `reducedInventoryObjective`
  (solving Problem 4.6 and all downstream formulas in Sections 4–8 verbatim at $\lambda$) and
  `parametricExpectation Pos lam (totalInventoryProfit ...)` (solving Problem 4.3 via parameter
  reflection $1 - \lambda$).
- **Lean counterexample**:
  `Papers.arxiv_2408_02700.exists_not_parametricExpectation_totalInventoryProfit_eq_reduced` in
  `Papers/arxiv_2408_02700/InventoryOptimization.lean`.
- **Lean amended statements**:
  `Papers.arxiv_2408_02700.parametricExpectation_totalInventoryProfit`,
  `Papers.arxiv_2408_02700.credibilityExpectation_totalInventoryProfit`,
  `Papers.arxiv_2408_02700.isMaxOn_reducedInventoryObjective`,
  `Papers.arxiv_2408_02700.isMaxOn_credibility_totalInventoryProfit`, and
  `Papers.arxiv_2408_02700.isMaxOn_expectation_totalInventoryProfit` in
  `Papers/arxiv_2408_02700/InventoryOptimization.lean`.

---

### 7. Non-Zero Side Spreads ($r_1 < r_2, r_3 < r_4$ / $\alpha_i > 0, \beta_i > 0$) in Section 5

- **Source location**: `manuscript.tex`, Section 5, Proposition 5.1 Eq. (5.1) (`ll.
  374–379`), Corollary 5.2 Eq. (5.4) (`ll. 429–435`), Remarks 5.3–5.5 Eqs. (5.5)–(5.8) (`ll.
  441–485`), Theorem 5.6 Eq. (5.9) (`ll. 496–501`), and Corollary 5.7 Eq. (5.10) (`ll. 512–518`)
  (`arXiv:2408.02700`).
- **Note**: Proposition 5.1 assumes weak inequalities $0 < r_1 \le r_2 \le r_3 \le r_4$ (and
  Remarks 5.4–5.5, Theorem 5.6, and Corollary 5.7 similarly allow $\alpha_i, \beta_i \ge 0$, i.e.
  $a_i - \alpha_i \le a_i$ and $b_i \le b_i + \beta_i$), while stating the logarithmic difference
  quotient formulas
  $$E_\lambda\!\left(\frac{1}{D}\right) = \frac{\lambda}{r_2 - r_1}\ln\frac{r_2}{r_1} +
    \frac{1 - \lambda}{r_4 - r_3}\ln\frac{r_4}{r_3}
    = \frac{\lambda}{\alpha}\ln\frac{a}{a - \alpha} +
      \frac{1 - \lambda}{\beta}\ln\frac{b + \beta}{b}.$$
  When $r_1 = r_2$ ($\alpha = 0$) or $r_3 = r_4$ ($\beta = 0$), the denominators $r_2 - r_1$ or
  $r_4 - r_3$ vanish; for instance, for the crisp positive demand $D = (2, 2, 2, 2)$, the true
  expectation is $E_\lambda(1 / D) = 1 / 2$, whereas the unguarded quotient evaluates to $0 / 0$
  (and to $0 \neq 1 / 2$ under real division/logarithm conventions). Replacing $(\ln b - \ln a) /
  (b - a)$ by the continuous inverse logarithmic mean (`invLogMean a b`, equal to $1 / a$ when
  $a = b$) extends Proposition 5.1 to all $0 < r_1 \le r_2 \le r_3 \le r_4$, while the paper's
  explicit logarithmic quotient formulas hold whenever $r_1 < r_2$ and $r_3 < r_4$ ($\alpha_i > 0,
  \beta_i > 0$, which is satisfied by all 10 items in Section 6).
  *(Minor typographical notes in Section 5 & Appendix: Remark 5.3 Eq. 5.5 l. 444 writes $r_4 - r_3$
  in the denominator where $r_2 = r_3$; Theorem 5.6 l. 498 cites `(3.5)` for Problem `(4.6)` and
  l. 506 omits subscript $i$ on $\beta$; Corollary 5.7 l. 513 writes $b_i + \beta_i$ in the domain
  inequality when $b_i = a_i$; and Appendix Proposition 8.2 proof l. 719 swaps the subscripts
  $\lambda_1, \lambda_2$ inside the intermediate difference $\frac{1}{E_{\lambda_1}(1/D_i)} -
  \frac{1}{E_{\lambda_2}(1/D_i)}$, though the stated inequality $x_i^* \ge y_i^*$ in Proposition 8.2
  is valid. Notice also that Proposition 8.2's proof cites Lemma 8.1 on $1/D_i$ even though $1/D_i$
  is reciprocal-trapezoidal rather than trapezoidal; in fact $E_{\lambda_1}(\xi) \le
  E_{\lambda_2}(\xi)$ holds for **every** $m_\lambda$-integrable fuzzy variable because $m_\lambda$
  is pointwise increasing in $\lambda$, as proved in `parametricExpectation_mono_param`.)*
- **Lean counterexample**:
  `Papers.arxiv_2408_02700.not_parametricExpectation_inv_degenerate_eq_div_zero` in
  `Papers/arxiv_2408_02700/InventoryOptimization.lean`.
- **Lean amended statements**:
  `ProbabilityTheory.parametricExpectation_inv_trapezoidal_general` (for all
  $0 < r_1 \le r_2 \le r_3 \le r_4$ via `invLogMean`) in
  `PaperLib/Probability/Possibility/TrapezoidalReciprocal.lean`, and
  `Papers.arxiv_2408_02700.parametricExpectation_inv_trapezoidal_paper`,
  `Papers.arxiv_2408_02700.parametricExpectation_inv_spreadTrapezoidal`,
  `Papers.arxiv_2408_02700.inventoryOptOrder_eq_trapezoidalOptOrder`, and
  `Papers.arxiv_2408_02700.inventoryOptOrder_eq_triangularOptOrder` (with $\alpha_i > 0, \beta_i > 0$) in
  `Papers/arxiv_2408_02700/InventoryOptimization.lean`.

---

### 8. Sample-Percentile Calculation Inconsistencies in Section 6, Tables of $A_1, \dots, A_{10}$

- **Source location**: `manuscript.tex`, Section 6, Equation (6.1) and the two tables for
  $A_1, \dots, A_{10}$, lines 594–618 (`arXiv:2408.02700`).
- **Note**: Equation (6.1) specifies applying Vercher et al.'s sample-percentile formulas
  $a = P_{40}$, $b = P_{60}$, $\alpha = P_{40} - P_5$, and $\beta = P_{95} - P_{60}$ uniformly to
  each $11$-element column of the historical demand dataset (`ll. 558–586`) to produce the 10
  trapezoidal numbers $A_i = (a_i, b_i, \alpha_i, \beta_i)$. Under standard Hyndman–Fan Type-7
  linear interpolation (`sampleType7Percentile11`, where rank $h = 10p / 100$ gives $P_5 =
  (x_{(1)} + x_{(2)}) / 2$, $P_{40} = x_{(5)}$, $P_{60} = x_{(7)}$, and $P_{95} = (x_{(10)} +
  x_{(11)}) / 2$):
  1. $a_i$ ($P_{40}$) and $\alpha_i$ ($P_{40} - P_5$) match all 10 printed tuples;
  2. $b_i$ ($P_{60}$) matches for 9 of the 10 items, whereas for Item 4 (`i = 3`) the printed table
     gives $b_4 = 32 = x_{(6)}$ instead of $x_{(7)} = 33$;
  3. $\beta_i$ ($P_{95} - P_{60}$) matches for Items 1, 2, 8, 10 (`i ∈ {0, 1, 7, 9}`, where Item 1
     interpolates $(37 + 44) / 2 - 30 = 10.5$ and Items 2, 8, 10 satisfy $x_{(10)} = x_{(11)}$),
     whereas for Items 3, 4, 5, 6, 7, 9 (`i ∈ {2, 3, 4, 5, 6, 8}`) the printed table uses the
     uninterpolated 10th order statistic $x_{(10)}$ ($b_i + \beta_i = x_{(10)}$) instead of
     $(x_{(10)} + x_{(11)}) / 2$.
  More strongly, no uniform convex combination $\sum_{k=0}^{10} w_k x_{(k+1)}$ ($w_k \ge 0$,
  $\sum_k w_k = 1$) of the 11 order statistics can simultaneously produce all 10 printed $b_i$
  values (witnessed by Item 4 vs. Item 10) or all 10 printed $b_i + \beta_i$ values (witnessed by
  Item 1 vs. Item 3). Because the printed quadruples $A_1, \dots, A_{10}$ are carried forward
  verbatim into the third table (`ll. 624–650`) to compute $x_i^*(\lambda)$, `exampleDemandA..Beta`
  record those printed quadruples while `vercherSampleTrapezoidal11` formalizes the uniform Type-7
  estimator alongside both discrepancy and convex-weight impossibility theorems.
- **Lean counterexamples & comparison theorems**:
  `Papers.arxiv_2408_02700.exampleVercherPercentile_discrepancy` and
  `Papers.arxiv_2408_02700.not_exists_convexWeights_exampleDemand` in
  `Papers/arxiv_2408_02700/NumericalExample.lean`.

---

### 9. Numerical Value for Item 1 ($\lambda = 1/2$) in Section 6, Table 3

- **Source location**: `manuscript.tex`, Section 6, third table (`l. 629`), Row 1 (Item 1),
  column $x_i^*(\lambda = 1/2)$ (`arXiv:2408.02700`).
- **Note**: For Item 1 ($d_1 = 12$, $c_1 = 2$, $h_1 = 0.5$, $A_1 = (28, 30, 9, 10.5)$) at
  $\lambda = 1/2$, Equation (5.12) gives
  $$x_1^*(1/2) = \frac{2 \cdot 12}{0.5 \left[\frac{1}{9}\ln\frac{28}{19} +
    \frac{1}{10.5}\ln\frac{40.5}{30}\right]} = 669.769478\ldots \in (669.76, 669.77),$$
  whereas line 629 prints `668.76` (off by $1$ in the ones digit). All other 29 optimal-order
  entries across the 10 items and $\lambda \in \{1/3, 1/2, 2/3\}$ in lines 629–647 agree with the
  two-decimal floor $\lfloor 100\,x_i^*(\lambda) \rfloor / 100$.
- **Lean counterexample & certified table bounds**:
  `Papers.arxiv_2408_02700.exampleItem1Credibilistic_discrepancy` and
  `Papers.arxiv_2408_02700.exampleOptOrder_enclosure` in
  `Papers/arxiv_2408_02700/NumericalExample.lean`.

## Source & Attribution

- **Title**: *Inventory problems and the parametric measure $m_{\lambda}$*
- **Author**: Irina Georgescu (Department of Informatics and Economic Cybernetics, Bucharest
  University of Economics)
- **Copyright**: Copyright © 2024 Irina Georgescu (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2408.02700 — `arXiv:2408.02700` (`math.OC`, `2024-08-04`;
  `manuscript.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical deed https://creativecommons.org/licenses/by/4.0/, legal code
  https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: Pursuant to Section 5 of `CC BY 4.0`
  (https://creativecommons.org/licenses/by/4.0/legalcode), the original work is provided "as-is" and
  "as-available" without representations or warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2408_02700.lean` and
  `Papers/arxiv_2408_02700/*.lean`, together with `Papers/arxiv_2408_02700/README.md` and
  `## Formalization Notes`, constitute an AI-generated formalization adapted from the
  source preprint `arXiv:2408.02700` by translating its mathematical definitions, equations,
  theorems, proofs, and numerical example into formal Lean 4 code (with statement refinements and
  counterexamples documented in `## Formalization Notes`). No endorsement by, or affiliation with, the original
  author is implied.

## Scope

All mathematical definitions, equations, propositions, lemmas, theorems, corollaries, remarks, and
numerical computations in the compiled manuscript (`manuscript.tex`, Sections 2–6 and Section 8
Appendix; Section 1 Introduction and Section 7 Conclusions consist of literature review and open
modeling directions) are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). No external axioms, axiomatized pillars, or unproven conjecture hypotheses are used.

General possibility-theoretic and Choquet-expectation foundations — arbitrary-supremum possibility
measures $\mathrm{Pos}$, dual necessity measures $\mathrm{Nec}(A) = 1 - \mathrm{Pos}(A^c)$,
Yang–Iwamura parametric measures $m_\lambda = \lambda\,\mathrm{Pos} + (1 - \lambda)\,\mathrm{Nec}$,
Liu's credibility measure $\mathrm{Cred} = m_{1/2}$, non-interactive product possibility spaces and
possibilistic independence, Choquet $m_\lambda$-expectations $E_\lambda(\xi)$ with reflection
duality $E_\lambda(-\xi) = -E_{1-\lambda}(\xi)$ and independent additivity, and trapezoidal plus
reciprocal-trapezoidal distributions — are developed in `PaperLib.Probability.Possibility`
and specialized to the multi-item inventory problem in `Papers/arxiv_2408_02700/`.

## Module Architecture & Section Mapping

- `Papers/arxiv_2408_02700.lean`: Root umbrella re-exporting all paper modules.
- `Papers/arxiv_2408_02700/Preliminaries.lean` (**Sections 2 & 3**):
  - **Section 2 (`ll. 117–171`)**: Distribution-induced possibility, complement-dual necessity,
    $m_\lambda$, and credibility measures on subsets of $\mathbb{R}$
    (`isPossibilityMeasure_ofDistribution_real`, `necessity_ofDistribution_eq_one_sub_sSup_compl`,
    `parametricMeasure_ofDistribution_eq_compl`, `credibility_ofDistribution_eq_half`,
    `necessity_fuzzyVar_eq_one_sub_sSup_compl`, `parametricMeasure_fuzzyVar_eq_compl`), plus
    counterexamples to the literal $\inf_{x \in A} \mu(x)$ formulas in Eqs. (2.4)–(2.8)
    (`not_necessity_ofDistribution_eq_sInf_self`, `not_necessity_fuzzyVar_eq_sInf_self`).
  - **Section 3 (`ll. 173–242`)**: Credibilistic expectation specialization Eq. (3.2)
    (`credibilityExpectation_eq_half_real`), independent linearity Proposition 3.1 Eqs. (3.3)–(3.4)
    (`parametricExpectation_add_smul_indep`) with dependent and negative-scalar counterexamples
    (`exists_not_parametricExpectation_add_without_indep`,
    `exists_not_parametricExpectation_smul_neg`), strict positivity Lemma 3.2
    (`parametricExpectation_pos_of_pos_of_param_pos`,
    `parametricExpectation_pos_of_bounded_away_zero`) with the $\lambda = 0$ counterexample
    (`exists_pos_fuzzyVar_parametricExpectation_zero_eq_zero`), trapezoidal membership and
    cumulative $m_\lambda$-distribution Eqs. (3.5)–(3.6) (`trapezoidalRightRamp_discrepancy`,
    `trapezoidalCDF_numerator_discrepancy`, `parametricMeasure_Iic_trapezoidal_real`), and
    trapezoidal/triangular expectations Proposition 3.4 Eq. (3.7) and Corollary 3.5 Eq. (3.8)
    (`parametricExpectation_trapezoidal_real`, `parametricExpectation_triangular_real`).
- `Papers/arxiv_2408_02700/InventoryOptimization.lean` (**Sections 4, 5 & 8 Appendix**):
  - **Section 4 (`ll. 244–360`)**: Single-item and multi-item profits Eqs. (4.1)–(4.2)
    (`itemInventoryProfit`, `totalInventoryProfit`), reduced separable objective Eqs. (4.5)–(4.6)
    (`reducedInventoryObjective`), exact Choquet reflection expansion of $E_\lambda(\pi(\vec{x},
    \vec{D}))$ with $1 - \lambda$ (`parametricExpectation_totalInventoryProfit`), credibilistic
    agreement at $\lambda = 1/2$ (`credibilityExpectation_totalInventoryProfit`), disproof of
    literal Eq. (4.5) for $\lambda \neq 1/2$
    (`exists_not_parametricExpectation_totalInventoryProfit_eq_reduced`), coordinate derivatives and
    first-order stationarity Eq. (4.9) (`hasDerivAt_reducedInventoryObjective_coord`,
    `deriv_reducedInventoryObjective_eq_zero_iff`), completion-of-the-square identity
    (`reducedInventoryObjective_sub_eq_sum_sq`), and unique global maximization Proposition 4.4
    Eq. (4.8) (`inventoryOptOrder`, `isMaxOn_reducedInventoryObjective`,
    `isMaxOn_reducedInventoryObjective_of_pos_demands`, `isMaxOn_credibility_totalInventoryProfit`,
    `isMaxOn_expectation_totalInventoryProfit`).
  - **Section 5 (`ll. 362–538`)**: Reciprocal expectations for positive trapezoidal and triangular
    fuzzy numbers in endpoint and spread parametrizations, Proposition 5.1 Eq. (5.1), Corollary 5.2
    Eq. (5.4), and Remarks 5.3–5.5 Eqs. (5.5)–(5.8) (`parametricExpectation_inv_trapezoidal_paper`,
    `not_parametricExpectation_inv_degenerate_eq_div_zero`,
    `credibilityExpectation_inv_trapezoidal_paper`, `parametricExpectation_inv_triangular_paper`,
    `credibilityExpectation_inv_triangular_paper`, `trapezoidalMembership_spread_eq`,
    `parametricExpectation_inv_spreadTrapezoidal`, `parametricExpectation_inv_spreadTriangular`),
    closed-form optimal order quantities Theorem 5.6 Eq. (5.9), Corollary 5.7 Eq. (5.10), and
    Eqs. (5.11)–(5.13) (`trapezoidalOptOrder`, `triangularOptOrder`,
    `inventoryOptOrder_eq_trapezoidalOptOrder`, `inventoryOptOrder_eq_triangularOptOrder`,
    `trapezoidalOptOrder_one_third`, `trapezoidalOptOrder_one_half`,
    `trapezoidalOptOrder_two_thirds`), and constructive product-space realization
    (`exists_trapezoidalInventoryRealization`).
  - **Section 8 Appendix (`ll. 683–722`)**: Parameter monotonicity Lemma 8.1
    (`parametricExpectation_trapezoidal_mono_param`) and antitone/strictly antitone comparative
    statics of optimal order quantities Proposition 8.2 (`inventoryOptOrder_trapezoidal_anti_param`,
    `inventoryOptOrder_trapezoidal_strictAnti_param`).
- `Papers/arxiv_2408_02700/NumericalExample.lean` (**Section 6**):
  - **Section 6 (`ll. 540–658`)**: $11 \times 10$ demand table (`exampleDemandDataset`), sorted
    order statistics (`exampleSortedSample`, `exampleSortedSample_perm_and_mono`), Vercher et al.
    percentile formula Eq. (6.1) and uniform Type-7 sample percentile operator
    (`vercherTrapezoidalParams`, `sampleType7Percentile11`, `vercherSampleTrapezoidal11`,
    `exampleVercherPercentile_discrepancy`, `not_exists_convexWeights_exampleDemand`), 10-item
    parameters and domain validity (`exampleDemandA`, `exampleDemandB`, `exampleDemandAlpha`,
    `exampleDemandBeta`, `exampleRevenue`, `exampleFixedCost`, `exampleHoldingCost`,
    `exampleDemand_valid`), constructive 10-item product-space optimality and Remark 6.1 strict
    decrease (`examplePossibilityMeasure`, `exampleDemandFamily`, `exampleInventoryModel_optimal`,
    `exampleOptOrder_strict_decrease`), and certified $0.01$-width rational enclosures for all 30
    entries of Table 3 together with the Item 1 ($\lambda = 1/2$) digit discrepancy
    (`exampleTablePrinted`, `exampleTableTruncatedFloor`, `exampleOptOrder_enclosure`,
    `exampleItem1Credibilistic_discrepancy`).
