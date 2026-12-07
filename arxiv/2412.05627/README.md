# Formalization of `arXiv:2412.05627`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer to the compiled LaTeX source `main.tex` (`arXiv:2412.05627`). Minor typographical index misprints that are immediately transparent from adjacent equations (e.g. $v^{2m-2}$ for $u^{2m-2}$ on line 801 and $K - au$ for $K - ak$ on line 826) are corrected silently in the formalization; only compiled claims that fail mathematically under the stated assumptions are recorded here.

### 1. Index-Order Inversion in the $T_m^{(1)}(k)$ Inner-Sum Identity (`\eqref{sum}`, `main.tex:708–732`)

- **Compiled source statement**: In Subsubsection 2.2.3 (`main.tex`, lines 708–732), for $1 \le v \le K = \lfloor k / \eta \rfloor$ with $c > 0$ and $\eta = c\alpha + d > 0$, the proof splits by the sign of $\alpha$ and states `\eqref{sum}`:
  $$\sum_{-\frac{k+dv}{c}\le w\le \frac{k-dv}{c}}\frac{1}{\alpha v-w} = \pi\cot \pi\alpha v + \sum_{\frac{k-dv}{c}-\lfloor\alpha v\rfloor < w \le \frac{k+dv}{c}+\lfloor\alpha v\rfloor}\frac{1}{w-\{\alpha v\}} + \sum_{\frac{k+dv}{c}+\lfloor\alpha v\rfloor < w}\frac{2\{\alpha v\}}{w^2-\{\alpha v\}^2}.$$
- **Note**: Let $A := \lfloor\frac{k+dv}{c}\rfloor + \lfloor\alpha v\rfloor$ and $B := \lfloor\frac{k-dv}{c}\rfloor - \lfloor\alpha v\rfloor$. Recombining the shifted $N$-tail sums requires $B \le A$, which is equivalent to $dv + c\lfloor\alpha v\rfloor \ge 0$ when the endpoints hit integers. Although $\eta = c\alpha + d > 0$, one can have $dv + c\lfloor\alpha v\rfloor < 0$ (and hence $B > A$) for small $v$. In that regime, the finite discrepancy sum in `\eqref{sum}` drops the missing terms $-\sum_{A < w \le B} \frac{1}{w + \{\alpha v\}}$ and the infinite tail begins at $w > B$ rather than $w > A$.
- **Counterexample (`Papers.arxiv_2412_05627.eqref_sum_counterexample` in [InnerSums.lean](Papers/arxiv_2412_05627/InnerSums.lean))**: For $c = 2$, $d = 1$, $\alpha = \sqrt{2}/10 - 1/2$ ($\eta = \sqrt{2}/5 > 0$), $v = 1$, and $k = 10$, all standing hypotheses hold ($K = \lfloor 10/\eta \rfloor = 35$, so $1 \le v \le K$), yet $\lfloor \alpha v \rfloor = -1$, $A = 4 < 5 = B$, and the two sides of `\eqref{sum}` differ by $\frac{1}{5 + \{\alpha v\}} + \frac{2\{\alpha v\}}{25 - \{\alpha v\}^2} \ne 0$.
- **Repair in formalization**:
  - `Papers.arxiv_2412_05627.t1InnerSum_eq` ([InnerSums.lean](Papers/arxiv_2412_05627/InnerSums.lean)) proves the general exact identity valid for all $k \ge 0$, $c > 0$, and $\alpha v \notin \mathbb{Z}$, with finite term $\sum_{w=B+1}^A \frac{1}{w - \{\alpha v\}} - \sum_{w=A+1}^B \frac{1}{w + \{\alpha v\}}$ and tail starting at $\max(A, B) + 1$.
  - `Papers.arxiv_2412_05627.t1InnerSum_eq_of_nonneg` and `Papers.arxiv_2412_05627.nonneg_of_le_eta_mul` establish the sharp sufficient condition $0 \le dv + c\lfloor \alpha v \rfloor$ (implied whenever $\eta v \ge c$) under which verbatim `\eqref{sum}` holds. Because $|B - A| \le 2$ when $B > A$, the uniform bound `\eqref{t_m^1-4}` (`t1InnerSum_asymp_bound`) and Theorem `\ref{main theorem}` remain completely unaffected.

### 2. Index-Order Inversion in the $T_m^{(2)}(k)$ Inner-Sum Expansion (`main.tex:773–778`)

- **Compiled source statement**: In Subsubsection 2.2.3 (`main.tex`, lines 773–778), for $1 \le u \le k$, the proof asserts:
  $$\sum_{-\frac{K-au}{c}-1\le w\le \frac{K+au}{c}}\frac{1}{V\alpha u-w} = \pi\cot \pi V\alpha u - \sum_{\frac{K-au}{c}+\lfloor V\alpha u\rfloor+1 < w \le \frac{K+au}{c}-\lfloor V\alpha u\rfloor}\frac{1}{w+\{V\alpha u\}} + \sum_{\frac{K+au}{c}-\lfloor V\alpha u\rfloor < w}\frac{2\{V\alpha u\}}{w^2-\{V\alpha u\}^2}.$$
- **Note**: Let $A := \lfloor\frac{K-au}{c}\rfloor + \lfloor V\alpha u\rfloor + 1$ and $B := \lfloor\frac{K+au}{c}\rfloor - \lfloor V\alpha u\rfloor$. Using $c V\alpha = a - \eta^{-1}$, one has $au - c\lfloor V\alpha u\rfloor = \frac{u}{\eta} + c\{V\alpha u\} > 0$, which ensures $\lfloor\frac{K-au}{c}\rfloor + \lfloor V\alpha u\rfloor \le B$ but allows $A = B + 1$ when the $+1$ shift from the boundary term $w \ge -\frac{K-au}{c} - 1$ is included. Whenever $A = B + 1$, the printed finite sum is empty and the infinite tail misses the $w = A$ term while an uncancelled $+\frac{1}{A - \{V\alpha u\}}$ remains on the left.
- **Counterexample (`Papers.arxiv_2412_05627.l774_counterexample` in [InnerSums.lean](Papers/arxiv_2412_05627/InnerSums.lean))**: For $V = \begin{pmatrix} 1 & 1 \\ 3 & 4 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$, $\alpha = \sqrt{2}/10 - 1$ ($\eta = 1 + 3\sqrt{2}/10 > 0$), $u = 1$, and $k = 15$ ($K = 10$), all standing hypotheses hold ($A = 4 > 3 = B$), and the verbatim printed expansion fails.
- **Repair in formalization**: `Papers.arxiv_2412_05627.t2InnerSum_eq` ([InnerSums.lean](Papers/arxiv_2412_05627/InnerSums.lean)) provides the exact general identity with finite sums $\sum_{w=B+1}^A \frac{1}{w - \{V\alpha u\}} - \sum_{w=A+1}^B \frac{1}{w + \{V\alpha u\}}$ and tail starting at $\max(A, B) + 1$. Since $A - B \le 1$, `\eqref{t_m^2-3}` (`t2InnerSum_asymp_bound`) and Theorem `\ref{main theorem}` remain unaffected.

### 3. Sign discrepancy in Lerch's Functional Equation (`\eqref{lerch}`, `main.tex:358–379`)

- **Compiled source statement**: In the Remark at the end of Subsection 1.2 (`main.tex`, lines 358–379), taking $V = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ in Theorem `\ref{main theorem}` is stated to give, for any algebraic irrational real number $\alpha$ and integer $m \ge 2$,
  $$\xi\left(2m-1,\alpha\right)-\alpha^{2m-2}\xi\left(2m-1,\alpha^{-1}\right) = \left(-1\right)^{m-1}\left(2\pi\right)^{2m-1}\sum_{\ell=0}^{2m}\frac{B_\ell B_{2m-\ell}}{\ell!\left(2m-\ell\right)!}\alpha^{2m-\ell-1}.$$
- **Note**: For $V = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$, one has $\eta = \alpha$ and $V\alpha = -\alpha^{-1}$ (not $+\alpha^{-1}$). Because $\xi(2m - 1, \cdot)$ is an odd function of its second argument ($\xi(2m - 1, -\beta) = -\xi(2m - 1, \beta)$, formalized in `cotZetaOdd_neg`), the left-hand side limit of Theorem `\ref{main theorem}` is $\xi(2m - 1, \alpha) - \alpha^{2m - 2}\xi(2m - 1, -\alpha^{-1}) = \xi(2m - 1, \alpha) + \alpha^{2m - 2}\xi(2m - 1, \alpha^{-1})$, with a $+$ sign rather than a $-$ sign.
- **Counterexample (`Papers.arxiv_2412_05627.lerch_printed_sign_counterexample` in [BerndtArakawa.lean](Papers/arxiv_2412_05627/BerndtArakawa.lean))**: For the golden ratio $\alpha = \frac{1 + \sqrt{5}}{2} > 0$ and $m = 2$, $\alpha^{-1} = \alpha - 1$ implies $\xi(3, \alpha^{-1}) = \xi(3, \alpha)$, while the right-hand side evaluates to $-\frac{\pi^3 \alpha}{45} \ne 0$. Combining the printed $-$ equation with the true $+$ equation yields $\xi(3, \alpha) = 0$ and hence $-\frac{\pi^3 \alpha}{45} = 0$, a contradiction.
- **Repair in formalization**: `Papers.arxiv_2412_05627.lerch_functional_equation` ([BerndtArakawa.lean](Papers/arxiv_2412_05627/BerndtArakawa.lean)) proves the corrected functional equation
  $$\xi\left(2m-1,\alpha\right)+\alpha^{2m-2}\xi\left(2m-1,\alpha^{-1}\right) = \left(-1\right)^{m-1}\left(2\pi\right)^{2m-1}\sum_{\ell=0}^{2m}\frac{B_\ell B_{2m-\ell}}{\ell!\left(2m-\ell\right)!}\alpha^{2m-\ell-1}$$
  for every algebraic irrational real number $\alpha$ (both $\alpha > 0$ and $\alpha < 0$) and every integer $m \ge 2$.

## Source & Attribution

- **Title**: *On a certain identity for the cotangent zeta finite Dirichlet series and its application to the Berndt--Arakawa formula*
- **Author(s)**: Masaaki Furusawa, Tomo Narahara
- **Copyright**: Copyright © 2024 Masaaki Furusawa, Tomo Narahara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.05627 (`arXiv:2412.05627v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*(Note: the compiled LaTeX header in `main.tex` uses the shorter title *On a certain identity for the cotangent finite Dirichlet series and its application to the Berndt--Arakawa formula*.)*

## Mathematical Scope

This formalization covers all definitions, lemmas, propositions, and theorems in Sections 1–2 of `main.tex` (`arXiv:2412.05627`), proved unconditionally with zero `sorry`s **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Rather than axiomatizing external analytic or number-theoretic theorems, the proofs build directly on upstream Mathlib and TauCeti theorems:

- **Roth's theorem & rational heights**: `IsAlgebraic.exists_pos_mul_mulHeight₁_rpow_neg_le_abs_sub` (`TauCeti.NumberTheory.DiophantineApproximation.Roth.Theorem`) and `Rat.mulHeight₁_intCast_div_le`, `Rat.den_le_mulHeight₁` (`TauCeti.NumberTheory.Height.Rat`), used both for the absolute convergence of $\xi(s, \alpha)$ when $\mathrm{Re}(s) > 1$ and for the decay of the boundary fractional-part error term in `\eqref{main identity2}` as $k \to \infty$.
- **Bernoulli Fourier series & cotangent expansion**: `Mathlib.NumberTheory.ZetaValues` (`bernoulliFun`, Fourier series of `periodizedBernoulli`) and `Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent` (`cot_series_rep`).
- **Real quadratic fields & totally positive units**: `NumberField.totallyPositiveIntegerUnits` (`TauCeti.NumberTheory.NumberField.TotallyPositive`) and `Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex`, proving unconditionally the existence of a totally positive unit $\eta$ and $V \in \mathrm{SL}_2(\mathbb{Z})$ with $c > 0$ fixing $(\alpha, 1)^\top$ (`exists_totallyPositiveUnit_sl2_of_realQuadratic`).

Three local statement discrepancies present in `main.tex` (two intermediate index-range inversions in Subsubsection 2.2.3 and one printed sign discrepancy in `\eqref{lerch}` in Subsection 1.2) are documented, formally disproved via explicit counterexamples on genuine carriers, and repaired in `## Formalization Notes`.

## Module Map

| Module | Source correspondence | Key declarations |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2412_05627/Defs.lean) | Sec. 1 (`\eqref{cot zeta}`), Subsec. 1.1–1.2, Subsec. 2.1–2.2 (`\eqref{the series}`–`\eqref{u}`) | `eChar`, `cotZeta`, `cotZetaOdd`, `finiteCotZeta`, `mobiusAction`, `berndtArakawaSum`, `mainIdentityErrorTerm`, `bernoulliExpSum`, `doubleLatticeKernel`, `doubleLatticeSum`, `t1Sum`, `t2Sum`, `uSum` |
| [BernoulliAsymptotics.lean](Papers/arxiv_2412_05627/BernoulliAsymptotics.lean) | Lemma `\ref{lemma1}` (`\eqref{e:1-2}`), `\eqref{character}` | `sum_eChar_zmod`, `bernoulliExpSum_eq_zero_of_one_of_int`, `norm_bernoulliExpSum_sub_le_of_two_le`, `norm_bernoulliExpSum_one_sub_le`, `bernoulliExpSum_isBigO` |
| [Deformations.lean](Papers/arxiv_2412_05627/Deformations.lean) | Subsec. 2.2.1 (`\eqref{e:1-0}`, `\eqref{e:1-1}`, `\eqref{e: first m=2}`), Subsec. 2.2.2 (`\eqref{u-0}`) | `doubleLatticeKernel_eq_sum`, `doubleLatticeKernel_partial_fractions`, `doubleLatticeSum_eq_sum_bernoulliExpSum`, `doubleLatticeSum_first_asymptotic`, `uSum_asymptotic` |
| [SecondDeformation.lean](Papers/arxiv_2412_05627/SecondDeformation.lean) | Subsec. 2.2.2 (`\eqref{s_m^1}`, `\eqref{s_m^2}`, `\eqref{t_m^1}`–`\eqref{u}`) | `doubleLatticeSum_eq_t1_t2_u` |
| [CotangentZeta.lean](Papers/arxiv_2412_05627/CotangentZeta.lean) | Sec. 1 (`\eqref{cot zeta}`), Theorem `\ref{ba formula}` (existence of $\eta, V$) | `summable_cotZeta_norm`, `summable_cotZeta`, `summable_cotZetaOdd`, `tendsto_finiteCotZeta_cotZetaOdd`, `cotZetaOdd_neg`, `exists_totallyPositiveUnit_sl2_of_realQuadratic` |
| [InnerSums.lean](Papers/arxiv_2412_05627/InnerSums.lean) | Subsec. 2.2.3 (`\eqref{sum}`, `\eqref{t_m^1-4}`, `\eqref{t_m^2-3}`) | `tendsto_sum_Icc_inv_sub_eq_pi_mul_cot`, `t1InnerSum_eq`, `t1InnerSum_eq_of_nonneg`, `eqref_sum_counterexample`, `t1InnerSum_asymp_bound`, `t2InnerSum_eq`, `l774_counterexample`, `t2InnerSum_asymp_bound` |
| [MainIdentity.lean](Papers/arxiv_2412_05627/MainIdentity.lean) | Subsec. 2.2.4 (`\eqref{t_m^1-0}`–`\eqref{s_m(k)-2}`), Theorem `\ref{main theorem}` (`\eqref{main identity2}`) | `t1Sum_asymptotic`, `t2_boundary_denom_eq`, `c_inv_mul_one_sub_fract_le`, `t2Sum_asymptotic`, `main_theorem` |
| [BerndtArakawa.lean](Papers/arxiv_2412_05627/BerndtArakawa.lean) | Theorem `\ref{ba formula}` (`\eqref{e: ba formula}`), Remark (`\eqref{lerch}`) | `tendsto_mainIdentityErrorTerm_zero`, `berndt_arakawa_formula_of_sl2`, `exists_berndt_arakawa_formula`, `lerch_functional_equation`, `lerch_printed_sign_counterexample` |
| [../arxiv-2412.05627.lean](Papers/arxiv_2412_05627/) | Root re-export module | Re-exports all modules in `Papers.arxiv_2412_05627` |
