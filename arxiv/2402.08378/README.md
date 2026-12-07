# Formalization of `arXiv:2402.08378v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Christian Berg, *"A complete Bernstein function related to the fractal
dimension of Pascal's pyramid modulo a prime"* (`berg133arxiv2.tex`,
`arXiv:2402.08378v3`, dated `27.1.2025`; published in *Expositiones Mathematicae*, DOI
`10.1016/j.exmath.2024.125601`).

## Formalization Notes

Source inspected: `berg133arxiv2.tex` (`arXiv:2402.08378v3`,
dated `27.1.2025`; published in *Expositiones Mathematicae*, DOI `10.1016/j.exmath.2024.125601`).

Each item below records a compiled mathematical claim in `berg133arxiv2.tex` that does not hold on
its stated domain, together with a Lean-verified counterexample and adjusted formulation in
`Papers/arxiv_2402_08378/RatioQuestion.lean` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

---

### 1. Domain of Strict Inequality in `\label{eq:cor1}` (`berg133arxiv2.tex`, lines 353–367)

- **Compiled source claim:**
  > For $0 < r < 1$ we have
  > $$0 < f_r(x) < r \frac{1 + x}{1 + r x}, \qquad x > -1.$$
- **Mathematical analysis:**
  From `\label{eq:cor3}`, $f_r'(x) > 0$ implies
  $r(1+x)\log(1+x) > (1+rx)\log(1+rx)$ for $x \in (-1, \infty) \setminus \{0\}$ (and equality at
  $x = 0$). Dividing by $(1+rx)\log(1+x)$ reverses sign whenever $\log(1+x) < 0$, i.e., for
  $x \in (-1, 0)$:
  - for $x > 0$, $\log(1+x) > 0$, so $f_r(x) < r\frac{1+x}{1+rx}$;
  - at $x = 0$, $f_r(0) = r = r\frac{1+0}{1+r\cdot 0}$ (equality holds, so strict `<` fails);
  - for $-1 < x < 0$, $\log(1+x) < 0$, so the inequality reverses:
    $$r\frac{1+x}{1+rx} < f_r(x).$$
- **Verified counterexample & adjusted formulation (`Papers/arxiv_2402_08378/RatioQuestion.lean`):**
  - Counterexample: `Papers.arxiv_2402_08378.eq_cor1_counterexample` refutes the unrestricted
    statement over $x > -1$ (witnessed at $r = 1/2$, $x = -1/2$, as well as $x = 0$).
  - Adjusted formulation: `Papers.arxiv_2402_08378.bergFnReal_cor1_sharp` proves $0 < f_r(x)$ on
    $(-1, \infty)$, $f_r(x) < r\frac{1+x}{1+rx}$ on $(0, \infty)$, equality at $x = 0$, and
    $r\frac{1+x}{1+rx} < f_r(x)$ on $(-1, 0)$.

---

### 2. Domain of Strict Inequality in `\label{eq:2cor1}` (`berg133arxiv2.tex`, lines 439–450)

- **Compiled source claim:**
  > For $r > 1$ we have
  > $$f_r(x) > r \frac{1 + x}{1 + r x}, \qquad x > -1/r.$$
- **Mathematical analysis:**
  Since $f_r'(x) < 0$ for $r > 1$, Equation `\label{eq:cor3}` gives
  $r(1+x)\log(1+x) < (1+rx)\log(1+rx)$ away from $x = 0$. Dividing by $(1+rx)\log(1+x)$ yields:
  - for $x > 0$, $\log(1+x) > 0$, so $f_r(x) > r\frac{1+x}{1+rx}$;
  - at $x = 0$, $f_r(0) = r = r\frac{1+0}{1+r\cdot 0}$ (equality holds, so strict `>` fails);
  - for $-1/r < x < 0$, $\log(1+x) < 0$, so the inequality reverses:
    $$f_r(x) < r\frac{1+x}{1+rx}.$$
- **Verified counterexample & adjusted formulation (`Papers/arxiv_2402_08378/RatioQuestion.lean`):**
  - Counterexample: `Papers.arxiv_2402_08378.eq_2cor1_counterexample` refutes the unrestricted
    statement over $x > -1/r$ (witnessed at $r = 2$, $x = -1/4$, as well as $x = 0$).
  - Adjusted formulation: `Papers.arxiv_2402_08378.bergFnReal_2cor1_sharp` proves
    $r\frac{1+x}{1+rx} < f_r(x)$ on $(0, \infty)$, equality at $x = 0$, and
    $f_r(x) < r\frac{1+x}{1+rx}$ on $(-1/r, 0)$.

---

### 3. Section 5 Counterexample Candidate and Partial-Fraction Criterion (`berg133arxiv2.tex`, lines 515–520)

- **Compiled source claim (Section 5):**
  > A counterexample to the implication [$f \in \mathcal{CBF} \implies f(rx)/f(x) \in \mathcal{CBF}$
  > when $0 < r < 1$] is obtained, when $f(x) = x/(x+1) + x/(x+3)$ which is a complete Bernstein
  > function. A small calculation shows that
  > $$\frac{f(x/4)}{f(x)} = \frac{(x+1)(x+3)(x+8)}{(x+2)(x+4)(x+12)}
  >   = 1 - \frac{3/10}{x+2} - \frac{3/4}{x+4} - \frac{99/20}{x+12}.$$
  > Since we have negative coefficients in the partial fraction decomposition, the conclusion is that
  > the function $f(x/4)/f(x) \notin \mathcal{CBF}$.
- **Mathematical analysis:**
  The algebraic partial-fraction identity for
  $h(x) := \frac{(x+1)(x+3)(x+8)}{(x+2)(x+4)(x+12)}$ is exact. However, a function $h$ belongs
  to $\mathcal{CBF}$ when $h(x)/x$ (rather than $h(x)$) is a Stieltjes function with positive
  weights, i.e., when
  $$h(x) = c + \sum_k a_k \frac{x}{x + t_k}
    = \left(c + \sum_k a_k\right) - \sum_k \frac{a_k t_k}{x + t_k}$$
  with $c \ge 0$ and $a_k \ge 0$. Negative coefficients $-\frac{b_k}{x+t_k}$ in $h(x)$ with
  $\sum_k \frac{b_k}{t_k} \le 1$ therefore correspond to **positive** weights $a_k = b_k/t_k > 0$
  and a nonnegative constant $c = 1 - \sum_k a_k$. Specifically:
  $$\frac{(x+1)(x+3)(x+8)}{(x+2)(x+4)(x+12)}
    = \frac{1}{4} + \frac{3}{20}\frac{x}{x+2} + \frac{3}{16}\frac{x}{x+4}
      + \frac{33}{80}\frac{x}{x+12},$$
  so Berg's candidate $f(x/4)/f(x)$ **is** a complete Bernstein function.
- **Verified counterexample to Berg's candidate & genuine Section 5 repair (`Papers/arxiv_2402_08378/RatioQuestion.lean`):**
  - Refutation of the candidate claim:
    `Papers.arxiv_2402_08378.bergSection5ClaimedRatio_eq_partial_fraction`,
    `Papers.arxiv_2402_08378.bergSection5ClaimedRatio_eq_cbf_sum`, and
    `Papers.arxiv_2402_08378.isCompleteBernsteinFunction_bergSection5ClaimedRatio` establish that
    `bergSection5ClaimedRatio` satisfies `TauCeti.IsCompleteBernsteinFunction`.
  - Genuine counterexample to the Section 5 question:
    `bergRatioCounterexample x = x / (x + 1) + x / (x + 5)` (in $\mathcal{CBF}$ by
    `isCompleteBernsteinFunction_bergRatioCounterexample`) with $r = 1/2$ has ratio
    $g(x/2)/g(x) = \frac{(x+1)(x+5)(x+6)}{(x+2)(x+3)(x+10)}$, whose unique slit-plane holomorphic
    extension has strictly negative imaginary part at $z_0 = -3 + \frac{i}{10} \in \mathbb{H}$,
    proved in `not_isCompleteBernsteinFunction_bergRatioCounterexample_half`,
    `not_isCompleteBernsteinFunction_bergRatioCounterexample_ratio`, and
    `exists_isCompleteBernsteinFunction_and_not_isCompleteBernsteinFunction_ratio`.

## Source & Attribution

- **Title**: *A complete Bernstein function related to the fractal dimension of Pascal's pyramid modulo a prime*
- **Author(s)**: Christian Berg
- **Copyright**: Copyright © 2024 Christian Berg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.08378 (`arXiv:2402.08378v3`); arXiv math.CA; published in *Expositiones Mathematicae*, DOI `10.1016/j.exmath.2024.125601`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalization notes:** Three compiled mathematical claims in `berg133arxiv2.tex` (`\label{eq:cor1}`, and the Section 5 candidate $x/(x+1) + x/(x+3)$ at $r = 1/4$) do not hold
  as stated. Their Lean-verified counterexamples and adjusted formulations are in
  `Papers/arxiv_2402_08378/RatioQuestion.lean` and documented in
  `## Formalization Notes`.
- **Non-theorem figures & motivating preprint:** The illustrative function plots of $\sigma_{0.5}$
  (`sig1.eps`, `sig2.eps`) and $\omega_{2.5}$ (`om1.eps`, `om2.eps`) in Section 1 carry no
  mathematical claims and are omitted. David Bradley's motivating number-theoretic preprint
  (`\cite{Brad}`) appears only as historical context for the conjecture $f_r \in \mathcal{BF}$,
  which Berg's theorems settle unconditionally.

## Module Structure

All paper-specific declarations live inside `namespace Papers.arxiv_2402_08378`:

- [`Papers/arxiv_2402_08378.lean`](Papers/arxiv_2402_08378/) — root module re-exporting all eight submodules.
- [`Defs.lean`](Papers/arxiv_2402_08378/Defs.lean) — `bergFn`, `bergFnReal`, spectral densities `bergSigma`, `bergOmega`, boundary density `bergPhi`, slit-plane holomorphicity, continuity at $0$, limit $1$ at $+\infty$, functional identity `eq:Son`, and imaginary-part formula `eq:Ifr`.
- [`PickSetup.lean`](Papers/arxiv_2402_08378/PickSetup.lean) — pointwise and locally uniform upper-half-plane boundary limits to $\varphi_r$, strict positivity $\mathrm{Im}\,f_r > 0$ on $\mathbb{H}$ (`thm:min`), and $\alpha_r = \mathrm{Re}\,f_r(i)$.
- [`PickRepresentation.lean`](Papers/arxiv_2402_08378/PickRepresentation.lean) — `bergAlpha`, `IsPickFunction` and `RepresentsBergPick` (`eq:fr4`), integrability of $\sigma_r(t)/(1+t^2)$, complex representation `eq:fr5`, and second identity in `eq:sig`.
- [`SmallR.lean`](Papers/arxiv_2402_08378/SmallR.lean) — `bergSigmaMeasure`, `bergMulSigmaMeasure`, `bergMu`, integrability of $\sigma_r$, `eq:fr2`/`eq:fr3`/`eq:fr31`, first identity in `eq:sig`, `thm:main0`/`thm:main1` (`IsCompleteBernsteinFunction`, `IsStieltjesFunction`), strict monotonicity and strict concavity on $(-1, \infty)$, $\lim_{x \to -1^+} f_r(x) = 0$, and `eq:cor2`.
- [`LargeR.lean`](Papers/arxiv_2402_08378/LargeR.lean) — `bergOmegaMeasure`, `thm:main0` ($r \ge 1$) and `thm:main2` (`RepresentsStieltjes`, `eq:41`, `eq:42`), strict anti-monotonicity and strict convexity on $(-1/r, \infty)$, $\lim_{x \to (-1/r)^+} f_r(x) = +\infty$, `eq:2cor2`, and `thm:Rem2`.
- [`SmallRRemarks.lean`](Papers/arxiv_2402_08378/SmallRRemarks.lean) — Remark 1 (`thm:Rem1`: existence of threshold $r_0 \in (0.095, 0.1)$ and piecewise monotonicity of $\sigma_r$ on $(1, 1/r)$) and Remark 3 (`thm:Rem3`: strict monotonicity of $t\sigma_r$ on $(1, 1/r)$, $f_r \notin \mathcal{TBF}$, complex/real derivative `hasDerivAt_bergFn`/`deriv_bergFn_eq`/`bergFnReal_deriv_eq`, $f_r' \in \mathcal{S}_2 \setminus \mathcal{S}$, $f_r' \in \mathcal{LCM}$, $f_r \in \mathcal{HBF}$, `bergBernsteinDensity`, and Bernstein integral representation).
- [`RatioQuestion.lean`](Papers/arxiv_2402_08378/RatioQuestion.lean) — derivative formula (`eq:cor3`), counterexamples and adjusted formulations for `eq:cor1` and `eq:2cor1`, Section 5 necessity ($f(0)=0$ or constant), refutation of $x/(x+1)+x/(x+3)$ at $r = 1/4$, and counterexample $x/(x+1)+x/(x+5)$ at $r = 1/2$.
- [`Convolution.lean`](Papers/arxiv_2402_08378/Convolution.lean) — Section 4 (`eq:Son1`, `bergLaplaceG`, `bergLaplaceGMeasure`, `eq:Lap1`, `bergLaplaceH`, `bergLaplaceHMeasure`, `eq:Lap2`), the `TFAE` equivalence between `eq:Son1`, $g_r \star (\delta_0 + h_r) = m$, and the Volterra equation $g_r(x) + \int_0^x g_r(s) h_r(x-s)\,ds = 1$, and unconditional proofs of both.

Supporting paper-independent background modules used by this formalization live in `PaperLib`:
- `PaperLib.Analysis.Complex.PickBoundary` — upper-half-plane harmonic boundary minimum principle, Berg–Pick representation, Stieltjes–Perron uniqueness, and boundary density/atom recovery.
- `PaperLib.Analysis.CompletelyMonotone.ThorinBernstein` — Thorin–Bernstein class $\mathcal{TBF}$ and its characterization via $f' \in \mathcal{S}$.
- `PaperLib.Analysis.CompletelyMonotone.GeneralizedStieltjes` — generalized Stieltjes functions $\mathcal{S}_\lambda$, $\mathcal{S}_1 = \mathcal{S}$, $f' \in \mathcal{S}_2$ for $f \in \mathcal{CBF}$, and scaling invariance.
- `PaperLib.Analysis.CompletelyMonotone.LogCompletelyMonotone` — logarithmically completely monotone ($\mathcal{LCM}$) and Horn–Bernstein ($\mathcal{HBF}$) functions, plus separation $\mathcal{S}_3 \setminus \mathcal{LCM}$.
- `PaperLib.Analysis.CompletelyMonotone.SteutelKristiansen` — unconditional proof under standard Lean axioms of $\mathcal{S}_2 \setminus \{0\} \subseteq \mathcal{LCM}$ and $\mathcal{CBF} \subseteq \mathcal{HBF}$, together with base-case and sharpness lemmas.

## Paper-to-Lean Correspondence

| Source Reference (`berg133arxiv2.tex`) | Lean Declaration(s) (`Papers.arxiv_2402_08378`) | Status |
|:--- |:--- |:--- |
| Abstract, `f_r(0) = r`, $\lim_{x\to\infty} f_r(x) = 1$, slit-plane extension | `bergFn`, `bergFnReal`, `bergFn_zero`, `bergFnReal_zero`, `analyticOnNhd_bergFn`, `continuousOn_bergFnReal`, `tendsto_bergFnReal_atTop` | Standard Lean axioms |
| `\label{thm:main0}` ($0 \le r \le 1$) | `isCompleteBernsteinFunction_bergFnReal` | Standard Lean axioms |
| `\label{thm:main0}` ($1 \le r$) | `isStieltjesFunction_bergFnReal` | Standard Lean axioms |
| `\label{thm:main1}`, `\label{eq:sig}` | `bergSigma`, `bergSigmaMeasure`, `bergMulSigmaMeasure`, `bergMu`, `bergFn_eq_fr2`, `one_sub_bergFn_eq_fr3`, `bergFn_div_eq_fr31`, `representsCompleteBernstein_bergFnReal`, `isStieltjesFunction_one_sub_bergFnReal`, `isStieltjesFunction_bergFnReal_div`, `tendsto_bergSigma_nhdsGT_one`, `tendsto_bergSigma_atTop`, `integral_bergSigma`, `integral_bergSigma_div_one_add_sq`, `strictMonoOn_bergFnReal`, `strictConcaveOn_bergFnReal`, `tendsto_bergFnReal_nhdsGT_neg_one` | Standard Lean axioms |
| `\label{thm:Rem1}` (monotonicity threshold $r_0 \approx 0.1$) | `exists_threshold_bergSigma_monoOn` ($r_0 \in (0.095, 0.1)$) | Standard Lean axioms |
| `\label{thm:main2}`, `\label{eq:42}` | `bergOmega`, `bergOmegaMeasure`, `representsStieltjes_bergFnReal`, `bergFn_eq_41`, `bergFnReal_eq_41`, `integral_bergOmega_div`, `strictAntiOn_bergFnReal`, `strictConvexOn_bergFnReal`, `tendsto_bergFnReal_nhdsGT_neg_inv` | Standard Lean axioms |
| `\label{thm:Rem2}` (scaling & $\log(1+ax)/\log(1+bx)$) | `isCompleteBernsteinFunction_comp_const_mul`, `isStieltjesFunction_comp_const_mul`, `isCompleteBernsteinFunction_log_div_log_ite`, `isStieltjesFunction_log_div_log_ratio` | Standard Lean axioms |
| Section 2 (`\label{eq:Pi}`–`\label{eq:Pi4}`) | `Complex.IsPickFunction.existsUnique_representsBergPick`, `Complex.RepresentsBergPick.measure_restrict_eq_withDensity_of_tendstoUniformlyOn`, `Complex.RepresentsBergPick.measureReal_singleton_eq_iff_tendsto_mul_im` | Standard Lean axioms |
| Section 3 (`\label{thm:min}`, $\varphi_r$) | `Complex.eq_zero_on_or_pos_on_upperHalfPlane_of_liminf_nonneg`, `im_bergFn_eq`, `im_bergFn_pos`, `bergPhi`, `tendstoUniformlyOn_im_div_pi_bergFn`, `bergAlpha`, `representsBergPick_bergFn`, `bergFn_eq_fr5` | Standard Lean axioms |
| `\label{eq:cor1}` | `eq_cor1_counterexample`, `bergFnReal_cor1_sharp` | Formalization note repaired (Standard Lean axioms) |
| `\label{eq:cor2}`, `\label{eq:cor3}` | `bergFn_cor2`, `deriv_bergFnReal_mul_log_sq` | Standard Lean axioms |
| `\label{thm:Rem3}` ($t\sigma_r$ mono, $\notin \mathcal{TBF}$, $f_r'(z)$ integral, $\in \mathcal{S}_2 \setminus \mathcal{S}$, Bernstein rep) | `strictMonoOn_mul_bergSigma_Ioo`, `not_isThorinBernsteinFunction_bergFnReal`, `hasDerivAt_bergFn`, `deriv_bergFn_eq`, `bergFnReal_deriv_eq`, `isGenStieltjesFunction_two_deriv_bergFnReal`, `not_isStieltjesFunction_deriv_bergFnReal`, `bergBernsteinDensity`, `isCompletelyMonotoneOnIoi_bergBernsteinDensity`, `bergFnReal_eq_bernstein_integral` | Standard Lean axioms |
| `\label{thm:Rem3}` ($f_r' \in \mathcal{LCM}$, $f_r \in \mathcal{HBF}$) | `isLogCompletelyMonotone_deriv_bergFnReal`, `isHornBernsteinFunction_bergFnReal` | Standard Lean axioms |
| `\label{eq:2cor1}` | `eq_2cor1_counterexample`, `bergFnReal_2cor1_sharp` | Formalization note repaired (Standard Lean axioms) |
| `\label{eq:2cor2}` | `im_bergFn_neg`, `bergFn_2cor2` | Standard Lean axioms |
| Section 4 (`\label{eq:Son}`, Volterra) | `bergFnReal_mul_inv_self`, `bergFnReal_div_mul_inv_self`, `bergLaplaceG`, `bergLaplaceGMeasure`, `representsLaplaceOnIoi_bergFnReal_div`, `bergLaplaceH`, `bergLaplaceHMeasure`, `representsLaplace_bergFnReal_inv_mul`, `bergConvolution_tfae`, `bergLaplaceGMeasure_conv_eq_nnvolume`, `bergLaplaceG_add_volterra_eq_one` | Standard Lean axioms |
| Section 5 (necessity, candidate refutation, true counterexample) | `eqOn_const_of_isCompleteBernsteinFunction_ratio`, `isCompleteBernsteinFunction_bergSection5ClaimedRatio`, `not_isCompleteBernsteinFunction_bergRatioCounterexample_half`, `exists_isCompleteBernsteinFunction_and_not_isCompleteBernsteinFunction_ratio` | Formalization note repaired (Standard Lean axioms) |
