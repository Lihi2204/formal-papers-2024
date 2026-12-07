# High Probability Latency Quickest Change Detection over a Finite Horizon

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yu-Han Huang and Venugopal V. Veeravalli, *High Probability Latency Quickest Change Detection over a Finite Horizon* (arXiv metadata title: *High Probability Latency Sequential Change Detection over an Unknown Finite Horizon*, `arXiv:2408.05817v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement and proof-step discrepancies identified while formalizing the compiled LaTeX manuscript of Yu-Han Huang and Venugopal V. Veeravalli, *High Probability Latency Quickest Change Detection over a Finite Horizon* (`arXiv:2408.05817v2`), together with compiling Lean 4 counterexamples on genuine probability spaces (`Papers/arxiv_2408_05817/Counterexamples.lean`) and sharp amended statements.

---

### 1. Missing Integer Ceiling in Theorem 2

- **Source location**: `arXiv:2408.05817v2`, Section III (`Sections/3_CUSUM.tex`, Theorem 2 `\label{prop:HPDD_CuSum}`, Eq. `\label{eq:HPDD_upp}`, lines 97–104 and 147–160).
- **Note**: Equation `\label{eq:HPDD-CuSum}` defines the high-probability detection latency of the TVT-CuSum test as an integer infimum $d_r(T, \delta_{\mathrm{F}}, \delta_{\mathrm{D}}) \in \mathbb{N}$:
  $$d_r(T, \delta_{\mathrm{F}}, \delta_{\mathrm{D}}) \coloneqq \inf\left\{d \in \mathbb{N} : \mathbb{P}_\nu(\tau_r \ge \nu + d) \le \delta_{\mathrm{D}} \;\; \forall \nu \in \{1, \dots, T - d\}\right\}.$$
  Theorem 2 states that
  $$d_r(T, \delta_{\mathrm{F}}, \delta_{\mathrm{D}}) \le \inf_{\theta \in (0, 1)} \tilde{d}(\theta), \qquad \tilde{d}(\theta) \coloneqq \frac{1}{\lvert \Lambda(\theta) \rvert}\left[\log\frac{1}{\delta_{\mathrm{D}}} + \theta \log\frac{1}{\delta_{\mathrm{F}}} + r\theta\log T + \theta\log\zeta(r)\right],$$
  and the proof sets $d = \tilde{d}(\theta)$ in `\label{eq:prop_2_sketch_3}` to conclude $d_r \le \tilde{d}$. Because $\tilde{d}(\theta)$ is real-valued while $d_r$ is constrained to $\mathbb{N}$ (and the tail bound is only invoked at integer delays $d \in \mathbb{N}$), the inequality $d_r \le \tilde{d}(\theta)$ can fail whenever $\tilde{d}(\theta) < 1$ or $\tilde{d}(\theta)$ lies strictly below the smallest feasible integer delay.
- **Lean counterexamples (`Papers/arxiv_2408_05817/Counterexamples.lean`)**:
  1. **Binary witness at $T = 1$**: On $\mathcal{X} = \mathrm{Bool}$ with counting measure $\lambda = \mathrm{count}$, $f_0(\mathrm{true}) = 1/1000$, $f_0(\mathrm{false}) = 999/1000$, $f_1 = 1 - f_0$, $r = 2$, and $\delta_{\mathrm{F}} = \delta_{\mathrm{D}} = 9/10$ (all standing assumptions verified in `boolGapPreDensity_*` and `boolGapPostDensity_*`), `tvtCusumLatency_eq_one_boolGap` proves $d_2(1, 9/10, 9/10) = 1$, whereas `tvtCusumBoundReal_lt_one_boolGap` and `iInf_tvtCusumBoundReal_lt_tvtCusumLatency_boolGap` prove $\inf_{\theta \in (0, 1)} \tilde{d}(\theta) \le \tilde{d}(1/2) < 1 = d_2(1, 9/10, 9/10)$.
  2. **Ternary witness at $T = 2$ with nonempty change-point window**: On $\mathcal{X} = \mathrm{Fin}\,3$ with $\lambda = \mathrm{count}$, $f_0 = (13/100, 1/10000, 8699/10000)$, $f_1 = (13/100, 8699/10000, 1/10000)$, $r = 2$, $T = 2$, $\delta_{\mathrm{F}} = 99/100$, and $\delta_{\mathrm{D}} = 1/8$, the change-point set $\{1, \dots, T - d\} = \{1\}$ is nonempty at $d = 1$. Since $\log(f_1(0)/f_0(0)) = 0 < \beta(1, \delta_{\mathrm{F}}, 2)$ and $f_1(0) = 13/100 > 1/8 = \delta_{\mathrm{D}}$, `two_le_tvtCusumLatency_fin3Gap` and `tvtCusumLatency_eq_two_fin3Gap` prove $d_2(2, 99/100, 1/8) = 2$, whereas `tvtCusumBoundReal_lt_two_fin3Gap` and `iInf_tvtCusumBoundReal_lt_tvtCusumLatency_fin3Gap` prove $\inf_{\theta \in (0, 1)} \tilde{d}(\theta) \le \tilde{d}(1/2) < 2 = d_2(2, 99/100, 1/8)$.
- **Amended statement (`Papers/arxiv_2408_05817/TVTCusum.lean`)**: Applying the tail bound at $d = \lceil \tilde{d}(\theta) \rceil \in \mathbb{N}$ gives the sharp integer-ceiling upper bounds
  $$d_r(T, \delta_{\mathrm{F}}, \delta_{\mathrm{D}}) \le \lceil \tilde{d}(\theta) \rceil \qquad (\theta \in (0, 1)),$$
  $$d_r(T, \delta_{\mathrm{F}}, \delta_{\mathrm{D}}) \le \inf_{\theta \in (0, 1)} \lceil \tilde{d}(\theta) \rceil \le \inf_{\theta \in (0, 1)} \tilde{d}(\theta) + 1,$$
  formalized in `tvtCusumLatency_le_natCeil_bound`, `tvtCusumLatency_le_iInf_ceil`, and `tvtCusumLatency_le_iInf_add_one`. This preserves the $O(\log T)$ scaling (`tvtCusumLatency_le_const_mul_log`) and all asymptotic results in Section IV.

---

### 2. Positive-Index Window False-Alarm Denominator (`\label{eq:FA_window_tilnu}` and `\label{lem:LowBoundFA}`)

- **Source location**: `arXiv:2408.05817v2`, Section IV (`Sections/4_LowBound.tex`, lines 60–64 and 100–101, Eq. `\label{eq:FA_window_tilnu}` and Eq. `\label{eq:thm_1_sketch_4}`) and Appendix B (`Sections/B_Lem2.tex`, Lemma 2 `\label{lem:LowBoundFA}`, lines 3–16).
- **Note**: Lemma 2 states that for $\Pr_\infty(\tau \le T) \le \delta_{\mathrm{F}}$ and $d \in \{1, \dots, T\}$, there exists $\tilde{\nu} \in \{0, \dots, T - d\}$ such that
  $$\Pr_\infty(\tilde{\nu} \le \tau < \tilde{\nu} + d) \le \frac{\delta_{\mathrm{F}}}{\lfloor T / d \rfloor},$$
  proved by partitioning $\{0, \dots, d\lfloor T / d \rfloor - 1\}$ into the $\lfloor T / d \rfloor$ blocks $[di, d(i+1))$ for $i = 0, \dots, \lfloor T / d \rfloor - 1$ (note also that `B_Lem2.tex`, line 12 writes $\forall \nu \in \{1, \dots, T - d\}$ instead of $\{0, \dots, T - d\}$ in the contradiction hypothesis). In Section IV, the proof invokes Lemma 2 to obtain a positive change-point $\tilde{\nu} \in \{1, \dots, T - d^*\}$ (excluding $\tilde{\nu} = 0$, since `\label{eq:QCD}` only constrains $\nu \in \{1, \dots, T - d^*\}$) with the same denominator $\lfloor T / d^* \rfloor$, and then uses $\lfloor T / d^* \rfloor \ge (T - d^*) / d^*$ in `\label{eq:thm_1_sketch_4}`. Dropping the initial block $[0, d)$ removes one block of probability mass from the pigeonhole sum, so $\tilde{\nu} \in \{1, \dots, T - d\}$ need not achieve $\delta_{\mathrm{F}} / \lfloor T / d \rfloor$ (and when $d > T / 2$, $\lfloor T / d \rfloor = 1$ so the sole block $[0, d)$ starts at $0$).
- **Lean counterexample (`Papers/arxiv_2408_05817/Counterexamples.lean`)**: On $\mathcal{X} = \mathrm{Fin}\,3$ with $\lambda = \mathrm{count}$, $f_0 = (1/4, 1/4, 1/2)$, $f_1 = (1/2, 1/4, 1/4)$, $T = 4$, $d = 2$, and $\delta_{\mathrm{F}} = 5/8$, consider the causal stopping time $\tau$ (`fin3WindowStoppingTime`, verified in `isStoppingTime_fin3WindowStoppingTime`) that stops at $1$ if $X_1 = 0$, stops at $2$ if $X_1 \neq 0$ and $X_2 \in \{0, 1\}$, and equals $\infty$ otherwise. Then:
  - $\Pr_\infty(\tau \le 4) = 1/4 + (3/4)(1/2) = 5/8 \le \delta_{\mathrm{F}}$ (`fin3WindowStoppingTime_false_alarm_eq`),
  - $\delta_{\mathrm{F}} / \lfloor 4 / 2 \rfloor = 5/16$,
  - for $\nu = 0$, $\Pr_\infty(0 \le \tau < 2) = 4/16 \le 5/16$ (`fin3WindowStoppingTime_window_zero_eq`),
  - for every positive $\nu \in \{1, 2\} = \{1, \dots, 4 - 2\}$, $\Pr_\infty(\nu \le \tau < \nu + 2)$ equals $10/16 > 5/16$ at $\nu = 1$ and $6/16 > 5/16$ at $\nu = 2$ (`fin3WindowStoppingTime_pos_window_gt` and `not_exists_pos_window_false_alarm_le_floor_div`).
- **Amended statement (`Papers/arxiv_2408_05817/AppendixLemmas.lean`)**:
  - Including $\tilde{\nu} = 0$ preserves the denominator $\lfloor T / d \rfloor$ (`exists_window_false_alarm_le_zero`).
  - For $2d \le T$ (so $\lfloor T / d \rfloor \ge 2$), summing over the $\lfloor T / d \rfloor - 1$ positive-start blocks $[di, d(i+1))$ for $i = 1, \dots, \lfloor T / d \rfloor - 1$ yields $\tilde{\nu} \in \{1, \dots, T - d\}$ with
    $$\Pr_\infty(\tilde{\nu} \le \tau < \tilde{\nu} + d) \le \frac{\delta_{\mathrm{F}}}{\lfloor T / d \rfloor - 1}$$
    (`exists_window_false_alarm_le_pos`, instantiated on the counterexample in `fin3WindowStoppingTime_repaired_pos_window_le`).
  - For $2d < T$, using $\lfloor T / d \rfloor - 1 > (T - 2d) / d > 0$ gives the finite-horizon inequality
    $$\delta_{\mathrm{D}} \ge 1 - \delta_{\mathrm{F}} - \frac{d \exp(dc)\delta_{\mathrm{F}}}{T - 2d} - e^{-d(c - C)}$$
    (`delta_D_ge_one_sub_delta_F_sub_of_feasible` and `delta_D_ge_one_sub_delta_F_sub_optLatency`). Since $d^*(T, \delta_{\mathrm{F}}, \delta_{\mathrm{D}}) = O(\log T)$ (`optLatency_div_tendsto_zero`), the condition $2d^* < T$ holds for all sufficiently large $T$ (`eventually_two_mul_optLatency_lt`) and $T - 2d^* = T(1 - o(1))$, so Theorem 3 (`optLatency_asymptotic_lower_bound`) and Corollary 1 (`optLatency_log_asymptotic_lower_bound`) hold unchanged.

---

### 3. Proof-Step Inequality Reversals in Appendices C and D (`\label{eq:sub_mart}` and `\label{eq:lem_4_proof_1}`)

- **Source locations**:
  1. `arXiv:2408.05817v2`, Appendix C (`Sections/C_Lem3.tex`, Lemma 3 `\label{lem:sub_martin}`, Eq. `\label{eq:sub_mart}`, line 27).
  2. `arXiv:2408.05817v2`, Appendix D (`Sections/D_lem4.tex`, Lemma 4 `\label{lem:d_inf}`, Eq. `\label{eq:lem_4_proof_1}`, line 13).
- **Discrepancies**:
  1. In `\label{eq:sub_mart}`, after showing $C \ge \mathrm{kl}(f_1; f_0) \ge 0$, the display writes
     $$e^C \prod_{i=\nu+1}^{\nu+m-1} \frac{f_1(X_i)}{f_0(X_i)} \le e^0 \prod_{i=\nu+1}^{\nu+m-1} \frac{f_1(X_i)}{f_0(X_i)}.$$
     Because $C \ge 0$ (and $C > 0$ whenever $f_0 \neq f_1$), $e^C \ge e^0 = 1$, so the inequality direction is $\ge$ rather than $\le$ (which is the direction required for the submartingale inequality).
  2. In `\label{eq:lem_4_proof_1}`, assuming $d^*(T, \delta_{\mathrm{F}}, \delta_{\mathrm{D}}) \le \bar{d}$ and $c > C$, the proof replaces $d^*$ by $\bar{d}$ in $-e^{-d^*(c - C)}$ to write
     $$\delta_{\mathrm{D}} \ge 1 - \delta_{\mathrm{F}} - \frac{\bar{d}\exp(c\bar{d})\delta_{\mathrm{F}}}{T - \bar{d}} - e^{-\bar{d}(c - C)}.$$
     Because $c - C > 0$ and $d^* \le \bar{d}$, we have $e^{-d^*(c - C)} \ge e^{-\bar{d}(c - C)}$, so $-e^{-d^*(c - C)} \le -e^{-\bar{d}(c - C)}$, which goes in the opposite direction from the lower bound on $\delta_{\mathrm{D}}$.
- **Lean counterexamples & repairs (`Papers/arxiv_2408_05817/Counterexamples.lean`, `AppendixLemmas.lean`)**:
  - `one_lt_exp_chi2UpperConst`, `exp_zero_mul_lt_exp_chi2UpperConst_mul`, `exp_zero_mul_subMartingaleSeq_lt`, and `exp_zero_mul_lt_exp_chi2UpperConst_mul_fin3Window` verify $e^0 P < e^C P$ whenever $f_0 \neq f_1$ and $P > 0$; `submartingale_subMartingaleSeq` proves the submartingale property using the valid $\ge$ inequality.
  - `neg_exp_neg_mul_lt_of_lt`, `neg_exp_neg_optLatency_lt_of_lt`, and `neg_exp_neg_optLatency_lt_fin3Window` verify $-e^{-d^*(c - C)} < -e^{-\bar{d}(c - C)}$ whenever $c > C$ and $d^* < \bar{d}$; `neg_exp_neg_one_le_neg_exp_neg_optLatency` and `tendsto_optLatency_atTop` use $d^* \ge 1$ (`one_le_optLatency`) to obtain $-e^{-d^*(c - C)} \ge -e^{-(c - C)}$, from which letting $T \to \infty$ and then $c \to \infty$ yields $\delta_{\mathrm{D}} \ge 1 - \delta_{\mathrm{F}}$, contradicting $\delta_{\mathrm{F}} + \delta_{\mathrm{D}} < 1$.

## Source & Attribution

- **Title**: *High Probability Latency Sequential Change Detection over an Unknown Finite Horizon* (compiled manuscript title: *High Probability Latency Quickest Change Detection over a Finite Horizon*)
- **Author(s)**: Yu-Han Huang, Venugopal V. Veeravalli
- **Copyright**: Copyright © 2024 Yu-Han Huang, Venugopal V. Veeravalli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.05817 (`arXiv:2408.05817v2`); arXiv cs.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, propositions, lemmas, theorems, corollaries, and analytical benchmark instantiations in `arXiv:2408.05817v2`, implemented directly on canonical `Mathlib` and `TauCeti` measure-theoretic and martingale objects (`MeasureTheory.Measure.infinitePi`, `MeasureTheory.Measure.withDensity`, `TauCeti.Probability.blockSigma`, `MeasureTheory.Filtration`, `MeasureTheory.IsStoppingTime`, `MeasureTheory.Supermartingale`, `MeasureTheory.Submartingale`, `ProbabilityTheory.cgf`, `InformationTheory.klDiv`, `riemannZeta`, and `ProbabilityTheory.gaussianPDFReal`) under standard Lean axioms:

- **Problem formulation & change-of-measure foundations** (`Model.lean`): infinite-product pre-change ($\mathbb{P}_\infty$) and post-change ($\mathbb{P}_\nu$) path measures on `ℕ → 𝒳`, natural observation filtration $\mathcal{F}_n = \sigma(X_0, \dots, X_n)$, likelihood-ratio Radon–Nikodym bounds, null log-likelihood ratio cumulant generating function $\Lambda(\theta)$, upper constant $C = \log \mathbb{E}_{f_1}[f_1(X)/f_0(X)]$, Kullback–Leibler inequality $D(f_1 \Vert f_0) \le C$, and finite-horizon QCD minimax latency optimization $d^*(T, \delta_{\mathrm{F}}, \delta_{\mathrm{D}})$.
- **TVT-CuSum detector & upper bounds** (`TVTCusum.lean`): Riemann zeta function $\zeta(r)$ for $r > 1$, logarithmic threshold $\beta(n, \delta_{\mathrm{F}}, r) = \log(\zeta(r) n^r / \delta_{\mathrm{F}})$, CuSum recursion $W_n = \max\{W_{n-1}, 0\} + \log(f_1(X_n)/f_0(X_n))$, stopping rule $\tau_r$, discounted likelihood-ratio supermartingale (Lemma 1), anytime and finite-horizon false-alarm control $\mathbb{P}_\infty(\tau_r \le T) \le \delta_{\mathrm{F}}$ (Theorem 1), and repaired high-probability latency upper bounds $d_r(T, \delta_{\mathrm{F}}, \delta_{\mathrm{D}}) \le \lceil \tilde{d}(\theta) \rceil$ and $d_r(T, \delta_{\mathrm{F}}, \delta_{\mathrm{D}}) = O(\log T)$ (Theorem 2).
- **Asymptotic information-theoretic lower bound & order-optimality** (`AppendixLemmas.lean`, `LowerBound.lean`): windowed false-alarm pigeonhole bounds (Lemma 2 and positive-index repair), post-change likelihood-ratio submartingale (Lemma 3), divergence $d^*(T, \delta_{\mathrm{F}}, \delta_{\mathrm{D}}) \to \infty$ as $T \to \infty$ (Lemma 4), asymptotic lower bound $d^*(T, \delta_{\mathrm{F}}, \delta_{\mathrm{D}}) \ge (1/C + o(1))[\log T + \log(1/\delta_{\mathrm{F}}) + \log(1 - \delta_{\mathrm{F}} - \delta_{\mathrm{D}}) + o(1)]$ (Theorem 3), leading-order bound $d^*(T, \delta_{\mathrm{F}}, \delta_{\mathrm{D}}) \ge \frac{1}{C}\log T(1 + o(1))$ (Corollary 1), and order-optimality of TVT-CuSum.
- **Continuous Gaussian mean-shift benchmark** (`GaussianExample.lean`): exact closed-form evaluation of $\mathcal{N}(0, 1)$ vs $\mathcal{N}(1, 1)$ with respect to Lebesgue measure on $\mathbb{R}$ ($\Lambda(\theta) = -\theta(1 - \theta)/2$, $C = 1$, $\mathrm{kl}(\mathcal{N}(1,1) \Vert \mathcal{N}(0,1)) = 1/2$) and joint non-vacuity witnesses for Theorems 1–3 and Corollary 1. Numerical Monte Carlo empirical percentiles plotted in Figures 1 and 2 of Section V are simulation outputs rather than formal mathematical theorems.
- **Source discrepancies & counterexamples** (`Counterexamples.lean`, `## Formalization Notes`): sharp amended statements and explicit compiling Lean counterexamples on genuine discrete probability spaces (`Bool` and `Fin 3` with `Measure.count`) for the integer-ceiling omission in Theorem 2, the positive-index window denominator in Section IV / Appendix B, and two proof-step inequality reversals in Appendices C and D.

## File Structure & Source Correspondence

| Module | Source Section / Labels (`arXiv:2408.05817v2`) | Key Lean Declarations (`Papers.arxiv_2408_05817`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2408_05817.lean` | Paper umbrella (`ISIT2024_Extended.tex`) | Re-exports all six submodules below |
| `Papers/arxiv_2408_05817/Model.lean` | Section II | `obs`, `lr`, `llr`, `preStepMeasure`, `postStepMeasure`, `preChangeMeasure`, `postChangeMeasure`, `obsFiltration`, `postChangeMeasure_real_le_mul_preChangeMeasure`, `nullLLRCgf`, `nullLLRCgf_neg_of_mem_Ioo`, `chi2UpperConst`, `chi2UpperConst_pos`, `klDiv_le_chi2UpperConst`, `IsQCDFeasible`, `optLatency`, `IsObliviousQCDFeasible`, `obliviousOptLatency` |
| `Papers/arxiv_2408_05817/TVTCusum.lean` | Section III (`\label{sec:CuSum}`, `\label{eq:TVT_CuSum_statistic}`–`\label{eq:HPDD_upp}`) & Appendix A | `zetaReal`, `tvtThreshold`, `tvtCusumStat`, `constCusumStoppingTime`, `tvtCusumStoppingTime`, `shiftedObsFiltration`, `supMartingaleSeq`, `supermartingale_supMartingaleSeq`, `tvtCusum_anytime_false_alarm_le`, `tvtCusum_false_alarm_le`, `tvtCusumLatency`, `tvtCusumBoundReal`, `tvtCusumLatency_le_natCeil_bound`, `tvtCusumLatency_le_iInf_ceil`, `tvtCusumLatency_le_iInf_add_one`, `tvtCusumLatency_le_const_mul_log` |
| `Papers/arxiv_2408_05817/AppendixLemmas.lean` | Appendices B, C, D | `exists_window_false_alarm_le_zero`, `exists_window_false_alarm_le_pos`, `postObsFiltration`, `subMartingaleSeq`, `submartingale_subMartingaleSeq`, `delta_D_ge_one_sub_delta_F_sub_of_feasible`, `delta_D_ge_one_sub_delta_F_sub_optLatency`, `tendsto_optLatency_atTop` |
| `Papers/arxiv_2408_05817/LowerBound.lean` | Section IV (`\label{sec:LowBound}`, Corollary 1) | `optLatency_div_tendsto_zero`, `eventually_two_mul_optLatency_lt`, `optLatency_asymptotic_lower_bound`, `optLatency_log_asymptotic_lower_bound`, `eventually_one_div_chi2UpperConst_sub_mul_log_le_optLatency`, `obliviousOptLatency_asymptotic_lower_bound`, `tvtCusumLatency_order_optimal` |
| `Papers/arxiv_2408_05817/GaussianExample.lean` | Section V | `gaussianPreDensity`, `gaussianPostDensity`, `nullLLRCgf_gaussian`, `chi2UpperConst_gaussian`, `klDiv_gaussian`, `gaussian_tvtCusum_false_alarm_le`, `gaussian_tvtCusumLatency_le_ceil_r2_symm`, `gaussian_benchmark_nonvacuous`, `gaussian_optLatency_asymptotic_lower_bound`, `gaussian_tvtCusumLatency_order_optimal` |
| `Papers/arxiv_2408_05817/Counterexamples.lean` | Discrepancies in `\label{eq:HPDD_upp}`, `\label{eq:lem_4_proof_1}` | `tvtCusumBoundReal_lt_tvtCusumLatency_boolGap`, `tvtCusumBoundReal_lt_tvtCusumLatency_fin3Gap`, `fin3WindowStoppingTime_pos_window_gt`, `not_exists_pos_window_false_alarm_le_floor_div`, `exp_zero_mul_lt_exp_chi2UpperConst_mul`, `neg_exp_neg_optLatency_lt_of_lt` |
| `## Formalization Notes` | Compiled source discrepancies and adjusted formulations | Detailed mathematical statements, citations, counterexamples, and amended theorems |
