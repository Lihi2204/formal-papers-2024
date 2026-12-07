# Symplectic Extra-Gradient Type Method for Solving General Non-Monotone Inclusion Problem

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ya-xiang Yuan and Yi Zhang, *Symplectic Extra-gradient Type Method for
Solving General Non-monotone Inclusion Problem* (`arXiv:2406.10793`).

## Source & Attribution

- **Title**: *Symplectic Extra-gradient Type Method for Solving General Non-monotone Inclusion Problem*
- **Author(s)**: Ya-xiang Yuan, Yi Zhang
- **Copyright**: Copyright © 2025 Ya-xiang Yuan, Yi Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.10793 (`arXiv:2406.10793v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization covers all mathematical definitions, iterative algorithms, Lyapunov functions,
intermediate lemmas, propositions, theorems, and corollaries in the compiled LaTeX source
(`Manuscript.tex`, `arXiv:2406.10793`), proved inside
`namespace Papers.arxiv_2406_10793` entirely **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`):

- **Section 2 (Preliminaries)**: Maximal $\rho$-comonotonicity (`IsMaximalComonotone`), discrete
  Opial weak-convergence criterion (`prop:discreteopial`), and weak-strong graph closedness for
  maximally monotone operators (`prop:weakclosed`).
- **Section 3 (Symplectic Extra-Gradient Type Methods)**: General $s$-step and $1/L$-step
  Symplectic Forward-Backward Splitting (`SFBS`, `al:sfbsm`) Lyapunov descent (`lya:seg+`) and
  $O(1/k^2)$ last-iterate and ergodic convergence rates (`thm:sfbsmrate`) for $L$-Lipschitz
  $F$, maximally monotone $G$, and $\rho$-comonotone $F + G$ with $\rho > -1/(2L)$; equivalence
  between $0 \in F(z) + N_C(z)$ and the Stampacchia variational inequality; two-player zero-sum
  matrix game saddle-point reformulation (`ex:matrixgame`); and $O(1/k^2)$ residual / $O(1/k)$ gap
  rates for Symplectic Projected Extra-gradient+ (`SPEG+`, `al:spegm`, `thm:spegrate`).
- **Section 4 (Sharper Convergence Rates & Weak Convergence)**: Error estimation (`lem:error`),
  $o(1/k^2)$ last-iterate residual and step-length rates (`thm:fastsfbsm`, `coro:fastpseg+`),
  maximal comonotonicity of $\frac{1}{2L}(F + G)$ (`lem:maximallycomonotone`), weak-strong graph
  closedness for maximally $\rho$-comonotone operators (`lem:comonotoneconverge`), and weak
  convergence of iterates to $\mathrm{zero}(F + G)$ (`thm:weakconvergence`, `coro:fastpseg+`).
- **Section 5 (Line Search Framework)**: Adaptive line-search `SEG+` (`al:linesearchseg+`)
  Lyapunov descent (`thm:linesearchseg+`), $O(1 / (\sum_{i=0}^{k-1} (1/(2L_i) + \rho_i))^2)$
  rate (`coro:linesearchseg+`), constant-slack inexact-comonotonicity rate
  (`coro:linesearchseg+constant`), line-search `SPEG+` rates (`coro:linesearchspeg+`), and a
  2D non-monotone cohypomonotone planar spiral witness.
- **Appendix A (Convergence of SEG)**: Lyapunov monotonicity (`thm:lyapunov`), step-size limit
  and quadratic recurrence lemmas (`lem:1`, `lem:2`), and $O(1/k^2)$ residual / $O(1/k)$ gap
  rates for varying-step (`al:segvary`) and constant-step (`al:segconstant`, `coro:segconstant`)
  SEG methods across all $-1 < D$ below the upper threshold (including negative $D \in (-1, 0)$).
- **Appendix B (Stochastic SEG+)**: Martingale-difference cross-correlation bounds
  (`lem:sseglemma`), expected Lyapunov recursion (`thm:ssegrate`), and $O(1/k^2) + O(\varepsilon)$
  expected squared-residual rates for `SSEG+` (`al:sseg`, `coro:sseg+`), accompanied by
  fair-coin Rademacher witnesses on `Bool`.

### Numerical Experiments & Statement Discrepancies

- **Empirical plots**: Section 6 (`Manuscript.tex:1030–1078`, `fig:matrixgame`,
  `fig:SFBSvsSPEG+`, `fig:admm`) and `fig:seg+d` (`Manuscript.tex:825–830`) present empirical
  runtime benchmarks on synthetic matrix game and LASSO instances without formal theorem
  statements.
- **Statement discrepancies**: Several compiled statements in `arXiv:2406.10793` contain
  typographical or technical discrepancies (for instance, resolvent parameter $J_{(1/s)G}$ vs
  $J_{s G}$ in `Manuscript.tex:581`, missing $\frac{k}{k+r}$ factor in `lem:error`, missing factor
  $D$ in `thm:spegrate`, resolvent parameter $J_{L_k G}$ vs $J_{L_k^{-1} G}$ in `al:linesearchseg+`,
  swapped weights in `al:segvary`/`al:segconstant`, and parameter/denominator conditions in
  `thm:ssegrate`, `coro:sseg+`, and `lem:sseglemma`). Each discrepancy is documented in
  [Formalization Notes](#formalization-notes) alongside a compiling Lean 4 counterexample to the literal statement
  and a proof of the repaired theorem.

## Module Map

| Module | Source Correspondence | Summary |
| :--- | :--- | :--- |
| `Papers.arxiv_2406_10793.Defs` | §2 (`prop:discreteopial`, `prop:weakclosed`), §3–§5, App. A–B | Iterative schemes, Lyapunov functions, `IsMaximalComonotone`, Section 2 bridges. |
| `Papers.arxiv_2406_10793.SFBSRate` | §3 (`thm:sfbsmrate`, `ex:matrixgame`) | `SFBS` $O(1/k^2)$ rates, Stampacchia VI equivalence, matrix game saddle points, witnesses. |
| `Papers.arxiv_2406_10793.SPEGRate` | §3 (`thm:spegrate`) | `SPEG+` $O(1/k^2)$ residual and $O(1/k)$ gap rates, missing-$D$ counterexample. |
| `Papers.arxiv_2406_10793.SEGConvergence` | App. A (`thm:lyapunov`, `lem:1`, `lem:2`, `coro:segconstant`) | Varying- and constant-step `SEG` convergence rates and swapped-weight counterexamples. |
| `Papers.arxiv_2406_10793.SharperRate` | §4 (`lem:error`–`coro:fastpseg+`) | Sharper $o(1/k^2)$ rates, maximal comonotonicity, demiclosedness, weak convergence. |
| `Papers.arxiv_2406_10793.LineSearch` | §5 (`thm:linesearchseg+`–`coro:linesearchseg+constant`) | Line-search `SEG+` Lyapunov descent, convergence rates, and counterexamples. |
| `Papers.arxiv_2406_10793.LineSearchSPEG` | §5 (`coro:linesearchspeg+`, Eq. (36) `eq:seg+linesearchoriginal`) | Line-search `SPEG+` rates, counterexamples, and 2D planar spiral witness. |
| `Papers.arxiv_2406_10793.StochasticSEG` | App. B (`eq:ssega`–`eq:ssegd`, `lem:sseglemma`) | Three-phase oracle streams, $L^2$ martingale-difference noise bounds, `Bool` counterexamples. |
| `Papers.arxiv_2406_10793.StochasticSEGRate` | App. B (`thm:ssegrate`) | Expected Lyapunov recursion for `SSEG+` and deterministic counterexamples on $\mathbb{R}$. |
| `Papers.arxiv_2406_10793.StochasticSSEGPlus` | App. B (`al:sseg`, `coro:sseg+`) | Expected $O(1/k^2) + O(\varepsilon)$ `SSEG+` rates, 2D counterexamples, Rademacher witness. |

## Formalization Notes

This document records mathematical and typographical discrepancies identified in the compiled LaTeX
source (`Manuscript.tex`, `arXiv:2406.10793`) of Ya-xiang Yuan and
Yi Zhang, *Symplectic Extra-gradient Type Method for Solving General Non-monotone Inclusion
Problem*, together with the repaired statements and compiling Lean 4 counterexamples formalized in
`Papers.arxiv_2406_10793`.

---

### 1. Section 3: Intermediate Display in `thm:sfbsmrate` (`Manuscript.tex:335`)

- **Source statement**: In the proof of `thm:sfbsmrate`, the upper bound for part $\mathrm{II}$
  of $\mathcal{E}(k+1) - \mathcal{E}(k)$ (`Manuscript.tex:335`) omits the term
  $+ 2 D \rho k^2 \|\tilde{T}(z_k)\|^2$.
- **Mathematical resolution**: In `Manuscript.tex:351`, this term cancels identically against the
  $-2 D \rho k^2 \|\tilde{T}(z_k)\|^2$ contribution from part $\mathrm{I}$, so the resulting
  Lyapunov difference inequality (`Manuscript.tex:351–363`) and all conclusions of `thm:sfbsmrate`
  hold as stated.
- **Lean formalization**: `sfbsStep_lyap_diff_le` and `sfbs_lyap_diff_le` in
  `Papers/arxiv_2406_10793/SFBSRate.lean`.

### 2. Section 3: Missing Factor $D$ in `thm:spegrate` (`Manuscript.tex:429, 458, 518`)

- **Source statement**: Theorem `thm:spegrate` (`Manuscript.tex:429`) states
  $$\sum_{k=0}^{\infty} \frac{1}{2}\left(\frac{r - 1}{L} - D\right)(2k + r + 1)\|F(z_{k+1}) + \tilde{C}_{k+1}\|^2 \le \frac{r^3 - r^2}{2} \mathrm{dist}(z_0, \mathrm{zero}(T))^2,$$
  omitting $D$ in the denominator $2 D$ on the right-hand side (equivalently, $D$ on the left-hand
  side, cf. `Manuscript.tex:430, 567`). In addition, the intermediate displays at
  `Manuscript.tex:458` and `Manuscript.tex:518` omit the square exponent on
  $\|\tilde{C}_{k+1/2}\|^2$.
- **Counterexample**: `spegrate_missing_D_counterexample` (`Papers/arxiv_2406_10793/SPEGRate.lean`)
  constructs an explicit instance on $H = \mathbb{R}$, $C = \mathbb{R}$, $F(x) = 50 x$ ($L = 100$),
  $r = 2$, $D = 1/200$, $z_0 = 1$, $z^* = 0$, where $0 < D < (r - 1)/L$ holds and the $k = 0$
  summand alone equals $75/16 > 2 = \frac{r^3 - r^2}{2} \mathrm{dist}(z_0, \mathrm{zero}(T))^2$
  (whereas with $D$ restored, the $k = 0$ summand is $75/3200 \le 2$ and the total sum is $\le 2$).
- **Repaired formalization**: `speg_summable_residual` and `speg_summable_residual_div_D` in
  `Papers/arxiv_2406_10793/SPEGRate.lean` prove the sharp bound with $D$ restored (and
  `spegStep_norm_f_sub_fHalf_sq_le` establishes the squared intermediate inequality).

### 3. Section 4: Resolvent Parameter in the General $s$-Step Update (`Manuscript.tex:581–583`)

- **Source statement**: The third and fourth lines of the general $s$-step SFBS system
  (`Manuscript.tex:581–582`, preceding `eq:sfbsme` at `L583`) write
  $$z_{k+1} = J_{\frac{1}{s}G}\!\left[\tilde{z}_{k+1} - s F(z_{k+\frac{1}{2}}) - \frac{k}{k+r} 2\rho (F(z_k) + \tilde{G}_k)\right],$$
  $$\tilde{G}_{k+1} = s^{-1}\!\left[\tilde{z}_{k+1} - z_{k+1} - s F(z_{k+\frac{1}{2}}) - \frac{k}{k+r} 2\rho (F(z_k) + \tilde{G}_k)\right].$$
  By definition of the resolvent $J_{\gamma G} = (I + \gamma G)^{-1}$, the inclusion
  $s^{-1}(w - z_{k+1}) \in G(z_{k+1})$ required for $\tilde{G}_{k+1} \in G(z_{k+1})$ corresponds
  to $\gamma = s$ ($J_{s G}$), not $\gamma = 1/s$.
- **Counterexample**: `sfbsStep_resolvent_inv_s_counterexample`
  (`Papers/arxiv_2406_10793/SharperRate.lean`) verifies on $H = \mathbb{R}$ with maximally
  monotone $G(x) = \{x\}$ and $s = 1/2$ at input $1$ that $J_{(1/s)G}(1) = J_{2 G}(1) = 1/3$
  gives $s^{-1}(1 - 1/3) = 4/3 \notin \{1/3\} = G(1/3)$, whereas $J_{s G}(1) = 2/3$ satisfies
  $s^{-1}(1 - 2/3) \in G(2/3)$.
- **Repaired formalization**: `sfbsStepZ` (`Papers/arxiv_2406_10793/Defs.lean`) uses `resolvent G s`
  ($J_{s G}$), matching `al:sfbsm` (`Manuscript.tex:233`, where $s = L^{-1}$ gives $J_{L^{-1} G}$)
  and `Manuscript.tex:582`.

### 4. Section 4: Missing Factor $\frac{k}{k+r}$ in `lem:error` (`Manuscript.tex:586, 602`)

- **Source statement**: Lemma `lem:error` (`Manuscript.tex:586`) states
  $$\|F(z_{k+1}) - F(z_{k+\frac{1}{2}})\|^2 \le C \|F(z_{k+1}) + \tilde{G}_{k+1} - F(z_k) - \tilde{G}_k\|^2,$$
  whereas subtracting `Manuscript.tex:580` from `Manuscript.tex:582` gives the exact identity
  $$z_{k+1} - z_{k+\frac{1}{2}} = -s\!\left(F(z_{k+\frac{1}{2}}) + \tilde{G}_{k+1} - \frac{k}{k+r}(F(z_k) + \tilde{G}_k)\right).$$
  Both the lemma statement (`Manuscript.tex:586`) and the proof display (`Manuscript.tex:602`,
  which writes $\|F(z_{k+1}) - F(z_{k+1/2})\|^2 \le L^2 s^2 \|F(z_{k+1}) - F(z_{k+1/2}) - \tilde{T}(z_{k+1}) + \tilde{T}(z_k)\|^2$)
  omit the factor $\frac{k}{k+r}$ on $F(z_k) + \tilde{G}_k = \tilde{T}(z_k)$.
- **Counterexample**: `sfbsStep_lem_error_literal_counterexample`
  (`Papers/arxiv_2406_10793/SharperRate.lean`) exhibits an explicit instance on $H = \mathbb{R}$
  with $G = 0$, the $1$-Lipschitz monotone piecewise-linear map $F(x) = x + 1/6$ ($x \le 1/3$),
  $1/2$ ($1/3 < x \le 1/2$), $x$ ($x > 1/2$), $L = 1$, $s = 1/2$, $\rho = 0$, $r = 2$, $D = 1/2$,
  $z_0 = 1$, where at $k = 1$ we have $\|F(z_2) - F(z_{3/2})\|^2 = 1/36$ while
  $\|(F(z_2) + \tilde{G}_2) - (F(z_1) + \tilde{G}_1)\|^2 = 0$, refuting the literal inequality for
  every constant $C \in \mathbb{R}$.
- **Repaired formalization**: `sfbsStep_norm_f_sub_fHalf_sq_le`
  (`Papers/arxiv_2406_10793/SharperRate.lean`) proves the inequality with the $\frac{k}{k+r}$
  factor restored, from which `thm:fastsfbsm` and `coro:fastpseg+` follow intact.

### 5. Section 4: Conclusion Variables in `lem:comonotoneconverge` (`Manuscript.tex:732, 744`)

- **Source statement**: Lemma `lem:comonotoneconverge` (`Manuscript.tex:730–733`) assumes
  $u_k \in T(z_k)$, $u_k \to u$, and $z_k \rightharpoonup z$, and prints the conclusion as
  $z \in T(x)$ (`L732`, and $u \in T(x)$ at `L744`), whereas the proof (`Manuscript.tex:745–751`)
  augments $T$ at $z$ by $T(z) \cup \{u\}$ to deduce $u \in T(z)$.
- **Repaired formalization**: `IsMaximalComonotone.mem_of_tendsto_toWeakSpace_of_tendsto` in
  `Papers/arxiv_2406_10793/SharperRate.lean` proves $u_* \in T z_*$ under $u_k \in T z_k$,
  $z_k \rightharpoonup z_*$, and $u_k \to u_*$.

### 6. Section 5: Resolvent Parameter in `al:linesearchseg+` (`Manuscript.tex:852`)

- **Source statement**: Algorithm `al:linesearchseg+` (`Manuscript.tex:852`) writes
  $$z_{k+1} = J_{L_k G}\!\left(\tilde{z}_{k+1} - \frac{1}{L_k} F(z_{k+1/2}) - (1 - \alpha_k) 2 \rho_k (F(z_k) + \tilde{G}_k)\right),$$
  using resolvent parameter $L_k$ rather than $L_k^{-1}$, whereas `Manuscript.tex:853` defines
  $\tilde{G}_{k+1} = L_k\!\left[\tilde{z}_{k+1} - z_{k+1} - \frac{1}{L_k} F(z_{k+1/2}) - (1 - \alpha_k) 2 \rho_k (F(z_k) + \tilde{G}_k)\right]$,
  which requires $J_{L_k^{-1} G}$ so that $\tilde{G}_{k+1} \in G(z_{k+1})$.
- **Counterexample**: `lineSearchSEG_literal_resolvent_counterexample`
  (`Papers/arxiv_2406_10793/LineSearch.lean`) shows on $H = \mathbb{R}$, $F = 0$, $G = \mathrm{id}$,
  $L_0 = 2$, $\rho_0 = 0$, $z_0 = 1$ that literal $J_{L_0 G} = J_{2 G}$ produces
  $\tilde{G}_1 = 4/3 \notin \{1/3\} = G(z_1)$.
- **Repaired formalization**: `lineSearchSEGZ` (`Papers/arxiv_2406_10793/Defs.lean`) uses
  `resolvent G (1 / L k)` ($J_{L_k^{-1} G}$).

### 7. Section 5: Quantifier and Index Conditions in `coro:linesearchseg+constant` (`Manuscript.tex:970–978, 987, 989`)

- **Source statement**: Corollary `coro:linesearchseg+constant` (`Manuscript.tex:970–971`) writes
  $\langle F(z_k) + \tilde{G}_k, z - z^* \rangle \ge \tilde{\rho}_k \|F(z_k) + \tilde{G}_k\|^2$
  for all $z \in \mathcal{H}$, and allows arbitrary sequences $E_k \in [0, 1]$ while writing $E$
  without subscript in the proof (`Manuscript.tex:989`) and pairing $\tilde{\rho}_k$ with
  $z_{k+1}$ in `Manuscript.tex:987`.
- **Counterexamples**:
  - `lineSearchSEG_forall_z_trivializes` (`Papers/arxiv_2406_10793/LineSearch.lean`) proves that
    holding for all $z \in \mathcal{H}$ forces $F(z_k) + \tilde{G}_k = 0$ identically; the proof
    (`Manuscript.tex:985, 987`) evaluates at the iterate rather than for all $z \in \mathcal{H}$.
  - `lineSearchSEG_nonmonotone_Ek_counterexample` (`Papers/arxiv_2406_10793/LineSearch.lean`) shows
    on $\mathbb{R}^2$ ($G = 0$, $r = 2$, $D = 3/2$, $z_0 = (1, 0)$, $z^* = 0$) that if $E_k \in [0, 1]$
    is allowed to vary non-monotonically ($E_0 = 0$, $E_1 = 1/2$, and $E_k = 0$ for all $k \ge 2$),
    both the ergodic bound at `L976` ($1521/80 > 2$) and the last-iterate bound at `L978` at
    $k = 1$ ($169/40 > 4/3$) fail.
- **Repaired formalization**: `lineSearchSEG_slack_rate` (`Papers/arxiv_2406_10793/LineSearch.lean`)
  proves the ergodic sum bound, the un-divided last-iterate bound, and (when $E_k < 1$) the
  $O(1 / ((1 - E_k) \Sigma_{k+1}^2))$ rate for arbitrary time-varying sequences $E_k \in [0, 1]$
  when $\tilde{\rho}_k$ is paired with $z_{k+1}$ (`L987`); `lineSearchSEG_shifted_slack_rate`
  establishes the $k$-indexed last-iterate bound (`L978`) under $z_k$-indexed $\tilde{\rho}_k$
  with shifted slack $\rho_k - \tilde{\rho}_{k+1}$ against $E_{k+1} \in [0, 1]$; and
  `lineSearchSEG_constant_slack_rate` records the uniform $E \in [0, 1)$ specialization.

### 8. Section 5: Step-Size and Gap Denominators in `coro:linesearchspeg+` (`Manuscript.tex:1014, 1016`)

- **Source statement**: Corollary `coro:linesearchspeg+` (`Manuscript.tex:1014`) writes
  $$\alpha_k = \frac{r L_k^{-1}}{\sum_{i=0}^{k-1} L_i^{-1} + r L_k},$$
  with $r L_k$ instead of $r L_k^{-1}$ in the denominator, and `Manuscript.tex:1016` writes
  $$\langle F(z_k) + \tilde{C}_k, z_k - z^* \rangle \le \frac{r^2 - r}{D r \sum_{i=0}^{k-1} L_i^{-1}} \|z_0 - z^*\|^2,$$
  including an extra factor of $r$ in the denominator ($D r \sum_{i=0}^{k-1} L_i^{-1}$ instead of
  $D \sum_{i=0}^{k-1} L_i^{-1}$, since dividing $\mathcal{E}_{\mathrm{SPEG}}(0) = \frac{r^3 - r^2}{2}\|z_0 - z^*\|^2$
  by $\frac{D r}{2}\sum_{i=0}^{k-1} L_i^{-1}$ yields $\frac{r^2 - r}{D \sum_{i=0}^{k-1} L_i^{-1}}$).
- **Counterexamples**:
  - `lineSearchSPEG_alpha_denom_counterexample` (`Papers/arxiv_2406_10793/LineSearchSPEG.lean`)
    shows on $H = \mathbb{R}$, $C = \mathbb{R}$, $F(x) = x/10$, $L_k = 1/10$, $r = 2$, $D = 1$,
    $z_0 = 1$, $z^* = 0$ at $k = 1$ that the literal denominator $\sum_{i=0}^{k-1} L_i^{-1} + r L_k$
    violates the squared-residual bound ($9801/100 > 4/25$).
  - `lineSearchSPEG_gap_extra_r_counterexample` (`Papers/arxiv_2406_10793/LineSearchSPEG.lean`)
    shows on $H = \mathbb{R}$, $C = \mathbb{R}$, $F(x) = x$, $r = 20$, $D = 37$, $L_0 = 1$,
    $L_1 = L_2 = 10$, $z_0 = 1$, $z^* = 0$ at $k = 3$ that the literal right-hand side
    $(r^2 - r) / (D r \sum_{i=0}^{2} L_i^{-1}) = 95 / 222$ fails
    ($529322049 / 961000000 > 95 / 222$).
- **Repaired formalization**: `lineSearchSPEG_rate` (`Papers/arxiv_2406_10793/LineSearchSPEG.lean`)
  proves both the $O(1 / (\sum_{i=0}^{k-1} (2 L_i)^{-1})^2)$ squared-residual rate and the
  restricted gap bound $\frac{r^2 - r}{D \sum_{i=0}^{k-1} L_i^{-1}} \|z_0 - z^*\|^2$ for all
  $k \ge 1$.

### 9. Appendix A: Swapped Weights, Standing Hypotheses, and Negative $D$ (`Manuscript.tex:1101–1109, 1198, 1285, 1301–1305, 1331`)

- **Source statements**:
  1. Algorithms `al:segvary` (`Manuscript.tex:1198`) and `al:segconstant` (`Manuscript.tex:1331`)
     write $\tilde{z}_{k+1} = \frac{1}{k+r} z_k + \frac{k+r-1}{k+r} u_k$, swapping the weights
     relative to $\alpha_k = \frac{1}{k+r}$ and $\tilde{z}_{k+1} = (1 - \alpha_k) z_k + \alpha_k u_k$
     (`eq:seg`, `Manuscript.tex:1209, 1321`).
  2. Theorem `thm:lyapunov` (`Manuscript.tex:1101–1109`) omits explicit monotonicity and
     $L$-Lipschitz assumptions on $F$, $\alpha_k \in (0, 1)$, and $0 \le B_0$ from its statement,
     though all are used in the proof (`Manuscript.tex:1144, 1147, 1168, 1178`); and
     `Manuscript.tex:1285` writes $B_0 = 1$ whereas $B_k = k + r - 1$ gives $B_0 = r - 1$.
  3. The Appendix A rate proof (`Manuscript.tex:1301–1305`) bounds $|D|$ using the upper limit
     of `lem:1`, which does not cover $-1 < D < 0$ ($D = -1$ in `coro:segconstant`), and the
     factor $1 - E_1 / ((k + r)^2 - 1)$ can be negative for small $k$.
- **Counterexamples**: `segVary_swapped_alpha_counterexample` and
  `segConstant_swapped_alpha_counterexample` (`Papers/arxiv_2406_10793/SEGConvergence.lean`) prove
  on $H = \mathbb{R}$, $F = \mathrm{id}$ that the literal swapped weights fail to achieve the
  $O(1/k^2)$ rate.
- **Repaired formalization**: `seg_lyap_noninc`, `segVary_rate_sq`, `segVary_gap_le`,
  `segConst_rate_sq`, and `segConst_gap_le` (`Papers/arxiv_2406_10793/SEGConvergence.lean`)
  establish the full Appendix A results for all $-1 < D$ below the upper threshold (including
  negative $D \in (-1, 0)$) via a finite-step Lipschitz bound for small $k$ combined with a
  shifted version of `lem:2`.

### 10. Appendix B: Parameter Conditions and Signs in `thm:ssegrate` (`Manuscript.tex:1367–1370, 1374`)

- **Source statement**: Theorem `thm:ssegrate` (`Manuscript.tex:1367–1370`) requires
  $\beta_k \in (0, 1/L)$ (`L1367`),
  $\frac{B_k \beta_k}{\alpha_k} = \left(\frac{B_k \beta_k}{\alpha_k} + \frac{B_k \beta_k}{1 - \alpha_k}\right) L^2 \beta_k^2 (1 - \alpha_k)$ (`L1368`),
  $\frac{B_k \beta_k}{2\alpha_k} + \frac{B_k \beta_k}{2 - 2\alpha_k} \ge B_{k+1} C_k + \frac{C_k(1 - \alpha_k) B_{k+1} - C_k B_k}{2 - 2\alpha_k} + A_{k+1}$ (`L1369`),
  $\frac{B_k \beta_k}{2\alpha_k} \ge A_k$, and $\frac{(1 - \alpha_k) B_{k+1} - B_k}{2 C_k (1 - \alpha_k)}$
  non-increasing (`L1370`), while `L1374` prints $C_k(1 - \alpha_i) B_{i+1}$ (index $k$ instead of
  $i$ on $C_i$) and omits outer parentheses around the $\sigma_{i+1/2}^2$ and $\sigma_{i+1}^2$
  terms inside $\sum_{i=0}^{k-1}$.
  1. Whenever $B_k > 0$ and $\alpha_k \in (0, 1)$, simplifying
     $(1/\alpha_k + 1/(1 - \alpha_k))(1 - \alpha_k) = 1/\alpha_k$ in `L1368` forces
     $L^2 \beta_k^2 = 1$, i.e., $\beta_k = 1/L$ (the exact choice used in `al:sseg` at `L1387`),
     contradicting $\beta_k < 1/L$ at `L1367`.
  2. Relative to the Lyapunov function
     $\mathcal{E}(k) = A_k \|F(z_k)\|^2 + B_k \langle F(z_k), z_k - u_k \rangle + \frac{B_k - (1 - \alpha_k) B_{k+1}}{2(1 - \alpha_k) C_k} \|u_k - z^*\|^2$
     (`Manuscript.tex:1413`), `L1369` and `L1370` reverse the sign of $B_k - (1 - \alpha_k) B_{k+1}$
     and omit $(1 - \alpha_k) B_{k+1} \le B_k$.
  3. The Lyapunov descent requires the lower bound
     $\left(\frac{B_k \beta_k}{2\alpha_k} + \frac{B_k \beta_k}{2 - 2\alpha_k}\right) L^2 \beta_k^2 (1 - \alpha_k)^2 \le A_k$
     (which reduces to $\frac{B_k \beta_k (1 - \alpha_k)}{2\alpha_k} \le A_k$ when $L \beta_k = 1$),
     opposite to the upper bound $\frac{B_k \beta_k}{2\alpha_k} \ge A_k$ at `L1370`.
- **Counterexamples**: `ssegrate_L1367_L1368_inconsistent`,
  `ssegrate_missing_noninc_counterexample`, and `ssegrate_L1370_sign_counterexample` in
  `Papers/arxiv_2406_10793/StochasticSEGRate.lean` prove the incompatibility of `L1367` with `L1368`
  and exhibit explicit deterministic counterexamples on $H = \mathbb{R}$, $F = \mathrm{id}$ showing
  $\mathcal{E}(0) < \mathcal{E}(1)$ when either $(1 - \alpha_k) B_{k+1} \le B_k$ is omitted or
  $A_k \le B_k \beta_k / (2\alpha_k)$ is used.
- **Repaired formalization**: `sseg_expected_lyap_succ_le` and `sseg_expected_lyap_le` in
  `Papers/arxiv_2406_10793/StochasticSEGRate.lean` establish the expected Lyapunov recursion for
  all $\beta_k \in (0, 1/L]$ under the repaired parameter conditions.

### 11. Appendix B: Step-Size Range and Variance Hypothesis in `coro:sseg+` (`Manuscript.tex:1382, 1391–1397`)

- **Source statement**: Corollary `coro:sseg+` (`Manuscript.tex:1393–1396`) assumes $0 < D \le 1$
  (without $D < (r - 1)/L$), omits the variance bound $\sigma_{k+1}^2 \le E_1 \frac{\varepsilon}{r(k+1)}$
  on $\zeta_{k+1}$ (even though $\zeta_{k+1}$ enters $u_{k+1}$ in `L1388` and $\sigma_{i+1}^2$
  enters `L1374`), and states
  $$\mathbb{E}[\|F(z_k)\|^2] \le \frac{L(r^3 - r^2)}{D k^2} \mathrm{dist}^2(z_0, \mathrm{zero}(F)) + E_3 \varepsilon,$$
  omitting the denominator factor $\left(1 - \frac{D L}{r - 1}\right)$ (which vanishes at
  $D = (r - 1)/L$ and is negative for $D > (r - 1)/L$). (In addition, `al:sseg` at `L1382` prints
  $\rho \in (-1/(2\rho), +\infty)$ instead of $(-1/(2L), +\infty)$.)
- **Counterexamples**: `ssegPlus_D_le_one_L1_counterexample` ($L = 1, r = 2, D = 1, k = 2$,
  giving $10/9 > 1$) and `ssegPlus_D_le_one_L10_counterexample` ($L = 10, r = 2, D = 1, k = 1$,
  giving $200 > 40$) in `Papers/arxiv_2406_10793/StochasticSSEGPlus.lean` refute the literal bound
  even in the deterministic case $\varepsilon = 0$ on $\mathbb{R}^2$ with the skew rotation
  $F(x, y) = (-y, x)$ and $F(x, y) = (-10 y, 10 x)$.
- **Repaired formalization**: `ssegPlus_expected_lyap_one_le` (handling step $0 \to 1$ where
  $\alpha_0 = 1$), `ssegPlus_expected_rate` (for $0 < D < (r - 1)/L$), and
  `ssegPlus_expected_rate_half` (for $0 < D \le (r - 1)/(2L)$) in
  `Papers/arxiv_2406_10793/StochasticSSEGPlus.lean`.

### 12. Appendix B: Martingale-Difference Structure in `lem:sseglemma` (`Manuscript.tex:1401–1407`)

- **Source statement**: Lemma `lem:sseglemma` (`Manuscript.tex:1403`) states only
  $\mathbb{E}[\zeta_{k/2}] = 0$ and $\mathbb{E}[\|\zeta_{k/2}\|^2] = \sigma_{k/2}^2$ without
  specifying adaptedness / conditional mean-zero structure with respect to a filtration
  (martingale-difference property).
- **Counterexamples**: On the fair-coin probability space over `Bool` (`boolFairMeasure`),
  `sseglemma_shared_noise_counterexample` shows that under static zero-mean noise
  $\zeta_k = \zeta_{k+1/2} = \xi$, the bound $|\mathbb{E}[\langle F(z_{k+1/2}), \zeta_k \rangle]| \le L(1 - \alpha_k)\beta_k \sigma_k^2$
  (`L1405`) fails at $k = 1$; and `sseglemma_halfStep_reuse_counterexample` shows that even when
  the two-phase stream `ssegHalfStepSeq ζ ζHalf` is a genuine martingale-difference sequence on
  `Bool`, reusing $\zeta_{k+1}^{\mathrm{full}} = \zeta_{k+1}$ (with $\zeta_{k+1/2} = 0$,
  $\alpha = 1/2$, $\beta = 1$, $C = 1$) in Eq. (50d) (`eq:ssegd`) violates `L1405` at $k = 1$
  ($1/2 < 1$) (`Papers/arxiv_2406_10793/StochasticSEG.lean`).
- **Repaired formalization**: `sseg_inner_noise_half_le`, `sseg_inner_noise_zero_le`, and the
  shared-filtration variants `sseg_inner_noise_half_shared_le`,
  `sseg_inner_noise_zero_shared_zero_le`, and `sseg_inner_noise_zero_shared_succ_le` in
  `Papers/arxiv_2406_10793/StochasticSEG.lean` prove both bounds under
  `MeasureTheory.IsMartingaleDifference`.
