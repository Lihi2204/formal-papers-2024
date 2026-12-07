# Formalization of `arXiv:2411.19256`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the convergence and rate-of-convergence analysis of nonmonotone proximal
gradient (NPG) methods with average line search and max line search under local Lipschitz
continuity of the smooth gradient and the Kurdyka–Łojasiewicz (KL) property.

## Formalization Notes

Source version formalized: `arXiv:2411.19256v3` (source updated 2025-05-02;
`NMG.tex`).

The main global convergence theorems for both algorithms (Theorems 3.6, 3.9, and 4.9), the
sublinear and linear rates for Algorithm 3.1 (Theorem 3.10(ii)–(iii)), and the finite-termination
and sublinear rates for Algorithm 4.1 (Theorem 4.10(i), (iii)) hold unconditionally under the
paper's standing assumptions. Seven compiled statements in `NMG.tex` require sharpened hypotheses or
adjusted conclusions as detailed below; each entry is paired with a compiling counterexample on
objects satisfying all standing and local assumptions of the paper, together with a proved repair.

### 1. Lemma 3.7 (`LemNon:beta-small`, `NMG.tex` lines 681–747)

- **Note**:
  1. Algorithm 3.1 (`Alg:NonMonotoneProxGrad`, line 397) permits $p_{\min} \in [4/5, 1]$,
     whereas the constant $l := \frac{1}{2} - \sqrt{(1 - p_{\min})/p_{\min}}$ in equation `Eq:l`
     (line 683) vanishes at the endpoint $p_{\min} = 4/5$, making the denominator $l$ in
     equation `EqNon:alpha` (line 734) zero.
  2. Even when $p_{\min} \in (4/5, 1]$, Lemma 3.7 asserts the existence of an index
     $k_0 \in \mathcal{K} \cap \overline{S}$ (where $\overline{S} = \mathbb{N} \setminus S$ and
     $S$ is defined in equation `Eq:S`, line 687) making $\alpha$ arbitrarily small. However, on
     $f(x) = x^2 / 2$, $g \equiv 0$ on $\mathbb{R}$ with $p_k = p_{\min} = 9/10$ and
     $x^k = (1/10)^k \to 0$, every $k \ge 1$ belongs to $S$ for every
     $\mu \in (0, \tfrac{1}{2}\delta p_{\min} \gamma_{\min}]$, leaving $\overline{S} \subseteq \{0\}$
     with $\|x^0 - 0\| = 1 \ge 1/2$.
- **Counterexamples**:
  - `Papers.arxiv_2411_19256.counterexample_lemma3_7_pMin_eq_four_fifths` (`AverageKLConvergence.lean`)
  - `Papers.arxiv_2411_19256.counterexample_lemma3_7_empty_Sbar` (`AverageKLConvergence.lean`)
- **Formalization**:
  - `AvgNPGSeq.exists_small_radius_index` (`AverageKLConvergence.lean`) selects a sufficiently
    large subsequence index $k_0 = \varphi(j)$ making the KL tail radius arbitrarily small without
    requiring $k_0 \in \overline{S}$ or $p_{\min} > 4/5$, and `AvgNPGSeq.exists_small_alpha_strict`
    recovers the paper's exact formula `EqNon:alpha` for $p_{\min} \in (4/5, 1]$.
  - Theorem 3.9 (`AvgNPGSeq.tendsto_of_hasKLPropertyAt`) is proved unconditionally for all
    $p_{\min} \in [4/5, 1]$ without needing $k_0 \in \overline{S}$.

### 2. Theorem 3.10(i) (`Thm:Rate-of-Conv`, `NMG.tex` lines 1520–1522)

- **Note**: For KL exponent $\theta = 1$, Theorem 3.10(i) states that both $\{\Phi_k\}$ and
  $\{x^k\}$ converge to $q(\bar{x})$ and $\bar{x}$ in finitely many steps. When $p_k < 1$
  (e.g., $f \equiv 0$, $g(x) = |x|$ on $\mathbb{R}$, $p_k = p_{\min} = 9/10$, $x^0 = 1$, $x^k = 0$
  for all $k \ge 1$), the iterates terminate at step $1$ while the averaging merit sequence
  satisfies $\Phi_k = (1/10)^k > 0 = q(0)$ for all $k \in \mathbb{N}$ and never attains $q(0)$ in
  finitely many steps.
- **Counterexample**: `Papers.arxiv_2411_19256.counterexample_thm3_10_i` (`AverageKLRates.lean`)
- **Formalization**:
  - `AvgNPGSeq.rates_theta_eq_one` (`AverageKLRates.lean`) proves unconditionally for all
    $p_{\min} \in [4/5, 1]$ that eventually $\Phi_{k+1} - q(\bar{x}) \le (1 - p_{\min})(\Phi_k - q(\bar{x}))$,
    so $\{\Phi_k\}$ converges Q-linearly to $q(\bar{x})$ and $\{x^k\}$ converges R-linearly to
    $\bar{x}$.
  - `AvgNPGSeq.finite_termination_theta_eq_one_of_monotone` (`AverageKLRates.lean`) proves
    finite-step termination of both $\{\Phi_k\}$ and $\{x^k\}$ whenever $p_k = 1$ eventually
    (consistent with the monotone specialization remark on line 1506).

### 3. Proposition 4.3(c) (`Pro:maxprevious`, `NMG.tex` line 1724)

- **Note**: Proposition 4.3(c) asserts $\lim_{k \to \infty} \|x^{k+1} - x^k\| = 0$ under
  Assumptions 3.2 and 4.2 (`ContinuousOnEffDom`), citing uniform continuity of $q$ on the sublevel
  set $\mathcal{L}_q(x^0)$. Continuity of $q$ on $\operatorname{dom} g$ plus an affine lower bound
  does not imply uniform continuity on an unbounded sublevel set $\mathcal{L}_q(x^0)$. On
  $\mathbb{R}$ with $g \equiv 0$ and a $C^1$ function $f$ with locally Lipschitz derivative built
  from piecewise cubic Hermite blocks interpolating knots $x^{2n+1} - x^{2n} = 1$,
  $x^{2n+2} - x^{2n+1} = 2^{-(n+2)}$, Algorithm 4.1 with $m = 1$ generates iterates satisfying
  $\|x^{2n+1} - x^{2n}\| = 1$ for all $n \in \mathbb{N}$.
- **Counterexample**: `Papers.arxiv_2411_19256.counterexample_prop4_3c` (`MaxLineSearchErrata.lean`)
- **Formalization**:
  - `MaxNPGSeq.tendsto_norm_sub_zero_of_uniformContinuousOn` (`MaxLineSearch.lean`) proves
    $\|x^{k+1} - x^k\| \to 0$ when $q$ is uniformly continuous on $\mathcal{L}_q(x^0)$.
  - `MaxNPGSeq.tendsto_norm_sub_zero_of_isBounded` (`MaxLineSearch.lean`) proves
    $\|x^{k+1} - x^k\| \to 0$ whenever $\{x^k\}$ is bounded (in finite dimensions).
  - Downstream results (Proposition 4.3(d), Lemma 4.4, Lemma 4.7, Theorem 4.9, Theorem 4.10) do
    not require global uniform continuity and are proved unconditionally via the localized window
    lemma `MaxNPGSeq.exists_window_step_le_of_mem_ball` (`MaxLineSearch.lean`).

### 4. Proposition 4.5 (`Prop:Cons`, `NMG.tex` lines 1779–1785)

- **Note**: Proposition 4.5 claims that there exists $c > 0$ such that
  $\|x^{l(k+1)} - x^{k+1}\| \le c \|x^{l(k+1)} - x^{l(k+1)-1}\|$ for all $k \ge \hat{k}$. For
  nonconvex $g$ (specifically $f \equiv 0$, $g(x) = (x^2 - \varepsilon^2)^2$ on $\mathbb{R}$, with
  $m = 1$), a bounded Algorithm 4.1 sequence with arbitrarily small step lengths can remain at the
  unstable stationary point $0$ for $0 \le k \le \hat{k} + 1$ while jumping to
  $x^{\hat{k}+2} = y^* > 0$ when the initial stepsize decreases from $5\varepsilon^2$ to
  $\varepsilon^2$, yielding $l(\hat{k}+2) = \hat{k}+1$,
  $\|x^{l(\hat{k}+2)} - x^{l(\hat{k}+2)-1}\| = 0$, and
  $\|x^{l(\hat{k}+2)} - x^{\hat{k}+2}\| = y^* > 0$.
- **Counterexample**: `Papers.arxiv_2411_19256.counterexample_prop4_5` (`MaxLineSearchErrata.lean`)
- **Formalization**:
  - `MaxNPGSeq.norm_maxIdx_sub_le_of_convex` (`MaxLineSearch.lean`) proves the inequality for all
    $k \ge m + 1$ when $\operatorname{epi} g$ is convex and $\{x^k\}$ is bounded.
  - Theorem 4.9 (`MaxKLConvergence.lean`) bypasses Proposition 4.5 completely via a backward
    induction on the window offsets using `subproblem_value_increase_le`, establishing Theorem 4.9
    unconditionally for nonconvex $g$.

### 5. Lemma 4.6 (`LemNon:maxalpha-small`, `NMG.tex` lines 1809–1824)

- **Note**: Lemma 4.6 asserts the existence of an index
  $k_0 \in \mathcal{K} \cap \overline{K}$ (where $\overline{K} = \mathbb{N} \setminus K$ and $K$
  is defined in equation `Eq:definition for a`, line 1751) making $\alpha$ arbitrarily small. On
  $f(x) = x^2 / 2$, $g \equiv 0$ on $\mathbb{R}$ with $m = 1$, $x^k = 2^{-k} \to 0$, and
  $q(0) < q(x^{l(k)})$ for all $k$, every $k \in \mathbb{N}$ lies in $K$ for every
  $\mu \in (0, \delta \gamma_{\min})$, so $\overline{K} = \emptyset$.
- **Counterexample**: `Papers.arxiv_2411_19256.counterexample_lemma4_6_empty_Kbar` (`MaxKLConvergence.lean`)
- **Formalization**: `MaxNPGSeq.exists_small_radius_index` (`MaxKLConvergence.lean`) provides the small
  KL tail-radius index $k_0 = \varphi(j)$ without requiring $k_0 \in \overline{K}$, and Theorem 4.9
  (`MaxNPGSeq.tendsto_of_hasKLPropertyAt`) holds unconditionally for all $m \in \mathbb{N}$.

### 6. Theorem 4.8 (`Thmnon:maxauxConv`, `NMG.tex` lines 1855–1875)

- **Note**: Theorem 4.8 states the finite-sum bound with leading prefactor $\frac{4m}{3}$
  (lines 1867–1868), which vanishes at the monotone boundary case $m = 0$ permitted by Algorithm 4.1
  (line 1685). For $f(x) = x^2 / 2$, $g \equiv 0$, $m = 0$, $x^k = 2^{-k}$, the left-hand side sum
  $\sum_{k=k_0}^v \|x^{l(k)} - x^{l(k)-1}\|$ is strictly positive for all $v \ge k_0 \ge 1$ while
  $\frac{4m}{3} \cdot C = 0$.
- **Counterexample**: `Papers.arxiv_2411_19256.counterexample_theorem4_8_m_zero` (`MaxKLConvergence.lean`)
- **Formalization**: `MaxNPGSeq.sum_maxIdx_step_le` (`MaxKLConvergence.lean`) replaces $\frac{4m}{3}$ by
  $\frac{4(m+1)}{3}$ and proves the bound over $[k_0, v + m + 1]$ for every $m \in \mathbb{N}$.

### 7. Theorem 4.10(ii) (`Thm:maxRate-of-Conv`, `NMG.tex` lines 2274, 2291–2302)

- **Note**: In the proof of Theorem 4.10 (line 2294), the acceptance condition for
  $x^{l(k+1)}$ compares $q(x^{l(k+1)})$ against $q(x^{l(l(k+1)-1)})$ rather than $q(x^{l(k)})$.
  Because $l(k + m + 1) - 1 \ge k$, this yields a stride-$(m + 1)$ inequality rather than a
  single-step inequality. When $m \ge 1$ and $\theta = 1/2$, single-step Q-linear convergence of
  $\{q(x^{l(k)})\}$ fails: on $f(x) = x^2 / 2$, $g \equiv 0$ on $\mathbb{R}$ with $m = 1$ and
  alternating trial stepsizes $\gamma_k^0 = 2$ (even $k$) and $\gamma_k^0 = 2/5$ (odd $k$), the
  iterates satisfy $x^{2n} = (-3/4)^n$, $x^{2n+1} = \frac{1}{2}(-3/4)^n$, $2n \in K$ for all $n$
  (so $\overline{K} \neq \mathbb{N}$), and $q(x^{l(2n+1)}) = q(x^{l(2n)}) > 0 = q(0)$ for all $n$,
  preventing single-step Q-linear contraction.
- **Counterexample**: `Papers.arxiv_2411_19256.counterexample_thm4_10_ii` (`MaxKLRates.lean`)
- **Formalization**:
  - `MaxNPGSeq.rates_theta_ge_half` (`MaxKLRates.lean`) proves that for all $m \in \mathbb{N}$ and
    $\theta \in [1/2, 1)$, $\{q(x^{l(k)})\}$ satisfies stride-$(m + 1)$ Q-linear contraction
    $q(x^{l(k+m+1)}) - q(\bar{x}) \le c (q(x^{l(k)}) - q(\bar{x}))$ (hence converges R-linearly to
    $q(\bar{x})$), and $\{x^k\}$ converges R-linearly to $\bar{x}$.
  - `MaxNPGSeq.qLinear_q_maxIdx_theta_ge_half_of_m_eq_zero` (`MaxKLRates.lean`) recovers
    single-step Q-linear convergence of $\{q(x^{l(k)})\}$ when $m = 0$.
  - Theorem 4.10(i) (`MaxNPGSeq.rates_theta_eq_one`) and Theorem 4.10(iii)
    (`MaxNPGSeq.rates_theta_lt_half`) hold unconditionally for every $m \in \mathbb{N}$ via the
    stride-$(m + 1)$ recurrence lemmas `exists_eq_zero_of_stride_step_lower` and
    `rpow_sub_stride_rate_gt_one`.

## Source & Attribution

- **Title**: *Convergence analysis of nonmonotone proximal gradient methods under local Lipschitz continuity and Kurdyka–Łojasiewicz property*
- **Author(s)**: Xiaoxi Jia, Kai Wang
- **Copyright**: Copyright © 2025 Xiaoxi Jia, Kai Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.19256v3 (`arXiv:2411.19256v3`, source updated 2025-05-02); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations live in `namespace Papers.arxiv_2411_19256` and are re-exported
  by `Papers/arxiv_2411_19256.lean`.
- **Canonical carriers**: Subdifferentials and KL desingularizers are stated directly on
  `VariationalAnalysis.innerFrechetSubdiff`, `VariationalAnalysis.innerLimitingSubdiff`,
  `VariationalAnalysis.HasLocalSubdiffKLAt`, `TauCeti.IsDesingularizingOn`,
  `TauCeti.lojasiewiczProfile`, `Optimization.ConvergesRLinearlyTo`, `LocallyLipschitz`,
  `LowerSemicontinuous`, `ContDiff`, `gradient`, and `EReal` over real Hilbert spaces
  `[NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]` (with `[FiniteDimensional ℝ X]`
  where compactness of closed balls is used, matching the paper's setting $\mathbb{R}^n$).
- **Coverage & statement discrepancies**: Every compiled definition, assumption, algorithm,
  proposition, lemma, and theorem of Sections 1–4 of `NMG.tex` is
  formalized. The main global convergence theorems (Theorems 3.6, 3.9, and 4.9), Theorems 3.10(ii)–(iii),
  and Theorems 4.10(i) and (iii) hold unconditionally under the paper's standing assumptions. Seven
  compiled statements (Lemma 3.7, Theorem 3.10(i), Proposition 4.3(c), Proposition 4.5, Lemma 4.6,
  Theorem 4.8, and Theorem 4.10(ii)) admit counterexamples as literally stated; each is formalized
  with both a compiling counterexample and an amended statement documented in
  `## Formalization Notes`.
- **Non-vacuity**: `witness_avgNPG_nonGloballyLipschitz` (in `AverageKLRates.lean`) and
  `witness_maxNPG_nonGloballyLipschitz` (in `MaxKLRates.lean`) instantiate Algorithms 3.1 and 4.1
  (the latter with nontrivial window `m = 2`) and their global convergence / rate theorems on the
  non-globally-Lipschitz composite objective $f(x) = (x_0^4 + x_1^4)/4$, $g(x) = |x_0| + |x_1|$ on
  `EuclideanSpace ℝ (Fin 2)`.

## Section-to-Module Mapping

| Source section & items (`NMG.tex`) | Module | Key declarations |
|:--- |:--- |:--- |
| Sec. 1 (`Eq:P`) & Sec. 2 (`Sec: Pre`, `eq:sum_rule`) | `Papers/arxiv_2411_19256/Basic.lean` | `extInfDist`, `ConvergesQLinearly`, `ConvergesRLinearlyRoot`, `convergesRLinearlyRoot_iff_convergesRLinearlyTo`, `effDom`, `compositeObj`, `sublevelSet`, `zero_mem_innerLimitingSubdiff_of_isLocalMin`, `mem_innerLimitingSubdiff_compositeObj_iff`, `IsMStationaryPoint`, `isMStationaryPoint_of_isLocalMin` |
| Sec. 2, Def. 2.1 (`Def:KL-property`) & discrete KL recurrences | `Papers/arxiv_2411_19256/KLProperty.lean` | `IsKLDesingularizer`, `HasKLPropertyWith`, `HasKLPropertyAt`, `hasKLPropertyAt_iff_hasLocalSubdiffKLAt`, `powerDesingularizer`, `powerDesingularizer_eq_lojasiewiczProfile`, `rpow_sub_succ_rate_gt_one`, `rpow_sub_stride_rate_gt_one`, `convergesRLinearlyTo_of_stride_contraction`, `exists_eq_zero_of_stride_step_lower` |
| Sec. 3, Ass. 3.2 (`Ass:ProxGradNonMonotone`) & proximal subproblem / backtracking | `Papers/arxiv_2411_19256/ProximalSubproblem.lean` | `ProxGradAssumptions`, `proxLinearModel`, `exists_isMinOn_proxLinearModel`, `subproblem_residual_mem_innerLimitingSubdiff`, `lipschitzOnWith_gradient_closedBall`, `smooth_descent_bound_of_lipschitzOnWith`, `exists_backtracking_step`, `exists_rejected_stepsize_bound_on_ball` |
| Sec. 3.1: Alg. 3.1 (`Alg:NonMonotoneProxGrad`), Prop. 3.3 (`Prof:Nonresults`), Lem. 3.4 (`Lem:tools`), Lem. 3.5 (`Lem:stepsize is bounded somewhere`), Thm. 3.6 (`Thm:M-sta`) | `Papers/arxiv_2411_19256/AverageLineSearch.lean` | `AvgNPGSeq`, `exists_avgNPGSeq`, `AvgNPGSeq.phi_descent_sandwich`, `AvgNPGSeq.phi_antitone`, `AvgNPGSeq.mem_sublevelSet`, `AvgNPGSeq.exists_limit_q_and_phi`, `AvgNPGSeq.tendsto_norm_sub_zero`, `AvgNPGSeq.tendsto_gamma_mul_norm_sub_zero`, `AvgNPGSeq.exists_gamma_bound_on_ball`, `AvgNPGSeq.isMStationaryPoint_and_limit_of_subseq` |
| Sec. 3.2: index set $S$ (`Eq:S`), Lem. 3.7 (`LemNon:beta-small`), Lem. 3.8 (`LemNon:DistanceSubgrad`), Thm. 3.9 (`Thmnon:GlobConv`) | `Papers/arxiv_2411_19256/AverageKLConvergence.lean` | `avgLConst`, `AvgNPGSeq.indexSetS`, `counterexample_lemma3_7_pMin_eq_four_fifths`, `counterexample_lemma3_7_empty_Sbar`, `AvgNPGSeq.exists_small_radius_index`, `AvgNPGSeq.exists_small_alpha_strict`, `AvgNPGSeq.extInfDist_subdiff_le`, `AvgNPGSeq.finite_length_and_tail_bound_of_KL`, `AvgNPGSeq.tendsto_of_hasKLPropertyAt` |
| Sec. 3.2: Thm. 3.10 (`Thm:Rate-of-Conv`) & `Fin 2` witness | `Papers/arxiv_2411_19256/AverageKLRates.lean` | `counterexample_thm3_10_i`, `AvgNPGSeq.rates_theta_eq_one`, `AvgNPGSeq.finite_termination_theta_eq_one_of_monotone`, `AvgNPGSeq.rates_theta_ge_half`, `AvgNPGSeq.rates_theta_lt_half`, `witness_avgNPG_nonGloballyLipschitz` |
| Sec. 4.1: Alg. 4.1 (`Alg:maxNonMonotoneProxGrad`), Ass. 4.2 (`Ass:Cont`), Prop. 4.3 (`Pro:maxprevious`), Lem. 4.4 (`Lem:maxboundedgamma`), Prop. 4.5 (`Prop:Cons`), Lem. 4.7 (`LemNon:maxDistanceSubgrad`) | `Papers/arxiv_2411_19256/MaxLineSearch.lean` | `MaxNPGSeq`, `exists_maxNPGSeq`, `ContinuousOnEffDom`, `MaxNPGSeq.q_maxIdx_antitone`, `MaxNPGSeq.mem_sublevelSet`, `MaxNPGSeq.exists_limit_q_maxIdx`, `MaxNPGSeq.tendsto_norm_sub_zero_of_uniformContinuousOn`, `MaxNPGSeq.tendsto_norm_sub_zero_of_isBounded`, `MaxNPGSeq.exists_gamma_bound_on_ball`, `MaxNPGSeq.isMStationaryPoint_and_tendsto_gamma_mul_norm_sub_zero`, `MaxNPGSeq.norm_maxIdx_sub_le_of_convex`, `MaxNPGSeq.extInfDist_subdiff_le` |
| Sec. 4.1 counterexamples | `Papers/arxiv_2411_19256/MaxLineSearchErrata.lean` | `counterexample_prop4_3c`, `counterexample_prop4_5` |
| Sec. 4.2: index set $K$ (`Eq:definition for a`), Lem. 4.6 (`LemNon:maxalpha-small`), Thm. 4.8 (`Thmnon:maxauxConv`), Thm. 4.9 (`Thmnon:maxGlobConv`) | `Papers/arxiv_2411_19256/MaxKLConvergence.lean` | `MaxNPGSeq.indexSetK`, `counterexample_lemma4_6_empty_Kbar`, `MaxNPGSeq.exists_small_radius_index`, `counterexample_theorem4_8_m_zero`, `MaxNPGSeq.sum_maxIdx_step_le`, `MaxNPGSeq.finite_length_and_tail_bound_of_KL`, `MaxNPGSeq.tendsto_of_hasKLPropertyAt` |
| Sec. 4.2: Thm. 4.10 (`Thm:maxRate-of-Conv`) & `Fin 2` witness | `Papers/arxiv_2411_19256/MaxKLRates.lean` | `counterexample_thm4_10_ii`, `MaxNPGSeq.rates_theta_eq_one`, `MaxNPGSeq.rates_theta_ge_half`, `MaxNPGSeq.qLinear_q_maxIdx_theta_ge_half_of_m_eq_zero`, `MaxNPGSeq.rates_theta_lt_half`, `witness_maxNPG_nonGloballyLipschitz` |
