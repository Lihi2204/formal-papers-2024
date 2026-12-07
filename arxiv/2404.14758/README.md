# Second-order Information Promotes Mini-Batch Robustness in Variance-Reduced Gradients (`arXiv:2404.14758`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Recorded against the staged LaTeX source (`arXiv:2404.14758v1`, dated `2024-04-23`). Each item below identifies a statement or proof step in the compiled TeX that does not hold as written under the paper's standing assumptions, together with a compiling Lean counterexample on a genuine `FiniteSumProblem` instance in [`ErrataBasic.lean`](Papers/arxiv_2404_14758/ErrataBasic.lean) / [`ErrataWitnesses.lean`](Papers/arxiv_2404_14758/ErrataWitnesses.lean) and the sharp amended statement proved in the formalization.

---

### 1. Quadratic radius in Definition 3 fails Hessian Loewner stability

- **Source location**: `Convergence_analysis.tex:11–15` (Definition 3), and its repeated downstream use (`(1 + ε₀) ∇²f(x*)` / `(1 + c ε₀ η) ∇²f(x*)`, e.g. `Convergence_analysis.tex:771`, `appendix.tex:38, 74, 137, 191`).
- **Issue**: Definition 3 writes
  $$\mathcal{U}_f(\varepsilon_0) := \Big\{\mathbf{x} : \|\mathbf{x} - \mathbf{x}^*\|_{\mathbf{H}}^2 < \frac{\mu^{3/2}}{L} \varepsilon_0\Big\}$$
  with the squared Mahalanobis norm $\|\mathbf{x} - \mathbf{x}^*\|_{\mathbf{H}}^2$ on the left-hand side. Because $M_{\mathrm{sc}} = L / \mu^{3/2}$ bounds relative Hessian variation via $M_{\mathrm{sc}} \|\mathbf{x} - \mathbf{x}^*\|_{\mathbf{H}} < \varepsilon_0$, squaring the left-hand side breaks scale invariance when $\mu / L$ is small (or large), so membership in `paperNeighborhood P xStar r` does not imply $(1 + r)^{-1} \nabla^2 f(\mathbf{x}^*) \preceq \nabla^2 f(\mathbf{x}) \preceq (1 + r) \nabla^2 f(\mathbf{x}^*)$.
- **Lean counterexample**: `Papers.arxiv_2404_14758.erratum1_paperNeighborhood_loewner_fails` constructs a 1D `FiniteSumProblem` (`μ = s = 2⁻⁵⁴`, `λ = 101 s`, `L = 50 s`) with `x* = 0`, `r = 1 / 32`, and `x = π` satisfying `x ∈ paperNeighborhood P x* r`, yet `P.hess x = 101 • P.hess x* ≰ (1 + r) • P.hess x*`.
- **Formalized statement**: Linearizing the left-hand side to `localNeighborhood P xStar r := {x | P.localNorm xStar (x - xStar) < (P.mu ^ (3/2) / P.L) * r}` (`Defs.lean`) recovers the full two-sided Loewner Hessian stability (`hess_loewner_of_mem_localNeighborhood` in `Auxiliary.lean`).

---

### 2. Lemma 3 omits `δ ≤ 1` and the logarithmic threshold `4 ≤ ln(n / (b δ))`

- **Source location**: `Convergence_analysis.tex:46–56` (Lemma 3), `appendix.tex:108–173`.
- **Issue**: Lemma 3 states its high-probability gradient-noise bound "for any $\delta > 0$", omitting the requirements $\delta \le 1$ and $\ln(n / (b\delta)) \ge 4$ needed in the Bernstein tail bound. When $\delta = n / b > 1$, $\ln(n/(b\delta)) = 0$, making the stated upper bound zero while the target probability $1 - \delta (b/n)^2$ remains strictly positive whenever $b < n$. (In addition, the appendix states Minsker's vector Bernstein corollary in `appendix.tex:111–116` without explicit independence or $t > 0$ hypotheses and with leading prefactor $28$, then silently drops the factor $28$ when matching $\delta b^2 / n^2$ at `appendix.tex:150`; proving Lemma 3 directly via Pinelis–Gross vector Bernstein avoids the factor-$28$ overhead and recovers the stated $16/3$ and $4$ constants.)
- **Lean counterexample**: `Papers.arxiv_2404_14758.erratum2_lemma3_missing_delta_log_bounds` exhibits a 2-component `FiniteSumProblem` (`n = 2`, `b = 1`, `μ = 2`, `λ = 3`, `L = 1`) with `δ = 2`, `x* = xtilde = 0`, and `xt = 1/256` inside both `localNeighborhood` and `paperNeighborhood`, where `bound = 0`, every mini-batch incurs gradient error `1/256 > 0`, and the success probability is `0 < 1/2 = 1 - δ (b/n)²`.
- **Formalized statement**: Adding `0 < delta`, `delta ≤ 1`, and `4 ≤ Real.log (n / (b * delta))` (together with `0 ≤ eps0`, `0 ≤ eta`, and `1 ≤ c`) yields the full bound via Pinelis–Gross vector Bernstein (`lemma3_grad_noise_tail` and `lemma3_grad_noise` in `Auxiliary.lean`), while [`MatrixBernstein.lean`](Papers/arxiv_2404_14758/MatrixBernstein.lean) (`lemma12_matrix_bernstein`) formalizes the repaired Minsker corollary with explicit independence and `0 < t`.

---

### 3. Lemma 4 omits the step-size bound `η ≤ 1 / (4 √α)` (and `c ≥ 1`)

- **Source location**: `Convergence_analysis.tex:62–67` (Lemma 4), `appendix.tex:175–201`.
- **Issue**: Lemma 4 assumes $\tilde{\mathbf{x}} \in \mathcal{U}_f(\epsilon_0\eta)$ and $\mathbf{x}_t \in \mathcal{U}_f(c\epsilon_0\eta)$ for $\epsilon_0 < \frac{1}{8 c \sqrt{\alpha}}$ without imposing $\eta \le \frac{1}{4\sqrt{\alpha}}$ (or $c \ge 1$), even though the proof (`appendix.tex:191–194`) explicitly bounds $c \epsilon_0 \eta < 1/32$ using $\eta < \frac{1}{4\sqrt{\alpha}}$. For large $\eta$, the neighborhood radius $c \epsilon_0 \eta$ can be arbitrarily large so the Hessian variation factor $1 + c\epsilon_0\eta$ is unbounded.
- **Lean counterexample**: `Papers.arxiv_2404_14758.erratum3_lemma4_missing_eta_bound` constructs a 1D `FiniteSumProblem` (`μ = 1`, `λ = 101`, `L = 50`) with `α = 1`, `c = 1`, `ε₀ = 1/16`, `η = 20000`, `x* = xtilde = 0`, and `xt = 3` lying inside both `localNeighborhood` and `paperNeighborhood`, where `‖Ĥ⁻¹ g_t‖_H ≥ 103 > 6 = 2 √α ‖Δ_t‖_H`.
- **Formalized statement**: Adding `1 ≤ c`, `0 ≤ eps0`, `0 ≤ eta`, and `eta ≤ 1 / (4 * Real.sqrt alpha)` proves `lemma4_mvt` (`Auxiliary.lean`).

---

### 4. Remark 2(b) claims probability `1` invariance across `[T_i, L_{i+1})`, which fails on one-step overshoots above `e² ‖Δ̃‖_H²`

- **Source location**: `Convergence_analysis.tex:234–237` (Remark 2(b)).
- **Issue**: Remark 2(b) asserts unconditionally (`= 1`) that given $T_i \le t < L_{i+1}$ and $\|\Delta_{T_i}\|_{\mathbf{H}}^2 < \frac{\kappa\alpha^2\gamma}{n}\|\tilde{\Delta}\|_{\mathbf{H}}^2$, one has $\|\Delta_t\|_{\mathbf{H}}^2 < \frac{\kappa\alpha^2\gamma}{n}\|\tilde{\Delta}\|_{\mathbf{H}}^2$ with probability $1$. However, by the definition of the alternating stopping and resume times in Section 4.3, $L_{i+1}$ only triggers when $\frac{\kappa\alpha^2\gamma}{n}\|\tilde{\Delta}\|_{\mathbf{H}}^2 \le \|\Delta_t\|_{\mathbf{H}}^2 \le e^2\|\tilde{\Delta}\|_{\mathbf{H}}^2$; a high-variance mini-batch at step $T_i$ can jump directly from $< \frac{\kappa\alpha^2\gamma}{n}\|\tilde{\Delta}\|_{\mathbf{H}}^2$ to $> e^2\|\tilde{\Delta}\|_{\mathbf{H}}^2$ without triggering $L_{i+1}$.
- **Lean counterexample**: `Papers.arxiv_2404_14758.erratum4_remark2b_from_T_to_L_fails` constructs a 1D `FiniteSumProblem` (`n = 3000`, `b = 1000`, `tMax = n/b = 3`, `μ = 1`, `λ = κ = 100`, `L = 1`, `α = 1`, `η = 1/5`, `ε₀ = 1/64`, `γ = 21`, `x̃ = 2⁻¹²`) satisfying all standing step-size and neighborhood assumptions, where $T_0(\omega) = 1$ and $\|\Delta_{T_0}\|_{\mathbf{H}}^2 = \frac{16}{25}\|\tilde{\Delta}\|_{\mathbf{H}}^2 < \frac{7}{10}\|\tilde{\Delta}\|_{\mathbf{H}}^2$ for all $\omega$, while on the positive-probability path $\omega_0 \equiv 0$ one has $\|\Delta_2(\omega_0)\|_{\mathbf{H}}^2 = \frac{529}{25}\|\tilde{\Delta}\|_{\mathbf{H}}^2 > e^2\|\tilde{\Delta}\|_{\mathbf{H}}^2$ and $L_1(\omega_0) = 3 > 2$, so the conditional probability in Remark 2(b) at $t = 2$ is strictly less than $1$.
- **Formalized statement**: Restricting to `goodNoiseAt` (`pathwise_resume_bound_of_lt`) prevents any one-step jump from skipping across $[\frac{\kappa\alpha^2\gamma}{n}, e^2]\|\tilde{\Delta}\|_{\mathbf{H}}^2$, yielding the high-probability (`≥ 1 - δ b / n`) invariance bound `remark2b_from_T_to_L_high_prob` (`GoodNoise.lean`).

---

### 5. Lemma 9 defines an uncompensated indicator-frozen process `Y_t^i` that fails the supermartingale inequality `𝔼_t[Y_{t+1}^i] ≤ Y_t^i`

- **Source location**: `Convergence_analysis.tex:464–531` (Lemma 9).
- **Issue**: Lemma 9 defines $Y_t^i$ by freezing the increment ($Y_{t+1}^i = Y_t^i$) outside the gradient-noise event $\mathcal{A}_t^i$ (`Convergence_analysis.tex:464, 473, 523`) and claims $\mathbb{E}_t[Y_{t+1}^i] \le Y_t^i$. Because $\mathcal{A}_t^i$ depends on the mini-batch sampled at step $L_i + t$ ($\mathcal{F}_{L_i+t+1}$-measurable rather than $\mathcal{F}_{L_i+t}$-measurable), indicator truncation on $\mathcal{A}_t^i$ can selectively discard negative log-ratios where an outlier batch steps closer to $\mathbf{x}^*$ than $\mathbb{E}_{L_i+t}\|\Delta_{L_i+t+1}\|_{\mathbf{H}}$, making $\mathbb{E}_t[Y_{t+1}^i - Y_t^i] > 0$.
- **Lean counterexample**: `Papers.arxiv_2404_14758.erratum5_lemma9_indicator_not_supermartingale` constructs a 1D `FiniteSumProblem` (`n = 4`, `b = 2`, `tMax = 2`, `μ = 1`, `λ = κ = 4/3`, `L = 1`, `α = 1`, `β = 1/64`, `γ = 1`, `δ = 7/4`, `ε₀ = 1/64`, `η = 1/128`, `x̃ = 2⁻¹⁴`) satisfying all hypotheses of Lemma 9 (and both neighborhood definitions), with $L_0 = 0 < 1 < T_0 = 2$ everywhere and $\mathbb{E}_1[Y_2^0 - Y_1^0] > 0$ under both the line-464 (`6 M ln`) and Lemma 3 (`lma3Bound`) definitions of $\mathcal{A}_1^0$.
- **Formalized statement**: Replacing indicator freezing by symmetric clamping `clampedRatio` with deterministic predictable drift compensation `stepDrift n b δ = 2 δ (b / n)²` yields `logErrorProcess` (`SubmartingaleSetup.lean`) and `lemma9_submartingale_setup` (`Freedman.lean`) under the sharp `96² ln²` hypotheses of Lemma 9.

---

### 6. Theorem 4 omits the Case 2 `ln⁴` mini-batch upper bound

- **Source location**: `Convergence_analysis.tex:534, 550–573` (Theorem 4).
- **Issue**: Line 534 treats only Case 1 ($b < \frac{8}{9}\kappa$, $M = \kappa/b$) and states that Case 2 ($b \ge \frac{8}{9}\kappa$, $M = \sqrt{\kappa/b}$) follows analogously. In Case 2, substituting $M = \sqrt{\kappa/b}$ into $s = 96 \eta \omega \sqrt{\alpha} \sqrt{\kappa/b} \ln(n/(b\delta))$ gives $R \approx \frac{192 \beta \sqrt{\kappa} \ln(n/(b\delta))}{\sqrt{\gamma n / b}}$, so enforcing $\exp(-1/(4R)) \le \delta b / n$ (and $s \le 3/(25\ln(n/(b\delta)))$) requires $b \le \frac{\gamma n}{800^2 \beta^2 \ln(n/(b\delta))^4}$ and $n \ge \frac{800^2 \beta^2 \ln(n/(b\delta))^4 \kappa}{\gamma}$ with exponent $\ln^4$ rather than the theorem's stated $\ln^2$ upper bound. (Also, line 553 prints $\ln(1/\delta)$ instead of $\ln(n/(b\delta))$, line 557 prints $\exp(-\frac{1}{200}\frac{\lambda}{R})$ instead of $\exp(-\frac{1}{4}\frac{\lambda}{R})$, and line 577 shifts the stopping index from $t$ to $t+1$.)
- **Lean counterexample**: `Papers.arxiv_2404_14758.erratum6_theorem4_case2_freedman_fails` exhibits a `FiniteSumProblem` with `(n = 10¹⁰, b = 10⁷, α = 1, κ = 1, β = 1, δ = 1/4, γ = 20000)` satisfying every stated hypothesis of Theorem 4, yet `s > 3/(25 L)` and `exp(-1/(4R)) > 1/3 > 1/4000 = δ (b/n)`.
- **Formalized statement**: Imposing the $\ln^4$ bounds (`hn_freedman` and `hb_freedman`) and `3 * beta / gamma < 1 / 16` (together with `0 < delta ≤ 1`, `4 ≤ ln(n/(bδ))`) establishes `theorem4_freedman_concentration` (`MartingaleConcentration.lean`).

---

### 7. Remark 5(c) states a conditional probability given `T_0 < n / b` instead of an unconditional implication

- **Source location**: `Convergence_analysis.tex:608–611` (Remark 5(c)).
- **Issue**: Remark 5(c) writes $\Pr\big(\|\Delta_{T_0}\|_{\mathbf{H}}^2 \le \frac{\kappa\alpha^2\gamma}{n}\|\tilde{\Delta}\|_{\mathbf{H}}^2 \mid T_0 < \frac{n}{b}\big) \ge 1 - \delta\frac{b}{n}$, deducing it from Remark 5(b) ($\Pr(\|\Delta_{T_0}\|_{\mathbf{H}}^2 \le e^2\|\tilde{\Delta}\|_{\mathbf{H}}^2) \ge 1 - \delta\frac{b}{n}$). However, when typical trajectories reach $T_0 = n/b$ without crossing below $\frac{\kappa\alpha^2\gamma}{n}\|\tilde{\Delta}\|_{\mathbf{H}}^2$ while rare outlier trajectories of probability $\in (0, \delta\frac{b}{n})$ exit above $e^2\|\tilde{\Delta}\|_{\mathbf{H}}^2$ before $n/b$, the conditioning event $\{T_0 < n/b\}$ has positive probability yet consists exclusively of upward-overshoot paths, making the conditional probability $0 < 1 - \delta\frac{b}{n}$.
- **Lean counterexample**: `Papers.arxiv_2404_14758.erratum7_remark5c_cond_prob_fails` constructs a 2D `FiniteSumProblem` (`n = 2⁵⁶`, `b = 2⁵³`, `tMax = n/b = 8`, `μ = 1`, `λ = κ = 16`, `L = 1`, `α = 1`, `β = 3/2`, `η = 3/16`, `δ = 2⁻¹⁰`, `γ = 180000 ln(n/(bδ))⁴`, `x̃ = (2⁻³⁰, 2⁻³⁰)`) satisfying all stated and repaired `ln⁴` hypotheses of Theorem 4, where `{T_0 < 8}` has positive measure yet conditional probability `0 < 1 - δ (b/n)`.
- **Formalized statement**: Replacing conditioning on $\{T_0 < t_{\max}\}$ by the unconditional material implication $\Pr(T_0 < t_{\max} \to \|\Delta_{T_0}\|_{\mathbf{H}}^2 < \frac{\kappa\alpha^2\gamma}{n}\|\tilde{\Delta}\|_{\mathbf{H}}^2) \ge 1 - \delta\frac{b}{n}$ yields `remark5c_freedman_conclusion_3` (`MartingaleConcentration.lean`), which suffices for Lemma 10 (`StoppingBounds.lean`).

---

### 8. Theorem 5 prints `ln(n/δ)²` instead of `ln(n/δ)³`, omits the `ln³` mini-batch cap and `s`-epoch union scaling, and inverts a constant on line 783

- **Source location**: `Convergence_analysis.tex:698–705, 783, 789` (Theorem 5).
- **Issue**:
  1. Line 783 writes $f(\tilde{\mathbf{x}}) - f(\mathbf{x}^*) \ge 2(1+\epsilon_0)\|\tilde{\Delta}\|_{\mathbf{H}}^2$, whereas the Taylor lower bound gives $f(\tilde{\mathbf{x}}) - f(\mathbf{x}^*) \ge \frac{1}{2(1+\epsilon_0\eta)}\|\tilde{\Delta}\|_{\mathbf{H}}^2 \ge \frac{1}{3}\|\tilde{\Delta}\|_{\mathbf{H}}^2$ (producing $3 \cdot 2 e^2 = 6 e^2$ on line 787).
  2. In the contraction rate (line 702), $\gamma = 1280 \beta^2 \ln(n/(b\delta))$ with $\beta = 32 \ln(n/(2\alpha^2\kappa))$ yields $\ln^3$, not $\ln(n/\delta)^2$; no fixed constant $c_3$ can absorb the missing $\ln$ factor as $n \to \infty$ (and line 789 writes $c_3 = 6 e^2 \cdot 1280 \cdot 32$, omitting the square on $32$).
  3. Line 700 states $b < \frac{n}{c_2 \alpha \ln(n/\kappa)}$ without the $\frac{n}{500 \ln(n/\delta)^3}$ mini-batch bound needed for Freedman concentration in Case 2, and extending the single-epoch $1 - 2\delta$ bound across $s$ outer epochs requires scaling $\delta \mapsto \delta / \max(s, 1)$ (or stating $1 - 2s\delta$).
- **Lean counterexamples**: `Papers.arxiv_2404_14758.erratum8a_line783_bregman_reverse_false` proves that line 783 fails for every $\tilde{\mathbf{x}} \neq 0$ and $\epsilon_0 \ge 0$ on $f(x) = x^2 / 2$, and `Papers.arxiv_2404_14758.erratum8b_theorem5_log_sq_vs_cube` proves for every fixed constant $c_3 \in \mathbb{R}$ that the true $\ln^3$ bound strictly exceeds $c_3 \kappa \alpha^2 \ln(n/\delta)^2 / n$ for $n = 2^k$ sufficiently large while satisfying the stated Theorem 5 hypotheses.
- **Formalized statement**: Both the $1 - 2s\delta$ multi-epoch union bound (`theorem5_final_result_union`) and the $\delta / \max(s, 1)$-rescaled $1 - 2\delta$ bound (`theorem5_final_result`) with the sharp $\ln(n \max(s, 1)/\delta)^3$ rate and $c_3 = 6 e^2 \cdot 1280 \cdot 32^2$ are proved in `LocalConvergence.lean`.

---

### 9. Theorem 6 allows `η = 2 / (κ √α)` without strict contraction

- **Source location**: `Convergence_analysis.tex:802–808` (Theorem 6), `appendix.tex:297, 328–330`.
- **Issue**: Theorem 6 chooses $\eta = \min\big\{\frac{2}{\kappa\sqrt{\alpha}}, \frac{b}{8\kappa^3\alpha^{3/2}}\big\}$, while `appendix.tex:297` immediately assumes the strict inequality $\eta < \frac{2}{\kappa\sqrt{\alpha}}$ (and lines 328–330 treat $\eta = \frac{2}{\kappa\sqrt{\alpha}}$ as strictly contracting). When $b \ge 16 \kappa^2 \alpha$, the minimum attains $\eta = \frac{2}{\kappa\sqrt{\alpha}}$, which at $\kappa = \alpha = 1$ gives $\eta = 2$ — a pure reflection of Newton iterates on a quadratic with zero progress. (Also, `n / b = 0` when $b > n$ leaves zero inner iterations and no contraction.)
- **Lean counterexample**: `Papers.arxiv_2404_14758.erratum9_theorem6_eta_two_noncontraction` constructs `f(x) = x² / 2` with `n = 16`, `b = 16`, `κ = α = 1`, `Ĥ = 1`, and `x̃ = 1`, where $\eta = 2$, every SVRN iterate satisfies $\mathbf{x}_1 = -\tilde{\mathbf{x}}$, and $\mathbb{E}[f(\mathbf{x}_{n/b}) - f(\mathbf{x}^*)] = f(\tilde{\mathbf{x}}) - f(\mathbf{x}^*)$ with no $\rho' < 1$.
- **Formalized statement**: Replacing the first branch of $\eta$ by $\frac{1}{2\kappa\sqrt{\alpha}}$ and assuming `1 ≤ tMax` (or `b ≤ n`) gives strict geometric contraction `theorem6_global_convergence` and `theorem6_global_convergence_strict` (`Expectation.lean`).

## Source & Attribution

- **Title**: *Second-order Information Promotes Mini-Batch Robustness in Variance-Reduced Gradients*
- **Author(s)**: Sachin Garg, Albert S. Berahas, Michał Dereziński
- **Copyright**: Copyright © 2024 Sachin Garg, Albert S. Berahas, Michał Dereziński (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.14758 (`arXiv:2404.14758v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Source version**: Staged LaTeX source for `arXiv:2404.14758v1` (`2024-04-23`).
- **Namespace**: All declarations live strictly inside `namespace Papers.arxiv_2404_14758`.
- **Mathematical scope**: All definitions, assumptions, remarks with labeled mathematical claims, lemmas, propositions, and theorems in `full_paper.tex`, `Convergence_analysis.tex`, and `appendix.tex` (Assumption 1, Definitions 1–3, Algorithm 1, Theorems 1–7, Lemmas 1–13, Remarks 1–5) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. Nine technical gaps and typos identified in the compiled TeX are amended in the main theorems and accompanied by compiling Lean counterexamples in `ErrataBasic.lean`, `ErrataWitnesses.lean`, and `## Formalization Notes`. The empirical numerical benchmark sections (Experiments and Appendix B) contain only plots and experimental setups without mathematical theorems and are out of scope.
- **Non-vacuity**: `NonvacuityWitness.lean` constructs a non-quadratic `2 ^ 75`-sum problem on $\mathbb{R}^2$ (`witnessProblem`) with a non-exact Hessian oracle (`witnessOracle`) and nonzero starting iterate `witnessX0`, simultaneously satisfying every hypothesis of `theorem5_final_result`, `theorem5_single_epoch_strong`, and `theorem6_global_convergence_strict`.

## Section-to-Module Mapping

| Source Location | Paper Results | Lean Module & Key Declarations |
|---|---|---|
| Section 2 & Section 4 (`full_paper.tex`, `Convergence_analysis.tex`) | Assumption 1, Definitions 1–3, Algorithm 1 (`Mb-SVRN`), product probability spaces, Remark 2(a) & Remark 2(c) | [`Defs.lean`](Papers/arxiv_2404_14758/Defs.lean): `FiniteSumProblem`, `IsHessianApprox`, `paperNeighborhood`, `localNeighborhood`, `svrnStep`, `innerIterate`, `outerIterate`, `epochMeasure`, `multiEpochMeasure`, `epochFiltration`, `remark2a_first_stop_time_pathwise`, `stoppingTime_ge_add` |
| Section 4.1 & Appendices A.1–A.4 (`Convergence_analysis.tex`, `appendix.tex`) | Strong self-concordance, Bregman/Loewner bounds, Lemmas 1–4 | [`Auxiliary.lean`](Papers/arxiv_2404_14758/Auxiliary.lean): `lemma1_variance_bound`, `lemma2_approxNewton`, `lemma3_grad_noise_tail`, `lemma3_grad_noise`, `lemma4_mvt` |
| Appendix A.3 (`appendix.tex`) | Lemma 12 (Vector/Matrix Bernstein inequality) | [`MatrixBernstein.lean`](Papers/arxiv_2404_14758/MatrixBernstein.lean): `lemma12_vector_bernstein`, `lemma12_matrix_bernstein` |
| Section 4.2, Section 4.6, & Appendix A.6 (`Convergence_analysis.tex`, `appendix.tex`) | Theorem 2 (one-step expectation), Theorem 6 (global expected convergence) | [`Expectation.lean`](Papers/arxiv_2404_14758/Expectation.lean): `integral_svrgGrad`, `theorem2_exp_step`, `theorem2_exp_condExp`, `theorem6_global_step`, `theorem6_global_convergence`, `theorem6_global_convergence_strict` |
| Section 4.3 (`Convergence_analysis.tex`) | Alternating stopping/resume times $(T_i, L_i)$ and Remark 2(a) | [`StoppingTimes.lean`](Papers/arxiv_2404_14758/StoppingTimes.lean): `stoppingTime`, `resumeTime`, `isStoppingTime_stoppingTime`, `isStoppingTime_resumeTime`, `remark2a_first_stop_time` |
| Section 4.3 (`Convergence_analysis.tex`) | Remark 2(b) (high-probability one-step jump control) | [`GoodNoise.lean`](Papers/arxiv_2404_14758/GoodNoise.lean): `goodNoiseAt`, `goodNoiseEpoch`, `oneStep_jump_of_goodNoiseAt`, `pathwise_resume_bound_of_lt`, `remark2b_from_T_to_L_high_prob` |
| Section 4.4 (`Convergence_analysis.tex`) | Lemmas 5–8 (submartingale building blocks) | [`Submartingale.lean`](Papers/arxiv_2404_14758/Submartingale.lean): `lemma5_submartingale_prop`, `lemma6_bounded_variation`, `lemma7_quadratic_bound`, `lemma7_quadratic_bound_strict`, `lemma8_high_prob` |
| Section 4.4 (`Convergence_analysis.tex`) | Lemma 9 process construction: clamped log-ratio `Supermartingale` & predictable quadratic variation | [`SubmartingaleSetup.lean`](Papers/arxiv_2404_14758/SubmartingaleSetup.lean): `logErrorProcess`, `supermartingale_logErrorProcess`, `predictableQuadVariation_logErrorProcess_le` |
| Section 4.3, Section 4.4, & Appendix A.5 (`Convergence_analysis.tex`, `appendix.tex`) | Lemma 13 (Tropp MGF), Theorem 7 (master tail bound), Theorem 3 (Freedman's inequality), Lemma 9 | [`Freedman.lean`](Papers/arxiv_2404_14758/Freedman.lean): `lemma_freedman_mgf`, `theorem_master_tail_bound`, `theorem3_freedman`, `lemma9_submartingale_setup`, `submartingale_setup_pqv`, `cond_measureReal_freedman_le` |
| Section 4.5 (`Convergence_analysis.tex`) | Theorem 4 (Freedman concentration) & Remark 5(a)–(c) | [`MartingaleConcentration.lean`](Papers/arxiv_2404_14758/MartingaleConcentration.lean): `theorem4_freedman_concentration`, `remark5a_freedman_conclusion_1`, `remark5b_freedman_conclusion_2`, `remark5c_freedman_conclusion_3` |
| Section 4.5 (`Convergence_analysis.tex`) | Lemmas 10 & 11 (first and non-first stopping-time bounds) | [`StoppingBounds.lean`](Papers/arxiv_2404_14758/StoppingBounds.lean): `lemma10_first_stopping_time`, `lemma11_nonfirst_stopping_time` |
| Section 3 & Section 4.5 (`full_paper.tex`, `Convergence_analysis.tex`) | Theorems 1 & 5 (single-epoch $\ln^3$ contraction & multi-epoch convergence) | [`LocalConvergence.lean`](Papers/arxiv_2404_14758/LocalConvergence.lean): `log_seven_implies_five`, `theorem5_single_epoch_strong`, `theorem5_single_epoch`, `theorem5_final_result_union`, `theorem5_final_result` |
| Section 3 & Section 4 (`full_paper.tex`, `Convergence_analysis.tex`) | Remarks 1, 3, and 4 | [`Remarks.lean`](Papers/arxiv_2404_14758/Remarks.lean): `remark1_rate_and_passes`, `remark3_step_size_regime`, `remark4_batch_bound_reduction` |
| Intended-domain witness & formalization notes | Joint Theorems 5–6 witness; Notes #1–#9 counterexamples | [`NonvacuityWitness.lean`](Papers/arxiv_2404_14758/NonvacuityWitness.lean) (`witness_joint_nonvacuity`), [`ErrataBasic.lean`](Papers/arxiv_2404_14758/ErrataBasic.lean), [`ErrataWitnesses.lean`](Papers/arxiv_2404_14758/ErrataWitnesses.lean), `## Formalization Notes` |
