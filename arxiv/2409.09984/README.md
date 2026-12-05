# Convergence of Sharpness-Aware Minimization Algorithms (`arXiv:2409.09984v3`)

Lean 4 formalization of the mathematical definitions, calculus and finite-population variance
estimates, search direction noise bounds, and algebraic feasibility equivalences from Hinata Harada
and Hideaki Iiduka, *Convergence of Sharpness-Aware Minimization Algorithms using Increasing Batch
Size and Decaying Learning Rate* (`arXiv:2409.09984v3`), verified under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) using `Mathlib` and
`PaperLib.Optimization.FirstOrder.Smoothness`.

Every sound definition, lemma, and proposition in Sections 2.1–2.3 and Appendices A–B (up to
Proposition B.2), together with the full-batch and $A_t < 0$ branches of Theorem 2.2 and the
standalone results in Appendix C.2 (`\ref{eq:joint}` and full-batch $\sigma_t^2 = 0$), is formalized
in full under literal Assumption 2.1 (uniform without-replacement mini-batch sampling in `v3`),
alongside standard-Lean-axioms disproofs of **Theorem 2.2** (`\label{thm:2}`,
$b_t < n \land A_t \geq 0$ case), **Proposition B.3**, and
**Proposition B.4**. See `## Refuted Key Results` and `## Formalization Notes`
below for the downstream convergence claims (Theorems 2.3, 2.4, B.1, Corollary B.1, and the
Appendix C.1 rate derivation) whose proofs strictly rely on the refuted Propositions B.3 and B.4,
and Section 3 / Appendices D–F for empirical CIFAR-10/100, Tiny-ImageNet, and ImageNet training
experiments.

## Source & Attribution

- **Title**: *Convergence of Sharpness-Aware Minimization Algorithms using Increasing Batch Size and Decaying Learning Rate*
- **Author(s)**: Hinata Harada, Hideaki Iiduka
- **Copyright**: Copyright © 2026 Hinata Harada, Hideaki Iiduka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.09984 (`arXiv:2409.09984v3`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

All refutations below hold strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) and preserve all standing hypotheses of Sections 1–2 and Appendices A–B of
`arXiv:2409.09984v3` (`acml26_submission_template.tex`; further mathematical details in
`## Formalization Notes` below).

- **Theorem 2.2** (`\label{thm:2}`, `acml26_submission_template.tex:424-444`,
  `arXiv:2409.09984v3`): While the full-batch case ($b_t = n$) holds with equality
  (`thm2_searchNoise_eq_of_eq`) and the literal $b_t < n \land A_t < 0$ branch holds via
  $d_t = b_t / n \in (0, 1]$ (`thm2_searchNoise_lower_bound_of_lt_neg`), the mini-batch lower bound
  ($b_t < n \land A_t \geq 0$) is refuted by `Papers.arxiv_2409_09984.thm2_disproof` and
  `Papers.arxiv_2409_09984.thm2_not_universal` (`Papers/arxiv_2409_09984/NoiseBounds.lean`),
  constructed on smooth trigonometric losses satisfying `IsWithoutReplacementAssumption` with
  $\sigma = 1 > 0$, $b_t = 1 < n = 2$, $A_t \geq 0$ for all $t$, and non-vanishing initial
  gradients, yet $\mathbb{E}[\eta_0 \|\bm{\omega}_0\|_2] = 0 < c_0 \sigma / \sqrt{b_0}$ for
  every $c_0 \in (0, 1]$.
- **Proposition B.3** (`\label{prop:y_t}`, `acml26_submission_template.tex:1337-1350`,
  `arXiv:2409.09984v3`): Refuted for every constant $C \geq 0$ by
  `Papers.arxiv_2409_09984.prop_yt_disproof` and
  `Papers.arxiv_2409_09984.prop_yt_counterexample` (`Papers/arxiv_2409_09984/StepRefutations.lean`),
  exhibiting bounded-below $2$-smooth losses ($f_i(x) = (1+x^2)^{-1}$) with $\rho = 1/2 > 0$,
  $\sigma = 0$, $\eta_t \to 0$, and uniformly bounded gradients where unit-normalization flips across
  $0$ force $\mathbb{E}[Y_t] > 8/25$ at infinitely many steps while the claimed bound vanishes.
- **Proposition B.4** (`\label{prop:z_t}`, `acml26_submission_template.tex:1450-1460`,
  `arXiv:2409.09984v3`): Refuted (with $4\rho^2 C^2 / n^2$ and
  $6\rho^2 C^2 \sigma^2 / b_t$) for every constant $C \geq 0$ by
  `Papers.arxiv_2409_09984.prop_zt_disproof` and
  `Papers.arxiv_2409_09984.prop_zt_counterexample` (`Papers/arxiv_2409_09984/StepRefutations.lean`),
  using the same smooth bounded-below trajectory where $\mathbb{E}[Z_t] \geq 1$ at infinitely many
  sign crossings while the claimed upper bound $O(\eta_t^2) \to 0$.

**Downstream results not formalized (depend on refuted `prop:y_t` and `prop:z_t`)**:
Theorem 2.3 (`\label{thm:3_1}`, `acml26_submission_template.tex:489-520`), Theorem 2.4
(`\label{thm:3_2}`, `acml26_submission_template.tex:554-597`), Theorem B.1 (`\label{thm:3}`,
`acml26_submission_template.tex:1081-1114`), Corollary B.1 (`\label{cor:1}`,
`acml26_submission_template.tex:1706-1732`), and the convergence-rate derivation in Appendix C.1
(`\label{subsec:rate}`, `acml26_submission_template.tex:2029-2041`) strictly rely on `prop:y_t` and
`prop:z_t` (see `## Formalization Notes` §3 below).

## Non-Vacuity & Standalone Sound Results

- **Standing-hypothesis non-vacuity**: `Papers.arxiv_2409_09984.exists_nontrivial_gsam_witness`
  (`Papers/arxiv_2409_09984/StepRefutations.lean`) constructs a 2D nonconvex stochastic mini-batch
  GSAM system on `EuclideanSpace ℝ (Fin 2)` satisfying `IsWithoutReplacementAssumption` (Assumption
  2.1 of `arXiv:2409.09984v3`) with $n > 1$, $d > 1$, $\sigma > 0$, $\rho > 0$, $\alpha \neq 0$,
  $u \neq 0$, decaying $\eta_t \to 0$, $0 < b_t < n$, and uniform gradient bounds $G, G_\perp > 0$.
- **Theorem 2.2 sound branches**: `Papers.arxiv_2409_09984.thm2_searchNoise_eq_of_eq`
  (`Papers/arxiv_2409_09984/NoiseBounds.lean`) proves the exact identity
  $\mathbb{E}[\eta_t \|\bm{\omega}_t\|_2] = \eta_t |\alpha| \mathbb{E}[\|\nabla f_{S\perp}(\bm{x}_t)\|_2]$
  when $b_t = n$ (`acml26_submission_template.tex:427, 1075`), and
  `Papers.arxiv_2409_09984.thm2_searchNoise_lower_bound_of_lt_neg` proves the literal
  $b_t < n \land A_t < 0$ branch via $d_t = b_t / n \in (0, 1]$ (`acml26_submission_template.tex:435-443`).
- **Appendix C.2 results**: `Papers.arxiv_2409_09984.wor_miniBatchGrad_iterate_variance_eq_zero_of_eq`
  (`Papers/arxiv_2409_09984/NoiseBounds.lean`) proves $\sigma_t^2 = 0$ when $b_t = n$
  (`acml26_submission_template.tex:2061`), and `Papers.arxiv_2409_09984.eta2_endpoints_pos` and
  `Papers.arxiv_2409_09984.eta2_interval_nonempty_iff` (`Papers/arxiv_2409_09984/StepXBound.lean`)
  formalize positivity of the endpoints of `(\ref{eta_2})` and the algebraic equivalence with
  `(\ref{eq:joint})` (`acml26_submission_template.tex:2046-2054`).

## Formalization Notes

### 1. Refuted Key Result: Theorem 2.2

- **Source location**: `acml26_submission_template.tex:424-444`,
  `acml26_submission_template.tex:984-1076` (proof and `\label{key:2_3}`, `arXiv:2409.09984v3`).
- **Mathematical note**: While the full-batch case ($b_t = n$) holds with equality
  (`Papers.arxiv_2409_09984.thm2_searchNoise_eq_of_eq`) and the literal $b_t < n \land A_t < 0$
  branch holds via $d_t = b_t / n \in (0, 1]$ (`Papers.arxiv_2409_09984.thm2_searchNoise_lower_bound_of_lt_neg`,
  yielding a nonpositive lower bound $\leq 0$ rather than a positive bound requiring $d_t / b_t > 1/n$),
  Theorem 2.2 further claims that under the hypotheses of Theorem 2.1 and
  $|\alpha| \|\nabla f_{S_t \perp}(\bm{x}_t)\|_2 \leq \|\hat{\bm{\omega}}_t\|_2$ for $b_t < n$,
  there exist constants $c_t, d_t \in (0, 1]$ satisfying
  $$
  \mathbb{E}[\eta_t \|\bm{\omega}_t\|_2] \geq \eta_t \left\{ \frac{c_t \sigma}{\sqrt{b_t}}
  - \rho \left(\frac{1}{b_t} + \frac{1}{n}\right) \sum_{i\in [n]} L_i - |\alpha| G_\perp \right\}
  \qquad (b_t < n \land A_t \geq 0).
  $$
  The proof at `acml26_submission_template.tex:1021` infers a lower bound $c_t \sigma / \sqrt{b_t}$
  (requiring $c_t > 0$ in the theorem statement) from Proposition A.1, which provides only the variance
  upper bound $\mathbb{V}[\nabla f_{S_t}(\bm{x})] \leq \frac{n - b_t}{n - 1} \cdot \frac{\sigma^2}{b_t} \leq \frac{\sigma^2}{b_t}$.
  Assumption 2.1(A2)(ii) imposes no positive lower bound on the stochastic gradient variance at
  $\bm{x}_t$.
- **Counterexample & formal disproof**:
  For $d = 1$, $n = 2$, $b_t = 1 < n$, $\sigma = 1$, $\rho = 0$, $\alpha = 0$, $u = 0$, $x_0 = 0$,
  $\eta_t = 1$, $G_\perp = 1$, and smooth $1$-Lipschitz-gradient losses
  $f_0(x) = x + (1 - \cos x)$, $f_1(x) = x + (\cos x - 1)$, `IsWithoutReplacementAssumption` holds
  (with nontrivial variance $\sin^2 x$ reaching $\sigma^2 = 1$ away from $\pi\mathbb{Z}$),
  $\nabla f_{S_0}(x_0) = \nabla f_S(x_0) = e_0 \neq 0$, and $A_t \geq 0$ for all $t$.
  At $t = 0$, $\mathbb{E}[\eta_0 \|\bm{\omega}_0\|_2] = 0 < c_0 \cdot 1$ for every $c_0 \in (0, 1]$.
  Formalized as `Papers.arxiv_2409_09984.thm2_disproof` and
  `Papers.arxiv_2409_09984.thm2_not_universal` (`Papers/arxiv_2409_09984/NoiseBounds.lean`).

### 2. Refuted Key Results: Propositions B.3 and B.4

- **Source locations**: `acml26_submission_template.tex:1337-1350` and
  `acml26_submission_template.tex:1450-1460` (`\label{prop:z_t}`, `arXiv:2409.09984v3`).
- **Mathematical note**: Proposition B.3 claims that there exists a constant
  $C \geq 0$ such that for all $t \in \mathbb{N} \cup \{0\}$,
  $$
  \mathbb{E}[Y_t] \leq \rho C G \left\{ \frac{\eta_t (|\alpha|+1) G}{n} \sum_{i\in [n]} L_i
  + \frac{2\sigma}{\sqrt{b_t}} \right\},
  $$
  and Proposition B.4 claims that for the same $C \geq 0$ and all $t$,
  $$
  \mathbb{E}[Z_t] \leq \eta_t^2 (|\alpha|+1)^2 G^2 \left\{ 1 + \frac{4\rho^2 C^2}{n^2}\left(\sum_{i\in [n]} L_i\right)^2 \right\} + \frac{6 \rho^2 C^2 \sigma^2}{b_t}.
  $$
  Both proofs rely on `(\ref{y_t_1})` (`acml26_submission_template.tex:1359-1364`), which cites
  Zhuang et al. (2022, pp. 15–16) to bound
  $\|\hat{\bm{\epsilon}}_{t+1} - \hat{\bm{\epsilon}}_t\|_2 \leq \rho C_t \|\nabla f_{S_{t+1}}(\bm{x}_{t+1}) - \nabla f_{S_t}(\bm{x}_t)\|_2$
  with a uniform constant $C = \sup_t C_t < \infty$. Because $g \mapsto g / \|g\|_2$ is
  discontinuous at $0$, no uniform Lipschitz constant $C$ exists as gradients approach or cross $0$:
  across arbitrarily small steps $\eta_t \to 0$, sign reversals of $\nabla f_{S_t}(\bm{x}_t)$ produce
  jumps $\|\hat{\bm{\epsilon}}_{t+1} - \hat{\bm{\epsilon}}_t\|_2 = 2\rho$.
- **Counterexample & formal disproofs**:
  Take $d = 1$, $n = 2$, $b_t = 1 < n$, $f_0(x) = f_1(x) = (1 + x^2)^{-1}$ (bounded below by $0$,
  $C^\infty$, $2$-Lipschitz gradient, uniformly bounded gradient $\|\nabla f_S\|_2 \leq 1$),
  $\rho = 1/2 > 0$, $u = 0$, $x_0 = 1/8$, $\sigma = 0$ (explicitly permitted by Assumption 2.1(A2),
  $\sigma \geq 0$), $G = G_\perp = 1$, and a strictly decaying learning rate
  $\eta_t \in \{(2t+21)^{-1}, (2t+20)^{-1}\}$ chosen so iterates never land at $0$. Since
  $\sum_{t=0}^\infty \eta_t = \infty$ and $\eta_t \to 0$, the iterates oscillate across $0$ at
  infinitely many times $t$. At every crossing step, $Y_t > 8/25$ and $Z_t \geq 1$, whereas the
  claimed upper bounds in `prop:y_t` (proportional to $\eta_t$) and `prop:z_t` (proportional to
  $\eta_t^2$) converge to $0$ as $t \to \infty$, refuting every candidate $C \geq 0$.
  Formalized as `Papers.arxiv_2409_09984.prop_yt_counterexample`,
  `Papers.arxiv_2409_09984.prop_yt_disproof`,
  `Papers.arxiv_2409_09984.prop_zt_counterexample`, and
  `Papers.arxiv_2409_09984.prop_zt_disproof` (`Papers/arxiv_2409_09984/StepRefutations.lean`).
- **Irreparability**: Even if one restricted to $\sigma > 0$, absorbing the constant jump $2\rho G$
  (or $4\rho^2$) into the variance term requires $C = \Omega(1/\sigma)$ in `prop:y_t` and
  $C = \Omega(1/\sigma)$ in `prop:z_t`. That forces $\sigma \rho C = \Omega(\rho)$ not to vanish as
  $\sigma \to 0$ and makes the step-size intervals `(\ref{eta_2})`, `(\ref{eta_2_1})`,
  `(\ref{eta_thm_3_2})`, and `(\ref{h_1_2})` in Theorems 2.3, 2.4, B.1 and Corollary B.1
  incompatible in the small-$\sigma$ or small-$\epsilon$ regime.

### 3. Statement Discrepancies in Downstream Convergence Claims (Dependent on Refuted `prop:y_t` and `prop:z_t`)

The proofs (`acml26_submission_template.tex:1505-2041`) of Theorems 2.3 (`\label{thm:3_1}`,
`acml26_submission_template.tex:489-520`), 2.4 (`\label{thm:3_2}`,
`acml26_submission_template.tex:554-597`), and B.1 (`\label{thm:3}`,
`acml26_submission_template.tex:1081-1114`), Corollary B.1 (`\label{cor:1}`,
`acml26_submission_template.tex:1706-1732`), and the rate derivation in Appendix C.1
(`\label{subsec:rate}`, `acml26_submission_template.tex:2029-2041`) depend directly on the refuted
Propositions B.3 (`prop:y_t`) and B.4 (`prop:z_t`) catalogued under `## Refuted Key Results` above
(no conditional wrappers assuming those refuted propositions are introduced). Four additional
statement discrepancies are present in those downstream results:

1. **Missing lower-boundedness of $f_S$** (`acml26_submission_template.tex:489-520`, `554-597`,
   `1081-1114`, `1706-1732`): all four statements omit the assumption that $f_S$ is bounded below
   over $\mathbb{R}^d$ (invoked via $f_S^\star$ at `acml26_submission_template.tex:1576, 1598, 1760`).
   Without boundedness below, $f_0(x) = -x + \frac{1}{2}\sin x$ ($n = b = 1$, $L_0 = 1/2$,
   $\|\nabla f_0\|_2 \in [1/2, 3/2]$) satisfies all stated hypotheses for $\epsilon = 1/4$ while
   $\|\nabla \hat{f}_{S,\rho}^{\mathrm{SAM}}(\bm{x}_t)\|_2 \geq 1/2 > \epsilon$ for all $t$.
2. **Unlinked constants $B, C$ and zero-denominator bounds** (`acml26_submission_template.tex:499-515`,
   `565-591`, `1094-1109`, `1713-1727`): the statements introduce free nonnegative constants $B, C$
   without linking them to Propositions B.2–B.4; Theorems 2.3 and 2.4 divide by
   $CG\sqrt{b_0} + B\sigma$ (`acml26_submission_template.tex:509`) and $CG\sqrt{b} + B\sigma$
   (`acml26_submission_template.tex:584`) despite allowing $B, C \geq 0$, and Theorems 2.3, 2.4,
   B.1, and Corollary B.1 (`acml26_submission_template.tex:499, 565, 1096, 1714`) divide by
   $12\sigma \rho C$ or $24\sigma \rho C$ even when $\sigma = 0$, $\rho = 0$, or $C = 0$.
3. **Omitted $2\sigma_t^2$ / $2\sigma^2 / b$ term in Corollary B.1 and Theorem 2.4**
   (`\label{cor:1}`, `acml26_submission_template.tex:1722-1725` vs `1794-1796, 1811-1814`): condition
   `(\ref{h_1_2})` omits the variance term $2\sigma_t^2$ inside
   $V_6 = G \sqrt{4\rho^2(b^{-2}+n^{-2})(\sum_{i\in[n]} L_i)^2 + 2\sigma_t^2}$, so `(\ref{h_1_2})`
   does not imply $V_6 \leq \epsilon^2 / 6$ when $b < n$ and $\sigma > 0$ (Appendix C.2 at
   `acml26_submission_template.tex:2066-2073` notes that $b = \Omega(\epsilon^{-4})$ is additionally
   required for constant $b < n$, though this condition is absent from Corollary B.1 and Theorem 2.4).
4. **Typographical contradiction and finite-horizon mismatch in Theorem 2.4** (`\label{thm:3_2}`,
   `acml26_submission_template.tex:537-550, 558`): line 558 writes `$\overline{\eta} > 0$ ($= \underline{\eta}$)`
   (identifying $\overline{\eta}$ and $\underline{\eta}$, whereas `acml26_submission_template.tex:1966`
   requires $\overline{\eta} > \underline{\eta}$ and line 1942 sets $\underline{\eta} = 0$), and the
   cosine schedule `(\ref{cosine_lr})` is defined only on the finite horizon $t \in [0 : KE]$ with
   $T = KE$ (`acml26_submission_template.tex:542`), whereas the conclusion asserts $\forall T \geq t_0$.

### 4. Additional Proof Notes on Sound Propositions

- **Proposition B.2 (`\label{prop:x_t}`, `acml26_submission_template.tex:1195-1335`)**: While the
  statement of Proposition B.2 is true under `IsWithoutReplacementAssumption` (and is proved in full
  in `Papers.arxiv_2409_09984.prop_xt` in `StepXBound.lean`), its informal proof relies on the
  same unbounded uniform ratio $B = \sup_t B_t$ (`acml26_submission_template.tex:1265`) and claims
  $\mathbb{E}_{\bm{\xi}_t}[\nabla f_{S_t \perp}(\bm{x}_t) \mid \bm{\xi}_{t-1}] = \nabla f_{S \perp}(\bm{x}_t)$
  (`acml26_submission_template.tex:1315`), which fails in general because orthogonal projection onto
  $\nabla \hat{f}_{S_t,\rho}^{\mathrm{SAM}}(\bm{x}_t)$ is nonlinear in $\nabla f_{S_t}(\bm{x}_t)$.
  In Lean, `prop_xt` is proved rigorously using `hatOmega_L2_bound_step` and a direct uniform
  residual bound across all parameter regimes ($\rho = 0$, $\sum_i L_i = 0$, $\sigma = 0$, and all
  three positive with $b_t \leq n$).
- **Proposition A.2 (`\label{prop:2}`, `acml26_submission_template.tex:790-795`)**: Assumption
  2.1(A1) states "twice differentiable", and `IsSmoothLossFamily` uses `ContDiff ℝ 2` ($C^2$) so
  that the Hessian integral $\int_0^1 \nabla^2 f(\bm{x} + t(\bm{y}-\bm{x}))(\bm{y}-\bm{x}) \, \mathrm{d}t$
  is continuous and Bochner interval-integrable. All counterexamples (`thm2_disproof`,
  `prop_yt_counterexample`, `prop_zt_counterexample`) use $C^\infty$ loss functions, so this does
  not weaken any refutation.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2409_09984.lean` | Root module re-exporting all paper formalization leaves |
| `Papers/arxiv_2409_09984/Defs.lean` | Empirical/SAM/approx-SAM objectives (`prob:1`), `hatEpsilon`, `approxSamGrad`, `orthGrad`, `IsSmoothLossFamily`, `descent_lemma` (`lem:descent`), gradient FTC (`prop:2`), GSAM recursion (`algo:1`), `searchDirNoise` (`noise`), `IsWithoutReplacementAssumption` (`assum:1`) |
| `Papers/arxiv_2409_09984/WithoutReplacement.lean` | Combinatorial coordinate & pair marginals on injective `Fin (b t) → Fin n` tuples, without-replacement unbiasedness, exact finite-population variance identity, and finite-population correction bound `((n - b_t)/(n - 1)) · (σ²/b_t) ≤ σ²/b_t` (`prop:1`) |
| `Papers/arxiv_2409_09984/NoiseBounds.lean` | Finite-history filtration, Proposition A.1 (`prop:1`) conditional expectations and finite-population variance bounds, Appendix C.2 full-batch variance vanishing, Theorem 2.1 (`thm:1`) and monotone upper bound $U(\eta_t, b_t)$, Theorem 2.2 (`b_t = n` and `b_t < n ∧ A_t < 0`), and Theorem 2.2 ($b_t < n \land A_t \geq 0$) refutation (`thm2_disproof`, `thm2_not_universal`) |
| `Papers/arxiv_2409_09984/StepRefutations.lean` | Proposition B.1 (`prop:b_1`), refutations of Propositions B.3 (`prop:y_t`) & B.4 (`prop:z_t`) in `v3` form for all $C \geq 0$, and 2D non-vacuity witness (`exists_nontrivial_gsam_witness`) |
| `Papers/arxiv_2409_09984/StepXBound.lean` | Proposition B.2 (`prop:x_t`, `prop_xt`) upper bound on $\mathbb{E}[X_t]$ and Appendix C.2 joint-condition equivalence `(\ref{eq:joint})` (`eta2_endpoints_pos`, `eta2_interval_nonempty_iff`) |
