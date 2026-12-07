# Modulating Function-Based Fast Convergent Observer for the Coupled Tanks System

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Bahia Hadj Ali, Ania Adil, and Fazia Bedouhene**, *"Modulating function-based fast convergent observer for the Coupled Tanks system"* (`arXiv:2412.18471v1`, 2024), in `namespace Papers.arxiv_2412_18471`.

## Formalization Notes

The notes below record four mathematical statement discrepancies encountered while formalizing Bahia Hadj Ali, Ania Adil, and Fazia Bedouhene, *"Modulating function-based fast convergent observer for the Coupled Tanks system"* (`arXiv:2412.18471v1`, `moad.tex`). Each item cites its exact compiled location in `moad.tex`, points to a formal counterexample on canonical carriers in `Papers/arxiv_2412_18471/Errata.lean` (and `Preliminaries.lean`), and describes the amended formulation proved under standard Lean axioms.

---

### 1. Nonvanishing Higher-Derivative Condition in Definition 2.2 (`moad.tex`, lines 124–135)

- **Source statement**: For $m \in \mathbb{N}^*$, Definition 2.2 requires $\mu \in \mathcal{C}^{m-1}([t_0, \infty[)$ to satisfy simultaneously:
  1. $\mu^{(j)}(t_0) = 0$ for all $j = 0, 1, \dots, m - 1$;
  2. $\mu^{(j)}(t) \neq 0$ for all $t > t_0$ and all $j = 0, 1, \dots, m - 1$;
  3. $\sup_{t \ge t_0} |\mu^{(j)}(t)| \le M_j$.
- **Note**: For every order $m \ge 3$, no function on $[t_0, \infty[$ can satisfy these conditions simultaneously. By the intermediate value and mean value theorems, nonvanishing of $\mu', \mu''$ on $(t_0, \infty)$ together with $\mu(t_0) = \mu'(t_0) = 0$ forces $\mu'$ and $\mu''$ to share a strict sign on $(t_0, \infty)$, so $|\mu'(t)| \ge |\mu'(t_0 + 1)| > 0$ for all $t \ge t_0 + 1$, contradicting $|\mu(t)| \le M_0$ as $t \to \infty$. In particular, for the paper's canonical example $\mu(t) = (1 - e^{-(t - t_0)})^n$ (`moad.tex`, line 252) at $n = 3$, the second derivative vanishes at the interior point $t = t_0 + \ln 3 > t_0$. In addition, Section 3 differentiates $\mu$ up to order $n$ in $G_n(\mu(t))$ (`moad.tex`, lines 200 and 221), requiring $\mathcal{C}^n$ regularity and bounds for $0 \le j \le n$.
- **Formal counterexamples**:
  - `Papers.arxiv_2412_18471.not_exists_isLiteralModulatingFunction_of_three_le` (`Preliminaries.lean`, sharpness for $m = 1, 2$ shown by `isLiteralModulatingFunction_expModulating_one` and `isLiteralModulatingFunction_expModulating_two`).
  - `Papers.arxiv_2412_18471.erratum_expModulating_three_deriv2_zero` and `erratum_expModulating_three_not_literal` (`Errata.lean`).
- **Formalization**: `Papers.arxiv_2412_18471.IsModulatingFunction` (`Preliminaries.lean`) requires $\mu \in \mathcal{C}^n([t_0, \infty[)$, $\mu^{(j)}(t_0) = 0$ for $j < n$, $\mu(t) \neq 0$ for $t > t_0$ (the condition needed for invertibility of $T_n(\mu(t))$), and $|\mu^{(j)}(t)| \le M_j$ for $j \le n$; `isModulatingFunction_expModulating` verifies that $(1 - e^{-(t - t_0)})^n$ satisfies this predicate for all $n \ge 1$.

---

### 2. First Column of $G_n(\mu(t))$ in Lemma 3.1 and Eq. (8) (`moad.tex`, lines 191–208 and 217–224)

- **Source statement**: Lemma 3.1 states that $G_n(\mu(t)) = (T_n(\mu^{(1)}(t)) + T_n(\mu(t)) A) T_n^{-1}(\mu(t))$ has first-column entries $\alpha_{1,0}\mu^{(1)}(t)/\mu(t)$, $\alpha_{2,1}\mu^{(2)}(t)/\mu(t)$, $\dots$, $\alpha_{n,n-1}\mu^{(n-1)}(t)/\mu(t)$, $(-1)^n \mu^{(n)}(t)/\mu(t)$ (displaying $n + 1$ entries for an $n \times n$ matrix, with $\alpha_{j,j-1}$ taken from $T_{n+1}$), and Eq. (8) repeats this vector as $B_\alpha(\mu(t))$.
- **Note**: In 0-indexed row $r \in \{0, \dots, n - 1\}$ (1-indexed row $r + 1$), the $(r, 0)$ entry of $(T_n(\mu^{(1)}) + T_n(\mu) A) T_n(\mu)^{-1}$ is
  $$\frac{-\alpha^{(n+1)}_{r+2,\,r+1}\,\mu^{(r+1)}(t)}{\mu(t)} = \frac{(-1)^r \binom{n}{r+1} \mu^{(r+1)}(t)}{\mu(t)}.$$
  For $n = 2$, $T_3$ has $\alpha^{(3)}_{1,0} = 1$, $\alpha^{(3)}_{2,1} = -2$, and $\alpha^{(3)}_{3,2} = 1$, whereas the true $2 \times 2$ matrix $G_2(\mu(t))$ has first column $[+2\mu^{(1)}(t)/\mu(t),\; -\mu^{(2)}(t)/\mu(t)]^T$ (matching $2\mu^{(1)}(t) y(t)$ and $-\mu^{(2)}(t) y(t)$ in the Section 4 observer on lines 336–337).
- **Formal counterexample**: `Papers.arxiv_2412_18471.erratum_lemma1_fin_two` (`Errata.lean`), evaluating $n = 2$ and $\mu(t) = (1 - e^{-t})^2$ at $t = 1 > 0$.
- **Formalization**: `Papers.arxiv_2412_18471.modulatingBAlpha`, `modulatingBAlpha_eq_neg_modulatingAlpha`, `modulatingG`, `lemma1_modulatingG_eq`, and `modulatingG_mulVec_eq_add_smul` (`Transformation.lean`).

---

### 3. Decay Rate $\varpi$ and Error Bound $\kappa$ in Theorem 3.2 (`moad.tex`, lines 260–288)

- **Source statement**: Under Assumption 1 (with $z$-coordinate affine-Lipschitz constants $\gamma_f, \delta_f, \gamma_g, \delta_g > 0$ and input bound $M_u > 0$), a modulating function $\mu$, and positive-definite matrices $\mathcal{P}, \mathcal{Q}$ solving $(A - KC)^T\mathcal{P} + \mathcal{P}(A - KC) = -\mathcal{Q}$, Theorem 3.2 defines
  $$\varpi = \frac{\lambda_{\min}(\mathcal{Q})}{\lambda_{\max}(\mathcal{P})} - M_0 \lambda_{\max}(\mathcal{P})\left(1 + M_u^2 + \frac{\gamma_f^2 + \gamma_g^2}{\lambda_{\max}(\mathcal{P})}\right) > 0$$
  and claims $\|e(t)\| \le \kappa$ for all $t \ge t_a > t_0$ with
  $$\kappa = \tau_{t_a}\frac{\lambda_{\max}(\mathcal{P})}{\lambda_{\min}(\mathcal{P})}\|\hat{\xi}(t_0)\|^2 e^{-\varpi(t_a - t_0)} + \tau_{t_a}\frac{M_0(\delta_f^2 + \delta_g^2)}{\varpi\lambda_{\min}(\mathcal{P})}\bigl(1 - e^{-\varpi(t_a - t_0)}\bigr),$$
  writing $\tau_{t_a} = \max_{t \ge t_a} \|T^{-1}(\mu(t))\|$ in the theorem statement and $\tau_{t_a} = \max_{t \ge t_a} \|T^{-1}(\mu(t))\|^2$ in the proof.
- **Discrepancies**:
  1. **Unsquared $\lambda_{\max}(\mathcal{P})$ in $\varpi$ and $z$-to-$\xi$ Lipschitz scaling**: In the Young-inequality estimate for $2\mu(t)\Delta\tilde{a}\,\tilde{e}^T\mathcal{P}B_0 \le M_0(\lambda_{\max}(\mathcal{P})^2 + \gamma_{\tilde{a}}^2)\|\tilde{e}\|^2 + M_0\delta_{\tilde{a}}^2$, factoring out $\lambda_{\max}(\mathcal{P})\|\tilde{e}\|^2 \ge V(\tilde{e})$ divides $\gamma_{\tilde{a}}^2 + \gamma_{\tilde{b}}^2$ by $\lambda_{\max}(\mathcal{P})^2$, not $\lambda_{\max}(\mathcal{P})$. When $\lambda_{\max}(\mathcal{P}) < 1$, the stated $\varpi$ can be strictly positive while the linear closed-loop error matrix has a strictly unstable eigenvalue, causing $\|z(t) - \hat{z}(t)\| \to +\infty$ exponentially as $t \to +\infty$. Furthermore, when $\gamma_f, \gamma_g > 0$ in $z$-coordinates, composing with $T_n(\mu(t))^{-1}$ on $[t_a, \infty)$ scales the effective Lipschitz constants in $\xi$-coordinates by $\tau_{t_a} = \sup_{t \ge t_a}\|T_n(\mu(t))^{-1}\|$ (and requires boundedness of $\|T_n(\mu(t))^{-1}\|$ on $[t_a, \infty)$, ensured by $\det T_n(\mu(t)) \ge \epsilon > 0$ as noted on `moad.tex` line 252).
  2. **Squared vs. unsquared error bound $\kappa$**: In the proof (`moad.tex`, lines 283–285), the right-hand side bounds $\|z(t) - \hat{z}(t)\|^2$ rather than $\|z(t) - \hat{z}(t)\|$ (and $1 - e^{-\varpi(t - t_0)}$ is increasing in $t$, so its uniform upper bound over $t \ge t_a$ is $1$ rather than $1 - e^{-\varpi(t_a - t_0)}$). When $\|\hat{\xi}(t_0)\| \ll 1$, the unsquared expression is strictly smaller than $\|z(t_a) - \hat{z}(t_a)\|$ even for the zero-drift linear system $f = 0, g = 0, u = 0$ under both definitions of $\tau_{t_a}$.
- **Formal counterexamples**:
  - `Papers.arxiv_2412_18471.erratum_theorem1_blowup` (`Errata.lean`): explicit $2 \times 2$ system and observer satisfying all hypotheses of Assumption 1 and Theorem 3.2 with $\varpi > 0$ whose error $\|z(t) - \hat{z}(t)\|$ is unbounded on $[t_a, \infty)$ for every $t_a > 0$ (see also `literalLyapunovDecayRate_pos_not_implies_lyapunovDecayRate_pos` in `Convergence.lean`).
  - `Papers.arxiv_2412_18471.erratum_theorem1_zeroDrift_kappa` (`Errata.lean`): explicit zero-drift witness ($f = 0, g = 0, u = 0$) satisfying all hypotheses at $t_a = 1$ for which $\|z(1) - \hat{z}(1)\|$ strictly exceeds the stated $\kappa$ under both $\tau_{t_a} = \sup \|T_2^{-1}\|$ and $\tau_{t_a} = \sup \|T_2^{-1}\|^2$.
- **Formalization**: `Papers.arxiv_2412_18471.lyapunovDecayRate` and `lyapunov_deriv_bound` (`Observer.lean`), together with `transformedError_sq_le`, `repairedKappa`, `kappaFastConvergence_transformed`, `uniformKappaFastConvergence_transformed`, `kappaFastConvergence_boundedDrift`, `kappaFastConvergence_from_activation`, and `kappaFastConvergence_from_activation_expModulating` (`Convergence.lean`).

---

### 4. Coupled Tanks Activation Threshold and Transformed $\dot{\xi}_2$ Sign in Section 4 (`moad.tex`, lines 325–338 and 347)

- **Source statement**: For $n = 2$ and $\mu(t) = (1 - e^{-t})^2$, Section 4 states that $t_a > 0.38$ (and $t_a = 0.38013$ in Section 4.1) guarantees $\det T_2(\mu(t)) > 0.01$, and writes the second component of the transformed Coupled Tanks system (`moad.tex`, line 330) as $\dot{\xi}_2(t) = \mu(t)\varphi(\xi(t)) + \mu^{(2)}(t) y(t)$ while writing the observer (`moad.tex`, line 337) with $-\mu^{(2)}(t) y(t)$.
- **Discrepancies**:
  1. Since $\det T_2(\mu(t)) = (1 - e^{-t})^4$, the inequality $\det T_2(\mu(t)) > 0.01$ holds if and only if $t > -\ln(1 - 0.01^{1/4}) = -\ln(1 - 1/\sqrt{10}) \approx 0.3801304646$; at both $t = 0.3801 > 0.38$ and $t = 0.38013$, $\det T_2(\mu(t)) < 0.01$.
  2. Differentiating $\xi_2(t) = -\mu^{(1)}(t) z_1(t) + \mu(t) z_2(t)$ along $\dot{z}_1 = z_2$, $\dot{z}_2 = \varphi(z, u)$ gives $\dot{\xi}_2(t) = \mu(t)\varphi(z(t), u(t)) - \mu^{(2)}(t) y(t)$, with $-\mu^{(2)}(t) y(t)$ matching the observer equation on line 337 so the output-injection term cancels in $\dot{\tilde{e}}_2$.
- **Formal counterexamples**:
  - `Papers.arxiv_2412_18471.erratum_coupledTanks_det_of_le_038013`, `erratum_coupledTanks_det_at_038013`, and `erratum_coupledTanks_det_at_03801` (`Errata.lean`).
  - `Papers.arxiv_2412_18471.erratum_coupledTanks_xi2_sign_mismatch` (`Errata.lean`): physical benchmark trajectory $z(t) = [8 - 4 e^{-t}, 4 e^{-t}]^T$ ($z_0 = [4, 4]^T$) on `coupledTanksBenchmark` with bounded pump input $V_p$ for which $\dot{\xi}_2(1)$ strictly disagrees with $\mu(1)\varphi(z(1), V_p(1)) + \mu^{(2)}(1) y(1)$.
- **Formalization**: `Papers.arxiv_2412_18471.coupledTanks_det_gt_iff`, `coupledTanks_det_gt_of_ge_038014`, and `hasDerivAt_coupledTanksTransformedState` (`CoupledTanks.lean`), certified on the physical coupled-tanks benchmark at $t_a = 0.38014$ in `CoupledTanksConvergence.lean`.

## Source & Attribution

- **Title**: *Modulating function-based fast convergent observer for the Coupled Tanks system*
- **Author(s)**: Bahia Hadj Ali, Ania Adil, Fazia Bedouhene
- **Copyright**: Copyright © 2024 Bahia Hadj Ali, Ania Adil, Fazia Bedouhene (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.18471 (`arXiv:2412.18471v1`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, counterexamples, and non-vacuity witnesses in `Papers.arxiv_2412_18471` are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture hypotheses:

- **Section 2 (`Preliminaries.lean`)**: SISO input-affine Brunovsky observable canonical form (`brunovskyA`, `brunovskyC`, `brunovskyB0`, `psiVec`, `IsBrunovskySystemTrajectory`), unconditional Kalman observability (`isObservable_brunovsky`), affine-Lipschitz and bounded-input assumptions (`IsAffineLipschitzBound`, `IsBoundedInputFrom`), $\kappa$-fast and exact-fast observer convergence (`IsKappaFastConvergent`, `IsExactFastConvergent`, `IsUniformKappaFastConvergent`, `IsObserverKappaFastConvergent`, `IsObserverExactFastConvergent`), modulating-function definitions (`IsLiteralModulatingFunction`, `IsModulatingFunction`), and the exponential family $\mu(t) = (1 - e^{-(t - t_0)})^n$ (`expModulating`, `isModulatingFunction_expModulating`).
- **Section 3.1 (`Transformation.lean`, `Observer.lean`)**: Recursive triangular coefficients $\alpha_{j,i}$ and binomial closed forms (`modulatingAlpha`, `modulatingAlpha_eq`, `modulatingAlpha_sub_one`, `modulatingAlpha_sub_two`), block transition from $T_n$ to $T_{n+1}$ (`modulatingMatrix_succ_tail`, `modulatingMatrix_succ_col_zero`), determinant $\det T_n(\mu(t)) = \mu(t)^n$ (`det_modulatingMatrix`), invertibility for $t > t_0$ (`isUnit_modulatingMatrix_iff`), and explicit generator expressions for $G_n$ and $H_n$ (`lemma1_modulatingG_eq`, `lemma1_modulatingH_eq`, `hasDerivAt_transformedState_eq_modulatingGH`).
- **Section 3.2 (`Observer.lean`, `Convergence.lean`)**: Output-injection decomposition $G_n(\mu(t))\xi(t) = A\xi(t) + B_\alpha(\mu(t)) y(t)$ (`modulatingG_mulVec_eq_add_smul`), transformed plant and observer equations (`hasDerivAt_transformedState`, `IsModulatingObserverTrajectory`), delayed state estimate $\hat{z}(t)$ (`observerStateEstimate`), exact activation-time characterization $t_a > t_0 - \ln(1 - \epsilon^{1/n^2})$ (`det_modulatingMatrix_expModulating_gt_iff`), boundedness of $\tau_{t_a} = \sup_{t \ge t_a} \|T_n(\mu(t))^{-1}\|$ (`inverseTransformSup`, `bddAbove_inverseTransformSup_of_det_ge`, `bddAbove_inverseTransformSup_expModulating`), Rayleigh–Lyapunov–Grönwall estimates (`lyapunov_deriv_bound`, `gronwall_inhomogeneous_exp`, `transformedError_sq_le`), repaired finite-time $\kappa$-fast convergence theorems (`kappaFastConvergence_transformed`, `uniformKappaFastConvergence_transformed`, `kappaFastConvergence_boundedDrift`, `kappaFastConvergence_from_activation`, `kappaFastConvergence_from_activation_expModulating`), and exact-fast ($\kappa = 0$) specializations (`exactFastConvergence_zero_init_matched`, `exactFastConvergence_from_activation`).
- **Section 4 (`CoupledTanks.lean`, `CoupledTanksConvergence.lean`)**: Physical Coupled Tanks model on its positive-level operating domain (`CoupledTanks`, `coupledTanksBenchmark`, `coupledTanksPhysicalDomain`, `coupledTanksPhi`, `IsCoupledTanksTrajectory`), second-order modulating function $\mu(t) = (1 - e^{-t})^2$ (`coupledTanksMu`), sharp $\det T_2(\mu(t)) > 0.01$ characterization and rational sufficient bound $t \ge 0.38014$ (`coupledTanks_det_gt_iff`, `coupledTanks_det_gt_of_ge_038014`), unknown-$\varphi$ observer (`IsCoupledTanksObserver`), concrete positive-definite Lyapunov certificate for $K = [30, 200]^T$ (`coupledTanksLyapunovP`, `coupledTanksLyapunovQ`, `coupledTanks_lyapunov_eq`, `coupledTanksVarpi_gt_17_div_100`), finite-time error bounds (`coupledTanks_finite_time_error_bound`, `coupledTanks_kappa_fast_convergent`, `coupledTanks_benchmark_finite_time_error_bound`), bridges to the general Section 3 definitions (`coupledTanksTransformedState_eq_transformedState`, `coupledTanksEstimate_eq_observerStateEstimate`, `coupledTanksVarpi_eq_lyapunovDecayRate`), and a joint physical-domain trajectory witness (`exists_coupledTanks_observer_witness`).
- **Statement discrepancies (`Errata.lean`, `## Formalization Notes`)**: Four mathematical statement discrepancies in `arXiv:2412.18471v1` (the $m \ge 3$ derivative-nonvanishing condition in Definition 2.2, the first column of $G_n$ in Lemma 3.1, the decay-rate denominator and squared-vs-unsquared $\kappa$ expression in Theorem 3.2, and the numerical activation threshold and $\dot{\xi}_2$ sign in Section 4) are documented in `## Formalization Notes` with formal counterexamples in `Errata.lean` and amended statements in the main modules.
- **Graphical plots boundary**: The simulation figure files referenced in Section 4.1 (`coupletank.png`, `Z1.png`, `Z2.png`) are illustrative schematics/plots (and are not included in the arXiv LaTeX archive); the analytical parameters and convergence claims of Section 4.1 ($z_0 = [4, 4]^T$, $\hat{\xi}_0 = [0, 4]^T$, $K = [30, 200]^T$, $\epsilon = 0.01$, and repaired activation time $t_a = 0.38014$) are formalized analytically in `CoupledTanksConvergence.lean`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2412_18471.lean` | Top-level umbrella re-exporting all modules for `arXiv:2412.18471v1` |
| `Papers/arxiv_2412_18471/Preliminaries.lean` | Section 2 canonical system, observability, fast-convergence & modulating-function definitions |
| `Papers/arxiv_2412_18471/Transformation.lean` | Section 3.1 recursive coefficients $\alpha_{j,i}$, matrix $T_n$, generator $G_n$, and conjugation identity |
| `Papers/arxiv_2412_18471/Observer.lean` | Section 3.1 $H_n$ formula, Section 3.2 observer dynamics, activation threshold, and Lyapunov–Grönwall tools |
| `Papers/arxiv_2412_18471/Convergence.lean` | Section 3.2 repaired $\kappa$-fast and exact-fast convergence theorems and `Fin 2` nonlinear witness |
| `Papers/arxiv_2412_18471/CoupledTanks.lean` | Section 4 Coupled Tanks physical model, $\det T_2 > 0.01$ threshold, and unknown-$\varphi$ observer ODE |
| `Papers/arxiv_2412_18471/CoupledTanksConvergence.lean` | Section 4 $K = [30, 200]^T$ Lyapunov certificate, finite-time error bounds, Section 3 bridges, and witness |
| `Papers/arxiv_2412_18471/Errata.lean` | Standing-assumption-compliant counterexamples for the four statement discrepancies in `## Formalization Notes` |
