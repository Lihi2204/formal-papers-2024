# Towards Faster Decentralized Stochastic Optimization with Communication Compression (`arXiv:2405.20114v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory of *Towards Faster Decentralized Stochastic Optimization with Communication Compression* by Rustem Islamov, Yuan Gao, and Sebastian U. Stich (`arXiv:2405.20114v2`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2405_20114`.

## Formalization Notes

- **Paper**: Rustem Islamov, Yuan Gao, Sebastian U. Stich, *"Towards Faster Decentralized Stochastic Optimization with Communication Compression"*, `arXiv:2405.20114v2` (https://arxiv.org/abs/2405.20114).
- **Compiled TeX source**: `arXiv_new.tex` and `macros.tex` (because `macros.tex` lines 87 and 91 share the `lemma` counter between lemmas and remarks, the Section 3 Lyapunov descent lemma compiles as Lemma 1, the three Section 3 remarks compile as Remarks 2–4, the Appendix B auxiliary lemmas compile as Lemmas 5–16, the Appendix C auxiliary and Lyapunov descent lemmas compile as Lemmas 17–20, and `arXiv_new.tex` line 1587 compiles as Remark 21).

Below we record seven statement and proof-step discrepancies in `arXiv:2405.20114v2`, together with their formal counterexamples on non-degenerate two-client carriers (verified under all standing and local assumptions in `Papers/arxiv_2405_20114/ErrataCounterexamples.lean`) and the corresponding adjusted formulations formalized in `Papers/arxiv_2405_20114/`.

---

### 1. Assumption 5 (`arXiv_new.tex` lines 394–398 and 1447): Missing Square on `‖x - y‖`

- **Compiled statement**: Assumption 5 (Eq. (12), line 396) writes
  $$\mathbb{E}_{\xi}\!\left[\|\nabla f_i(x, \xi) - \nabla f_i(y, \xi)\|^2\right] \le \ell^2 \|x - y\|$$
  without the exponent $2$ on $\|x - y\|$, whereas the proof of Lemma 17 (line 1447) invokes Assumption 5 as $\ell^2 \mathbb{E}[\|X^{t+1} - X^t\|_F^2]$.
- **Counterexample (`Papers.arxiv_2405_20114.erratum1_assumption5_missing_square`)**: On $d = 1$, $n = 2$ with mixing matrix $W = \frac{1}{2}\mathbf{1}\mathbf{1}^\top$ ($\rho = 1$) and deterministic quadratics $f_i(x) = \frac{1}{2}\|x\|^2$ ($\sigma = 0$, $L = \ell = 1$), for every $\ell > 0$ the points $x = (\ell^2 + 1) e_0$ and $y = 0$ satisfy $\|\nabla f_0(x) - \nabla f_0(y)\|^2 = (\ell^2 + 1)^2 > \ell^2 (\ell^2 + 1) = \ell^2 \|x - y\|$; conversely, at $\|x - y\| = \frac{1}{2} < 1$, $\ell^2 \|x - y\| > \ell^2 \|x - y\|^2$.
- **Formalization**: `IsMeanSquaredSmooth` and `IsAdaptedMeanSquaredSmooth` (`Oracles.lean`) use the standard squared-norm bound $\ell^2 \|x - y\|^2$.

---

### 2. Lemma 17 (`arXiv_new.tex` lines 1421–1455): Missing Factor `2` on `ℓ^2 E[‖X^{t+1} - X^t‖_F^2]`

- **Compiled statement**: Lemma 17 states
  $$\hat{G}^{t+1} \le (1 - \lambda)\hat{G}^t + 2 \lambda^2 \sigma^2 n + \ell^2 \mathbb{E}\!\left[\|X^{t+1} - X^t\|_F^2\right],$$
  dropping at line 1451 the factor of $2$ established in line 1439 on $\mathbb{E}[\|(\widetilde{\nabla} F(X^{t+1}, \Xi^{t+1}) - \nabla F(X^{t+1}) + \nabla F(X^t) - \widetilde{\nabla} F(X^t, \Xi^{t+1}))\mathbf{1}\|^2]$.
- **Counterexample (`Papers.arxiv_2405_20114.erratum2_lemma17_hatG_counterexample`)**: On $d = 1$, $n = 2$, $W = \frac{1}{2}\mathbf{1}\mathbf{1}^\top$ ($\rho = 1$), $\alpha = 1$, $\Omega = \mathrm{Bool} \times \mathrm{Bool}$ (independent uniform coins across the two clients), $f_i = 0$, $\sigma = 10$, $\ell = 1$, $\gamma = \frac{1}{2}$, $\eta = 10$, $\lambda = \frac{1}{10}$ with clamped Rademacher oracles $g_i(\omega, x) = \pm (9 - \mathrm{clamp}_{[-1,1]}(x_0)) e_0$ and initial state $X^0 = H^0 = 0$, $V^0 = G^0 = M^0 = \frac{1}{10} e_0 \mathbf{1}^\top$, all hypotheses of Lemma 17 hold, while $\hat{G}^1 = \frac{18131}{2500} > \frac{1509}{250} = (1 - \lambda)\hat{G}^0 + 2 \lambda^2 \sigma^2 n + \ell^2 \mathbb{E}[\|X^1 - X^0\|_F^2]$.
- **Formalization**: `descent_hatG_motefVR_sharp` ($\frac{3}{2}\lambda^2 n \sigma^2 + (1 - \lambda)\hat{G}^t + 3 \ell^2 \mathbb{E}[\|X^{t+1} - X^t\|_F^2]$) and `descent_hatG_motefVR` ($2 \lambda^2 n \sigma^2 + (1 - \lambda)\hat{G}^t + 2 \ell^2 \mathbb{E}[\|X^{t+1} - X^t\|_F^2]$) in `MotefVRLyapunov.lean` restore the missing factor of $2$ and still imply Lemma 20 verbatim under the paper's exact Appendix C constants.

---

### 3. Lemma 18 (`arXiv_new.tex` lines 1456–1465): Missing Factor `2` on `ℓ^2 E[‖X^{t+1} - X^t‖_F^2]`

- **Compiled statement**: Lemma 18 states
  $$\widetilde{G}^{t+1} \le (1 - \lambda)\widetilde{G}^t + 2 \lambda^2 \sigma^2 n + \ell^2 \mathbb{E}\!\left[\|X^{t+1} - X^t\|_F^2\right],$$
  omitting the same factor of $2$ on $\ell^2 \mathbb{E}[\|X^{t+1} - X^t\|_F^2]$ across columns.
- **Counterexample (`Papers.arxiv_2405_20114.erratum3_lemma18_tildeG_counterexample`)**: On the same two-client $d = 1$, $n = 2$ instance as Item 2, $\widetilde{G}^1 = \frac{36181}{5000} > \frac{3009}{500} = (1 - \lambda)\widetilde{G}^0 + 2 \lambda^2 \sigma^2 n + \ell^2 \mathbb{E}[\|X^1 - X^0\|_F^2]$.
- **Formalization**: `descent_tildeG_motefVR_sharp` and `descent_tildeG_motefVR` (`MotefVRLyapunov.lean`) establish the sharp factor $2 \ell^2 \mathbb{E}[\|X^{t+1} - X^t\|_F^2]$, preserving Lemma 20 verbatim.

---

### 4. Lemma 19 (`arXiv_new.tex` lines 1468–1492): Non-Centered Difference Treated as Conditionally Mean-Zero

- **Compiled statement**: Lemma 19 states
  $$\mathbb{E}\!\left[\|M^{t+1} - M^t\|_F^2\right] \le 2 n \lambda^2 \sigma^2 + \lambda^2 \widetilde{G}^t + 2 \ell^2 \mathbb{E}\!\left[\|X^{t+1} - X^t\|_F^2\right].$$
  Line 1484 drops the inner product between $\lambda(\nabla F(X^t) - M^t)$ and $\widetilde{\nabla} F(X^{t+1}, \Xi^{t+1}) - \widetilde{\nabla} F(X^t, \Xi^{t+1})$, whose conditional expectation is $\nabla F(X^{t+1}) - \nabla F(X^t) \ne 0$.
- **Counterexample (`Papers.arxiv_2405_20114.erratum4_lemma19_mom_bound_counterexample`)**: On deterministic $d = 1$, $n = 2$, $W = \frac{1}{2}\mathbf{1}\mathbf{1}^\top$ ($\rho = 1$), $f_i(x) = \frac{1}{2}\|x\|^2$ ($\sigma = 0$, $\ell = 1$), $\gamma = \frac{1}{2}$, $\eta = \frac{1}{10}$, $\lambda = \frac{1}{2}$ with $X^0 = H^0 = 0$ and $V^0 = G^0 = M^0 = -10 e_0 \mathbf{1}^\top$, we have $X^1 = e_0 \mathbf{1}^\top$, $M^1 = -4 e_0 \mathbf{1}^\top$, and $\|M^1 - M^0\|_F^2 = 72 > 54 = 2 n \lambda^2 \sigma^2 + \lambda^2 \widetilde{G}^0 + 2 \ell^2 \|X^1 - X^0\|_F^2$.
- **Formalization**: Centering the stochastic increment into deterministic and conditional mean-zero orthogonal parts yields `integral_norm_motefVR_M_sub_sq_le` (`MotefVRLyapunov.lean`): $\mathbb{E}[\|M^{t+1} - M^t\|_F^2] \le 2 n \lambda^2 \sigma^2 + 2 \lambda^2 \widetilde{G}^t + 4 \ell^2 \mathbb{E}[\|X^{t+1} - X^t\|_F^2]$, which still implies Lemma 20 verbatim via `descent_Omega4_motefVR`.

---

### 5. Appendix B.2 PŁ Linear System (`arXiv_new.tex` lines 1283–1306): Row 6 of `((1 - μ η) I - A^T) b ≥ q` Under the Relaxed Matrix `A`

- **Compiled statement**: Appendix B.2 (lines 1283–1306) asserts that for the matrix $A$ defined in Appendix B.1 (`arXiv_new.tex` lines 1005–1064), the printed constants $c_\lambda = \frac{1}{200000}$, $c_\gamma = \frac{1}{200000}$, $c_\eta = \frac{1}{100000000}$ and $b = (\frac{1}{250}, \frac{13}{200000}, \frac{1}{20}, \frac{1}{400000}, 2, \frac{1}{200000})^\top$ satisfy $((1 - \mu \eta) I - A^\top) b \ge q$.
- **Counterexample (`Papers.arxiv_2405_20114.erratum5_pl_linear_system_row6_counterexample`)**: At valid parameters $d = 1$, $n = 2$, $\alpha = \rho = \tau = \mu = L = 1$ (and for every $C \ge 0$ in the matrix $A$ of Appendix B.1), the sixth coordinate of $((1 - \mu \eta) I - A^\top) b$ is strictly negative ($< 0 = q_6$) because $A_{5,6} = \frac{6 \eta^2}{\gamma \rho}$ relaxed $(1 - \gamma \rho)^2$ to $(1 - \gamma \rho)$ before applying Young's inequality.
- **Formalization**: Retaining the unrelaxed consensus contraction factor $(1 - \gamma \rho)^2$ from Lemma 5 in `descent_Omega3_sharp` and `descent_Omega4_orthogonal_sharp` (`MotefPL.lean`) proves the paper's subsequent Appendix B.2 Lyapunov contraction display (lines 1309–1314) **verbatim** under the exact printed constants of lines 1301–1305 (`descent_motefPLStdLyapunov`).

---

### 6. Appendices B & C (`arXiv_new.tex` lines 1190, 1197, 2055, 2062) and Theorems 1–3 (`lines 352–360, 374–382, 434–440`): Initial Tracking Heterogeneity `Ω_4^0`

- **Compiled statement**: Under $V^0 = G^0 = M^0 = \widetilde{\nabla} F(x^0 \mathbf{1}^\top)$ and $H^0 = X^0 = x^0 \mathbf{1}^\top$, lines 1190 and 2055 state $\Omega_4^0 = 0$, lines 1197 and 2062 deduce $\Phi^0 \le 3 F^0$ and $\Psi^0 \le 3 F^0$, and Theorems 1, 2, and 3 state iteration bounds proportional solely to $F^0 = f(x^0) - f^\star$ without assuming homogeneous gradients at $x^0$. In fact, $\Omega_4^0 = \mathbb{E}[\|V^0 - \bar{v}^0 \mathbf{1}^\top\|_F^2]$ equals $\|\nabla F(x^0 \mathbf{1}^\top) - \nabla f(x^0)\mathbf{1}^\top\|_F^2$ already in the noiseless regime $\sigma = 0$.
- **Counterexample (`Papers.arxiv_2405_20114.erratum6_initial_heterogeneity_counterexample`)**: On $d = 1$, $n = 2$, $W = \frac{1}{2}\mathbf{1}\mathbf{1}^\top$ ($\rho = 1$), $\alpha = 1$, $\sigma = 0$ with $1$-smooth, $\frac{3}{4}$-strongly-convex global objective from $f_0(x) = \frac{1}{4}(x + 2)^2$ and $f_1(x) = \frac{1}{2}(x - 1)^2$ ($x^\star = 0$, $f^\star = \frac{3}{4}$), initializing at $x^0 = 0$ via `batchInitState` gives $F^0 = 0$ while $\Omega_4^0 = 2 > 0$, $\Phi^0 > 3 F^0 = 0$, $\Psi^0 > 3 F^0 = 0$, and for every $\gamma, \eta, \lambda > 0$ both `MoTEF` and `MoTEF-VR` move away from $x^0 = 0$ at $t = 1$ with heterogeneously weighted local Hessians, producing $F^2 > 0$ and $\frac{1}{3}\sum_{t=0}^2 \|\nabla f(\bar{x}^t)\|^2 > 0$ despite $O(\cdots) F^0 = 0$.
- **Formalization**: `Omega4_err_batchInitState_le` (`Oracles.lean`) proves the sharp bound $\Omega_4^0 \le \|\nabla F(x_0 \mathbf{1}^\top) - \nabla f(x_0)\mathbf{1}^\top\|_F^2 + \frac{n \sigma^2}{B_{\mathrm{init}}}$, and Theorems 1, 2, and 3 (`motef_nonconvex_convergence_batchInit`, `motef_pl_convergence_batchInit`, `motefVR_nonconvex_convergence_batchInit`) replace $F^0$ by $\Delta_0 = (f(x_0) - f^\star) + \frac{c_6}{\rho n L}\|\nabla F(x_0 \mathbf{1}^\top) - \nabla f(x_0)\mathbf{1}^\top\|_F^2$ (with $b_6$ in PŁ and $d_6, \ell$ in `MoTEF-VR`), which reduces to $F^0$ whenever local gradients agree at $x_0$ (`motefInitDelta0_eq_sub_of_grad_eq`, `motefPLInitDelta0_eq_sub_of_grad_eq`, `motefVRInitDelta0_eq_sub_of_grad_eq`), alongside Remarks 2, 3, and 4 parameterized directly by $\Phi^0$ and $\Psi^0$.

---

### 7. Initial Mini-Batch Size `B_init` in Theorems 1–3 (`arXiv_new.tex` lines 352, 374, 434, 2060–2062)

- **Compiled statement**: Theorems 1 and 2 (lines 352 and 374) print the inverted fraction $B_{\mathrm{init}} \ge \lceil \frac{L F^0}{\sigma^2} \rceil$ (whereas Appendix B.1 line 1195 writes $\lceil \frac{\sigma^2}{L F^0} \rceil$), and Theorem 3 / Appendix C (lines 434 and 2060–2062) write $B_{\mathrm{init}} \ge \lceil \frac{\sigma^2}{L F^0 \alpha \rho^3} \rceil$ to deduce $\Psi^0 \le 3 F^0$, omitting the factor $\tau$ in the denominator of $\Psi^0$'s $\hat{G}^0$ weight $\frac{d_1}{\alpha \rho^3 n \tau \ell}$ (line 2058) as well as $\rho$ in the $\Omega_4^0$ weight.
- **Counterexample (`Papers.arxiv_2405_20114.erratum7_batch_init_counterexamples`)**: On homogeneous $d = 1$, $n = 2$, $W = \frac{1}{2}\mathbf{1}\mathbf{1}^\top$ ($\rho = 1$), $f_i(x) = \frac{1}{2}\|x\|^2$ ($L = \ell = \mu = 1$, $f^\star = 0$) at $x_0 = e_0$ ($F^0 = \frac{1}{2}$): (a) with $\sigma = 100$ and independent uniform coins on $\mathrm{Bool} \times \mathrm{Bool}$, $B_{\mathrm{init}} = 1 \ge \lceil \frac{L F^0}{\sigma^2} \rceil = 1$ gives $\Phi^0 > \frac{3}{2} = 3 F^0$; (b) with $\sigma = \alpha = \rho = 1$ and four independent uniform coins on $(\mathrm{Fin}\;2 \times \mathrm{Fin}\;2) \to \mathrm{Bool}$, $B_{\mathrm{init}} = 2 = \lceil \frac{\sigma^2}{L F^0 \alpha \rho^3} \rceil$ gives $\Psi^0 > \frac{3}{2} = 3 F^0$ at $\tau = \frac{1}{2000} \in (0, 1]$.
- **Formalization**: `motefStdLyapunov_batchInitState_one_le` (`MotefRates.lean`), `motefPLStdLyapunov_batchInitState_le` (`MotefPL.lean`), and `motefVRStdLyapunov_batchInitState_le_three_mul` (`MotefVRRates.lean`) establish $\Phi^0 \le 3 \Delta_0$ under $\sigma^2 \le B_{\mathrm{init}} \rho L \Delta_0$ and $\Psi^0 \le 3 \Delta_0$ under $\sigma^2 \le B_{\mathrm{init}} \alpha \rho^3 \tau \ell \Delta_0$ (with `motefVROptTau` chosen prior to and independently of $B_{\mathrm{init}}$ and $T$).

## Source & Attribution

- **Title**: *Towards Faster Decentralized Stochastic Optimization with Communication Compression*
- **Author(s)**: Rustem Islamov, Yuan Gao, Sebastian U. Stich
- **Copyright**: Copyright © 2024 Rustem Islamov, Yuan Gao, Sebastian U. Stich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.20114 (`arXiv:2405.20114v2`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized content**: Every mathematical definition, assumption, algorithm (`MoTEF` and `MoTEF-VR`), intermediate lemma (Lemmas 1 and 5–20), main convergence theorem (Theorems 1, 2, and 3), single-batch and variance-scaling remarks (Remarks 2, 3, 4, and 21), consensus-error and local-model rate analysis (Appendices B.1.1 and B.1.2), Polyak–Łojasiewicz contraction analysis (Appendix B.2), variance-reduced Lyapunov analysis (Appendix C), and the Section 4.1 synthetic heterogeneous least-squares family.
- **Statement discrepancies & repairs**: Seven statement and proof-step discrepancies in `arXiv:2405.20114v2` (missing exponent $2$ in Assumption 5, correlated-noise splits in Lemmas 17–19, row 6 of the relaxed matrix inequality in Appendix B.2, initial tracking heterogeneity $\Omega_4^0$ in Appendices B–C and Theorems 1–3, and initial mini-batch formulas $B_{\mathrm{init}}$) are documented in `## Formalization Notes`, accompanied by compiling two-client counterexamples in `ErrataCounterexamples.lean` and adjusted formulations across `Oracles.lean`, `MotefVRLyapunov.lean`, `MotefRates.lean`, `MotefPL.lean`, and `MotefVRRates.lean`.
- **Non-theorem experimental sections**: Empirical training curves and hyperparameter grid searches on LibSVM datasets (`a9a`, `w8a`, `a7a`, `ijcnn1`, `mushrooms`) in Section 4.2 and Appendix D are numerical benchmark evaluations rather than mathematical propositions.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2405_20114.lean` | Umbrella export of all modules for `arXiv:2405.20114v2`. |
| `Papers/arxiv_2405_20114/Defs.lean` | Stacked client matrices `Matrix (Fin d) (Fin n) ℝ`, column operations, global objective/gradient, `IsLocalSmooth`, `TauCeti.IsPolyakLojasiewicz` bridges, and `IsMixingMatrix` (Assumption 1 & Lemma 5). |
| `Papers/arxiv_2405_20114/Compressors.lean` | Column-wise `compressMatrix`, `IsSingleContractiveCompressor`, `IsAdaptedContractiveCompressor` (Definition 1), deterministic `topOneCompressor`, and randomized `randOneCompressor` with $\alpha = 1/d$. |
| `Papers/arxiv_2405_20114/Algorithms.lean` | `MotefState`, `motefStep`/`motefIter` (Algorithm 1), `motefVRStep`/`motefVRIter` (Algorithm 2), tracking average invariants (Lemma 6), history-adaptedness predicates, `StateMemLp`, and error functionals $F^t, \hat{G}^t, \widetilde{G}^t, \Omega_1^t\text{–}\Omega_5^t$. |
| `Papers/arxiv_2405_20114/Oracles.lean` | `IsStochasticGradOracle`, `IsAdaptedStochasticGradOracle` (Assumption 3), `IsMeanSquaredSmooth`, `IsAdaptedMeanSquaredSmooth` (amended Assumption 5), $L^2(\mu)$ trajectory preservation, and `batchInitState` initial bounds. |
| `Papers/arxiv_2405_20114/TrackingDescent.lean` | Shared one-step descent and iterate-difference bounds for $F^t$, $\Omega_1^t\text{–}\Omega_4^t$, $X^{t+1} - X^t$, and $V^{t+1} - V^t$ (Lemmas 7, 10, 11, 12, 13, 14, and 16). |
| `Papers/arxiv_2405_20114/MotefLyapunov.lean` | `MoTEF` momentum bounds (Lemmas 8, 9, and 15), Lyapunov functional $\Phi^t$ (`motefStdLyapunov`), consensus-retaining descent, and Lemma 1 (`descent_motefStdLyapunov`). |
| `Papers/arxiv_2405_20114/MotefVRLyapunov.lean` | Repaired `MoTEF-VR` momentum bounds (Lemmas 17, 18, and 19), Lyapunov functional $\Psi^t$ (`motefVRStdLyapunov`), and verbatim Lemma 20 & Remark 21 (`descent_motefVRStdLyapunov`, `descent_motefVRStdLyapunov_nSq`). |
| `Papers/arxiv_2405_20114/MotefRates.lean` | Telescoped Cesàro stationarity, Remark 2 (`motef_nonconvex_convergence_general`), amended Theorem 1 (`motef_nonconvex_convergence_batchInit`), consensus rate (`motef_consensus_convergence`), and local-model rate (`motef_local_models_convergence`). |
| `Papers/arxiv_2405_20114/MotefPL.lean` | Sharpened $(1 - \gamma\rho)^2$ consensus/tracking contraction, verbatim Appendix B.2 PŁ contraction (`descent_motefPLStdLyapunov`), Remark 3 (`motef_pl_convergence_general`), and amended Theorem 2 (`motef_pl_convergence_batchInit`). |
| `Papers/arxiv_2405_20114/MotefVRRates.lean` | Telescoped `MoTEF-VR` Cesàro bound, explicit optimal $\tau$ (`motefVROptTau`), Remark 4 (`motefVR_nonconvex_convergence_general`), and amended Theorem 3 (`motefVR_nonconvex_convergence_batchInit`). |
| `Papers/arxiv_2405_20114/Witnesses.lean` | Section 4.1 synthetic heterogeneous least-squares instance ($d = 2, n = 2, \alpha = \frac{1}{2}, \rho = \frac{1}{2}, \sigma = 1$) on `MeasureTheory.Measure.infinitePi` jointly instantiating Theorems 1–3 and Remarks 2–4. |
| `Papers/arxiv_2405_20114/ErrataCounterexamples.lean` | Genuine-carrier two-client counterexamples under all standing and local assumptions for all seven items in `## Formalization Notes`. |

## Key Theorem Correspondence

| Paper Result (`arXiv:2405.20114v2`) | Lean Declaration(s) (`Papers.arxiv_2405_20114`) |
|:--- |:--- |
| Lemma 1 (Lyapunov descent for `MoTEF`) | `descent_motefStdLyapunov`, `descent_motefStdLyapunov_consensus` |
| Theorem 1 & Remark 2 (Non-convex `MoTEF`) | `motef_nonconvex_convergence_batchInit`, `motef_nonconvex_convergence_general` |
| Appendices B.1.1 & B.1.2 (Consensus & Local Models) | `motef_consensus_convergence`, `motef_local_models_grad_le`, `motef_local_models_convergence` |
| Theorem 2, Remark 3 & Appendix B.2 PŁ Contraction | `descent_motefPLStdLyapunov`, `motef_pl_convergence_batchInit`, `motef_pl_convergence_general` |
| Lemma 20 & Remark 21 (Lyapunov descent for `MoTEF-VR`) | `descent_motefVRStdLyapunov`, `descent_motefVRStdLyapunov_nSq` |
| Theorem 3 & Remark 4 (Non-convex `MoTEF-VR`) | `motefVR_nonconvex_convergence_batchInit`, `motefVR_nonconvex_convergence_general` |
| Lemmas 5–19 (Auxiliary & momentum bounds) | `IsMixingMatrix.affComb`, `avgCol_motefIter_V`, `avgCol_motefVRIter_V`, `descent_Ft`, `descent_hatG_motef`, `descent_tildeG_motef`, `descent_Omega1`–`descent_Omega4_orthogonal`, `integral_norm_nextX_sub_sq_le`, `integral_norm_motef_M_sub_sq_le`, `integral_norm_tracking_V_sub_sq_le`, `descent_hatG_motefVR`, `descent_tildeG_motefVR`, `integral_norm_motefVR_M_sub_sq_le` |
