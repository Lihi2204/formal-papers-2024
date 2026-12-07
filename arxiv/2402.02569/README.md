# On the Complexity of Finite-Sum Smooth Optimization under the Polyak–Łojasiewicz Condition (`arXiv:2402.02569v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of *On the Complexity of Finite-Sum Smooth
Optimization under the Polyak–Łojasiewicz Condition* (`arXiv:2402.02569v1`) by Yunyan Bai, Yuxing
Liu, and Luo Luo. All formalizable definitions, algorithms, lemmas, theorems, and corollaries of the
preprint (Sections 2–5 and Appendices A–D; Section 6 reports empirical numerical plots) are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2402_02569`.

## Source & Attribution

- **Title**: *On the Complexity of Finite-Sum Smooth Optimization under the Polyak–Łojasiewicz Condition*
- **Author(s)**: Yunyan Bai, Yuxing Liu, Luo Luo
- **Copyright**: Copyright © 2024 Yunyan Bai, Yuxing Liu, Luo Luo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.02569 (`arXiv:2402.02569v1`, submitted 2024-02-04); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

- **Axiomatic foundation**: Proved strictly under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms and zero open-conjecture
  hypotheses. Cited literature prerequisites — including the $33$-smoothness and
  $1/(19708 T)$-Polyak–Łojasiewicz property of the Yue–Fang–Lin zero-chain hard instance, Scaman
  path-Laplacian spectral gaps, and Chebyshev accelerated gossip contraction — are proved directly
  from first principles on `Mathlib` and `PaperLib` carriers.
- **Canonical carriers**: Statements use `EuclideanSpace ℝ (Fin d)` and `gradient`,
  `TauCeti.finiteSumObj` and `TauCeti.finiteSumGrad`, `TauCeti.HasLipschitzGrad`,
  `Optimization.IsLipschitzGrad`, `Optimization.IsAvgSmooth`, `TauCeti.IsPolyakLojasiewicz`,
  `Optimization.aggGrad`, `Optimization.meanVec`, `Optimization.consensusVec`,
  `Optimization.gossipAction`, `Optimization.secondEigenvalue`, `Optimization.IsGossipMatrix`,
  `SimpleGraph (Fin n)` with `SimpleGraph.pathGraph` and `SimpleGraph.edist`,
  `Matrix (Fin n) (Fin n) ℝ` with `Matrix.PosSemidef` and `Matrix.IsHermitian.eigenvalues₀`, and
  `PMF` / `MeasureTheory.Measure` for randomized algorithms.
- **Statement discrepancies**: Two localized boundary/exponent discrepancies in `arXiv:2402.02569v1`
  (the factor of $1/2$ inside the logarithm defining $t$ in Lemma 3.1(e) and Lemma 4.2, and the
  $L = \mu$ boundary in Corollaries 3.6 and 4.4 where $n$ oracle calls achieve exact global
  optimality in a single full-gradient step) are documented in [Formalization Notes](#formalization-notes) alongside
  both Lean 4 counterexamples and repaired theorems.

## Module & Theorem Correspondence

| Module | Paper Section / Results | Main Lean Declarations |
| :--- | :--- | :--- |
| `Defs.lean` | Section 2.1 (Assumptions 2.1–2.3, Definitions 2.4–2.5) | `IsSupportedPrefix`, `optVal`, `IsLowerBounded`, `IsSmooth`, `IsMeanSquaredSmooth`, `IsPL`, `conditionNumber`, `IsEpsSuboptimal`, `mu_le_of_isSmooth_of_isPL`, `apply_sub_inv_smul_grad_eq_optVal_of_eq` |
| `OracleModels.lean` | Section 2.1–2.2 & Appendix B.2 (Assumption 2.6, Definitions 2.7–2.10, Remark B.2) | `AgentMatrix`, `aggGrad`, `meanVec`, `onesMul`, `mixMul`, `secondEigenvalue`, `spectralGap`, `IsMixingMatrix`, `ifoOracle`, `IsIFOTrajectory`, `RandomizedIFORun`, `lfoOracle`, `DFOStep`, `DFOExecution`, `RealTimeDFO` |
| `Scaling.lean` | Section 3 & Appendix A/C.1 (Lemmas 3.2, 3.3, C.2, C.3, C.4) | `blockProj`, `blockEmbed`, `finite_sum_block_smooth_pl`, `scale_smooth_pl`, `norm_sub_onesMul_meanVec_le`, `meanSquaredSmooth_imp_smooth`, `smooth_step_decrease` |
| `HardInstance.lean` | Section 3 & Appendix B (Lemma B.1, Lemma 3.1(a)–(e)) | `psi`, `psiDeriv`, `lemma_psi`, `hardB`, `qHardPrev`, `qHard`, `gHard`, `optVal_gHard`, `gHard_zero_chain`, `isSmooth_gHard`, `isPL_gHard`, `gHard_zero_le`, `hardTParam`, `gHard_lower_bound_repaired`, `gHard_counterexample_t72` |
| `IFOLowerBound.lean` | Sections 3 & 4 (Theorems 3.4, 3.5; Corollaries 3.6, 4.4) | `thm_ifo_large_kappa`, `thm_ifo_large_n`, `completeGraphMixing`, `isMixingMatrix_completeGraph`, `ifo_counterexample_L_eq_mu`, `decentralized_lfo_counterexample_L_eq_mu`, `cor_ifo_repaired`, `cor_ifo_regime_split`, `cor_decentralized_lfo_repaired`, `cor_decentralized_lfo_regime_split` |
| `ScamanMixing.lean` | Section 4 & Appendix B.3 (Scaman path & $K_3$ mixing matrices) | `farSet`, `edist_pathGraph_eq`, `iotaGap`, `scamanM`, `k3MixingMatrix`, `exists_k3_mixingMatrix`, `pathLaplacian`, `exists_pathGraph_mixingMatrix` |
| `DecentralizedLowerBound.lean` | Section 4 & Appendix B.1–B.3 (Lemmas 4.1, 4.2; Theorem 4.3) | `q1Hard`, `q2Hard`, `rHard`, `hDec`, `decentralized_instance_props`, `decentralized_comm_time_lower_bound`, `decentralized_realTime_lower_bound`, `decentralized_comm_counterexample_t72`, `thm_decentralized_lower_bound` |
| `AccGossip.lean` | Section 5 & Appendices C.1, C.3, D (Algorithms 1–3, 5; Lemma C.1; Theorem 5.1; Remark C.7) | `gdIter`, `gdIter_sub_optVal_le`, `centralizedGdIter`, `accGossip`, `chebyshevFactor`, `accGossip_contraction`, `chebyshevRounds`, `chebyshevFactor_sq_le`, `dgdGtState`, `dgdGt_dfoExecution`, `dgdGt_convergence_and_complexity` |
| `DroneProb.lean` | Section 5 (Algorithm 4 `DRONE`, probability space & Lyapunov potentials) | `DroneSampleSpace`, `multinomialCount`, `dronePMF`, `droneMeasure`, `droneState`, `droneOut`, `droneDFOExecution`, `droneU`, `droneV`, `droneC`, `dronePhi` |
| `Drone.lean` | Section 5 & Appendix C.2 (Lemmas C.5, C.6; Theorem 5.2; Corollary 5.3) | `drone_func_decrease`, `drone_lyapunov_recursion`, `thm_drone_convergence`, `cor_drone_complexity`, `intended_domain_joint_witness` |

## Formalization Notes

This document records statement discrepancies encountered while formalizing Yunyan Bai, Yuxing Liu,
and Luo Luo, *On the Complexity of Finite-Sum Smooth Optimization under the Polyak–Łojasiewicz
Condition*, `arXiv:2402.02569v1` (`https://arxiv.org/abs/2402.02569`, submitted 2024-02-04),
together with the corresponding Lean 4 counterexamples and repaired statements in
`Papers/arxiv_2402_02569/`.

---

### 1. Block-Count Parameter $t$ in Lemma 3.1(e) and Lemma 4.2

- **Source location (`arXiv:2402.02569v1`)**:
  - `main.tex`, line 322, Lemma 3.1(e):
    states that for any $\delta < 0.01$, $t = 2\lfloor \log_{8/7} \frac{2}{3\delta}\rfloor$, and
    $\mathbf{x} \in \mathbb{R}^{Tt}$ with $\mathrm{supp}(\mathbf{x}) \subseteq \{1, \dots, Tt/2\}$,
    one has $g_{T,t}(\mathbf{x}) - g_{T,t}^* > 3 T \delta$ (also used in Theorem 3.4 at line 353 /
    864).
  - `main.tex`, lines 424–425 and 1046, Lemma 4.2: uses the same parameter
    $t = 2\lfloor \log_{8/7} \frac{2}{3\delta}\rfloor$ to conclude that any decentralized
    first-order oracle (DFO) algorithm requires at least $T t \sigma / 2$ communication rounds to
    obtain a $(3 \alpha T \delta / n)$-suboptimal solution (also written at lines 1130 and 1184 in
    the proof of Theorem 4.3).
- **Mathematical observation**:
  In the hard instance $g_{T,t}$ adapted from Yue, Fang, and Lin (COLT 2023), the reference vector
  entries satisfy $b_{kT + \tau} = (7/8)^k$, while each bump term satisfies
  $\psi_{b_m}(b_m) = \frac{31}{64} b_m^2 = \frac{31}{64} (49/64)^k$. Summing the quadratic terms
  over the second half of the blocks $k \in \{t/2, \dots, t - 1\}$ yields decay proportional to
  $((7/8)^2)^{t/2} = (7/8)^t$ rather than $(7/8)^{t/2}$. When
  $t_{\mathrm{lit}} = 2\lfloor \log_{8/7} \frac{2}{3\delta}\rfloor$, $(7/8)^{t_{\mathrm{lit}}}$ is
  of order $\delta^2 \ll \delta$ for $\delta < 0.01$. Specifically, taking
  $\delta = \frac{2}{3}(7/8)^{36} \approx 0.00547 < 0.01$ gives $t_{\mathrm{lit}} = 72$; setting
  $\mathbf{x}^*$ equal to $\mathbf{b}$ on the first $36 T = T t_{\mathrm{lit}} / 2$ coordinates and
  $0$ thereafter satisfies $\mathrm{supp}(\mathbf{x}^*) \subseteq \{1, \dots, 36 T\}$ while giving
  $$g_{T,72}(\mathbf{x}^*) - g_{T,72}^* = \frac{1}{2}\left(\frac{7}{8}\right)^{72} +
  \frac{31}{64} T \sum_{k=36}^{71} \left(\frac{49}{64}\right)^k < 3 T \left(\frac{7}{8}\right)^{72}
  < 2 T \left(\frac{7}{8}\right)^{36} = 3 T \delta.$$
  On the two-agent path graph ($n = 2$, $\mathcal{C} = \{0\}$, $\sigma = 1$, $T = 2$,
  $\alpha = \beta = 1$), alternating local gradient queries and neighbor communications reaches
  $\mathbf{x}^*$ in $71 < 72 = T t_{\mathrm{lit}} \sigma / 2$ communication rounds.
- **Lean 4 counterexamples**:
  - `Papers.arxiv_2402_02569.gHard_counterexample_t72` (`Papers/arxiv_2402_02569/HardInstance.lean`)
  - `Papers.arxiv_2402_02569.decentralized_comm_counterexample_t72`
    (`Papers/arxiv_2402_02569/DecentralizedLowerBound.lean`)
- **Repaired formulation**:
  Defining `hardTParam δ` as
  $$t = 2\left\lfloor \frac{1}{2} \log_{8/7} \frac{2}{3\delta}\right\rfloor =
  2\left\lfloor \log_{64/49} \frac{2}{3\delta}\right\rfloor$$
  restores $(49/64)^{t/2} \ge \frac{3}{2}\delta$ and $(49/64)^{t/2} < \frac{1}{31}$ for all
  $\delta \in (0, 0.01)$, yielding $g_{T,t}(\mathbf{x}) - g_{T,t}^* > 3 T \delta$ and preserving
  all $\Omega(\kappa \sqrt{n} \log(\Delta / \epsilon))$,
  $\Omega((\kappa / \sqrt{\gamma}) \log(\Delta / \epsilon))$, and
  $\Omega(\kappa (1 + \tau / \sqrt{\gamma}) \log(\Delta / \epsilon))$ complexity bounds up to the
  constant factor $1/2$:
  - `Papers.arxiv_2402_02569.gHard_lower_bound_repaired`
    (`Papers/arxiv_2402_02569/HardInstance.lean`)
  - `Papers.arxiv_2402_02569.decentralized_comm_time_lower_bound` and
    `decentralized_realTime_lower_bound` (`Papers/arxiv_2402_02569/DecentralizedLowerBound.lean`)
  - `Papers.arxiv_2402_02569.thm_ifo_large_kappa` (`Papers/arxiv_2402_02569/IFOLowerBound.lean`)
  - `Papers.arxiv_2402_02569.thm_decentralized_lower_bound`
    (`Papers/arxiv_2402_02569/DecentralizedLowerBound.lean`)

---

### 2. Condition-Number Regime $L = \mu$ in Corollaries 3.6 and 4.4

- **Source location (`arXiv:2402.02569v1`)**:
  - `main.tex`, lines 372–377, Corollary 3.6:
    combines Theorem 3.4 (which assumes $L \ge 37 a \sqrt{n} \mu$) and Theorem 3.5 (which assumes
    $L \ge \mu$ and gives $\Omega(n)$) to state an $\Omega(n + \kappa \sqrt{n} \log(1/\epsilon))$
    IFO lower bound for all $L \ge \mu$ and $\epsilon < 0.005 \Delta$.
  - `main.tex`, lines 443–448, Corollary 4.4: states the corresponding
    $\Omega(n + \kappa \sqrt{n} \log(1/\epsilon))$ LFO lower bound in the decentralized setting for
    all $L \ge \mu$, $\gamma \in (0, 1]$, and $\epsilon < 0.005 \Delta$.
- **Mathematical observation**:
  At the boundary $L = \mu > 0$ ($\kappa = 1$), any $L$-mean-squared smooth family
  $\{f_i\}_{i=1}^n$ has an $L$-smooth average $f = \frac{1}{n}\sum_{i=1}^n f_i$ (Lemma C.3). When
  $f$ is both $L$-smooth and $L$-PL, the smoothness upper bound at
  $\mathbf{x}^+ = \mathbf{x}^0 - L^{-1} \nabla f(\mathbf{x}^0)$ and the PL inequality at
  $\mathbf{x}^0$ satisfy
  $$f(\mathbf{x}^+) - f^* \le f(\mathbf{x}^0) - f^* - \frac{1}{2 L}\|\nabla f(\mathbf{x}^0)\|^2 \le
  0,$$
  so $f(\mathbf{x}^+) = f^*$ (`apply_sub_inv_smul_grad_eq_optVal_of_eq`). Evaluating the $n$
  component gradients once at $\mathbf{x}^0 = \mathbf{0}$ and taking this single exact-gradient
  step uses only $n$ IFO (respectively $n$ LFO queries plus $n - 1$ communication rounds across
  any mixing network $(G, \mathbf{W})$ satisfying Assumption 2.6, since $\gamma > 0$ implies $G$
  is connected) — independent of $\epsilon$ — and attains exact global optimality
  $f(\mathbf{x}^{\mathrm{out}}) - f^* = 0 \le \epsilon$ simultaneously for every $\epsilon > 0$,
  precluding any $\log(1/\epsilon)$ growth when $L = \mu$.
- **Lean 4 counterexamples**:
  - `Papers.arxiv_2402_02569.ifo_counterexample_L_eq_mu` and `ifo_disproof_unrepaired_cor`
    (`Papers/arxiv_2402_02569/IFOLowerBound.lean`)
  - `Papers.arxiv_2402_02569.decentralized_lfo_counterexample_L_eq_mu` and
    `decentralized_lfo_disproof_unrepaired_cor` (`Papers/arxiv_2402_02569/IFOLowerBound.lean`,
    quantified over all $(G, \mathbf{W})$ satisfying Assumption 2.6 with non-vacuity witness)
- **Repaired formulation**:
  Corollaries 3.6 and 4.4 are formalized both in the large-condition-number regime
  $L \ge 37 a \sqrt{n} \mu$, where the full $\Omega(n + \kappa \sqrt{n} \log(\Delta / \epsilon))$
  lower bound holds, and across the entire range $L \ge \mu$ as a two-regime bound giving
  $\Omega(n + \kappa \sqrt{n} \log(\Delta / \epsilon))$ when $L \ge 37 a \sqrt{n} \mu$ and
  $\Omega(n)$ when $\mu \le L < 37 a \sqrt{n} \mu$:
  - `Papers.arxiv_2402_02569.cor_ifo_repaired` and `cor_ifo_regime_split`
    (`Papers/arxiv_2402_02569/IFOLowerBound.lean`)
  - `Papers.arxiv_2402_02569.cor_decentralized_lfo_repaired` and
    `cor_decentralized_lfo_regime_split` (`Papers/arxiv_2402_02569/IFOLowerBound.lean`)

---

### 3. Minor Typographical Conventions Noted in Formalization

These localized display conventions did not require altering any mathematical proof and are
recorded for completeness:

- **Infimum domain in Lemma 3.2** (`main.tex`, line 333): writes $\inf_{\mathbf{y} \in \mathbb{R}}
  f(\mathbf{y})$ and $\inf_{\mathbf{y} \in \mathbb{R}} g(\mathbf{y})$ for $f : \mathbb{R}^{mn} \to
  \mathbb{R}$ and $g : \mathbb{R}^m \to \mathbb{R}$; formalized over their domains $\mathbb{R}^{mn}$
  and $\mathbb{R}^m$ via `optVal`.
- **Row-average notation in Lemma C.2** (`main.tex`, line 1247): writes
  $\mathbf{X} = \frac{1}{n}\mathbf{1}^\top \mathbf{X}$ where
  $\bar{\mathbf{x}} = \frac{1}{n}\mathbf{1}^\top \mathbf{X}$ is intended (`meanVec X`).
- **Squared Lipschitz factor in proof of Lemma C.3** (`main.tex`, line 1259): writes $L
  \|\mathbf{x} - \mathbf{y}\|^2$ at an intermediate line before taking square roots to conclude
  $L \|\mathbf{x} - \mathbf{y}\|$; formalized with $L^2 \|\mathbf{x} - \mathbf{y}\|^2$.
- **Loop index in Algorithm 2 (`FastMix`)** (`main.tex`, lines 469–472): writes `for k = 0, 1, ...,
  K do` while returning `Output: Y^K` and counting $K$ communication rounds per invocation (line
  600); formalized as the $K$-step Chebyshev recurrence returning $\mathbf{Y}^K$.
