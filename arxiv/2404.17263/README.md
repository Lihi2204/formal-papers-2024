# Formalization of *Multiple-Target Detection in Cell-Free Massive MIMO-Assisted ISAC* (`arXiv:2404.17263v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Multiple-Target Detection in Cell-Free Massive MIMO-Assisted ISAC*
- **Author(s)**: Mohamed Elfiatoure, Mohammadali Mohammadi, Hien Quoc Ngo, Hyundong Shin, Michail Matthaiou
- **Copyright**: Copyright © 2024 Mohamed Elfiatoure, Mohammadali Mohammadi, Hien Quoc Ngo, Hyundong Shin, Michail Matthaiou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.17263 (`arXiv:2404.17263v2`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All mathematical definitions, derivations, intermediate lemmas, propositions, algorithms, and asymptotic/optimization theorems in Sections II–IV and Appendices A–B of `Final.tex` (`arXiv:2404.17263v2`) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

- **Empirical simulation section**: Section V (*Numerical Examples*, Figures 2–7 and Table 2) consists of empirical simulation figures and solver timing benchmarks rather than mathematical theorems, and is outside the formalization scope.
- **Source discrepancies & repairs**: Six statement or proof-step discrepancies identified during formalization (in Appendix A, Eq. `(19)`, Eq. `(28)`, Algorithm 2, Eq. `(55)`, and the joint convexity statement for `(P5)`) are documented with verified counterexamples and proved sharp repairs in [Formalization Notes](#formalization-notes).
- **Minor notation notes in `(P2)`/`(P3)`**: In `JointOptimizationDefs.lean`, Eqs. `(41a)` and `(53a)` omit grouping parentheses around `a_m - a_m^{(n)}(2 a_m - a_m^{(n)})` inside the sum over `m`, and replacing `a_m` with `a_m^2` in `(41e)`/`(53e)` relaxes `(39d)` to `(1 - a_m^2)/N` on `(0, 1)` while coinciding at binary points `a_m ∈ {0, 1}`. In `JointOptimizationConvexity.lean`, the scalar variable count `A_v = M + 2MK + 1` is proved under the paper's explicit assumption `K = L`.

## Module Map (`Papers.arxiv_2404_17263`)

Root umbrella: [Papers/arxiv_2404_17263.lean](Papers/arxiv_2404_17263/).

| Module | Mathematical Content | Source Coverage |
| :--- | :--- | :--- |
| [SystemDefs.lean](Papers/arxiv_2404_17263/SystemDefs.lean) | ULA steering vector, LoS channel, MMSE gain, strong/weak UE partition, PZF indicators, closed-form SINR/SE/MASR, power feasibility, non-vacuity witness | Section II, Section IV |
| [UplinkTraining.lean](Papers/arxiv_2404_17263/UplinkTraining.lean) | `UplinkPilotSpace`, `uplinkPilotMeasure`, orthonormal pilot matrix construction, despreading cancellation, scalar LMMSE optimality | Section II-A |
| [UplinkGaussianLaws.lean](Papers/arxiv_2404_17263/UplinkGaussianLaws.lean) | Proper complex Gaussian laws and mutual independence of `gHat`, `gTilde`, and stacked whitened strong-UE estimate matrices | Section II-A |
| [ZeroForcingLemma.lean](Papers/arxiv_2404_17263/ZeroForcingLemma.lean) | Strong-UE Gram invertibility, `zfPrecoder`/`mrPrecoder`, biorthogonality (`Eq. (10)`), Lemma 1 (`Eq. (62)`), Appendix A counterexample | Section II-C, Appendix A |
| [SpectralEfficiency.lean](Papers/arxiv_2404_17263/SpectralEfficiency.lean) | Downlink signal space, UatF decomposition (`DS_k`, `BU_k`, `IUI_{kk'}`, `IR_k`), Appendix B expectations, Proposition 1, Remark 1, Eq. `(19)` counterexample | Section II-B/C, Appendix B |
| [PerAPPowerConstraints.lean](Papers/arxiv_2404_17263/PerAPPowerConstraints.lean) | Second-moment independence helpers, `𝔼[‖x_{c,m}‖²]`, `𝔼[‖x_{r,m}‖²]`, exact equivalence of Eq. `(11)` and Eqs. `(38)`–`(39d)` | Section II-C, Section IV |
| [SpatialBeampattern.lean](Papers/arxiv_2404_17263/SpatialBeampattern.lean) | Spatial beampattern definitions, orthogonal split `P^{ave} = P^{ave}_{Com} + P^{ave}_{Sen}` (`Eq. (20)`), zero-mean `zfPrecoder`, Eq. `(24)` & angle independence | Section II-D |
| [SensingMASR.lean](Papers/arxiv_2404_17263/SensingMASR.lean) | Closed-form sensing patterns (`Eqs. (26)–(27)`), `masrOperational_eq_masrClosed` (`Eq. (28)`), literal Eq. `(28)` conjugation counterexample | Section II-D |
| [AsymptoticAPScaling.lean](Papers/arxiv_2404_17263/AsymptoticAPScaling.lean) | Equal power control (`Eq. (29)`), Chebyshev WLLN, Case I (`M_c, M_s → ∞`, `ρ = E/M_c²`) convergence in probability (`Eqs. (30)–(34)`) | Section III, Section III-A |
| [AsymptoticAntennaScaling.lean](Papers/arxiv_2404_17263/AsymptoticAntennaScaling.lean) | Infinite-antenna measure space, fourth-moment Borel–Cantelli strong law, Case II (`N → ∞`, `ρ = E/N`) a.s. convergence (`Eqs. (35)–(37)`) | Section III-B |
| [JointOptimizationDefs.lean](Papers/arxiv_2404_17263/JointOptimizationDefs.lean) | Binary/SCA inequalities, auxiliary coefficients `(μ, q, ω)`, `(P1)`–`(P3)` feasibility predicates and penalty objectives | Section IV-A |
| [JointOptimizationSCA.lean](Papers/arxiv_2404_17263/JointOptimizationSCA.lean) | Exact SINR/MASR algebraic reformulations (`Eqs. (42)–(52)`) and SCA feasibility bridges `(P3) → (P2) → (P1)` and self-feasibility | Section IV-A |
| [JointOptimizationConvexity.lean](Papers/arxiv_2404_17263/JointOptimizationConvexity.lean) | Convexity of `(P3)` feasible set `p3FeasibleSet`, affinity/concavity of `p2PenaltyObj`, variable count `M + 2MK + 1` (`K = L`) | Section IV-A |
| [JointOptimizationConvergence.lean](Papers/arxiv_2404_17263/JointOptimizationConvergence.lean) | `IsJAPOPAStep`, iterate feasibility, penalty objective monotonicity, uniform SINR upper bound, Algorithm 1 (`JAP-OPA`) convergence, non-vacuity witness | Section IV-A |
| [LowComplexityGreedy.lean](Papers/arxiv_2404_17263/LowComplexityGreedy.lean) | Literal vs repaired Algorithm 2 greedy mode selection, MASR preservation, SINR monotonicity, `≤ M`-step termination, failure counterexamples | Section IV-B |
| [LowComplexityPower.lean](Papers/arxiv_2404_17263/LowComplexityPower.lean) | Fixed-mode `(P4)`/`(P5)`, repaired Eq. `(55)` & counterexample, `(P5)` joint non-convexity & fixed-`t` slice convexity, Remark 2 metrics | Section IV-B |

## Formalization Notes

All citations refer to the compiled LaTeX source `Final.tex` of Mohamed Elfiatoure, Mohammadali Mohammadi, Hien Quoc Ngo, Hyundong Shin, and Michail Matthaiou, *Multiple-Target Detection in Cell-Free Massive MIMO-Assisted ISAC* (`arXiv:2404.17263v2`). Each item below is accompanied in the Lean formalization by a compiling counterexample satisfying all standing assumptions of the paper together with a proved sharp repair under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Appendix A Proof of Lemma 1 (`Final.tex`, lines 1547 & 1613)

- **Source statement discrepancy**: In the proof of Lemma 1 (`Final.tex`, lines 1546–1548 and 1604–1614), with $\mathbf{Q} = \hat{\mathbf{G}}_{\mathcal{S}_m}(\hat{\mathbf{G}}_{\mathcal{S}_m}^\dagger \hat{\mathbf{G}}_{\mathcal{S}_m})^{-1}$ and $\mathbf{q}_k = \mathbf{Q}\mathbf{e}_k$, line 1547 equates
  $$\gamma_{mk}^2 \mathbb{E}\{\mathbf{q}_k \mathbf{q}_k^\dagger\} = \frac{\gamma_{mk}^2}{|\mathcal{S}_m|} \sum_{k'=1}^{|\mathcal{S}_m|} \mathbb{E}\{\mathbf{q}_{k'} \mathbf{q}_{k'}^\dagger\},$$
  and line 1613 writes
  $$\frac{1}{N}\mathbb{E}\{\mathrm{tr}((\hat{\mathbf{G}}_{\mathcal{S}_m}^\dagger \hat{\mathbf{G}}_{\mathcal{S}_m})^{-1})\} = \frac{|\mathcal{S}_m|}{N(N - |\mathcal{S}_m|)\gamma_{mk}}.$$
  The intermediate equalities implicitly treat the channel estimate variances $\gamma_{mk'} = \frac{\tau_t \rho_t \beta_{mk'}^2}{\tau_t \rho_t \beta_{mk'} + 1}$ as identical across $k' \in \mathcal{S}_m$. The conclusion of Lemma 1 itself in Eq. `(62)` (`Final.tex`, lines 1534–1535), $\mathbb{E}\{\mathbf{t}_{mk}^{\mathrm{ZF-Com}}(\mathbf{t}_{mk}^{\mathrm{ZF-Com}})^\dagger\} = \frac{\gamma_{mk}}{N(N - |\mathcal{S}_m|)}\mathbf{I}_N$, holds unconditionally for heterogeneous $\gamma_{mk'}$.
- **Verified counterexample**: `Papers.arxiv_2404_17263.exists_appendixA_L1547_L1613_counterexample` (`ZeroForcingLemma.lean`) exhibits a non-degenerate system (`M = 1, K = 2, τ_t = 2, N = 3, ρ_t = 1`, $\mathcal{S}_0 = \{0, 1\}$, $\beta_{00} = 1$, $\beta_{01} = 3$) in which both intermediate equalities (lines 1547 and 1613) fail.
- **Sharp repair**: `Papers.arxiv_2404_17263.integral_trace_inv_strongGramMatrix` proves the heterogeneous trace identity $\mathbb{E}\{\mathrm{tr}((\hat{\mathbf{G}}_{\mathcal{S}_m}^\dagger \hat{\mathbf{G}}_{\mathcal{S}_m})^{-1})\} = \sum_{k' \in \mathcal{S}_m} \frac{1}{(N - |\mathcal{S}_m|)\gamma_{mk'}}$, and `Papers.arxiv_2404_17263.integral_zfPrecoder_outerProd` establishes Eq. `(62)` by whitening $\hat{\mathbf{G}}_{\mathcal{S}_m}$ column-wise by $\gamma_{mk'}^{-1/2}$ (`normalizedEstimateMatrix`) and applying left unitary invariance.

### 2. Downlink Inter-User Interference Indicators in Eq. `(19)` (`Final.tex`, lines 616–618, 648–651, 660, 726, 1725–1729)

- **Source statement discrepancy**: In Eq. `(19)` (`Final.tex`, lines 719–728), the inter-user interference denominator writes
  $$\rho \sum_{m \in \mathcal{M}} \sum_{k' \in \mathcal{K}} a_m \eta_{mk'}^c \gamma_{mk'} \left(\zeta_m^{\mathcal{Z}_k} \frac{\beta_{mk} - \gamma_{mk}}{N - |\mathcal{S}_m|} + \zeta_m^{\mathcal{M}_k} N \beta_{mk}\right),$$
  indexing the PZF/MR group indicators by the *receiver* UE $k$ ($\zeta_m^{\mathcal{Z}_k}, \zeta_m^{\mathcal{M}_k}$) inside the sum over interfering transmitters $k' \in \mathcal{K}$. Likewise, Eq. `(13)` (`Final.tex`, lines 616–618) and Appendix B (lines 1725–1729) partition the $k'$-summand over $m \in \mathcal{Z}_k, \mathcal{M}_k$ rather than $m \in \mathcal{Z}_{k'}, \mathcal{M}_{k'}$ (in addition, `BU_k` at lines 648–651 writes index $k'$ in place of $k$, and line 660 writes $\mathbf{g}_{mk}^T$ instead of $\mathbf{g}_{mk}^\dagger$). Because AP $m$ applies ZF or MR precoding for user $k'$ according to whether $k' \in \mathcal{S}_m$ or $k' \in \mathcal{W}_m$ (Eq. `(10)`), the ZF cross-channel term uses the *transmitter* indicator $\delta_{k'}^{\mathcal{S}_m}$ (giving channel estimation error variance $\beta_{mk} - \gamma_{mk}$ when $k \in \mathcal{S}_m$, and full channel variance $\beta_{mk}$ when $k \in \mathcal{W}_m$), while the MR term $N\beta_{mk}$ applies under $\delta_{k'}^{\mathcal{W}_m}$.
- **Verified counterexample**: `Papers.arxiv_2404_17263.exists_sinrPaper_counterexample` (`SpectralEfficiency.lean`) constructs a genuine PZF system (`M = 1, K = 2, L = 1, τ_t = 2, N = 3`, $\mathcal{S}_0 = \{0\}$, $\mathcal{W}_0 = \{1\}$) proving that `uatfSINR ... k ≠ sinrPaper ... k` for both the strong UE (`k = 0`) and the weak UE (`k = 1`).
- **Sharp repair**: `Papers.arxiv_2404_17263.ϱTrueCoeff` and `Papers.arxiv_2404_17263.sinrTrue` (`SystemDefs.lean`), together with `Papers.arxiv_2404_17263.proposition1_uatfSINR_eq_sinrTrue` (`SpectralEfficiency.lean`), establish the exact closed-form SINR and spectral efficiency; `remark1_sinrTrue_mr`, `remark1_sinrTrue_zf`, `remark1_uatfSINR_mr`, and `remark1_uatfSINR_zf` recover the exact pure MR and pure ZF limits of Remark 1 (`N > K` for ZF).

### 3. Closed-Form MASR Conjugation Typo in Eq. `(28)` (`Final.tex`, line 881)

- **Source statement discrepancy**: In Eq. `(28)` (`Final.tex`, line 881), the sensing sidelobe denominator term writes $\big|\mathbf{a}_N^\dagger(\theta_{t,ml}) \mathbf{a}_N^\dagger(\theta_{t,ml'})\big|^2$, placing an extra Hermitian transpose on the second steering vector $\mathbf{a}_N(\theta_{t,ml'})$, rather than the Hermitian inner product $\big|\mathbf{a}_N^\dagger(\theta_{t,ml}) \mathbf{a}_N(\theta_{t,ml'})\big|^2$ derived in Eqs. `(26)` and `(27)` (lines 849 and 862).
- **Verified counterexample**: `Papers.arxiv_2404_17263.exists_eq28_transpose_counterexample` (`SensingMASR.lean`) gives a genuine `M = 2, K = 1, L = 2, N = 2, d = 1, λ = 4` instance with $\theta_{t,m0} = \pi/2$ and $\theta_{t,m1} = -\pi/2$, where $\mathbf{a}_2^\dagger(\pi/2)\mathbf{a}_2(-\pi/2) = 0$ gives `masrOperational = masrClosed = 4`, whereas the literal Eq. `(28)` formula (`masrPaperEq28`) evaluates to `4 / 5`.
- **Sharp repair**: `Papers.arxiv_2404_17263.masrClosed` (`SystemDefs.lean`) and `Papers.arxiv_2404_17263.masrOperational_eq_masrClosed` (`SensingMASR.lean`).

### 4. Greedy AP Mode Selection Pseudocode (Algorithm 2, `Final.tex`, lines 1309, 1319–1323)

- **Source statement discrepancy**: In Algorithm 2 (`Final.tex`, lines 1303–1328):
  1. Line 12 (line 1319) updates $\Pi^\star[i+1] = \max_{m \in \mathcal{A}_{\mathrm{Com}}} \Pi_m$ over $\mathcal{A}_{\mathrm{Com}}$ rather than $\mathcal{A}_{\mathrm{Sen}}$; initialized with $\mathcal{A}_{\mathrm{Com}} = \emptyset$ (line 1308), the argmax ranges over an empty set at iteration $i = 0$.
  2. Line 2 (line 1309) initializes $\Pi^\star[0] = \min_{k \in \mathcal{K}} \mathrm{SE}_k$ while line 7 (line 1314) scores $\Pi_m = \min_{k \in \mathcal{K}} \mathrm{SINR}_k$, comparing spectral efficiency and SINR values in $e = |\Pi^\star[i+1] - \Pi^\star[i]|$.
  3. Lines 14–16 (lines 1321–1323) switch AP $m^\star$ whenever $|\Pi^\star[i+1] - \Pi^\star[i]| \ge e_{\min}$, without guarding that $m^\star$ preserves the MASR constraints ($\Pi_m = 0$ on MASR failure, line 1316) or strictly increases $\Pi^\star[i]$. Consequently, even if $\mathcal{A}_{\mathrm{Com}}$ is corrected to $\mathcal{A}_{\mathrm{Sen}}$ in line 12, when all remaining sensing APs violate $\mathrm{MASR}_l \ge \kappa$ the best score is $\Pi^\star[i+1] = 0$, which satisfies $|0 - \Pi^\star[i]| \ge e_{\min}$ and triggers an MASR-violating switch.
- **Verified counterexample**: `Papers.arxiv_2404_17263.exists_greedyLiteral_failures` (`LowComplexityGreedy.lean`) demonstrates both the empty-set failure at iteration $i = 0$ (`greedyStepLiteral`) and the MASR-violating switch at iteration $i = 1$ under `greedyStepLiteralSen` (with $\mathcal{A}_{\mathrm{Com}}$ replaced by $\mathcal{A}_{\mathrm{Sen}}$).
- **Sharp repair**: `Papers.arxiv_2404_17263.greedyStepRepaired` and `Papers.arxiv_2404_17263.greedyLoopRepaired` (`LowComplexityGreedy.lean`) restrict candidate selection to MASR-feasible sensing APs (`greedyCandidates`) with SINR improvement check, proved to preserve all MASR constraints (`greedyLoopRepaired_preserves_masr`), increase $\min_k \mathrm{SINR}_k$ monotonically (`greedyLoopRepaired_monotone_minSinr`), and terminate in at most $M$ iterations (`greedyLoopRepaired_terminates`).

### 5. Missing Transmit-Power Factor `ρ` in Eq. `(55)` (`Final.tex`, line 1354)

- **Source statement discrepancy**: In Eq. `(55)` (`Final.tex`, lines 1354–1358), the linearized SINR numerator omits the transmit-power factor $\rho$ while the denominator $\Delta(\boldsymbol{\xi}, \boldsymbol{\eta}^s)$ (line 1360) retains $\rho$. At the linearization point $\boldsymbol{\xi} = \boldsymbol{\xi}^{(n)}$, Eq. `(55)` therefore evaluates to $\mathrm{SINR}_k / \rho \ge t$ instead of $\mathrm{SINR}_k \ge t$, violating equivalence with `(P4)` whenever $\rho \neq 1$.
- **Verified counterexample**: `Papers.arxiv_2404_17263.exists_sinrFixedModeSCALiteral_failure` (`LowComplexityPower.lean`) constructs a genuine `M = 2, K = 1, L = 2, N = 2, ρ = 2` system in which the `(P4)`-feasible target `t = 2 / 7` at $\boldsymbol{\xi} = \boldsymbol{\xi}^{(n)}$ is rejected by literal `(P5)` (`IsP5FeasibleLiteral`), while `t / 2` is accepted.
- **Sharp repair**: `Papers.arxiv_2404_17263.sinrFixedModeSCARepaired` and `Papers.arxiv_2404_17263.IsP5FeasibleRepaired` (`LowComplexityPower.lean`) restore $\rho$ in the numerator and prove soundness for `(P4)` (`IsP5FeasibleRepaired.to_isP4Feasible`) as well as exact equivalence with `(P4)` at $\boldsymbol{\xi} = \boldsymbol{\xi}^{(n)}$ (`isP5FeasibleRepaired_self_iff`).

### 6. Joint Convexity Statement for Problem `(P5)` (`Final.tex`, line 1373)

- **Source statement discrepancy**: Following Eq. `(56)` (`Final.tex`, lines 1364–1370), line 1373 states that *"The optimization problem in (56) is again convex"*. Even after restoring $\rho$ in Eq. `(55)`, the constraint $\rho\, z_k^{(n)}(2 z_k(\boldsymbol{\xi}) - z_k^{(n)}) \ge t \cdot \Delta(\boldsymbol{\xi}, \boldsymbol{\eta}^s)$ multiplies the decision variable $t$ by the non-constant convex quadratic denominator $\Delta(\boldsymbol{\xi}, \boldsymbol{\eta}^s)$, so the joint feasible set `p5JointFeasibleSet` in $(\boldsymbol{\xi}, \boldsymbol{\eta}^s, t)$ is not convex. Rather, `(P5)` is quasi-convex: each fixed-$t$ slice (`t ≥ 0`) in $(\boldsymbol{\xi}, \boldsymbol{\eta}^s)$ is convex and downward monotone in $t$, matching the bisection solution over $t$ noted in Section VI (line 1518).
- **Verified counterexample**: `Papers.arxiv_2404_17263.exists_not_convex_p5JointFeasibleSet` (`LowComplexityPower.lean`) constructs an active-ISAC `M = 2, K = 1, L = 1, N = 2` instance (`a = ![1, 0], κ = 1 / 250 > 0`) with two positive-`t` points in `p5JointFeasibleSet` whose midpoint violates repaired Eq. `(55)`.
- **Sharp repair**: `Papers.arxiv_2404_17263.convex_p5Slice_fixed_t` (`LowComplexityPower.lean`) proves convexity over `ℝ` of `p5Slice ... t` in $(\boldsymbol{\xi}, \boldsymbol{\eta}^s)$ for every fixed $t \ge 0$, and `Papers.arxiv_2404_17263.IsP5FeasibleRepaired.mono_t` establishes downward `t`-monotonicity for bisection.
