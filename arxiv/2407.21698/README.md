# Formalization of `arXiv:2407.21698`

**Title:** *Long-Term Energy Management for Microgrid with Hybrid Hydrogen-Battery Energy Storage: A Prediction-Free Coordinated Optimization Framework*
**Authors:** Ning Qi, Kaidi Huang, Zhiyuan Fan, Bolun Xu
**Venue:** *Applied Energy*, vol. 377 (2025), 124485 (`arXiv:2407.21698v2`, updated 2025-06-10; compiled source `LDES.tex`)
**Umbrella module:** `Papers.arxiv_2407_21698` (`Papers/arxiv_2407_21698.lean`)

## Formalization Notes

The notes below record verified mathematical statement discrepancies and scope clarifications in the compiled LaTeX source `LDES.tex` (`arXiv:2407.21698v2`) identified during formalization, together with compiling Lean counterexamples on genuine bounded convex domains satisfying Assumptions 1–3 and repaired formal statements.

---

### 1. Expert Index Exponent in Appendix B

- **Source location:** `LDES.tex` (`arXiv:2407.21698v2`), Appendix B (target-expert selection step, lines 1128–1133).
- **Discrepancy:** Under Eq. (26) (line 726), the multi-expert ensemble has size $M = \lfloor \kappa \log_2(1 + T) \rfloor + 1$ with $\kappa \in [0, c]$ and $c \in (0, 1)$, and step sizes $\alpha_{i, t} = \alpha_0 2^{i - 1} / t^c$ ($1$-based $i \in \{1, \dots, M\}$). Appendix B instead selects
  $$i_0 = \left\lfloor \frac{1}{2} \log_2\!\left(1 + \frac{P_x}{d(\mathbf{X})}\right)\right\rfloor + 1 \in [M]$$
  with fixed coefficient $\frac{1}{2}$ rather than $\kappa$. When $\kappa < \frac{1}{2}$, this index need not lie in $\{1, \dots, M\}$, and the resulting bound $2^{i_0 - 1} \le \sqrt{1 + P_x / d(\mathbf{X})} \le 2^{i_0}$ yields exponents $\frac{1}{2}$ rather than the claimed exponents $1 - \kappa$ and $\kappa$ in the subsequent Appendix B regret inequality.
- **Counterexample (`Papers.arxiv_2407_21698.DynamicRegret`):**
  `Papers.arxiv_2407_21698.erratum_reg9_index_out_of_range` constructs the compact convex domain $X = [-1, 1] \subseteq \mathbb{R}$ ($d(X) = 2$), convex objectives $f_t(x) = -y_t x$, subgradients $-y_t$ ($\lVert \partial f_t(x) \rVert \le 1$), and zero constraint $g_t(x) = 0$ satisfying Assumptions 1–3 ($F = 2$, $G = 2$), together with parameters $\kappa = \frac{1}{4}$, $c = \frac{1}{2}$, $T = 64$, and the globally optimal feasible comparator trajectory $y_t = (-1)^t \in X$ ($0 \le t < 64$) with path length $P_x = 126$. Then $M = \lfloor \frac{1}{4}\log_2(65) \rfloor + 1 = 2$, whereas the Appendix B index with $\frac{1}{2}$ is $\lfloor \frac{1}{2}\log_2(64) \rfloor + 1 = 4 \notin \{1, 2\}$, and $2^{4 - 1} = 8 > 64^{1/4} = (1 + P_x / d(X))^\kappa$.
- **Repair:** Replace $\frac{1}{2}$ by $\kappa$ in Appendix B:
  $$i_0 = \left\lfloor \kappa \log_2\!\left(1 + \frac{P_x}{d(\mathbf{X})}\right)\right\rfloor + 1 \in [M], \qquad 2^{i_0 - 1} \le \left(1 + \frac{P_x}{d(\mathbf{X})}\right)^{\kappa} \le 2^{i_0}.$$
  This is proved for all $\kappa \ge 0$, $d > 0$, $T \ge 1$, and feasible trajectories in `Papers.arxiv_2407_21698.repaired_reg9_index_in_range` and `Optimization.targetExpertIndex_lt_vqbNumExperts`, yielding the Appendix B dynamic regret inequality with exact exponents $1 - \kappa$ and $\kappa$.

---

### 2. Missing `+ 2` Offset Inside the Prior Logarithm in Appendix B

- **Source location:** `LDES.tex` (`arXiv:2407.21698v2`), Appendix B (lines 1155 and 1168).
- **Discrepancy:** With $1$-based $i_0 = \lfloor \kappa \log_2(1 + P_x / d(\mathbf{X})) \rfloor + 1$ and $\rho_{i, 1} = (M + 1) / [i (i + 1) M]$, one has $i_0 + 1 = \lfloor \kappa \log_2(1 + P_x / d(\mathbf{X})) \rfloor + 2$. However, Appendix B writes
  $$\ln\frac{1}{\rho_{i_0, 1}} \le \ln(i_0 (i_0 + 1)) \le 2\ln(i_0 + 1) \le 2\ln\!\left(\left\lfloor \kappa \log_2\!\left(1 + \frac{P_x}{d(\mathbf{X})}\right)\right\rfloor\right),$$
  dropping the `+ 2` offset inside the final logarithm, and propagates the omitted `+ 2` into the final explicit regret bound in Appendix B. For stationary comparators ($P_x = 0$) the final floor vanishes (so the logarithm argument $0$ lies outside $(0, \infty)$), and even when the floor is strictly positive ($P_x = 14$, $d = 2$, $\kappa = \frac{1}{2}$, $T = 64$, where $\lfloor \frac{1}{2}\log_2(8) \rfloor = 1 > 0$), the right-hand side equals $2\ln(1) = 0$ whereas $\ln(1 / \rho_{2, 1}) = \ln(24 / 5) > 0$.
- **Counterexample (`Papers.arxiv_2407_21698.DynamicRegret`):**
  `Papers.arxiv_2407_21698.erratum_reg13_missing_add_two` equips $X = [-1, 1] \subseteq \mathbb{R}$ ($d = 2$), $\kappa = \frac{1}{2}$, $T = 64$ ($M = 4$) with convex objectives $f_{0, t}(x) = x^2$ (attaining its global minimum at $y_0 \equiv 0$) and $f_{1, t}(x) = -y_1(t) x$ (attaining its global minimum at $y_1(t)$) and zero constraint $g_t(x) = 0$ satisfying Assumptions 1–3 ($F = 2$, $G = 2$), verifying both failures:
  - for $y_0 \equiv 0$ ($P_x = 0$), $\lfloor \frac{1}{2}\log_2(1 + P_x / 2) \rfloor = 0$ (outside the domain $(0, \infty)$ of $\ln$), whereas $\ln(1 / \rho_{1, 1}) = \ln(8 / 5) > 0$;
  - for $y_1(t) = -1$ on $t \in \{0, 2, 4, 6\}$ and $+1$ otherwise ($P_x = 14$), $\lfloor \frac{1}{2}\log_2(1 + 14 / 2) \rfloor = 1 > 0$ yet $2\ln(1) = 0 < \ln(24 / 5) = \ln(1 / \rho_{2, 1})$.
- **Repair:** Retain the `+ 2` offset inside the logarithm:
  $$\ln\frac{1}{\rho_{i_0, 1}} \le 2\ln\!\left(\left\lfloor \kappa \log_2\!\left(1 + \frac{P_x}{d(\mathbf{X})}\right)\right\rfloor + 2\right),$$
  proved in `Papers.arxiv_2407_21698.repaired_reg13_log_bound` and `Optimization.log_inv_toReal_telescopingPriorPMF_le`, and used in `Papers.arxiv_2407_21698.vqbOco_paper_theorem1_explicit`. Because $\ln(\lfloor \kappa \log_2(1 + P_x / d(\mathbf{X})) \rfloor + 2) \le (1 - \kappa)^{-1}\bigl((2 + (\ln 2)^{-1})(1 + P_x / d(\mathbf{X}))\bigr)^{1 - \kappa}$ whenever $\kappa \le c < 1$, Theorem 1's big-$\mathcal{O}$ dynamic regret rate in Eq. (27) remains true without modification (`Papers.arxiv_2407_21698.vqbOco_paper_theorem1`).

---

### 3. Scope Clarifications for Theorem 1, Single-Period Online Constraints, and Appendix A

- **Theorem 1 (`Reg` vs. `Vio`):** The prose of Theorem 1 in Section 4.4(4) refers to the performance of both `Reg` and `Vio`, whereas Eq. (27) and Appendix B only define and bound `Reg` (no definition or bound for `Vio` appears in Eq. (27) or Appendix B). Accordingly, `Papers.arxiv_2407_21698.vqbOco_paper_theorem1` and `Papers.arxiv_2407_21698.vqbOco_paper_theorem1_explicit` formalize the dynamic regret bound Eq. (27).
- **Single-period online constraints (`microgridPeriodConstraints`):** For the 10-dimensional online subproblem ($\mathbf{P}_3$, Eqs. (16)–(17b)), `Papers.arxiv_2407_21698.microgridPeriodConstraints` encodes the single-period relaxation consisting of power balance (two-sided `≤ 0` form) together with load-curtailment and RES-dispatch upper bounds, while static box bounds and intertemporal couplings are handled through the convex domain `X` (the full multi-period MILP constraints of $\mathbf{P}_1$/$\mathbf{P}_2$ are formalized in `Papers.arxiv_2407_21698.IsMicrogridFeasible`).
- **Appendix A storage discharge priority:** `Papers.arxiv_2407_21698.hbes_priority_cost_lt` formalizes the single-step cost comparison in Appendix A, and `Papers.arxiv_2407_21698.singlePeriod_battery_priority_of_headroom` / `Papers.arxiv_2407_21698.not_isMicrogridOptimal_of_discharge_headroom` formalize multi-period battery discharge priority under the explicit battery power/SoC/cycle headroom, `0 ≤ slopeD`, and hydrogen tank upper-SoC headroom hypotheses required for shifting discharge within the full MILP.

## Source & Attribution

- **Title**: *Long-Term Energy Management for Microgrid with Hybrid Hydrogen-Battery Energy Storage: A Prediction-Free Coordinated Optimization Framework*
- **Author(s)**: Ning Qi, Kaidi Huang, Zhiyuan Fan, Bolun Xu
- **Copyright**: Copyright © 2024 Ning Qi, Kaidi Huang, Zhiyuan Fan, Bolun Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.21698v2 (`arXiv:2407.21698v2`); DOI: https://doi.org/10.1016/j.apenergy.2024.124485; Applied Energy, vol. 377, p. 124485, 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization establishes in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`, with zero `sorry` or custom axioms):

- The semi-empirical alkaline water electrolyzer and Amphlett PEMFC electrochemical models of **Section 2.2–2.3** (`Electrochemical.lean`).
- The piecewise-linear equivalent hydrogen storage MILP model, unique active segment collapse, SoC telescoping, and fixed-segment convex relaxation of **Section 2.4** (`HydrogenStorage.lean`).
- The full multi-period microgrid dispatch formulations ($\mathbf{P}_1$, $\mathbf{P}_2$, $\mathbf{P}_3$), Appendix A storage discharge priority analysis, and 10-dimensional Euclidean online dispatch objective and constraints of **Sections 3, 4.1, 4.3, 4.4(2), and Appendix A** (`MicrogridDispatch.lean`).
- The data-driven temporal Gaussian kernel regression SoC reference-tracking estimator, SoC bound preservation, and small-bandwidth localization limits of **Section 4.4(1)** (`ReferenceTracking.lean`), built directly on `ProbabilityTheory.nadarayaWatsonEstimator`.
- The adaptive multi-expert virtual-queue-based online convex optimization (VQB-OCO) algorithm, **Theorem 1** (Eq. (27)), **Appendix B**, a concrete 10-dimensional microgrid dispatch instantiation, and compiling counterexamples and repairs for two Appendix B proof-step discrepancies (`DynamicRegret.lean`), built on the reusable online convex optimization modules `PaperLib.Optimization.OnlineConvex` and `ProbabilityTheory.hedgeForecaster`.

**Out-of-scope empirical computations:** Section 5 reports 10-year empirical simulations on Elia and North China datasets solved via MATLAB/Gurobi. Those large-scale numerical experiments are outside formal proof scope and are represented via Table-2-scale parameter instantiations and concrete multi-period / 10-dimensional witnesses (`alkalineElectrolyzerBenchmark_operating`, `pemfcBenchmark_operating`, `hydrogenBenchmark_feasible`, `refTrackingBenchmark_valid`, `microgridBenchmark_feasible`, `twoPeriod_hydrogen_strictly_better_witness`, and `microgrid_online_dynamicRegret_witness`).

## Source-to-Module Map

| Source section / label | Module | Key declarations |
|:--- |:--- |:--- |
| Section 2.2–2.3 (Eqs. (1)–(5b)) | `Electrochemical.lean` | `Papers.arxiv_2407_21698.ElectrolyzerParams`, `Papers.arxiv_2407_21698.electrolyzerCellVoltage`, `Papers.arxiv_2407_21698.faradayEfficiency`, `Papers.arxiv_2407_21698.electrolyzerChargeEfficiency`, `Papers.arxiv_2407_21698.PemfcParams`, `Papers.arxiv_2407_21698.pemfcCellVoltage`, `Papers.arxiv_2407_21698.pemfcDischargeEfficiency`, `Papers.arxiv_2407_21698.strictMonoOn_electrolyzerCellVoltage`, `Papers.arxiv_2407_21698.strictAntiOn_pemfcCellVoltage` |
| Section 2.4 (Eqs. (6a)–(6g)) | `HydrogenStorage.lean` | `Papers.arxiv_2407_21698.IsBinarySegmentChoice`, `Papers.arxiv_2407_21698.existsUnique_active_segment`, `Papers.arxiv_2407_21698.IsHydrogenStorageFeasible`, `Papers.arxiv_2407_21698.IsHydrogenStorageFeasible.collapse_charge`, `Papers.arxiv_2407_21698.IsHydrogenStorageFeasible.collapse_discharge`, `Papers.arxiv_2407_21698.hydrogen_soc_telescope`, `Papers.arxiv_2407_21698.hydrogen_sustainable_iff`, `Papers.arxiv_2407_21698.convex_isHydrogenStorageFixedSegFeasible` |
| Section 4.4(1) (Eqs. (15a)–(15d)) | `ReferenceTracking.lean` | `Papers.arxiv_2407_21698.uncertaintyPrefixVec`, `Papers.arxiv_2407_21698.temporalGaussianKernel`, `Papers.arxiv_2407_21698.kernelScenarioWeight`, `Papers.arxiv_2407_21698.onlineSocReference`, `Papers.arxiv_2407_21698.onlineSocRefTraj`, `Papers.arxiv_2407_21698.onlineSocReference_mem_Icc`, `Papers.arxiv_2407_21698.tendsto_onlineSocReference_exact` |
| Section 3, 4.1, 4.3, 4.4(2) (Eqs. (7)–(14), Eqs. (16)–(17b)) | `MicrogridDispatch.lean` | `Papers.arxiv_2407_21698.MicrogridParams`, `Papers.arxiv_2407_21698.MicrogridSchedule`, `Papers.arxiv_2407_21698.IsBatteryFeasible`, `Papers.arxiv_2407_21698.IsMicrogridFeasible`, `Papers.arxiv_2407_21698.IsMicrogridOptimal`, `Papers.arxiv_2407_21698.IsMicrogridFixedSegFeasible`, `Papers.arxiv_2407_21698.convex_isMicrogridFixedSegFeasible`, `Papers.arxiv_2407_21698.microgridOnlineVecObj`, `Papers.arxiv_2407_21698.microgridPeriodConstraints`, `Papers.arxiv_2407_21698.microgridLagrangian`, `Papers.arxiv_2407_21698.microgridLagrangian_isMinOn_le_feasible` |
| Appendix A (Eqs. (28a)–(28c)) | `MicrogridDispatch.lean` | `Papers.arxiv_2407_21698.hbesCostMixture`, `Papers.arxiv_2407_21698.hbes_priority_cost_lt`, `Papers.arxiv_2407_21698.singlePeriod_battery_priority_of_headroom`, `Papers.arxiv_2407_21698.not_isMicrogridOptimal_of_discharge_headroom`, `Papers.arxiv_2407_21698.twoPeriod_hydrogen_strictly_better_witness` |
| Section 4.4(3)–(4), Algorithm 1, Theorem 1 (Eq. (27)), Appendix B | `DynamicRegret.lean` + `PaperLib.Optimization.OnlineConvex` | `Optimization.vqbStep`, `Optimization.vqbStep_one_step_feasible_le`, `Optimization.telescopingPriorPMF`, `Optimization.vqbOcoRollout`, `Optimization.vqbOco_dynamicRegret_explicit_le`, `Optimization.vqbOco_dynamicRegret_le`, `Papers.arxiv_2407_21698.vqbOco_paper_theorem1_explicit`, `Papers.arxiv_2407_21698.vqbOco_paper_theorem1`, `Papers.arxiv_2407_21698.microgrid_online_dynamicRegret_witness` |
