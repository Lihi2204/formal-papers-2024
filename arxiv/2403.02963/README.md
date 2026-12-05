# Opportunistic User Scheduling for Secure RIS-aided Wireless Communications (`arXiv:2403.02963v1`)

This directory contains a Lean 4 formalization of `arXiv:2403.02963v1`, proved inside
`namespace Papers.arxiv_2403_02963` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero additional axioms or megatheorems.

## Formalization Notes

The notes below record minor typographical and scoping discrepancies noted while formalizing the
compiled LaTeX source `RIS.tex` of `arXiv:2403.02963v1`
(*"Opportunistic User Scheduling for Secure RIS-aided Wireless Communications"*, B. Wafai, S. Ghose,
C. Kundu, A. Dubey, and M. F. Flanagan, 2025, `CC BY 4.0`). Each item identifies the exact compiled
source equation or remark, states the amended formulation used in `Papers.arxiv_2403_02963`, and
cites the machine-checked counterexample theorem verifying the discrepancy under the paper's
standing assumptions.

### 1. Instantaneous SNR Scaling and Phase Imaginary Unit in Eqs. (4), (6), and (27)

- **Source (`arXiv:2403.02963v1`, `RIS.tex:310`, `RIS.tex:375`, and `RIS.tex:658–659`)**:
  - In Eq. (4) (`RIS.tex:310`) and Corollary 1's Eq. (27)
    (`RIS.tex:658–659`), the instantaneous user SNR is printed with an un-squared outer reflection
    factor $\eta$ and without the imaginary unit $j$ inside $\exp(\cdot)$:
    $$\Gamma_{\text{U}}^{(m)} = \eta \bar{\Gamma}_{\text{U}} \left\lvert \sum_{n=1}^N
      |h_{\text{RU}}^{(n,m)}| |h_{\text{SR}}^{(n)}|
      \exp(\psi^{(n,m)} + \phi^{(n)} + \theta^{(n)}) \right\rvert^2.$$
    Similarly, Eq. (6) (`RIS.tex:375`) omits $j$ inside
    $\exp(\omega^{(n,l)} - \psi^{(n,m)})$.
- **Context & Repair**:
  - From the baseband received signals Eqs. (2)–(3)
    (`RIS.tex:297–301`), the aligned amplitude $Y_{\text{U}}^{(m)} = \eta \sum_{n=1}^N
    |h_{\text{RU}}^{(n,m)}| |h_{\text{SR}}^{(n)}|$ (`RIS.tex:330`), and the eavesdropper mean SNR
    $\lambda_{\text{E}} = \eta^2 N \bar{\Gamma}_{\text{E}}$ (`RIS.tex:384`), $\eta$ lies inside the
    squared modulus (producing $\eta^2$ outside) and the phase exponential carries $j = \sqrt{-1}$.
  - `Papers.arxiv_2403_02963.instUserSnr`, `Papers.arxiv_2403_02963.instEveSnr`, and
    `Papers.arxiv_2403_02963.instMultiAntUserSnr` place $\eta$ inside the squared norm and include
    `Complex.I` in the phase exponential.
- **Lean Counterexamples**:
  - `Papers.arxiv_2403_02963.paperUnrepairedSnrGeneral_ne_instUserSnr` and
    `Papers.arxiv_2403_02963.paperUnrepairedSnrGeneral_exceeds_alignedUserSnr`
    (`SignalModel.lean`), plus
    `Papers.arxiv_2403_02963.paperUnrepairedMultiAntSnr_ne_instMultiAntUserSnr` and
    `Papers.arxiv_2403_02963.paperUnrepairedMultiAntSnr_exceeds_alignedMultiAntUserSnr`
    (`SuboptimalScheduling.lean`).

### 2. Individual-User Mean SNR Formula in Section II (`RIS.tex:418`)

- **Source (`arXiv:2403.02963v1`, `RIS.tex:418`)**:
  - Following Eq. (5), the inline mean-SNR formula is printed as
    $$\mathbb{E}[\Gamma_{\text{U}}^{(m)}] = \frac{\eta \bar{\Gamma} N}{4}
      \left(\pi + \frac{\eta (16 - \pi)^2}{4}\right).$$
- **Context & Repair**:
  - For $Y_{\text{U}}^{(m)} \sim \mathcal{N}(\mu_{\text{U}}, \sigma_{\text{U}}^2)$ with
    $\mu_{\text{U}} = \eta N \pi / 4$ and $\sigma_{\text{U}}^2 = \eta^2 N (16 - \pi^2) / 16$, the
    second moment is $\bar{\Gamma}_{\text{U}} (\sigma_{\text{U}}^2 + \mu_{\text{U}}^2) =
    \frac{\eta^2 \bar{\Gamma}_{\text{U}} N}{16} (N \pi^2 + 16 - \pi^2)$ (proved in
    `Papers.arxiv_2403_02963.integral_sq_untruncatedUserSnr`).
- **Lean Counterexamples**:
  - `Papers.arxiv_2403_02963.paperUnrepairedCltAvgSnr_ne_true` (`SignalModel.lean`) and
    `Papers.arxiv_2403_02963.truncated_userAmplitude_sq_lt_paperUnrepaired` (`SystemModel.lean`),
    showing that at $N = 1, \eta = 1, \bar{\Gamma}_{\text{U}} = 1$, both the un-truncated and
    nonnegative-truncated mean SNRs are $< 2$ while `paperUnrepairedCltAvgSnr 1 1 1 > 9`.

### 3. Omitted $1/2$ Integrand Factor in Eqs. (24) and (42)

- **Source (`arXiv:2403.02963v1`, `RIS.tex:617–621` and `RIS.tex:969–973`)**:
  - Both Eq. (24) and Eq. (42) omit
    the factor $\frac{1}{2}$ in the integrand of
    $\mathcal{I}_+^{(\boldsymbol{k},l)}((\sigma_{\text{U}}^{(\boldsymbol{k})})^2)$, whereas the
    parallel definitions Eq. (21) and Eq. (32), the
    multinomial weight normalization $2^{-(k_1+k_2+k_3-1)}$ in Eq. (12), the Appendix B
    and D intermediate steps, and the
    closed forms Eq. (15) and Eq. (43) all include the
    $\frac{1}{2}$ factor.
- **Formalization**:
  - `Papers.arxiv_2403_02963.suboptIPlus_eq_integral` (`SuboptimalScheduling.lean`) and
    `Papers.arxiv_2403_02963.highSnrIPlusTerm_eq_integral` (`HighSnrSuboptimal.lean`) retain the
    $\frac{1}{2}$ factor so that the integrals equal the paper's closed-form expressions
    Eq. (15) and Eq. (43) identically.
- **Lean Counterexamples**:
  - `Papers.arxiv_2403_02963.paperUnrepairedSuboptIPlusIntegral_ne_suboptIPlusTerm`
    (`SuboptimalScheduling.lean`) and
    `Papers.arxiv_2403_02963.paperUnrepairedHighSnrIPlusIntegral_ne_highSnrIPlusTerm`
    (`HighSnrSuboptimal.lean`).

### 4. Multi-Index Summation Scope in Eq. (46)

- **Source (`arXiv:2403.02963v1`, `RIS.tex:1027–1041`)**:
  - In Eq. (46), the sum $\sum_{\boldsymbol{k} \in \mathcal{S}_m}$ is absorbed
    into the scalar definition $W_m = (-1)^m \binom{M}{m} \sum_{\boldsymbol{k} \in \mathcal{S}_m}
    \binom{m}{\boldsymbol{k}} \frac{w_1^{k_1} w_2^{k_2} w_3^{k_3}}{2^{k_1+k_2+k_3-1}}$, while the
    summands inside $\sum_{m=1}^M$ still reference $\boldsymbol{k}$ through
    $\mathcal{A} = \frac{16 - \pi^2}{16 \sum_{i=1}^3 k_i p_i}$ and $\sum_{i=1}^3 k_i p_i$.
- **Formalization**:
  - `Papers.arxiv_2403_02963.highSnrSuboptClosedForm` (`HighSnrClosedForms.lean`) scopes the
    entire $\boldsymbol{k}$-dependent summand inside $\sum_{\boldsymbol{k} \in \mathcal{S}_m}$, and
    `Papers.arxiv_2403_02963.highSnrSuboptClosedForm_eq_from_asymp` proves exact algebraic
    equivalence with Eq. (45) under the 3-exponential $Q$-approximation.
- **Lean Counterexamples**:
  - `Papers.arxiv_2403_02963.suboptAsympCoeffA_ne_on_piAntidiag` and
    `Papers.arxiv_2403_02963.paperFactoredHighSnrSuboptM1_ne_repaired` (`HighSnrClosedForms.lean`),
    showing that $\mathcal{A}$ varies across multi-indices in $\mathcal{S}_m$ and that factoring
    $W_m$ outside the summand produces values strictly below the repaired closed form even for
    $M = L = N = 1$ and $r = 1/10$, $\rho = 2$.

### 5. Decay-Rate Bounds $\beta_1, \beta_2 > 1$ in Remark 6 (`RIS.tex:1063–1064`)

- **Source (`arXiv:2403.02963v1`, `RIS.tex:1063–1064`)**:
  - Remark 6 writes $\beta_1 = \frac{\pi^2 \zeta_{\text{SU}}}{16 \rho \zeta_{\text{SE}}} > 1$ and
    $\beta_2 = \frac{\pi^2 \frac{\zeta_{\text{SU}}}{\zeta_{\text{SE}}} (\frac{1}{2} + p_i
    \mathcal{A} \frac{\zeta_{\text{SU}}}{\rho \zeta_{\text{SE}}})}{8 (\rho + 2 \mathcal{A}
    \frac{\zeta_{\text{SU}}}{\zeta_{\text{SE}}})} > 1$ to justify exponential decay as
    $N \to \infty$.
- **Context & Repair**:
  - Whenever $\zeta_{\text{SU}} / \zeta_{\text{SE}}$ is small (for instance on the paper's own
    Fig. 2–3 geometry `fig2Geometry` with $R_{\text{th}} = 1$, $\rho = 2$, where
    $\zeta_{\text{SU}} / \zeta_{\text{SE}} < 1/10$), both $\beta_1$ and $\beta_2$ lie in $(0, 1)$.
    Strict positivity $\beta_1 > 0$ and $\beta_2 > 0$ (`highSnrSuboptBeta1_pos`,
    `highSnrSuboptBeta2_pos`) holds for all positive path losses and $\rho > 0$, and suffices for
    `tendsto_highSnrSuboptClosedForm_atTop`.
- **Lean Counterexamples**:
  - `Papers.arxiv_2403_02963.fig2Geometry_highSnrSuboptBeta1_lt_one` and
    `Papers.arxiv_2403_02963.fig2Geometry_highSnrSuboptBeta2_lt_one`
    (`HighSnrClosedForms.lean`).

### 6. Direct-Link Pole Factor and Denominator Signs in Eq. (49)

- **Source (`arXiv:2403.02963v1`, `RIS.tex:1150–1157`)**:
  - Integrating Eq. (48) against Eq. (8) in Eq. (49) is printed as
    $$\mathcal{P}_{\text{out}} = 1 - \sum_{m=1}^M \sum_{l=1}^L \binom{M}{m} \binom{L}{l}
      \frac{(-1)^{m+l}}{\lambda_{\text{RE}}^{(l)}} \left[
      \frac{\exp\!\left(-\frac{\rho-1}{\lambda_{\text{SU}}}\right)}
        {\frac{\rho}{\lambda_{\text{SU}}} + \frac{1}{\lambda_{\text{RE}}^{(l)}}} +
      \frac{\exp\!\left(-(\rho-1)\left(\frac{1}{\lambda_{\text{SR}}} +
        \frac{1}{\lambda_{\text{RU}}^{(m)}}\right)\right)}
        {\left(1 - \frac{\lambda_{\text{SU}}}{\lambda_{\text{SR}}} -
          \frac{\lambda_{\text{SU}}}{\lambda_{\text{RU}}^{(m)}}\right)
         \left(\frac{\rho}{\lambda_{\text{SR}}} - \frac{\rho}{\lambda_{\text{RU}}^{(m)}} -
          \frac{1}{\lambda_{\text{RE}}^{(l)}}\right)} \right].$$
- **Context & Repair**:
  - Combining the $-\exp(-x / \lambda_{\text{SU}})$ term and the $+\sum_{m=1}^M \frac{(-1)^{m+1}
    \binom{M}{m}}{1 - \lambda_{\text{SU}}/\lambda_{\text{SR}} -
    \lambda_{\text{SU}}/\lambda_{\text{RU}}^{(m)}} \exp(-x / \lambda_{\text{SU}})$ terms in
    Eq. (48) via $\sum_{m=1}^M (-1)^{m+1} \binom{M}{m} = 1$ multiplies the first
    term inside the sum by $\left(1 - \frac{1}{1 - \lambda_{\text{SU}}/\lambda_{\text{SR}} -
    \lambda_{\text{SU}}/\lambda_{\text{RU}}^{(m)}}\right)$, and integrating
    $\exp(-(\rho x + \rho - 1)(1/\lambda_{\text{SR}} + 1/\lambda_{\text{RU}}^{(m)}) -
    x/\lambda_{\text{RE}}^{(l)})$ over $(0, \infty)$ yields plus signs
    $\frac{\rho}{\lambda_{\text{SR}}} + \frac{\rho}{\lambda_{\text{RU}}^{(m)}} +
    \frac{1}{\lambda_{\text{RE}}^{(l)}}$ in the second denominator.
  - `Papers.arxiv_2403_02963.dfRelayDlClosedFormSop` and
    `Papers.arxiv_2403_02963.dfRelayDl_sop_eq_closed_form` (`RelayModel.lean`) prove the repaired
    identity from Eq. (48) and Eq. (8).
- **Lean Counterexample**:
  - `Papers.arxiv_2403_02963.dfRelayUnrepairedClosedFormSop_gt_one_and_ne_repaired`
    (`RelayModel.lean`), exhibiting a physical 2-hop relay configuration (`relayPathLoss` with
    $\upsilon = 3$, $\alpha = 1/2$, $R_{\text{th}} = 1$, $\rho = 2^{2 R_{\text{th}}} = 4$, $M = L
    = 1$) where the literal printed formula strictly exceeds $1$ while the repaired SOP lies
    strictly in $(0, 1)$.

## Source & Attribution

- **Title**: *Opportunistic User Scheduling for Secure RIS-aided Wireless Communications*
- **Author(s)**: Burhan Wafai, Sarbani Ghose, Chinmoy Kundu, Ankit Dubey, Mark F. Flanagan
- **Copyright**: Copyright © 2025 Burhan Wafai, Sarbani Ghose, Chinmoy Kundu, Ankit Dubey, Mark F. Flanagan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.02963 (`arXiv:2403.02963v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All mathematical definitions, probabilistic channel models, closed-form integral derivations,
asymptotic limits, multi-user scaling laws, and decode-and-forward (DF) relay comparisons in
Sections II–VII and Appendices A–D of `arXiv:2403.02963v1` are formalized under standard Lean
axioms:

- **Shared mathematical carriers**:
  - Planar 2D Euclidean geometry (`EuclideanSpace ℝ (Fin 2)`) for node positions, Euclidean link
    distances, inner-product incidence/reflection cosines, and indirect free-space path losses.
  - Proper complex Gaussian fading (`TauCeti.Probability.properComplexGaussianMeasure`), Rayleigh
    moduli (`TauCeti.Probability.chiMeasure`), nonnegative truncated normal amplitudes
    (`TauCeti.Probability.truncatedNormalMeasure`), exponential eavesdropper and relay link SNRs
    (`ProbabilityTheory.expMeasure`), and the Gaussian tail function
    (`ProbabilityTheory.gaussianQ` from `PaperLib.Probability.GaussianTail.MillsRatio`).
- **Modeling scope**:
  - Following Section II of `arXiv:2403.02963v1`, the aligned RIS cascade amplitude
    $Y_{\text{U}}^{(m)}$ for large $N$ is modeled by the Central Limit Theorem (CLT) nonnegative
    truncated Gaussian distribution `userAmplitudeMeasure`, and closed-form expressions that
    replace $Q(z)$ by the three-term exponential approximation (Eqs. (19a)–(19b))
    are formalized both on the exact probability measures and on the
    3-exponential $Q$-approximated integrals (`qApprox3` / `qApproxSum`), proving exact equality
    between those integrals and the closed-form expressions.
  - Section VII-B discusses a numerical simulation curve for a two-user NOMA benchmark without
    analytical formulas or theorems; all analytical statements and remarks across Sections II–VII
    (including Theorem 1, Corollary 1, and Remarks 1–11) are formalized.
  - Minor typographical discrepancies in display formulas of `arXiv:2403.02963v1` are documented
    with machine-checked counterexamples in `## Formalization Notes`.

## Module Map & Correspondence

| Module | Paper Sections | Key Formalized Results |
|:--- |:--- |:--- |
| `GaussianIntegrals.lean` | Sec. III, Appendices A–D | Unified improper Gaussian-tail integral `integral_Ioi_risTailIntegrand`, 3-exponential $Q$-approximation `qApprox3`, and 3-simplex multinomial expansion `pow_qApproxSum_eq` |
| `PlanarGeometry.lean` | Sec. II, Fig. 1–2, Remark 4 | `RisPlanarGeometry`, angle-dependent indirect path losses `zetaSU` and `zetaSE` (Eq. (1)), ratio cancellation `zetaSU_div_zetaSE_eq`, and `fig2Geometry` |
| `SignalModel.lean` | Sec. II | Baseband signals `receivedSignalUser` / `receivedSignalEve`, phase-alignment optimality `instUserSnr_le_alignedUserSnr` & `instUserSnr_aligned_eq`, Rayleigh moments `doubleRayleighMean_eq` & `doubleRayleighVar_eq`, and CLT parameters `risMuU`, `risSigmaU`, `risXi` |
| `SystemModel.lean` | Sec. II | Truncated-normal user SNR law `cdf_userSnrMeasure_eq` (Eq. (5)), max-eavesdropper law `cdf_maxEveMeasure_eq` & `maxEveMeasure_eq_withDensity` (Eqs. (7)–(8)), and product-measure SOP integral `sop_prod_eq_integral` (Eq. (9)) |
| `SuboptimalScheduling.lean` | Sec. III (Theorem 1, Corollary 1) | Scheduled user CDF `cdf_suboptUserSnrMeasure_eq` (Eq. (16)), **Theorem 1** `theorem_subopt_sop_closed_form` (Eqs. (10a)–(15)), and **Corollary 1** `corollary_multiAnt_sop_eq_subopt` & `corollary_multiAnt_approx_eq_suboptClosedForm` (Eqs. (27)–(28)) |
| `OptimalScheduling.lean` | Sec. IV | Global-CSI `maxSecrecyRate`, product factorization `opt_sop_eq_singleUser_pow` (Eq. (29)), closed-form `theorem_opt_sop_closed_form`, and Jensen dominance chain `sop_ordering_chain` ($\mathcal{P}_{\text{out}}^{\text{OS}} \le \mathcal{P}_{\text{out}}^{\text{SS}} \le \mathcal{P}_{\text{out}}^{\text{single}}$) |
| `HighSnrSaturation.lean` | Sec. V, V-A, Remark 7 | Lebesgue dominated convergence saturation `tendsto_suboptSopIntegral_atTop` & `tendsto_optSop_atTop` (Eq. (30)), $(\eta, P, N_0)$-invariance `highSnrSuboptSopIntegral_eq_normalized`, single-user high-SNR closed forms `highSnrJPlusTerm_eq_integral` & `highSnrSingleUserApprox2_eq_approx3` (Eqs. (32)–(36)), and Remarks 1–4 & 7 |
| `HighSnrSuboptimal.lean` | Sec. V-B, App. D | Multi-user high-SNR decomposition `highSnrSubopt_breakup_eq` (Eqs. (37)–(45)), binomial-inversion collapse `highSnrSuboptP2_eq`, monotonicity `highSnrSuboptJPlus_strictAnti_m`, `highSnrSuboptP3Term_neg`, and Appendix D integral `highSnrIPlusTerm_eq_integral` (Eqs. (42)–(43)) |
| `HighSnrClosedForms.lean` | Sec. V-B (Eq. (46), Remarks 5–6) | Closed-form high-SNR SS SOP `highSnrSuboptClosedForm_eq_from_asymp` (Eq. (46)), multi-user monotonicity `suboptSopIntegral_strictAnti_M` (Remark 5), linear-$L$ scaling, positive exponential decay rates `highSnrSuboptBeta1_pos` & `highSnrSuboptBeta2_pos` (`tendsto_highSnrSuboptClosedForm_atTop`, repaired Remark 6), and Eq. (46) / Remark 6 formalization notes counterexamples |
| `RelayDistributions.lean` | Sec. VI | Direct free-space `relayPathLoss`, instantaneous DF relay SNRs `dfRelayDlInstSnr` & `dfRelayNdlInstSnr` (Eq. (47)), and exact `R-NDL` and `R-DL` MRC convolution CDFs `cdf_dfRelayNdlSnrMeasure_eq` & `cdf_dfRelayDlSnrMeasure_eq` (Eq. (48)) |
| `RelayModel.lean` | Sec. VI | Closed-form DF relay SOPs `dfRelayNdl_sop_eq_closed_form` & `dfRelayDl_sop_eq_closed_form` (repaired Eq. (49)), `dfRelayDlSop_le_dfRelayNdlSop`, vanishing direct-link limit `tendsto_dfRelayDlClosedFormSop_nhdsWithin_zero`, and strict positivity `dfRelayNdlClosedFormSop_pos` & `dfRelayDlClosedFormSop_pos` |
| `RelayComparison.lean` | Sec. V-C (Remark 8), Sec. VII-A, VII-C (Remarks 9–11) | High-SNR `OS` closed form & scaling `highSnrOptClosedForm`, `highSnrOptClosedForm_pow_L`, `highSnrOptClosedForm_exp_bound`, `tendsto_highSnrOptClosedForm_atTop_M`, `tendsto_highSnrOptSop_atTop_M` (Remark 8), large-$N$ vanishing `tendsto_suboptSopIntegral_atTop_N` & `tendsto_optSop_atTop_N`, vanishing `SS`–`OS` gap `tendsto_subopt_sub_opt_sop_atTop_N` (Remark 9), strict high-SNR multi-user gain ordering `highSnr_opt_gain_gt_subopt_gain` (Remark 10), and eventual RIS dominance over `R-NDL` and `R-DL` relaying `ris_eventually_outperforms_dfRelayNdl` & `ris_eventually_outperforms_dfRelayDl` (Remark 11) |
