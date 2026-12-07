# Analytical Characterization of the Operational Diversity Order in Fading Channels

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *Analytical Characterization of the Operational Diversity Order in Fading Channels* (`arXiv:2405.09336v3`) by Santiago Fernández, J. Alfonso Bailón-Martínez, Juan E. Galeote-Cazorla, and F. Javier López-Martínez, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This document records a statement discrepancy identified in the compiled LaTeX source of:

- **Authors**: Santiago Fernández, J. Alfonso Bailón-Martínez, Juan E. Galeote-Cazorla, and F. Javier López-Martínez
- **Title**: *Analytical Characterization of the Operational Diversity Order in Fading Channels*
- **Version**: `arXiv:2405.09336v3` (`main.tex`)

---

### 1. Normalization of $\Omega_0$ in the MRC Prefactor $A_{K,N}(W_{\mathrm{th}}, \Omega_0)$ (Section IV-B, Eq. (13))

### Source Location

`main.tex`, Section IV-B ("Multiple antennas"), lines 179–183, Equation (13):

$$\delta_{\mathrm{Rice}}^{\mathrm{MRC}} = \frac{W_{\mathrm{th}}}{\Omega_0} \frac{A_{K,N}(W_{\mathrm{th}}, \Omega_0)\, I_{N-1}\!\left(2\sqrt{\frac{K N (1+K) W_{\mathrm{th}}}{\Omega_0}}\right)}{1 - Q_N\!\left(\sqrt{2 K N};\, \sqrt{\frac{2(1+K)W_{\mathrm{th}}}{\Omega_0}}\right)},$$

followed on line 183 by the definition

$$A_{K,N}(W_{\mathrm{th}}, \Omega_0) = \left(\frac{1+K}{\Omega_0}\right)^{\frac{N+1}{2}} \left(\frac{W_{\mathrm{th}}}{N K}\right)^{\frac{N-1}{2}} e^{-K N - \frac{(1+K)W_{\mathrm{th}}}{\Omega_0}},$$

and the statement: *"which reduces to (12) for $N = 1$."*

### Description of the Discrepancy

In Lemma 1 (Eq. (9)), the operational diversity order is expressed in terms of the probability density function $f_g$ and cumulative distribution function $F_g$ of the **normalized** fading power coefficient $g = W / \Omega_0$ evaluated at $y = W_{\mathrm{th}} / \Omega_0$:

$$\delta = \frac{W_{\mathrm{th}}}{\Omega_0} \frac{f_g(W_{\mathrm{th}} / \Omega_0)}{F_g(W_{\mathrm{th}} / \Omega_0)}.$$

Equivalently, in terms of the PDF $f_W(w) = \frac{1}{\Omega_0} f_g(w / \Omega_0)$ and CDF $F_W(w) = F_g(w / \Omega_0)$ of the unnormalized received power $W = g \Omega_0$, the Jacobian factor $1 / \Omega_0$ is already absorbed into $f_W(W_{\mathrm{th}})$, so $\delta = W_{\mathrm{th}} \frac{f_W(W_{\mathrm{th}})}{F_W(W_{\mathrm{th}})}$.

For $N$-branch Maximal Ratio Combining (MRC) with i.i.d. Rician branches, the normalized sum $g_{\mathrm{MRC}}$ with CDF $F_{g_{\mathrm{MRC}}}(y) = 1 - Q_N\!\left(\sqrt{2 K N}; \sqrt{2(1+K)y}\right)$ has density at $y = W_{\mathrm{th}} / \Omega_0$ given by

$$f_{g_{\mathrm{MRC}}}(W_{\mathrm{th}} / \Omega_0) = (1+K)^{\frac{N+1}{2}} \left(\frac{W_{\mathrm{th}}}{\Omega_0 N K}\right)^{\frac{N-1}{2}} e^{-K N - \frac{(1+K)W_{\mathrm{th}}}{\Omega_0}} I_{N-1}\!\left(2\sqrt{\frac{K N (1+K) W_{\mathrm{th}}}{\Omega_0}}\right),$$

where $\Omega_0$ appears with exponent $-\frac{N-1}{2}$. In contrast, the printed expression $A_{K,N}(W_{\mathrm{th}}, \Omega_0)$ on line 183 is the prefactor of the unnormalized power density $f_W(W_{\mathrm{th}}) = \frac{1}{\Omega_0} f_{g_{\mathrm{MRC}}}(W_{\mathrm{th}} / \Omega_0)$, where $\Omega_0$ appears with exponent $-\frac{N+1}{2}$. Because Eq. (13) also retains the leading factor $\frac{W_{\mathrm{th}}}{\Omega_0}$, the factor $\frac{1}{\Omega_0}$ is included twice whenever $\Omega_0 \ne 1$.

In particular, setting $N = 1$ in the printed definition of $A_{K,N}(W_{\mathrm{th}}, \Omega_0)$ yields

$$A_{K,1}^{\mathrm{printed}}(W_{\mathrm{th}}, \Omega_0) = \frac{1+K}{\Omega_0} e^{-K - \frac{(1+K)W_{\mathrm{th}}}{\Omega_0}},$$

so the printed right-hand side of Eq. (13) evaluates at $N = 1$ to $\frac{1}{\Omega_0} \delta_{\mathrm{Rice}}$ rather than $\delta_{\mathrm{Rice}}$ (Eq. (12)), and therefore does not reduce to Eq. (12) when $\Omega_0 \ne 1$.

### Formal Counterexample and Amended Statement in Lean

In `Papers/arxiv_2405_09336/MultiAntennaChannels.lean`:

1. **Literal printed formula and counterexample at $N = 1$**:
   - `Papers.arxiv_2405_09336.ricianMRCPrefactorPrinted` and `Papers.arxiv_2405_09336.ricianMRCODOPrinted` formalize the literal printed expressions from Section IV-B, Eq. (13).
   - `Papers.arxiv_2405_09336.ricianMRCODOPrinted_one` proves that for all $K, W_{\mathrm{th}}, \Omega_0 \in \mathbb{R}$,
     $$\mathrm{ricianMRCODOPrinted}(K, 1, W_{\mathrm{th}}, \Omega_0) = \frac{\mathrm{ricianODO}(K, W_{\mathrm{th}}, \Omega_0)}{\Omega_0}.$$
   - `Papers.arxiv_2405_09336.ricianMRCODOPrinted_one_ne_ricianODO` proves that for every $K \ge 0$, $W_{\mathrm{th}} > 0$, and $\Omega_0 > 0$ with $\Omega_0 \ne 1$,
     $$\mathrm{ricianMRCODOPrinted}(K, 1, W_{\mathrm{th}}, \Omega_0) \ne \mathrm{ricianODO}(K, W_{\mathrm{th}}, \Omega_0).$$

2. **Amended normalized prefactor and ODO formula**:
   - `Papers.arxiv_2405_09336.ricianMRCPrefactor` defines the normalized prefactor
     $$A_{K,N}(W_{\mathrm{th}}, \Omega_0) = (1+K)^{\frac{N+1}{2}} \left(\frac{W_{\mathrm{th}}}{\Omega_0 N K}\right)^{\frac{N-1}{2}} e^{-K N - \frac{(1+K)W_{\mathrm{th}}}{\Omega_0}},$$
     and `Papers.arxiv_2405_09336.ricianMRCODO` defines the corresponding $N$-branch MRC Rician operational diversity order.
   - `Papers.arxiv_2405_09336.ricianMRCCDF_eq_fadingCDF` and `Papers.arxiv_2405_09336.hasDerivAt_ricianMRCCDF` prove that `Papers.arxiv_2405_09336.ricianMRCCDF` is the integral of `Papers.arxiv_2405_09336.ricianMRCPDF` on $[0, y]$ ($K > 0$, $N \ge 1$, $y \ge 0$).
   - `Papers.arxiv_2405_09336.operationalDiversityOrder_ricianMRC_eq` proves that `Papers.arxiv_2405_09336.ricianMRCODO` equals `Papers.arxiv_2405_09336.operationalDiversityOrder` applied to `ricianMRCPDF` and `ricianMRCCDF`.
   - `Papers.arxiv_2405_09336.ricianMRCODO_one` proves that at $N = 1$, `Papers.arxiv_2405_09336.ricianMRCODO` reduces identically to `Papers.arxiv_2405_09336.ricianODO` (Eq. (12)) for all $K, W_{\mathrm{th}}, \Omega_0 \in \mathbb{R}$.
   - `Papers.arxiv_2405_09336.tendsto_ricianMRCODO_atTop` and `Papers.arxiv_2405_09336.exists_gt_nat_ricianMRCODO` establish the asymptotic full diversity order $\delta_{\mathrm{Rice}}^{\mathrm{MRC}} \to N$ as $\Omega_0 \to \infty$ and the existence of operational points with $\delta_{\mathrm{Rice}}^{\mathrm{MRC}} > N$ under dominant line-of-sight ($K > 1$).

## Source & Attribution

- **Title**: *Analytical Characterization of the Operational Diversity Order in Fading Channels*
- **Author(s)**: Santiago Fernández, J. Alfonso Bailón-Martínez, Juan E. Galeote-Cazorla, and F. Javier López-Martínez (Department of Signal Theory, Networking and Communications, Research Centre for Information and Communication Technologies (CITIC-UGR), University of Granada, Granada, Spain)
- **Copyright**: Copyright © 2024 Santiago Fernández, J. Alfonso Bailón-Martínez, Juan E. Galeote-Cazorla, and F. Javier López-Martínez. Retained under the Creative Commons Attribution 4.0 International license.
- **Source**: [https://arxiv.org/abs/2405.09336](https://arxiv.org/abs/2405.09336) (formalized version: `arXiv:2405.09336v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical summary at [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) and full legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Pursuant to Section 5 of the Creative Commons Attribution 4.0 International Public License ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), the original work is provided "as-is" and "as-available", without representations or warranties of any kind.
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2405_09336.lean` and `Papers/arxiv_2405_09336/*.lean`) and companion documentation (`README.md`) constitute an AI-generated formalization adapted from `arXiv:2405.09336v3`, translating the mathematical definitions, analytical models, lemmas, remarks, and proofs into machine-checked Lean 4 theorems. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

---

## Scope & Mathematical Overview

This formalization covers all analytical sections and appendices of `arXiv:2405.09336v3` under standard Lean axioms:

1. **System Model and Outage Probability (Section II, Eqs. (1)–(4))**:
   - Instantaneous SNR $\gamma = g \overline{\gamma}$, average SNR $\overline{\gamma} = \Omega / N_0$, threshold SNR $\gamma_{\mathrm{th}} = 2^R - 1$, instantaneous received power $W = g \Omega$, and threshold power $W_{\mathrm{th}} = \gamma_{\mathrm{th}} N_0$.
   - Equivalence of the Shannon rate-outage event $\{\log_2(1 + \gamma) < R\}$, the SNR-threshold event $\{\gamma < \gamma_{\mathrm{th}}\}$, the received-power event $\{W < W_{\mathrm{th}}\}$, and the normalized fading event $\{g < W_{\mathrm{th}} / \Omega\}$, together with their measure-theoretic outage probability equalities.
   - Density-integral cumulative distribution function $F_g(y) = \int_{g_{\min}}^y f_g(u)\,du$, outage probability $P_{\mathrm{op}}(\Omega) = F_g(W_{\mathrm{th}} / \Omega)$, canonical decibel conversions `RadioPropagation.toDecibel` ($x^{\mathrm{dB}} = 10 \log_{10}(x)$) and `RadioPropagation.fromDecibel` ($10^{x_{\mathrm{dB}} / 10}$) from `PaperLib.InformationTheory.RadioPropagation.Decibel`, logarithmic CDF `logCDF`, and the high-SNR power-law approximation $\alpha (W_{\mathrm{th}} / \Omega)^b$ in linear and base-$10$ logarithmic scales.

2. **Operational Diversity Order, Lemma 1, Remark 1, and Appendices A–B (Section III, Eqs. (5)–(11); Appendix A, Eqs. (17)–(22); Appendix B, Eq. (23))**:
   - First-order Taylor approximation $T(x, x_0) = \mathcal{G}'(x_0)(x - x_0) + \mathcal{G}(x_0)$ of the base-$10$ logarithmic outage probability $\mathcal{G}(\Omega^{\mathrm{dB}}) = \log_{10} P_{\mathrm{op}}(\Omega)$ around an arbitrary operating point $\Omega_0^{\mathrm{dB}}$.
   - Operational power offset $\alpha_0 = F_g(W_{\mathrm{th}} / \Omega_0)$ and operational diversity order
     $$\delta(\Omega_0) = \frac{W_{\mathrm{th}}}{\Omega_0} \frac{f_g(W_{\mathrm{th}} / \Omega_0)}{F_g(W_{\mathrm{th}} / \Omega_0)}.$$
   - Chain-rule derivative identities of Appendix A proving $\frac{\partial P_{\mathrm{op}}}{\partial \Omega}\big|_{\Omega = \Omega_0} = -\frac{W_{\mathrm{th}}}{\Omega_0^2} f_g(W_{\mathrm{th}} / \Omega_0)$ and $\delta = -10 \frac{\partial \log_{10} P_{\mathrm{op}}}{\partial \Omega^{\mathrm{dB}}}\big|_{\Omega = \Omega_0}$, and Lemma 1 proving that exponentiating the first-order decibel linear approximation yields $\alpha_0 (\Omega_0 / \Omega)^\delta$.
   - Remark 1 power-scaling law: under the local ODO power-law approximation around $\Omega_0$, scaling received power by $c > 0$ scales outage probability by $c^{-\delta}$, and a $10$-fold outage improvement corresponds to $c_{\mathrm{dB}} = 10 / \delta\text{ dB}$.
   - General analytical criteria relating the monotonicity and boundary derivative of $f_g$ to $\delta < 1$, $\delta > 1$, and $\lim_{\Omega_0 \to \infty} \delta(\Omega_0) = 1$.
   - Appendix B proof that $N$-branch Selection Combining (SC) with i.i.d. branches satisfies $F_{g_{\mathrm{SC}}}(x) = F_g(x)^N$, $f_{g_{\mathrm{SC}}}(x) = N f_g(x) F_g(x)^{N-1}$, and $\delta_{\mathrm{SC}} = N \delta$.

3. **Application Examples (Section IV, Eqs. (12)–(16))**:
   - **Section IV-A (Dominant Line-of-Sight / Rician Fading, Eq. (12))**: expressed via the canonical `TauCeti` modified Bessel function `Real.besselI`, the canonical `PaperLib` generalized Marcum $Q$-function `ProbabilityTheory.marcumQ 1`, and the noncentral $\chi^2_2(2K)$ law `TauCeti.Probability.noncentralChiSquaredMeasure`; Rician fading PDF, CDF, closed-form ODO $\delta_{\mathrm{Rice}}$ (Eq. (12)), fundamental theorem of calculus link $F_{\mathrm{Rice}}(K, y) = \int_0^y f_{\mathrm{Rice}}(K, u)\,du$, Lemma 1 instantiation, reduction at $K = 0$ to single Rayleigh fading, Remark (i) high-SNR convergence $\delta_{\mathrm{Rice}} \to 1$ as $\Omega_0 \to \infty$ for all $K \ge 0$, Remark (ii) super-unitary diversity $\delta_{\mathrm{Rice}} > 1$ for dominant LoS ($K > 1$), and Remark (iii) full-range ($0 \le K \le 1$) strict PDF anti-monotonicity, strict monotonicity of $\delta_{\mathrm{Rice}}$ in $\Omega_0 > 0$, and finite-SNR sub-unitary bound $\delta_{\mathrm{Rice}} < 1$ for all $\Omega_0 > 0$.
   - **Section IV-C (Second Specular Component / TWDP Fading, Eq. (14) and Abstract item (ii))**: Durgin's Two-Wave with Diffuse Power (TWDP) fading model with $\xi_0 = (K + 1) / \Omega_0$ and $\kappa_\theta = K(1 + \Delta \cos\theta)$, PDF, CDF, closed-form ODO $\delta_{\mathrm{TWDP}}$ (Eq. (14)), exact reduction to the Rician PDF, CDF, and ODO when $\Delta = 0$, density-integral and derivative verification $F_{\mathrm{TWDP}}'(y) = f_{\mathrm{TWDP}}(y)$, Lemma 1 instantiation, $\Omega_0 \to \infty$ convergence $\delta_{\mathrm{TWDP}} \to 1$, effective Rician factor $K_{\mathrm{eff}}(K, \Delta)$ and second-order asymptotics $\frac{\delta_{\mathrm{TWDP}} - 1}{W_{\mathrm{th}} / \Omega_0} \to \frac{K + 1}{2}(K_{\mathrm{eff}}(K, \Delta) - 1)$, strict attenuation of $\delta_{\mathrm{TWDP}}$ (and growth of $c_{\mathrm{dB}}$) as $\Delta$ increases, persistent super-unitary diversity $\delta_{\mathrm{TWDP}} > 1$ for $K > 1$ and $0 \le \Delta \le 1 - 1/K$, and worse-than-Rayleigh behavior ($\delta_{\mathrm{TWDP}} < 1$, $c_{\mathrm{dB}} > 10$) near $\Delta = 1$ including the reference $K = 12$ scenario.
   - **Section IV-B (Multiple Antennas: SC and MRC, Eq. (13))**: $N$-branch SC and $N$-branch Maximal Ratio Combining (MRC) under i.i.d. Rician fading, proving full asymptotic diversity order $\delta \to N$ as $\Omega_0 \to \infty$ (observation (i)), super-$N$ operational diversity order ($\delta > N$) under dominant LoS $K > 1$ (observation (iii)), and Fig. 3 sub-$N$ bounds for $K \le 1$ (together with strict monotonicity in $\Omega_0$ for SC), plus the Case-1 analysis of the $\Omega_0$ normalization in the printed prefactor $A_{K,N}(W_{\mathrm{th}}, \Omega_0)$ of Eq. (13) (see `## Formalization Notes`).
   - **Section IV-D (Single and Cascaded / Product Rayleigh Fading, Eqs. (15)–(16) and Abstract item (iii))**: single Rayleigh ODO $\delta_{\mathrm{Ray}}$ (Eq. (16)), canonical Mathlib exponential links `ProbabilityTheory.exponentialPDFReal 1` and `expMeasure 1`, strict positivity, unit upper bound $0 < \delta_{\mathrm{Ray}} < 1$, strict monotonicity in $\Omega_0 > 0$, convergence $\delta_{\mathrm{Ray}} \to 1$ as $\Omega_0 \to \infty$, and Lemma 1 approximation; cascaded (product) Rayleigh fading expressed via canonical `Real.besselK` (`PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind`) with PDF $f_{\mathrm{cas}}(y) = 2 K_0(2\sqrt{y})$, CDF $F_{\mathrm{cas}}(y) = 1 - 2\sqrt{y}\,K_1(2\sqrt{y})$, Macdonald integral representations, derivative link $F_{\mathrm{cas}}'(y) = f_{\mathrm{cas}}(y)$ for $y > 0$, closed-form ODO $\delta_{\mathrm{cas}}$ (Eq. (15)), Lemma 1 approximation, and full Abstract (iii) / Section IV-D analysis: $0 < \delta_{\mathrm{cas}}(W_{\mathrm{th}}, \Omega_0) < 1$ for all $\Omega_0 > 0$, strict monotonicity in $\Omega_0 > 0$, slow logarithmic convergence $(1 - \delta_{\mathrm{cas}}) \ln(\Omega_0 / W_{\mathrm{th}}) \to 1$ ($\delta_{\mathrm{cas}} \to 1$), and $\delta_{\mathrm{cas}} < \delta_{\mathrm{Ray}}$ for large $\Omega_0$.

---

## Module Mapping

| Paper Section / Equations | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II (Eqs. (1)–(4)), Section III (Eqs. (5)–(11), Lemma 1, Remark 1), Appendix A (Eqs. (17)–(22)), Appendix B (Eq. (23)) | `Papers/arxiv_2405_09336/OperationalDiversityOrder.lean` | `Papers.arxiv_2405_09336.instantaneousSNR`, `Papers.arxiv_2405_09336.thresholdSNR`, `Papers.arxiv_2405_09336.outageProb`, `RadioPropagation.toDecibel`, `RadioPropagation.fromDecibel`, `Papers.arxiv_2405_09336.logCDF_powerLawApprox_eq`, `Papers.arxiv_2405_09336.operationalPowerOffset`, `Papers.arxiv_2405_09336.operationalDiversityOrder`, `Papers.arxiv_2405_09336.odoOutageApprox`, `Papers.arxiv_2405_09336.linearApprox_logOutageProbDB_eq`, `Papers.arxiv_2405_09336.rpow_ten_linearApprox_logOutageProbDB_eq_odoOutageApprox`, `Papers.arxiv_2405_09336.odoOutageApprox_ratio_eq_ten_iff_toDecibel_eq`, `Papers.arxiv_2405_09336.operationalDiversityOrder_sc_eq_mul` |
| Section IV-A (Eq. (12), Remarks (i)–(iii)) | `Papers/arxiv_2405_09336/LineOfSightChannels.lean` | `Papers.arxiv_2405_09336.marcumQ_one_eq_marcumQ1`, `Papers.arxiv_2405_09336.one_sub_marcumQ_one_eq_integral`, `Papers.arxiv_2405_09336.ricianPDF`, `Papers.arxiv_2405_09336.ricianCDF`, `Papers.arxiv_2405_09336.ricianCDF_eq_cdf_noncentralChiSquared`, `Papers.arxiv_2405_09336.ricianODO`, `Papers.arxiv_2405_09336.operationalDiversityOrder_rician_eq`, `Papers.arxiv_2405_09336.tendsto_ricianODO_atTop`, `Papers.arxiv_2405_09336.eventually_one_lt_ricianODO_atTop`, `Papers.arxiv_2405_09336.exists_one_lt_ricianODO`, `Papers.arxiv_2405_09336.strictAntiOn_ricianPDF`, `Papers.arxiv_2405_09336.ricianODO_lt_one`, `Papers.arxiv_2405_09336.eventually_ricianODO_lt_one_atTop`, `Papers.arxiv_2405_09336.strictMonoOn_ricianODO` |
| Section IV-C (Eq. (14)), Abstract item (ii) | `Papers/arxiv_2405_09336/TWDPChannels.lean` | `Papers.arxiv_2405_09336.twdpXi0`, `Papers.arxiv_2405_09336.twdpKappa`, `Papers.arxiv_2405_09336.twdpPDF`, `Papers.arxiv_2405_09336.twdpCDF`, `Papers.arxiv_2405_09336.twdpODO`, `Papers.arxiv_2405_09336.operationalDiversityOrder_twdp_eq`, `Papers.arxiv_2405_09336.twdpODO_zero_right`, `Papers.arxiv_2405_09336.twdpCDF_eq_fadingCDF`, `Papers.arxiv_2405_09336.hasDerivAt_twdpCDF`, `Papers.arxiv_2405_09336.tendsto_twdpODO_atTop`, `Papers.arxiv_2405_09336.twdpEffectiveK`, `Papers.arxiv_2405_09336.tendsto_twdpODO_sub_one_div_atTop`, `Papers.arxiv_2405_09336.strictAntiOn_twdpEffectiveK`, `Papers.arxiv_2405_09336.eventually_twdpODO_lt_of_lt`, `Papers.arxiv_2405_09336.eventually_one_lt_twdpODO_atTop`, `Papers.arxiv_2405_09336.exists_twdpODO_lt_one_twelve` |
| Section IV-B (Eq. (13), SC and MRC diversity, Fig. 3) | `Papers/arxiv_2405_09336/MultiAntennaChannels.lean` | `Papers.arxiv_2405_09336.operationalDiversityOrder_sc_rician_eq`, `Papers.arxiv_2405_09336.tendsto_sc_ricianODO_atTop`, `Papers.arxiv_2405_09336.eventually_gt_nat_sc_ricianODO_atTop`, `Papers.arxiv_2405_09336.exists_gt_nat_sc_ricianODO`, `Papers.arxiv_2405_09336.sc_ricianODO_lt_nat`, `Papers.arxiv_2405_09336.strictMonoOn_sc_ricianODO`, `Papers.arxiv_2405_09336.ricianMRCPDF`, `Papers.arxiv_2405_09336.ricianMRCCDF`, `Papers.arxiv_2405_09336.ricianMRCPrefactor`, `Papers.arxiv_2405_09336.ricianMRCODO`, `Papers.arxiv_2405_09336.operationalDiversityOrder_ricianMRC_eq`, `Papers.arxiv_2405_09336.ricianMRCCDF_eq_fadingCDF`, `Papers.arxiv_2405_09336.ricianMRCODO_one`, `Papers.arxiv_2405_09336.tendsto_ricianMRCODO_atTop`, `Papers.arxiv_2405_09336.eventually_gt_nat_ricianMRCODO_atTop`, `Papers.arxiv_2405_09336.exists_gt_nat_ricianMRCODO`, `Papers.arxiv_2405_09336.ricianMRCODO_lt_nat`, `Papers.arxiv_2405_09336.ricianMRCODOPrinted_one_ne_ricianODO` |
| Section IV-D (Eqs. (15)–(16)), Abstract item (iii) | `Papers/arxiv_2405_09336/RayleighChannels.lean` | `Papers.arxiv_2405_09336.rayleighPDF`, `Papers.arxiv_2405_09336.rayleighCDF`, `Papers.arxiv_2405_09336.rayleighPDF_eq_exponentialPDFReal`, `Papers.arxiv_2405_09336.rayleighCDF_eq_cdf_expMeasure`, `Papers.arxiv_2405_09336.rayleighODO`, `Papers.arxiv_2405_09336.operationalDiversityOrder_rayleigh_eq`, `Papers.arxiv_2405_09336.rayleighODO_lt_one`, `Papers.arxiv_2405_09336.strictMonoOn_rayleighODO`, `Papers.arxiv_2405_09336.tendsto_rayleighODO_atTop`, `Papers.arxiv_2405_09336.cascadedRayleighPDF`, `Papers.arxiv_2405_09336.cascadedRayleighCDF`, `Papers.arxiv_2405_09336.hasDerivAt_cascadedRayleighCDF`, `Papers.arxiv_2405_09336.cascadedRayleighODO`, `Papers.arxiv_2405_09336.operationalDiversityOrder_cascadedRayleigh_eq`, `Papers.arxiv_2405_09336.cascadedRayleighODO_lt_one`, `Papers.arxiv_2405_09336.strictMonoOn_cascadedRayleighODO`, `Papers.arxiv_2405_09336.tendsto_cascadedRayleighODO_atTop`, `Papers.arxiv_2405_09336.tendsto_one_sub_cascadedRayleighODO_mul_log_atTop`, `Papers.arxiv_2405_09336.eventually_cascadedRayleighODO_lt_rayleighODO_atTop` |
| Top-level umbrella export | `Papers/arxiv_2405_09336.lean` | Re-exports all five modules above |
