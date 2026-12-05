# Distributed IRSs Always Benefit Every Mobile Operator (`arXiv:2401.08434v1`)

Lean 4 formalization of L. Yashvanth and Chandra R. Murthy, *"Distributed IRSs Always Benefit Every
Mobile Operator"* (`arXiv:2401.08434v1`).

## Formalization Notes

The notes below record two formula discrepancies encountered when formalizing L. Yashvanth and
Chandra R. Murthy, *"Distributed IRSs Always Benefit Every Mobile Operator"* (`arXiv:2401.08434v1`,
compiled from `Yashvanth_WCL2024_1108.tex`), together with their
formal counterexamples and amended statements in `Papers/arxiv-2401.08434/`.

---

### 1. Section II, Equation `(7)` (line 137 of `Yashvanth_WCL2024_1108.tex` in `arXiv:2401.08434v1`) — Combined Directional Parameter $\omega^1_{X,s,k}$

#### Source Location and Statement

In Section II (`Yashvanth_WCL2024_1108.tex`, lines 124--131), the directional parameter of a physical
angle $\chi$ is defined by $\phi_\chi = (2d/\lambda)\sin(\chi)$ (with inter-element spacing
$d = \lambda/2$, so $\phi_\chi = \sin(\chi)$), Footnote 3 notes that the term "angle" denotes the
sine of a physical angle, and the path directional parameters $\phi^i_{s,p}, \psi^j_{s,t}$ are drawn
from the discrete angle-book
$$\mathbf{\Phi} \triangleq \left\{-1 + \frac{2i}{M} \;\middle|\; i = 0, \dots, M - 1\right\}.$$
Equation `(5)` (line 129) defines the uniform linear array (ULA)
response vector with $\phi$ entering the complex exponential phase linearly:
$$\mathbf{a}_M(\phi) = \frac{1}{\sqrt{M}}\left[1, e^{-j\pi\phi}, \dots, e^{-j(M-1)\pi\phi}\right]^T.$$
In Equation `(7)` (lines 133--137), step `(a)` rewrites the single-IRS
reflection term via the Hadamard product $\mathbf{a}_M^H(\phi^1_{s,X}) \odot
\mathbf{a}_M^H(\psi^1_{s,k})$, and step `(b)` rewrites this Hadamard product as
$\sqrt{M}\,\dot{\mathbf{a}}_M^H(\omega^1_{X,s,k})$ with
$$\omega^1_{X,s,k} \triangleq \sin^{-1}\!\left(\sin(\phi^1_{s,X}) + \sin(\psi^1_{s,k})\right).$$

#### Explanation of the Discrepancy

Because $\phi^1_{s,X}$ and $\psi^1_{s,k}$ in Eq. `(5)` are already the directional sines (entering
$e^{-jm\pi\phi}$ linearly rather than via $e^{-jm\pi\sin(\phi)}$), the $m$th entry of the Hadamard
product $\mathbf{a}_M^*(\phi) \odot \mathbf{a}_M^*(\psi)$ is
$$\frac{1}{\sqrt{M}} e^{jm\pi\phi} \cdot \frac{1}{\sqrt{M}} e^{jm\pi\psi} =
  \frac{1}{M} e^{jm\pi(\phi + \psi)} = \dot{\mathbf{a}}_M^*(\phi + \psi)_m,$$
so the combined directional parameter in the array response exponent is the linear sum
$\omega = \phi + \psi$ (corresponding to $\sin(\chi_1) + \sin(\chi_2)$ in terms of physical angles
$\chi_1, \chi_2$). Applying $\sin^{-1}(\sin(\phi) + \sin(\psi))$ to the directional sines
$\phi, \psi \in \mathbf{\Phi}$ alters the phase argument and can evaluate $\sin^{-1}$ outside its
real domain $[-1, 1]$:

1. For $M = 4$ and $\phi = \psi = \Phi_4(3) = 1/2 \in \mathbf{\Phi}$, the sum
   $\sin(1/2) + \sin(1/2) = 2\sin(1/2)$ lies in $[-1, 1]$, yet
   $\arcsin(\sin(1/2) + \sin(1/2)) \ne 1/2 + 1/2 = 1$ and the resulting $M$-normalized array vectors
   $\dot{\mathbf{a}}_4(\arcsin(\sin \phi + \sin \psi))$ and $\dot{\mathbf{a}}_4(\phi + \psi)$ are
   distinct (`DistributedIRS.erratum_eq6_arcsin_ne_add`).
2. For $M = 2$ and $\phi = \psi = \Phi_2(0) = -1 \in \mathbf{\Phi}$,
   $|\sin(-1) + \sin(-1)| = 2\sin(1) > 1$, which lies strictly outside the real domain $[-1, 1]$ of
   $\arcsin$ (`DistributedIRS.erratum_eq6_abs_sin_add_sin_gt_one`).

#### Formal Counterexamples and Amended Statements

- **Counterexamples**: `DistributedIRS.erratum_eq6_arcsin_ne_add` and
  `DistributedIRS.erratum_eq6_abs_sin_add_sin_gt_one` in
  `Papers/arxiv-2401.08434/ArrayBeamforming.lean`.
- **Amended statements**: `DistributedIRS.arrayVec_mul_arrayVec`,
  `DistributedIRS.hadamard_star_arrayVec`,
  `DistributedIRS.star_arrayVec_dotProduct_diagonal_mulVec`,
  `DistributedIRS.effectiveChannel_singlePath` (Eq. `(7)`), and
  `DistributedIRS.effectiveChannel_multipath` (Eq. `(8)`) in
  `Papers/arxiv-2401.08434/ArrayBeamforming.lean`.

---

### 2. Section IV, Theorem 2 (Equations `(21)`--`(25)`, lines 270--302 of `Yashvanth_WCL2024_1108.tex` in `arXiv:2401.08434v1`) — Extra Direct-Link Outage Factor in Eq. `(21)` and Shared-Direct-Link Conditioning

#### Source Location and Statement

In Section IV (`Yashvanth_WCL2024_1108.tex`, lines 270--285), Theorem 2
states in Equation `(21)` that
the outage probability $P_{\mathrm{out},q}^\rho \triangleq \mathsf{Pr}(|h_q|^2 \le \rho)$ at an
out-of-band UE-$q$ is given by
$$P_{\mathrm{out},q}^\rho = \left(1 - e^{-\rho/\beta_{d,q}}\right)\mathrm{P}_0^S,$$
where
$$\mathrm{P}_0 = 1 - \frac{\bar{L}}{M}\left(
  \frac{\bar{L} e^{\frac{\bar{L}\beta_{d,q}}{M^2\beta_{r,q}}}}{M^2\beta_{r,q}}
  \mathcal{I}_0\!\left(\rho; \beta_{d,q}, \frac{M^2}{\bar{L}}\beta_{r,q}\right)
  - e^{-\frac{\rho}{\beta_{d,q}}}\right) - e^{-\frac{\rho}{\beta_{d,q}}}.$$
In the proof of Theorem 2 (lines 286--302), $\mathcal{E}_s$ ($s = 1, \dots, S$) denotes the event
that the $s$th IRS aligns with the OOB UE's channel, and $\mathcal{E}_0$ denotes the event that no
IRS aligns with the OOB channel. Equations `(24)` and `(25)`
write
$$P_{\mathrm{out},q}^\rho = \mathsf{Pr}(|h_{d,q}|^2 \le \rho)
  \left(\mathbb{E}_{\mathbbm{1}_{\{\mathcal{E}_1\}}}\!\left[
    \mathsf{Pr}(|h_q|^2 \le \rho \mid \mathbbm{1}_{\{\mathcal{E}_1\}})\right]\right)^S,$$
and evaluate the inner expectation in Eq. `(25)` (lines 298--301) as
$$\mathbb{E}_{\mathbbm{1}_{\{\mathcal{E}_1\}}}\!\left[
  \mathsf{Pr}(|h_q|^2 \le \rho \mid \mathbbm{1}_{\{\mathcal{E}_1\}})\right]
  = \left(1 - \frac{\bar{L}}{M}\right)\mathsf{Pr}(|h_{d,q}|^2 \le \rho)
    + \frac{\bar{L}}{M}\,\mathsf{Pr}\!\left(
      \left|h_{d,q} + \frac{M}{\sqrt{\bar{L}}}\gamma^{\ell^*}_{Y,1,q}\right|^2 \le \rho\right)
  = \mathrm{P}_0.$$

#### Explanation of the Discrepancy

In Eq. `(25)`, the quantity $\mathrm{P}_0$ is computed by the law of total probability over the
Bernoulli indicator $\mathbbm{1}_{\{\mathcal{E}_1\}} \sim \mathrm{Ber}(\bar{L}/M)$, which already
includes both the non-alignment branch $\mathbbm{1}_{\{\mathcal{E}_1\}} = 0$ (weight
$1 - \bar{L}/M$, where the effective channel is the direct link $h_{d,q}$ with outage probability
$1 - e^{-\rho/\beta_{d,q}}$) and the alignment branch $\mathbbm{1}_{\{\mathcal{E}_1\}} = 1$ (weight
$\bar{L}/M$, where the effective channel is $h_{d,q} + (M/\sqrt{\bar{L}})\gamma^{\ell^*}_{Y,1,q}$).
Separating $\mathcal{E}_0 = \bigcap_{s=1}^S \mathcal{E}_s^c$ as an additional independent factor in
step `(b)` and Eq. `(24)` introduces an extra factor of
$\mathsf{Pr}(|h_{d,q}|^2 \le \rho) = 1 - e^{-\rho/\beta_{d,q}}$:

1. **Single-IRS case ($S = 1$)**: When $S = 1$, $\mathcal{E}_0 = \mathcal{E}_1^c =
   \{\mathbbm{1}_{\{\mathcal{E}_1\}} = 0\}$, so the exact total-probability outage probability given
   by Eq. `(25)` is $\mathrm{P}_0$ itself (`DistributedIRS.exactBinomialOutageProb_one`), whereas
   Eq. `(21)` multiplies $\mathrm{P}_0$ by $(1 - e^{-\rho/\beta_{d,q}}) \in (0, 1)$, yielding a
   strictly smaller value for all $L, M \ge 1$ and $\rho, \beta_{d,q}, \beta_{r,q} > 0$
   (`DistributedIRS.erratum_thm2_eq21_single_IRS_ne`).
2. **Comparison with the no-alignment ($B = 0$) contribution**: In the channel model Eq. `(20)`, all
   $S$ IRSs share the single direct link $h_{d,q}$, and the number of aligned IRSs is
   $B = \sum_{s=1}^S \mathbbm{1}_{\{\mathcal{E}_s\}} \sim \mathrm{Bin}(S, \bar{L}/M)$ (as in Section
   III, lines 218--234). Conditioning on $B = \mathfrak{s}$ yields the binomial mixture
   `DistributedIRS.exactBinomialOutageProb`. Even the $B = 0$ (no-alignment) term
   $(1 - \bar{L}/M)^S (1 - e^{-\rho/\beta_{d,q}})$ alone can strictly exceed the entire formula
   $(1 - e^{-\rho/\beta_{d,q}})\mathrm{P}_0^S$ of Eq. `(21)` — for example, at
   $S = 1, L = 1, M = 2, \rho = 1, \beta_{d,q} = 1, \beta_{r,q} = 1$, where
   $\mathrm{P}_0 < 1/2 = 1 - \bar{L}/M$
   (`DistributedIRS.erratum_thm2_eq22_no_alignment_lower_bound`).

#### Formal Counterexamples and Formalized Statements

- **Counterexamples**: `DistributedIRS.erratum_thm2_eq21_single_IRS_ne` and
  `DistributedIRS.erratum_thm2_eq22_no_alignment_lower_bound` in
  `Papers/arxiv-2401.08434/OutageProbability.lean`.
- **Formalized statements**: `Papers/arxiv-2401.08434/OutageProbability.lean` formalizes:
  1. The improper integral $\mathcal{I}_0(\rho; c_1, c_2)$ (`DistributedIRS.outageIntegral`), the
     conditional Rayleigh-mixture integral derivation
     (`DistributedIRS.alignedSingleIRSOutage_eq_integral`,
     `DistributedIRS.alignedSingleIRSOutageProb_eq_integral`), and the single-IRS total-probability
     identity Eq. `(25)` (`DistributedIRS.singleIRSOutageFactor_eq_totalProb`) showing
     $0 < \mathrm{P}_0 < 1 - e^{-\rho/\beta_{d,q}} < 1$
     (`DistributedIRS.singleIRSOutageFactor_pos`,
     `DistributedIRS.singleIRSOutageFactor_lt_directOutageProb`,
     `DistributedIRS.singleIRSOutageFactor_lt_one`).
  2. Both the paper's expression $(1 - e^{-\rho/\beta_{d,q}})\mathrm{P}_0^S$
     (`DistributedIRS.outageProbPaper`, Eq. `(21)`) and the $S$-branch diversity product
     $\mathrm{P}_0^S$ (`DistributedIRS.independentBranchOutageProb`), together with their strict
     exponential decrease in $S$ (`DistributedIRS.outageProbPaper_strictAnti`,
     `DistributedIRS.independentBranchOutageProb_strictAnti`) and convergence to $0$ as
     $S \to \infty$ (`DistributedIRS.tendsto_outageProbPaper_atTop`,
     `DistributedIRS.tendsto_independentBranchOutageProb_atTop`).
  3. The exact binomial total-probability outage formula over $B \sim \mathrm{Bin}(S, \bar{L}/M)$ in
     the shared-direct-link model (`DistributedIRS.alignedMultiIRSOutageProb`,
     `DistributedIRS.exactBinomialOutageProb`, `DistributedIRS.exactBinomialOutageProb_one`,
     `DistributedIRS.exactBinomialOutageProb_of_ge`,
     `DistributedIRS.noAlignment_le_exactBinomialOutageProb`).

## Source & Attribution

- **Title**: *Distributed IRSs Always Benefit Every Mobile Operator*
- **Authors**: L. Yashvanth and Chandra R. Murthy (Department of Electrical Communication
  Engineering, Indian Institute of Science, Bengaluru, India)
- **Copyright**: Copyright © 2024 L. Yashvanth and Chandra R. Murthy, retained under the Creative
  Commons Attribution 4.0 International license.
- **Source**: https://arxiv.org/abs/2401.08434 (`arXiv:2401.08434v1`, submitted 2024-01-16, revised
  metadata 2024-07-13); published in *IEEE Wireless Communications Letters*,
  DOI: `10.1109/LWC.2024.3429201` (https://doi.org/10.1109/LWC.2024.3429201).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/, full legal code at
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original work and this adaptation are provided "as-is" and
  without warranties of any kind, as set forth in Section 5 of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2401.08434.lean` and
  `Papers/arxiv-2401.08434/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted from the source preprint `arXiv:2401.08434v1`, translating and
  formalizing its mathematical definitions, theorem statements, and proofs in Lean 4. No endorsement
  by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, propositions, theorems, and proofs of
`arXiv:2401.08434v1` in Lean 4 with standard foundational axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s, zero external `megatheorem`s, and zero open-conjecture
assumptions:

1. **System Model, Uniform Linear Array (ULA) Beamforming, and Optimal IRS Phase Alignment
   (Section II & Section III Eq. `(9)`)**:
   - The $M$-point ULA discrete angle-book $\Phi_M(i) = -1 + 2i / M \in [-1, 1)$
     (`DistributedIRS.angleBook`), the unit-norm ULA array response vector $\mathbf{a}_M(\phi)$
     (`DistributedIRS.arrayVec`), and the $M$-normalized array vector
     $\dot{\mathbf{a}}_M(\phi) = M^{-1/2}\mathbf{a}_M(\phi)$ (`DistributedIRS.normArrayVec`).
   - The $L$-path Saleh--Valenzuela millimeter-wave channel vector (`DistributedIRS.svChannel`), the
     $S$-IRS cascaded downlink effective channel (`DistributedIRS.effectiveChannel`), the conjugate
     Hadamard product identity $\mathbf{a}_M^*(\phi) \odot \mathbf{a}_M^*(\psi) =
     \dot{\mathbf{a}}_M^*(\phi + \psi)$ (`DistributedIRS.hadamard_star_arrayVec`), and the exact
     single-path ($L_1 = L_2 = 1$, Eq. `(7)`) and multipath ($L = L_1 L_2$, Eq. `(8)`) cascaded
     effective channel reductions (`DistributedIRS.effectiveChannel_singlePath`,
     `DistributedIRS.effectiveChannel_multipath`).
   - Unit-modulus IRS phase configurations (`DistributedIRS.IsUnitModulus`), the optimal unit-modulus
     phase configuration $\boldsymbol{\theta}_s^{\mathrm{opt}}$ (`DistributedIRS.optIRSPhase`,
     Eq. `(9)`), coherent combining (`DistributedIRS.norm_effectiveChannel_optIRSPhase`,
     `DistributedIRS.norm_sq_effectiveChannel_optIRSPhase`, Eq. `(13)`), and global maximization of
     the instantaneous spectral efficiency (`DistributedIRS.spectralEfficiency_le_optIRSPhase`,
     Problem `(P1)`).
   - Exact Discrete Fourier Transform (DFT) orthogonality and Parseval energy conservation over the
     $M$-element angle-book (`DistributedIRS.dotProduct_star_normArrayVec_angleBook`,
     `DistributedIRS.sum_norm_sq_dotProduct_normArrayVec_angleBook`).

2. **Ergodic Sum Spectral Efficiency, Pre-Log Scaling Laws, and Distributed IRS System Design
   (Section III, Section III-A, and Section V)**:
   - Exponential channel power density $\beta^{-1} e^{-x/\beta}$ for $\mathcal{CN}(0, \beta)$ links
     (`DistributedIRS.expPowerPDF`), second moment $\mathbb{E}[|Z|^2] = \beta$
     (`DistributedIRS.integral_mul_expPowerPDF_Ioi`), Rayleigh amplitude first moment
     $\mathbb{E}[|Z|] = \frac{\sqrt{\pi}}{2}\sqrt{\beta}$ via $\Gamma(3/2) = \sqrt{\pi}/2$
     (`DistributedIRS.gamma_three_halves`, `DistributedIRS.integral_sqrt_mul_expPowerPDF_Ioi`), and
     cascaded product moments (`DistributedIRS.rayleighMean_mul_rayleighMean`,
     `DistributedIRS.two_mul_rayleigh_mul_cascaded_moment`).
   - **Theorem 1 Part 1 (In-Band Ergodic Sum-SE, Eqs. `(10)`, `(12)`, `(13)`)**: expected optimal
     in-band channel gain `DistributedIRS.inBandExpectedGain`, Term II algebraic identity
     `DistributedIRS.inBand_term_two_eq`, derivation from exponential power density integrals
     `DistributedIRS.inBandExpectedGain_eq_from_expPowerPDF_moments`, measure-theoretic expectation
     `DistributedIRS.integral_norm_sq_effectiveChannel_optIRSPhase`, per-user and round-robin sum-SE
     (`DistributedIRS.inBandErgodicSE`, `DistributedIRS.inBandErgodicSumSE`), and Jensen's
     concavity upper bound (`DistributedIRS.integral_logb_one_add_mul_le`).
   - **Theorem 1 Part 2 (Out-of-Band Ergodic Sum-SE, Eqs. `(11)`, `(14)`--`(18)`)**: uniform
     angle-book alignment probability $L / M$ (`DistributedIRS.card_angleBook_align_eq`,
     `DistributedIRS.uniform_angleBook_align_prob`), binomial alignment PMF
     $\binom{S}{\mathfrak{s}} (L/M)^{\mathfrak{s}} (1 - L/M)^{S - \mathfrak{s}}$
     (`DistributedIRS.binomAlignPMF`, `DistributedIRS.binomAlignPMF_eq_factorial`,
     `DistributedIRS.sum_binomAlignPMF_eq_one`, `DistributedIRS.sum_mul_binomAlignPMF`), conditional
     and rich-multipath expected channel gains (`DistributedIRS.integral_oob_channel_gain_cond`,
     `DistributedIRS.integral_oob_channel_gain_large_L`), per-user and round-robin OOB ergodic
     sum-SE (`DistributedIRS.oobErgodicSE`, `DistributedIRS.oobErgodicSumSE`), boundary agreement at
     $L = M$ (`DistributedIRS.oobErgodicSE_binom_eq_at_L_eq_M`), improvement over the no-IRS direct
     link (`DistributedIRS.logb_direct_le_oobErgodicSE`,
     `DistributedIRS.direct_sum_le_oobErgodicSumSE`), and the discrete Jensen upper bound by the
     $L \ge M$ full-alignment rate (`DistributedIRS.oobErgodicSE_le_fullAlignment`,
     `DistributedIRS.oobErgodicSumSE_le_fullAlignment`).
   - **Asymptotic Pre-Log Scaling & Numerical Analysis Identities (Section III & Section V)**:
     distance-dependent path loss $\beta(d) = C_0 (d_0 / d)^\alpha$ (`DistributedIRS.pathLoss`),
     pre-log scaling factor $\tau = \mathrm{SE} / \log_2 N$ (`DistributedIRS.preLogFactor`), the
     $4\times$ element boost $\log_2(4N) = 2 + \log_2 N$ (`DistributedIRS.logb_two_four_mul`), and
     the asymptotic limits $\tau \to 1$ ($\mathcal{O}(\log_2 N)$ for full-alignment OOB SE,
     `DistributedIRS.tendsto_preLogFactor_oob_fullAlignment`) and $\tau \to 2$
     ($\mathcal{O}(2\log_2 N)$ for in-band SE,
     `DistributedIRS.tendsto_preLogFactor_inBandErgodicSE`).
   - **Proposition 1 (Distributed IRS Design for $\mathcal{O}(\log_2 N)$ OOB Growth, Eq. `(19)`)**:
     critical exponent $\delta^* = \min\{1, \log_N L\}$ (`DistributedIRS.deltaStar`), maximum
     elements per IRS $M^* = N^{\delta^*} = \min(N, L)$ (`DistributedIRS.maxElementsPerIRS`,
     `DistributedIRS.maxElementsPerIRS_eq_min`), minimum IRS count
     $S^* = \lceil N^{1-\delta^*} \rceil$ (`DistributedIRS.minNumIRSs`), Proposition 1
     (`DistributedIRS.prop_oob_snr_linear_N`), and its tightness converse when $S < S^*$
     (`DistributedIRS.lt_elements_of_lt_minNumIRSs`).

3. **Outage Probability Evaluation (Section IV, Theorem 2, Eqs. `(20)`--`(25)`)**:
   - Instantaneous outage event $\|h\|^2 \le \rho$ (`DistributedIRS.IsInOutage`,
     `DistributedIRS.isInOutage_effectiveChannel_multipath_iff`) and direct-link Rayleigh outage
     probability $1 - e^{-\rho/\beta_d}$ (`DistributedIRS.directOutageProb`,
     `DistributedIRS.integral_exp_directOutageProb`).
   - The improper integral
     $\mathcal{I}_0(x; c_1, c_2) = \int_{c_1}^{\infty} \exp(-(x/t + t/c_2))\,\mathrm{d}t$
     (`DistributedIRS.outageIntegral`), its Bochner integrability
     (`DistributedIRS.integrableOn_outageIntegral`), sharp upper and lower bounds
     (`DistributedIRS.outageIntegral_gt`, `DistributedIRS.outageIntegral_lt`), and the conditional
     Rayleigh-mixture integral identity (`DistributedIRS.alignedSingleIRSOutage_eq_integral`).
   - Effective path count $\bar{L} = \min\{L, M\}$ (`DistributedIRS.effectivePaths`), aligned
     single-IRS outage probability (`DistributedIRS.alignedSingleIRSOutageProb`,
     `DistributedIRS.alignedSingleIRSOutageProb_eq_integral`), single-IRS outage factor
     $\mathrm{P}_0 \in (0, 1 - e^{-\rho/\beta_d})$ (`DistributedIRS.singleIRSOutageFactor`,
     `DistributedIRS.singleIRSOutageFactor_eq_totalProb`,
     `DistributedIRS.singleIRSOutageFactor_pos`,
     `DistributedIRS.singleIRSOutageFactor_lt_directOutageProb`), **Theorem 2**
     (`DistributedIRS.outageProbPaper`, `DistributedIRS.independentBranchOutageProb`), strict
     exponential decay in $S$ (`DistributedIRS.outageProbPaper_strictAnti`,
     `DistributedIRS.independentBranchOutageProb_strictAnti`), and convergence to $0$ as
     $S \to \infty$ (`DistributedIRS.tendsto_outageProbPaper_atTop`,
     `DistributedIRS.tendsto_independentBranchOutageProb_atTop`), alongside the exact binomial
     total-probability outage law (`DistributedIRS.exactBinomialOutageProb`).

## Section-to-Module Mapping

| Paper Section / Result | Lean 4 Module | Key Declarations |
|:--- |:--- |:--- |
| Section II, Eqs. `(1)`--`(8)` (System Model, ULA Angle-Book, Saleh--Valenzuela & Cascaded Channels) | `Papers/arxiv-2401.08434/ArrayBeamforming.lean` | `DistributedIRS.angleBook`, `DistributedIRS.arrayVec`, `DistributedIRS.normArrayVec`, `DistributedIRS.svChannel`, `DistributedIRS.effectiveChannel`, `DistributedIRS.hadamard_star_arrayVec`, `DistributedIRS.effectiveChannel_singlePath`, `DistributedIRS.effectiveChannel_multipath` |
| Section II Problem `(P1)` & Section III Eq. `(9)`, Eq. `(13)` (Optimal IRS Phase Alignment & DFT Beamforming) | `Papers/arxiv-2401.08434/ArrayBeamforming.lean` | `DistributedIRS.IsUnitModulus`, `DistributedIRS.optIRSPhase`, `DistributedIRS.isUnitModulus_optIRSPhase`, `DistributedIRS.optIRSPhase_eq_div`, `DistributedIRS.norm_effectiveChannel_optIRSPhase`, `DistributedIRS.norm_sq_effectiveChannel_optIRSPhase`, `DistributedIRS.spectralEfficiency_le_optIRSPhase`, `DistributedIRS.dotProduct_star_normArrayVec_angleBook`, `DistributedIRS.sum_norm_sq_dotProduct_normArrayVec_angleBook` |
| Section III, Theorem 1, Eqs. `(10)`--`(18)` (In-Band & OOB Ergodic Sum Spectral Efficiency) | `Papers/arxiv-2401.08434/ErgodicSpectralEfficiency.lean` | `DistributedIRS.inBandExpectedGain`, `DistributedIRS.inBandExpectedGain_eq_from_expPowerPDF_moments`, `DistributedIRS.integral_norm_sq_effectiveChannel_optIRSPhase`, `DistributedIRS.inBandErgodicSE`, `DistributedIRS.inBandErgodicSumSE`, `DistributedIRS.integral_logb_one_add_mul_le`, `DistributedIRS.uniform_angleBook_align_prob`, `DistributedIRS.binomAlignPMF`, `DistributedIRS.integral_oob_channel_gain_cond`, `DistributedIRS.integral_oob_channel_gain_large_L`, `DistributedIRS.oobErgodicSE`, `DistributedIRS.oobErgodicSumSE` |
| Section III-A, Proposition 1, Eq. `(19)` (Distributed IRS System Design for $\mathcal{O}(\log_2 N)$ OOB Growth) | `Papers/arxiv-2401.08434/ErgodicSpectralEfficiency.lean` | `DistributedIRS.deltaStar`, `DistributedIRS.maxElementsPerIRS`, `DistributedIRS.minNumIRSs`, `DistributedIRS.maxElementsPerIRS_eq_min`, `DistributedIRS.prop_oob_snr_linear_N`, `DistributedIRS.lt_elements_of_lt_minNumIRSs` |
| Section IV, Theorem 2, Eqs. `(20)`--`(25)` (OOB Outage Probability & Exponential Decay in $S$) | `Papers/arxiv-2401.08434/OutageProbability.lean` | `DistributedIRS.IsInOutage`, `DistributedIRS.directOutageProb`, `DistributedIRS.outageIntegral`, `DistributedIRS.alignedSingleIRSOutage_eq_integral`, `DistributedIRS.alignedSingleIRSOutageProb`, `DistributedIRS.singleIRSOutageFactor`, `DistributedIRS.singleIRSOutageFactor_eq_totalProb`, `DistributedIRS.outageProbPaper`, `DistributedIRS.outageProbPaper_strictAnti`, `DistributedIRS.tendsto_outageProbPaper_atTop`, `DistributedIRS.exactBinomialOutageProb` |
| Section V (Large-Scale Path Loss & Pre-Log Scaling Laws) | `Papers/arxiv-2401.08434/ErgodicSpectralEfficiency.lean` | `DistributedIRS.pathLoss`, `DistributedIRS.preLogFactor`, `DistributedIRS.logb_two_four_mul`, `DistributedIRS.tendsto_preLogFactor_oob_fullAlignment`, `DistributedIRS.tendsto_preLogFactor_inBandErgodicSE` |
