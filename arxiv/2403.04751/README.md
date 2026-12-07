# Noise-Mitigated Randomized Measurements and Self-Calibrating Shadow Estimation (`arXiv:2403.04751v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of E. Onorati, J. Kitzinger, J. Helsen, M. Ioannou, A. H. Werner, I. Roth,
and J. Eisert, *Noise-mitigated randomized measurements and self-calibrating shadow estimation*,
`arXiv:2403.04751v1` (`RobustShadowPRLFinal.tex`).

## Formalization Notes

This document records the statement discrepancies identified when formalizing
E. Onorati, J. Kitzinger, J. Helsen, M. Ioannou, A. H. Werner, I. Roth, and J. Eisert,
*Noise-mitigated randomized measurements and self-calibrating shadow estimation*,
`arXiv:2403.04751v1` (`RobustShadowPRLFinal.tex`).
All three items below are local typographical or algebraic discrepancies in compiled statements
whose intended mathematical conclusions are proved in full in the paper's derivations and
formalized with both concrete counterexamples to the literal printed expressions and sharp
amended theorems under standard Lean axioms.

---

### 1. Lemma 3 (`shadow_dihedral_fitting_model`, `RobustShadowPRLFinal.tex:1721`)

- **Literal printed statement (`RobustShadowPRLFinal.tex:1719-1722`)**:
  $$\mathcal{Q}(m+1) = \langle\!\langle E | \Pi_Z | \rho \rangle\!\rangle \, \lambda_Z(\Lambda)^{m+1}.$$
- **Note**: The projector $\Pi_Z$ in the displayed equation at line 1721 is a typographical
  slip for the adjoint-irrep projector $\Pi_{\mathrm{adj}} = \mathbb{1} - \Pi_{\mathrm{triv}}$.
  Both the main text at Eq. (14) (`RobustShadowPRLFinal.tex:344`) and the final line of the
  paper's own proof at `RobustShadowPRLFinal.tex:1767` write
  $\langle\!\langle E | \Pi_{\mathrm{adj}} | \rho \rangle\!\rangle \, \lambda_Z(\Lambda)^{m+1}$.
  Because the initial gate $c$ is drawn from the full Clifford group $\mathcal{C}$, the
  first-step Clifford twirl projects onto $\Pi_{\mathrm{triv}}$ and $\Pi_{\mathrm{adj}}$
  (`RobustShadowPRLFinal.tex:1760-1762`), and the filter $(d+1)\Pi_{\mathrm{adj}}$ annihilates
  $\Pi_{\mathrm{triv}}$ while acting as the identity on $\Pi_{\mathrm{adj}}$ (including the
  off-diagonal $X/Y$ Pauli sectors in $\Pi_{\mathrm{adj}} - \Pi_Z$).
- **Counterexample (`Papers.arxiv_2403_04751.shadow_dihedral_fitting_model_literal_counterexample`)**:
  On $n = 1$ qubit (`Fin 1`) with the noiseless identity channel $\Lambda = \mathrm{id}$,
  input state $\rho = |+\rangle\!\langle +|$, and POVM effect $E = |+\rangle\!\langle +|$,
  we have $\Pi_Z(\rho) = 0$ so the literal formula gives $0$ for every $m \ge 0$, whereas the
  true expectation is $\mathcal{Q}_{\mathrm{avg}}(m+1) = \langle\!\langle E | \Pi_{\mathrm{adj}} | \rho \rangle\!\rangle = 1/2 \neq 0$.
- **Adjusted formulation (`Papers.arxiv_2403_04751.shadow_dihedral_fitting_model`)**:
  For every $n \ge 1$, every $m \in \mathbb{N}$, every trace-preserving superoperator $\Lambda$,
  and all matrices $E, \rho$,
  $$\mathcal{Q}_{\mathrm{avg}}(m+1) = \langle\!\langle E | \Pi_{\mathrm{adj}} | \rho \rangle\!\rangle \, \lambda_Z(\Lambda)^{m+1}.$$

---

### 2. Lemma 9 (`ex:amp_damp_noise`, `RobustShadowPRLFinal.tex:2133`)

- **Literal printed statement (`RobustShadowPRLFinal.tex:2133`)**:
  $$\lambda_Z(\Lambda_{\mathrm{AD}}) = \frac{d + (2 - p + (p - 1)\gamma)^n - (2 - p)^n - 1}{d - 1}, \qquad d = 2^n.$$
- **Note**: In the derivation at `RobustShadowPRLFinal.tex:2160`, when summing
  $\langle b | \Lambda_{\mathrm{AD}}(|b\rangle\!\langle b|) | b \rangle$ over $b \in \{0,1\}^n$
  for subsets of $k$ damped qubits and $n - k$ error-free qubits, each error-free qubit
  contributes $\sum_{b_i \in \{0,1\}} \langle b_i | b_i \rangle^2 = 2$, yielding an overall
  factor $2^{n-k}$ on the $k$-damped term:
  $$\sum_{b \in \{0,1\}^n} \langle b | \Lambda_{\mathrm{AD}}(|b\rangle\!\langle b|) | b \rangle
    = \sum_{k=0}^n \binom{n}{k} p^{n-k} (1 - p)^k 2^{n-k} (2 - \gamma)^k
    = \bigl(2p + (1 - p)(2 - \gamma)\bigr)^n = \bigl(2 - (1 - p)\gamma\bigr)^n.$$
  Line 2160 omits the factor $2^{n-k}$ inside the binomial sum (while keeping $2^n$ only in the
  split first term), which introduces the spurious terms $d - (2 - p)^n$ for $n \ge 2$ (for
  $n = 1$ the two expressions coincide).
- **Counterexample (`Papers.arxiv_2403_04751.lemma_ampDamp_literal_lambdaZ_counterexample`)**:
  On $n = 2$ qubits (`Fin 2`, $d = 4$) with $p = 1/2$ and $\gamma = 1$, $\Lambda_{\mathrm{AD}}$
  is a valid quantum channel (`IsQuantumChannel`) whose true $Z$-parameter is
  $\lambda_Z(\Lambda_{\mathrm{AD}}) = ((3/2)^2 - 1)/3 = 5/12$, whereas the literal expression
  at line 2133 evaluates to $(4 + 1^2 - (3/2)^2 - 1)/3 = 7/12 \neq 5/12$.
- **Adjusted formulation (`Papers.arxiv_2403_04751.lambdaZ_ampDampChannel`)**:
  For every $n \ge 1$, every $p \in \mathbb{R}$, and every $\gamma \in [0, 1]$,
  $$\lambda_Z(\Lambda_{\mathrm{AD}}) = \frac{(2 - (1 - p)\gamma)^n - 1}{d - 1}.$$
  (The companion formula for $\lambda_{\mathrm{adj}}(\Lambda_{\mathrm{AD}})$ at
  `RobustShadowPRLFinal.tex:2137` is exact and is formalized unchanged in
  `Papers.arxiv_2403_04751.lambdaAdj_ampDampChannel`.)

---

### 3. Theorem 12 (`app:variance`, `RobustShadowPRLFinal.tex:2379`)

- **Literal printed statement (`RobustShadowPRLFinal.tex:2377-2380`)**:
  $$\mathrm{Var}[\hat{\xi}] \le \frac{(2^n + 1)2^{2n - 1}}{\lambda_{\mathrm{RB}}^2(\mathrm{adj})(2^n - 1)(2^{2n} - 4)} \bigl(\mathrm{Tr}^2[O] + \mathrm{Tr}[O^2]\bigr).$$
- **Note**:
  1. In the derivation (`RobustShadowPRLFinal.tex:2416-2419`), line 2416 sums over all $6$
     permutations $\pi \in \mathcal{S}_3$ ($1$ identity, $1$ swap $(12)$, $2$ transpositions
     $(13),(23)$, and $2$ three-cycles $(123),(132)$), and line 2419 inaccurately introduces a
     spurious factor $1/6$ in front of the sum, making the printed upper bound $6$ times too
     small.
  2. In addition, the rational prefactor contains $(2^{2n} - 4)$ in the denominator, which
     vanishes at $n = 1$ ($2^2 - 4 = 0$, formalized in
     `Papers.arxiv_2403_04751.theorem_globalClifford_variance_literal_denom_zero_fin1`), so
     the rational form tacitly requires $n \ge 2$ (and line 2409 also omits the $\Pi_{\mathrm{triv}}$
     component of $\hat{\mathcal{M}}_{\mathrm{adj}}^{-1}$, though $\Pi_{\mathrm{triv}}(O)$ shifts
     $\hat{\xi}$ by a constant and leaves $\mathrm{Var}[\hat{\xi}]$ invariant).
- **Counterexample (`Papers.arxiv_2403_04751.theorem_globalClifford_variance_literal_counterexample`)**:
  On $n = 3$ qubits (`Fin 3`, $d = 8$) under the noiseless identity channel $\Lambda = \mathrm{id}$
  ($\lambda_{\mathrm{adj}}(\mathrm{id}) = 1$), with observable $O = |0\rangle\!\langle 0|$
  ($\mathrm{Tr}[O] = 1$, $\mathrm{Tr}[O^2] = 1$) and input state $\rho = |0\rangle\!\langle 0|$,
  the exact single-round variance is $\mathrm{Var}[\hat{\xi}] = 7/5 = 49/35$, whereas the
  literal right-hand side of `RobustShadowPRLFinal.tex:2379` evaluates to
  $\frac{9 \cdot 32}{1^2 \cdot 7 \cdot 60}(1 + 1) = 48/35 < 7/5$.
- **Adjusted formulations**:
  - `Papers.arxiv_2403_04751.theorem_globalClifford_variance_sharp` and
    `Papers.arxiv_2403_04751.theorem_globalClifford_variance_trace_sq`: for **all** $n \ge 1$
    (`[Nonempty ι]`), any quantum channel $\Lambda$, any Hermitian observable $O$, and any
    density matrix $\rho$,
    $$\mathrm{Var}[\hat{\xi}] \le \frac{3}{\lambda_{\mathrm{adj}}(\Lambda)^2} \mathrm{Re}\,\mathrm{Tr}\!\left(\Pi_{\mathrm{adj}}(O)^2\right) \le \frac{3}{\lambda_{\mathrm{adj}}(\Lambda)^2} \mathrm{Re}\,\mathrm{Tr}(O^2).$$
  - `Papers.arxiv_2403_04751.theorem_globalClifford_variance_rational_repaired`: for all
    $n \ge 2$, restoring the missing factor of $6$ yields
    $$\mathrm{Var}[\hat{\xi}] \le \frac{6(2^n + 1)2^{2n - 1}}{\lambda_{\mathrm{adj}}(\Lambda)^2(2^n - 1)(2^{2n} - 4)} \bigl((\mathrm{Re}\,\mathrm{Tr}[O])^2 + \mathrm{Re}\,\mathrm{Tr}[O^2]\bigr).$$

## Source & Attribution

- **Title:** Noise-mitigated randomized measurements and self-calibrating shadow estimation
- **Authors:** E. Onorati, J. Kitzinger, J. Helsen, M. Ioannou, A. H. Werner, I. Roth, J. Eisert
- **Copyright:** Copyright © 2024 the author(s)
- **Source:** [https://arxiv.org/abs/2403.04751](https://arxiv.org/abs/2403.04751) (`arXiv:2403.04751v1`)
- **Source Paper License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties:** The original work is provided without warranties of any kind
  (see Section 5 of `CC BY 4.0`, [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice:** This Lean 4 formalization (`Papers/arxiv_2403_04751.lean`,
  `Papers/arxiv_2403_04751/*.lean`, and reusable unitary-design library modules in
  `PaperLib/InformationTheory/UnitaryDesign/`) and accompanying documentation (`README.md`,
  `## Formalization Notes`) constitute an AI-generated adaptation of the `arXiv:2403.04751v1` preprint in which
  all mathematical definitions, statements, and proofs are translated and formalized in Lean 4.
  No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all analytical definitions, calibration protocols, noise-model
calculations, and sample-complexity variance bounds in `arXiv:2403.04751v1` under standard
Lean axioms (with zero `sorry`s and zero external megatheorem axioms), including the full proof
that the multi-qubit Clifford group is a unitary $3$-design (Webb / Zhu) and the exact $3$-copy
Haar/Clifford shadow second-moment bound $\le 3\,\mathrm{Tr}(O^2)$.

Three local typographical/algebraic discrepancies in compiled statements (Lemma 3, Lemma 9,
and Theorem 12) are documented in [Formalization Notes](#formalization-notes) and resolved via both concrete
counterexamples to the literal printed expressions and sharp amended theorems:

1. **Lemma 3 (`shadow_dihedral_fitting_model`, `RobustShadowPRLFinal.tex:1721`)**: literal
   $\Pi_Z$ vs. intended $\Pi_{\mathrm{adj}}$ (proved in `shadow_dihedral_fitting_model` with
   `1`-qubit counterexample `shadow_dihedral_fitting_model_literal_counterexample`).
2. **Lemma 9 (`ex:amp_damp_noise`, `RobustShadowPRLFinal.tex:2133`)**: omitted $2^{n-k}$ factor in
   $\lambda_Z(\Lambda_{\mathrm{AD}})$ (proved in `lambdaZ_ampDampChannel` with `2`-qubit
   counterexample `lemma_ampDamp_literal_lambdaZ_counterexample`).
3. **Theorem 12 (`app:variance`, `RobustShadowPRLFinal.tex:2379`)**: spurious $1/6$ factor and
   tacit $n \ge 2$ condition (proved in `theorem_globalClifford_variance_sharp`,
   `theorem_globalClifford_variance_trace_sq`, and
   `theorem_globalClifford_variance_rational_repaired`, with `3`-qubit counterexample
   `theorem_globalClifford_variance_literal_counterexample` showing $7/5 > 48/35$).

Numerical simulation figures (`main_numerics.pdf`, `5q_local_depol.pdf`, `5q_bitflip.pdf`,
`5q_ampdamp.pdf`, `gate_dependence.pdf`) and qualitative gate-dependent discussions in Appendix E
and Appendix F (`RobustShadowPRLFinal.tex:2462-2510`) contain empirical Qiskit/Cirq simulation
plots rather than formal theorem statements.

## Module Structure

- [`Papers/arxiv_2403_04751.lean`](Papers/arxiv_2403_04751/): top-level umbrella module exporting
  all paper declarations in `namespace Papers.arxiv_2403_04751`.
- [`Papers/arxiv_2403_04751/Defs.lean`](Papers/arxiv_2403_04751/Defs.lean): Hilbert–Schmidt inner product `hsInner`,
  gate-independent noisy implementation `noisyImpl`, non-commutative Fourier transform
  `fourierTransformAd`, decay parameters `lambdaTriv`, `lambdaZ`, `lambdaAdj`, `lambdaOrt`,
  ideal/physical/calibrated frame operators, and **Lemma 1** (`lemma_diff_uncalibrated_inv`).
- [`Papers/arxiv_2403_04751/CNOTDihedralCalibration.lean`](Papers/arxiv_2403_04751/CNOTDihedralCalibration.lean):
  random-sequence subgroup twirls (`rbSequence_avg_eq_channelTwirl_pow`,
  `rbSequence_avg_dephasing_eq`), **Lemma 2** (`lemma_cnotDihedral_rb_exact`,
  `lemma_cnotDihedral_rb_fitting_model`), **Lemma 4** (`lemma_circuit_M_estimator`,
  `calibratedCircuitShadow_unbiased`), and **Lemma 3** (`shadow_dihedral_fitting_model` and
  `shadow_dihedral_fitting_model_literal_counterexample`).
- [`Papers/arxiv_2403_04751/CliffordCalibration.lean`](Papers/arxiv_2403_04751/CliffordCalibration.lean): **Lemma 5**
  (`lemma_diff_calibrated_inv`, `lemma_diff_calibrated_inv_trace`,
  `cliffordCircuitPhysicalFrameOp_eq`, `selfCalibrated_clifford_bias`), $n$-qubit product channels
  (`tensorChannel`), **Lemmas 6–9** (global depolarizing, local depolarizing, bit-flip, and
  amplitude damping noise channels), and **Lemma 10** (`lemma_localClifford_frameOp`,
  `lemma_localClifford_coeff_eq`, `localFidelityParam_eq_coeff`, `superopTrace_localProbeOp_sq`,
  `localCalibratedFrameOp_agrees_on_support`).
- [`Papers/arxiv_2403_04751/VarianceBounds.lean`](Papers/arxiv_2403_04751/VarianceBounds.lean): **Theorem 11**
  (`theorem_cnotDihedral_variance`, `calibratedCircuitShadowVariance_le`) and **Theorem 12**
  (`theorem_globalClifford_variance_sharp`, `theorem_globalClifford_variance_trace_sq`,
  `theorem_globalClifford_variance_rational_repaired`,
  `theorem_globalClifford_variance_literal_counterexample`).

Reusable paper-independent unitary-design foundations are formalized in `PaperLib`:
- `PaperLib.InformationTheory.UnitaryDesign.CliffordGroup` (multi-qubit Clifford, local
  Clifford, and CNOT-dihedral subgroups, finiteness, and Pauli conjugation)
- `PaperLib.InformationTheory.UnitaryDesign.CliffordTwirl` (superoperator trace, channel
  twirls, irrep projectors, and Clifford/CNOT-dihedral/local-Clifford twirl formulas)
- `PaperLib.InformationTheory.UnitaryDesign.CliffordThreeDesign` (symplectic $6$-orbit
  commutant decomposition and proof that the $n$-qubit Clifford group is a unitary $3$-design)
- `PaperLib.InformationTheory.UnitaryDesign.ShadowSecondMoment` (exact $3$-copy Haar/Clifford
  shadow second-moment identity and $\le 3\,\mathrm{Tr}(O^2)$ bound)

## Statement Correspondence

| Paper Reference (`RobustShadowPRLFinal.tex`) | Lean Declaration (`Papers.arxiv_2403_04751.*`) |
|:--- |:--- |
| Preliminaries & Assumption (`app:notation`, L1415–1454) | `hsInner`, `noisyImpl`, `fourierTransformAd`, `fourierTransformAd_noisyImpl_eq_channelTwirl` |
| Ideal & physical frame operators (`eq:uncalibrated_frame`, `eq_app:natM`, `eq:lambda_Z`, L1501–1573) | `lambdaTriv`, `lambdaZ`, `lambdaAdj`, `lambdaOrt`, `idealFrameOp`, `idealFrameOp_clifford`, `physicalFrameOp`, `physicalFrameOp_clifford`, `calibratedFrameOp`, `calibratedFrameOpInv` |
| **Lemma 1** (`lemma:diff_uncalibrated_inv`, L1577–1586) | `lemma_diff_uncalibrated_inv` |
| **Lemma 2** (`app:RB_dihedral`, L1632–1657) | `cnotDihedralRBSurvival`, `lemma_cnotDihedral_rb_exact`, `lemma_cnotDihedral_rb_fitting_model`, `cnotDihedralOrtProj_single_zero` |
| **Lemma 3** (`shadow_dihedral_fitting_model`, L1716–1776) | `shadowDihedralSurvival`, `shadow_dihedral_fitting_model`, `shadow_dihedral_fitting_model_literal_counterexample` |
| **Lemma 4** (`lemma:circuit_M_estimator`, L1727–1800) | `circuitPhysicalFrameOp`, `lemma_circuit_M_estimator`, `calibratedCircuitShadow`, `calibratedCircuitShadow_unbiased` |
| **Lemma 5** (`thm:diff_calibrated_inv_app`, `eq:self-calibrated_Clifford`, L1891–1918) | `lemma_diff_calibrated_inv`, `lemma_diff_calibrated_inv_trace`, `lambdaZ_div_lambdaAdj_sub_one`, `cliffordCircuitPhysicalFrameOp_eq`, `selfCalibrated_clifford_bias` |
| **Lemma 6** (Global depolarizing noise, L1976–2000) | `globalDepolarizingChannel`, `superopTrace_globalDepolarizingChannel`, `lambdaZ_globalDepolarizingChannel`, `lambdaAdj_globalDepolarizingChannel`, `lemma_global_depolarizing_calibration` |
| **Lemma 7** (Local depolarizing noise, `eq:local_depol_values`, L2016–2060) | `localDepolarizingChannel`, `lambdaZ_localDepolarizingChannel`, `lambdaAdj_localDepolarizingChannel`, `lemma_local_depolarizing_bias` |
| **Lemma 8** (Bit-flip noise, L2074–2112) | `bitFlipChannel`, `lambdaZ_bitFlipChannel`, `lambdaAdj_bitFlipChannel`, `lemma_bitFlip_bias` |
| **Lemma 9** (Amplitude damping noise, `ex:amp_damp_noise`, L2130–2181) | `ampDampChannel`, `lambdaZ_ampDampChannel`, `lambdaAdj_ampDampChannel`, `lemma_ampDamp_literal_lambdaZ_counterexample` |
| **Lemma 10** (`sec:local_Clifford`, `eq:natM_local_Clifford`, `coeff_c_w`, L2194–2285) | `localCliffordCoeff`, `localProbeOp`, `localFidelityParam`, `localCalibratedFrameOp`, `lemma_localClifford_frameOp`, `lemma_localClifford_coeff_eq`, `localProbeOp_eq`, `localFidelityParam_eq_coeff`, `superopTrace_localProbeOp_sq`, `localCalibratedFrameOp_agrees_on_support` |
| **Theorem 11** (`app:variance_dihedral`, L2348–2366) | `cnotDihedralFilteredSample`, `cnotDihedralFilteredVariance`, `theorem_cnotDihedral_variance`, `calibratedCircuitShadowVariance`, `calibratedCircuitShadowVariance_le` |
| **Theorem 12** (`app:variance`, L2374–2458) | `globalCliffordSample`, `globalCliffordVariance`, `theorem_globalClifford_variance_sharp`, `theorem_globalClifford_variance_trace_sq`, `theorem_globalClifford_variance_rational_repaired`, `theorem_globalClifford_variance_literal_denom_zero_fin1`, `theorem_globalClifford_variance_literal_counterexample` |
