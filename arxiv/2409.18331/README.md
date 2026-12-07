# Designing Sparse AC False Data Injection Attack (`arXiv:2409.18331v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohammadreza Iranpour and Mohammad Rasoul Narimani, *"Designing Sparse AC
False Data Injection Attack"*, `arXiv:2409.18331v1` (`main.tex`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies and minor notation observations identified
while formalizing Mohammadreza Iranpour and Mohammad Rasoul Narimani, *"Designing Sparse AC False
Data Injection Attack"*, `arXiv:2409.18331v1` (`main.tex`). All
counterexamples below are formally proved in Lean 4 on passive $\Pi$-circuit networks satisfying
all standing operational assumptions of the paper.

### 1. Scalar Norm Bars in Displayed Attack Equation (1)

- **Source reference**: Section II (`\label{sec:AC design}`, `main.tex` lines 163–169), Equation (1).
- **Note**: The derivation at line 163 writes $r_{\mathrm{attack}} = r + a - h(x_{\mathrm{attack}}) + h(x)$
  and concludes that $r_{\mathrm{attack}} = r$ when $a = h(x_{\mathrm{attack}}) - h(x)$. However,
  displayed Equation (1) at line 167 writes
  $$a = \| h(x_{\mathrm{attack}}) - h(x) \|,$$
  wrapping the difference in norm bars, before Equation (4) (`\label{eq:attack_vector_final}`,
  lines 271–278) reverts to signed componentwise differences
  $[\tilde{P}_{ml} - P_{ml}, \tilde{Q}_{ml} - Q_{ml}, \tilde{P}_m - P_m, \tilde{Q}_m - Q_m, \tilde{V}_m \angle \tilde{\theta}_m - V_m \angle \theta_m]^T$.
  For vector-valued measurement maps $h : X \to Z$, $\|h(x_{\mathrm{attack}}) - h(x)\|$ is a
  nonnegative real scalar rather than an element of $Z$; even on a scalar channel $h : X \to \mathbb{R}$,
  $|h(x_{\mathrm{attack}}) - h(x)|$ coincides with $h(x_{\mathrm{attack}}) - h(x)$ and preserves the
  residual if and only if $h(x) \le h(x_{\mathrm{attack}})$.
- **Formalization & Counterexample**:
  - `Papers.arxiv_2409_18331.stealthAttackVector` formalizes the signed difference
    $a = h(x_{\mathrm{attack}}) - h(x)$ and proves exact residual invariance
    (`attackedResidual_eq_measurementResidual_iff`) and BDD stealthiness
    (`passesBDD_attacked_stealthAttackVector_iff`).
  - `Papers.arxiv_2409_18331.attackVectorNorm_eq_stealthAttackVector_iff` and
    `Papers.arxiv_2409_18331.isBadDataDetected_attackVectorNorm_of_lt` characterize the literal
    norm expression, and `Papers.arxiv_2409_18331.erratum1_literal_eq1_acGrid_counterexample`
    exhibits a passive two-bus $\Pi$-circuit attack satisfying all voltage, angle-difference, and
    fixed-boundary bounds where `stealthAttackVector` passes BDD whereas `attackVectorNorm`
    triggers `IsBadDataDetected` on both PMU voltage magnitude and branch active power flow.

### 2. Internal Shunt and Branch Ohmic Losses in Zonal Active-Power Sum Balance

- **Source reference**: Section II (`\label{sec:AC design}`, `main.tex` line 175).
- **Note**: Line 175 states that inter-regional power transfers between the attack area and
  normal area remain equivalent during an FDI attack and that *"the algebraic sum of generated and
  consumed power within the attack zone must be preserved."* Under locked boundary and exterior
  states (`IsOutsideInteriorFixed`), inter-regional tie-line transfers indeed remain invariant
  (`interRegionalActiveTransfer_eq`), so the change in $\sum_{i \in \mathcal{B}_A} P_i$ equals the
  change in interior nodal shunt dissipation plus internal branch Ohmic losses:
  $$\sum_{i \in \mathcal{B}_A} (\tilde{P}_i - P_i)
    = \sum_{i \in \mathcal{B}_A \setminus \partial \mathcal{B}_A} g_{\mathrm{sh},i}(\tilde{V}_i^2 - V_i^2)
      + \sum_{e \in \mathcal{L}_A} g_e \Bigl(|\tilde{u}_{\mathrm{src}(e)} - \tilde{u}_{\mathrm{dst}(e)}|^2 - |u_{\mathrm{src}(e)} - u_{\mathrm{dst}(e)}|^2\Bigr).$$
  This sum is preserved identically in lossless networks ($g_{\mathrm{sh},i} = 0$ on interior buses
  and $g_e = 0$ on attack-zone branches), whereas in lossy AC networks ($g_e > 0$) modifying
  interior bus voltages changes internal Ohmic losses and therefore shifts the zonal sum of nodal
  active power injections.
- **Formalization & Counterexample**:
  - `Papers.arxiv_2409_18331.sum_zoneBuses_nodalActiveInj_sub` proves the exact zonal active-power
    balance identity, and `Papers.arxiv_2409_18331.sum_zoneBuses_nodalActiveInj_eq_of_lossless`
    proves exact preservation in the lossless regime.
  - `Papers.arxiv_2409_18331.sum_zoneBuses_nodalActiveInj_ne_on_shuntCounterexample` exhibits a
    passive $\Pi$-circuit attack where inter-regional active tie-line transfer is invariant yet
    $\sum_{i \in \mathcal{B}_A} \tilde{P}_i \neq \sum_{i \in \mathcal{B}_A} P_i$.

### 3. Omission of Nodal Shunt Admittance Increments in Equations (3a)–(3b)

- **Source reference**: Section III (`\label{sec:sparse AC design}`, `main.tex` lines 260–263),
  Equations (3a)–(3b).
- **Note**: Equations (2g)–(2h) (`\label{eq:active_injection}`, lines 218–220) include nodal shunt terms $g_{\mathrm{sh},i}\tilde{V}_i^2$
  and $-b_{\mathrm{sh},i}\tilde{V}_i^2$ in nodal active and reactive power balance. However, the
  post-attack injection update formulas in Equations (3a)–(3b) write
  $$\tilde{P}_m = P_m + \sum_{(m,l) \in \mathcal{L}_A} (\tilde{P}_{m,l} - P_{m,l}),
    \qquad
    \tilde{Q}_m = Q_m + \sum_{(m,l) \in \mathcal{L}_A} (\tilde{Q}_{m,l} - Q_{m,l}),$$
  omitting the nodal shunt increments $g_{\mathrm{sh},m}(\tilde{V}_m^2 - V_{m,\mathrm{fix}}^2)$ and
  $-b_{\mathrm{sh},m}(\tilde{V}_m^2 - V_{m,\mathrm{fix}}^2)$. Whenever an interior non-zero
  injection bus carries a nonzero nodal shunt admittance (such as a shunt capacitor bank) and its
  voltage magnitude changes ($\tilde{V}_m \neq V_{m,\mathrm{fix}}$), Equations (3a)–(3b) disagree
  with the AC nodal injection equations (2g)–(2h) and thus fail residual invariance in Equation (4).
- **Formalization & Counterexample**:
  - `Papers.arxiv_2409_18331.repairedPostAttackActiveInj` and
    `Papers.arxiv_2409_18331.repairedPostAttackReactiveInj` include the nodal shunt increments and
    satisfy exact AC nodal balance unconditionally (`repairedPostAttackActiveInj_eq_nodalActiveInj`,
    `repairedPostAttackReactiveInj_eq_nodalReactiveInj`).
  - `Papers.arxiv_2409_18331.literalPostAttackActiveInj_eq_nodalActiveInj_iff` and
    `Papers.arxiv_2409_18331.literalPostAttackReactiveInj_eq_nodalReactiveInj_iff` characterize
    when literal Equations (3a)–(3b) hold ($g_{\mathrm{sh},m}(\tilde{V}_m^2 - V_{m,\mathrm{fix}}^2) = 0$
    and $b_{\mathrm{sh},m}(\tilde{V}_m^2 - V_{m,\mathrm{fix}}^2) = 0$), and
    `Papers.arxiv_2409_18331.erratum3_literal_eq3_shunt_counterexample` constructs a passive
    $\Pi$-circuit grid with shunt susceptance $b_{\mathrm{sh},2} = 1/2$ where literal Equation (3b)
    differs from the exact post-attack reactive injection by $-41/800$.

### 4. Minor Notation Notes in Equations (2i)–(2l) and Section IV

- **Source reference**: Section III, Equations (2i)–(2l) (`main.tex` lines 221–229), and Section IV
  (`main.tex` line 302).
- **Notes**:
  1. In Equations (2i)–(2l), the displayed branch flow equations for line $(l, m)$ print $V_m$ and
     $\theta_m$ without tildes while printing $\tilde{V}_l$ and $\tilde{\theta}_l$ with tildes,
     even though line 247 defines $\tilde{V}_l(\tilde{V}_m)$ and $\tilde{\theta}_l(\tilde{\theta}_m)$
     as the post-attack voltage magnitudes and angles at both endpoints $l$ and $m$. The
     formalization evaluates post-attack branch flows at `(vTilde, θTilde)` at both endpoints.
  2. In Section IV, line 302 lists the boundary buses of the 21-bus IEEE 57-bus attack zone as
     `20, 27, 38, 38, and 56` (repeating `38`), whereas line 393 and Tables I–II list the four
     distinct boundary buses `{20, 27, 38, 56}`.

## Source & Attribution

- **Title**: *Designing Sparse AC False Data Injection Attack*
- **Author(s)**: Mohammadreza Iranpour, Mohammad Rasoul Narimani
- **Copyright**: Copyright © 2024 Mohammadreza Iranpour, Mohammad Rasoul Narimani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.18331 (`arXiv:2409.18331v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

All results are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on top of single-phase polar AC $\Pi$-circuit power flow networks
(`Optimization.PolarPowerFlow.PiCircuitGrid`) and Balas conditional fixed-or-box disjunctive
linearizations (`Optimization.IsConditionalBox`, `Optimization.IsConditionalSymBox`,
`Optimization.binarySelectionSum`).

1. **Nonlinear State Estimation & Bad Data Detection (`Papers.arxiv_2409_18331.StateEstimation`)**:
   - General residual decomposition `r_attack = r + a - (h x_attack - h x)` over arbitrary additive
     groups (`attackedResidual_eq_residual_add_sub`), residue-based Bad Data Detection (`PassesBDD`,
     `IsBadDataDetected`), exact residual invariance iff `a = stealthAttackVector h x xAttack`
     (`attackedResidual_eq_measurementResidual_iff`), perturbation norm bounds for imperfect
     attacks (`norm_attackedResidual_le`), and linear DC column-space specialization
     (`exists_stealthAttackVector_linear_iff_mem_range`).
   - Polar AC measurement space `ACMeasurementSpace Bus Branch` and structured attack vector
     `acAttackVector` (Section III, Eq. (4)), proving exact residual invariance and BDD
     stealthiness whenever post-attack nodal injection increments match the AC network injection
     changes (`acAttackVector_eq_stealthAttackVector_iff`, `passesBDD_acAttackVector_iff`).
   - Exact characterization of the scalar norm expression `attackVectorNorm h x xAttack = ‖h xAttack - h x‖`
     (Section II, Eq. (1)) versus signed differences, with a standing-assumption passive
     $\Pi$-circuit counterexample (`erratum1_literal_eq1_acGrid_counterexample`).

2. **Attack-Zone Topology, Boundary Invariance & Post-Attack Injection Updates (`Papers.arxiv_2409_18331.AttackZone`)**:
   - Undirected network adjacency graph `gridGraph` and attack-zone decomposition `AttackZone`
     ($\mathcal{B}_A$, $\partial\mathcal{B}_A$, $\mathcal{B}_{A,0}$, $\mathcal{L}_A$), graph
     contiguity (`AttackZone.IsContiguous`), and topological boundary separation
     (`AttackZone.IsWellFormed`).
   - Invariance of normal-area branch flows, exterior nodal injections, and inter-regional tie-line
     power transfers under locked boundary/exterior states (`IsOutsideInteriorFixed`,
     `nodalActiveInj_eq_outside_zone`, `interRegionalActiveTransfer_eq`,
     `interRegionalReactiveTransfer_eq`).
   - Exact zonal active-power balance across internal nodal shunt dissipation and branch Ohmic
     losses (`sum_zoneBuses_nodalActiveInj_sub`), collapsing to exact zonal active-power sum
     conservation in the lossless regime (`sum_zoneBuses_nodalActiveInj_eq_of_lossless`).
   - Shunt-complete post-attack non-zero nodal injection updates (`repairedPostAttackActiveInj`,
     `repairedPostAttackReactiveInj`) vs. the branch-only formulas of Eq. (3a)–(3b)
     (`literalPostAttackActiveInj`, `literalPostAttackReactiveInj`), with exactness criteria and
     standing-assumption counterexamples (`erratum3_literal_eq3_shunt_counterexample`).

3. **Sparse AC FDI MINLP Formulation & Sparsity Guarantees (`Papers.arxiv_2409_18331.SparseMINLP`)**:
   - Cardinality objective `sparseAttackObjective` (Eq. (2a)), active bus selection
     `activeAttackBuses`, and full nonlinear MINLP feasibility `IsSparseAttackFeasible` /
     `IsSparseAttackReactiveFeasible` combining conditional voltage-magnitude box bounds
     (Eq. (2b)–(2c)), conditional voltage-angle Big-$M$ bounds (Eq. (2d)–(2e)), branch phase-angle
     difference bounds $[-\pi/6, \pi/6]$ (Eq. (2f)), zero-injection AC power balance (Eq. (2g)–(2l)),
     and target line-overload constraints (Eq. (2m)–(2n)).
   - Automatic boundary/exterior locking (`isOutsideInteriorFixed_of_isSparseAttackFeasible`),
     discrete global minimum attainment over the nonconvex AC feasible region
     (`exists_isMinOn_sparseAttackObjective`), embedding of arbitrary attacks with objective
     $|\mathcal{B}_A \setminus \partial\mathcal{B}_A|$
     (`isSparseAttackFeasible_of_isArbitraryAttackFeasible`), strict sparsity improvement bounds
     (`sparseAttackObjective_lt_card_interiorBuses_of_exists_zero`), induced effective sub-zone
     reduction (`effectiveAttackZone`, `effectiveAttackZone_isWellFormed`), and BDD stealthiness of
     feasible MINLP solutions (`stealthy_acAttackVector_of_isSparseAttackFeasible`).
   - Non-vacuous passive $\Pi$-circuit overload witness (`sparseVsArbitraryOverload_witness`,
     achieving $W = \sqrt{3}$ active power overload while reducing manipulated interior buses from
     $3$ to $2$) and combinatorial verification of the Section IV 21-bus IEEE 57-bus attack-zone
     reduction from $17$ interior buses to $4$ (`ieee57ZoneCardinalityReduction_witness`). (External PGLib-OPF
     v18.08 IEEE 57-bus numerical tables are empirical solver outputs not bundled as mathematical
     data in the TeX source.)

## Module Guide

- `Papers/arxiv_2409_18331.lean`: root module re-exporting all formalization components.
- `Papers/arxiv_2409_18331/StateEstimation.lean`: residual calculus, BDD stealthiness, `ACMeasurementSpace`, `acAttackVector`, and scalar-norm discrepancy analysis.
- `Papers/arxiv_2409_18331/AttackZone.lean`: `AttackZone`, contiguity/well-formedness, boundary/tie-line invariance, zonal loss balance, and shunt-complete Eq. (3) updates.
- `Papers/arxiv_2409_18331/SparseMINLP.lean`: Eq. (2a)–(2n) MINLP formulation, global attainment, arbitrary-vs.-sparse comparison, effective sub-zone reduction, and witnesses.
- `## Formalization Notes`: formal statement discrepancies and compiling counterexamples.
