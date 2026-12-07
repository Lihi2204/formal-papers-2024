# AC False Data Injection Attacks in Power Systems: Design and Optimization

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *AC False Data Injection Attacks in Power Systems: Design and Optimization* (`arXiv:2406.06988v2`, submitted `2024-06-11`, updated `2024-08-24`).

## Formalization Notes

All items below refer strictly to the compiled portion of `main.tex` (before `\end{document}`, `arXiv:2406.06988v2`, submitted `2024-06-11`, updated `2024-08-24`). Each entry provides a compiling Lean counterexample on genuine mathematical objects satisfying the paper's standing hypotheses together with the amended statement proved in Lean.

1. **Scalar norm vs. vector difference in Eq. (2) (`main.tex:196`)**
   - **Note**: Equation (2) defines the attack vector as the scalar norm $a = \|h(x_{\mathrm{attack}}) - h(x)\|$ instead of the measurement difference $a = h(x_{\mathrm{attack}}) - h(x)$. Substituting the scalar norm into $z + a - h(x_{\mathrm{attack}})$ in Eq. (1) fails both syntactically (scalar vs. vector addition when measurement dimension exceeds $1$) and numerically even on $\mathbb{R}$ whenever $h(x_{\mathrm{attack}}) < h(x)$.
   - **Counterexample**: `Papers.arxiv_2406_06988.vector_a_norm_counterexample` (`AttackZone.lean`) exhibits $h = \mathrm{id} : \mathbb{R} \to \mathbb{R}$, $z = 2$, $x = 1$, $x' = 0$, $a = \|h(x') - h(x)\| = 1$, and $\tau = 1$, where the uncorrupted residual passes ($\|2 - 1\| \le 1$) while the corrupted state fails ($\|(2 + 1) - 0\| = 3 > 1$) and `bddResidual h (z + a) x' ≠ bddResidual h z x`.
   - **Amended formalization**: `Papers.arxiv_2406_06988.stealthyAttackResidual_eq` establishes the exact additive-group characterization `bddResidual h (z + a) x' = bddResidual h z x ↔ a = h x' - h x`, and `isResidualWithin_bddAttack_iff` proves threshold invariance under $a = h(x') - h(x)$.

2. **Two-way branch-flow sum at zero-injection bus 1 (`main.tex:237`)**
   - **Note**: Item 1 of Section II-B (*Constraints-based AC False Data Injection Attack*) writes $\tilde{p}_{1,2} + \tilde{p}_{2,1} + \tilde{p}_{1,5} + \tilde{p}_{5,1} + \tilde{p}_{1,4} + \tilde{p}_{4,1} = 0$ (and the analogous sum for $\tilde{q}$) for zero-injection bus $1$ in the 6-bus illustrative network. Summing both directions $\tilde{p}_{i,j} + \tilde{p}_{j,i}$ computes the sum of active losses across the three incident lines rather than the net power leaving bus $1$; for any resistive lines ($g_{ij} > 0$) with distinct terminal phasors, that two-way sum is strictly positive rather than zero.
   - **Counterexample**: `Papers.arxiv_2406_06988.zeroInj_twoWay_sum_counterexample` (`AttackZone.lean`) proves on a non-degenerate zero-injection-balanced 6-bus $\Pi$-circuit network (with $g_e > 0$, $b_e \neq 0$, `IsEnclosedAttackZone`, `IsBoundaryConfined`, and `IsZeroInjBalanced` holding both before and after the attack) that `nodalPiOutActive ... 0 = 0` whereas the printed two-way sum over the three incident branches is strictly positive.
   - **Amended formalization**: `Papers.arxiv_2406_06988.IsZeroInjBalanced` enforces vanishing net outgoing active and reactive nodal injections (`PiPowerFlow.nodalPiOutActive` and `PiPowerFlow.nodalPiOutReactive`) at each zero-injection bus.

3. **Two-way branch-flow difference at non-zero-injection boundary bus 4 (`main.tex:240`)**
   - **Note**: Item 2 of Section II-B writes $\tilde{P}_4 = P_4 + (\tilde{p}_{1,4} + \tilde{p}_{4,1} - p_{1,4} - p_{4,1})$ (and analogously for $\tilde{Q}_4$) for boundary bus $4$. Including both $\tilde{p}_{1,4} - p_{1,4}$ and $\tilde{p}_{4,1} - p_{4,1}$ adds the change in active loss on branch $(1,4)$ rather than the change in power flowing out of bus $4$ into incident attack-zone branches.
   - **Counterexample**: `Papers.arxiv_2406_06988.nonZeroInj_twoWay_boundary_counterexample` (`AttackZone.lean`) verifies on the same zero-injection-balanced 6-bus $\Pi$-circuit network that the post-attack injection at boundary bus $4$ strictly differs from $P_4 + ((\tilde{p}_{1,4} + \tilde{p}_{4,1}) - (p_{1,4} + p_{4,1}))$.
   - **Amended formalization**: `Papers.arxiv_2406_06988.nodalPiOutActive_boundary_sub_eq` and `Papers.arxiv_2406_06988.nodalPiOutReactive_boundary_sub_eq` establish exact post-attack boundary injection updates via the outgoing attack-branch flow differences `attackBranchOutActiveDiff` and `attackBranchOutReactiveDiff`.

4. **Fixed remote voltage $(V_m, \theta_m)$ in interior branch equations (`main.tex:301-313`)**
   - **Note**: Constraints (5)–(10) mix bus index $i$ on the left-hand side with $m$ on the right-hand side ($P_{m,G} - P_{m,D}$, $Q_{m,G} - Q_{m,D}$), and the branch formulas for $(l,m) \in \mathcal{L}_A$ substitute the unattacked voltage $(V_m, \theta_m)$ at bus $m$ rather than $(\tilde{V}_m, \tilde{\theta}_m)$. Fixing $(V_m, \theta_m)$ agrees with post-attack $\Pi$-circuit flows when $m$ is a boundary bus whose state is held fixed (`piFromActive_eq_fixed_remote_of_boundary`), but disagrees on interior attack-zone branches whose receiving bus voltage varies.
   - **Counterexample**: `Papers.arxiv_2406_06988.eq_pki1_fixed_remote_voltage_counterexample` (`OptimalAttack.lean`) exhibits a non-degenerate 3-bus enclosed $\Pi$-circuit network ($g_e > 0$, $b_e \neq 0$) in which branch $0$ connects two interior attack buses and fixing $(V_1, \theta_1)$ strictly disagrees with the post-attack sending-end flow `piFromActive`.
   - **Amended formalization**: `Papers.arxiv_2406_06988.IsAttackFeasible` consistently uses the post-attack voltages $(\tilde{V}, \tilde{\theta})$ at all buses (which automatically collapse to $(V_m, \theta_m)$ on boundary and normal buses under `IsBoundaryConfined`) and aligns nodal balance indices cleanly ($P_i^G - P_i^D$, $Q_i^G - Q_i^D$).

5. **Branch direction mismatch in overload constraints (11)–(12) (`main.tex:315-319`)**
   - **Note**: Equations (11)–(12) equate the receiving-end post-attack flows $\tilde{P}_{ml}$ and $\tilde{Q}_{ml}$ to the scaled sending-end nominal flows $W_{lm} P_{lm}^{PF}$ and $W_{lm} Q_{lm}^{PF}$. Because $P_{ml} \neq P_{lm}$ on lossy or asymmetric lines, this reversed-index equation fails even for the unattacked state at $W_{lm} = 1$ and disagrees when sending-end flow is scaled by $W_{lm} = 1.5$.
   - **Counterexample**: `Papers.arxiv_2406_06988.overload_index_order_counterexample` (`OptimalAttack.lean`) constructs a non-degenerate 2-bus $\Pi$-circuit branch ($g > 0$, $b \neq 0$) where `piToActive ≠ 1 * piFromActive` pre-attack and `piToActive ≠ (3 / 2) * piFromActive` at a post-attack state satisfying `piFromActive_post = (3 / 2) * piFromActive_pre`.
   - **Amended formalization**: `Papers.arxiv_2406_06988.IsAttackFeasible` enforces the consistent same-direction sending-end overload relations `piFromActive_post = overloadFactor * piFromActive_pre` and `piFromReactive_post = overloadFactor * piFromReactive_pre` (`preState_feasible_of_overload_one`).

## Source & Attribution

- **Title**: *AC False Data Injection Attacks in Power Systems: Design and Optimization*
- **Author(s)**: Mohammadreza Iranpour, Mohammad Rasoul Narimani
- **Copyright**: Copyright © 2024 Mohammadreza Iranpour, Mohammad Rasoul Narimani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.06988v2 (`arXiv:2406.06988v2`, submitted `2024-06-11`, updated `2024-08-24`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, invariance properties, nodal balance updates, optimal-magnitude AC false data injection attack (FDIA) formulation, global minimizer existence theorem, combined SCADA and PMU attack-vector residual stealthiness, and structural/numerical $\Pi$-circuit witnesses from Sections I–IV of the compiled source (`main.tex`, before `\end{document}`) are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no external pillar axioms, and no open-conjecture hypotheses.

In Section IV (*Analysis of Attack Success Rate*), the empirical IEEE 118-bus numerical solver runs and MATGRID state-estimation bar charts (whose external `.pdf`/`.eps` figure files are not included in the source package) are computational experiments rather than deductive theorem claims. Deductive coverage of Section IV consists of the verified IEEE 118-bus attack-zone partition witness (`ieee118_attackZone_partition_witness`: 22 attack buses, 7 fixed boundary buses $\{13,14,17,23,70,37,44\}$, 15 unfixed interior buses, 20 non-zero-injection buses, 25 attack branches, target line $(15,19)$, overload factor $1.5$) together with a non-degenerate resistive-inductive $\Pi$-circuit witness establishing $1.5\times$ overload feasibility, strict objective and Euclidean $L^2$-norm improvement from global optimization, boundary confinement, and combined SCADA+PMU stealthiness (`piCircuit_optimal_vs_nonOptimal_attack_witness`). Five statement discrepancies identified in the compiled LaTeX source are documented with compiling counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

| Source section | Lean module | Main contents |
|:--- |:--- |:--- |
| $\Pi$-circuit AC power flow & BDD residuals | [`Papers.arxiv_2406_06988.PiPowerFlow`](Papers/arxiv_2406_06988/PiPowerFlow.lean) | Polar phasors, $\Pi$-branch currents/powers/losses, admittance matrices $Y_f, Y_t$, nodal active/reactive balance, residual threshold predicate |
| Section II: attack zone & constraints | [`Papers.arxiv_2406_06988.AttackZone`](Papers/arxiv_2406_06988/AttackZone.lean) | BDD residual invariance, enclosed attack zone & boundary confinement theorems, nodal/boundary active & reactive update formulas, attack-zone loss conservation, zero-injection balance, 6-bus network & Section II discrepancy counterexamples |
| Sections III–IV: optimal AC FDIA | [`Papers.arxiv_2406_06988.OptimalAttack`](Papers/arxiv_2406_06988/OptimalAttack.lean) | Perturbation vector $c$, quadratic objective & `EuclideanSpace` $L^2$ bridge, feasibility predicate, $W=1$ zero-attack optimality, Extreme Value Theorem global minimizer existence, PMU currents & SCADA+PMU attack vector stealthiness, IEEE 118-bus partition & strict optimal-vs-suboptimal witnesses |
| Umbrella re-export | [`Papers.arxiv_2406_06988`](Papers/arxiv_2406_06988/) | Unified public import of all formalized declarations |
