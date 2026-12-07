# Symmetric Discrete Optimal Control and Deep Learning (`arXiv:2404.06556v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anthony M. Bloch, Peter E. Crouch, and Tudor S. Ratiu,
*Symmetric Discrete Optimal Control and Deep Learning* (`arXiv:2404.06556v1`, compiled source:
`OptDeep_2024m2.tex`, lines 1–1632 up to `\end{document}`).

## Source & Attribution

- **Title**: *Symmetric Discrete Optimal Control and Deep Learning*
- **Author(s)**: Anthony M. Bloch, Peter E. Crouch, Tudor S. Ratiu
- **Copyright**: Copyright © 2024 Anthony M. Bloch, Peter E. Crouch, Tudor S. Ratiu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.06556 (`arXiv:2404.06556v1`, version `v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, propositions, theorems, corollaries, and proofs in Sections 2, 2.1,
2.2, 3.1, 3.2, 3.3, and 3.4 of `OptDeep_2024m2.tex` (L1–L1632) are formalized inside
`namespace Papers.arxiv_2404_06556` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers,
including both repaired theorems and explicit counterexamples on canonical carriers for all
statement-level source discrepancies.

- **Non-theorem commentary excluded**: Narrative prose in §1 (Introduction), numerical/algorithmic
  remarks (shooting methods, ResNet choice, MV-Algorithm 1/2 step ordering), and §4 (Conclusions)
  contain no formal theorem statements.

## Formalization Notes

Seven statements in `OptDeep_2024m2.tex` (`arXiv:2404.06556v1`) exhibit sign, summation-index,
regularity, or `SO(n)` vs. `gl(n)` costate discrepancies under the paper's standing assumptions.
Each item is verified by a compiling, zero-`sorry` counterexample theorem under standard Lean axioms
on canonical carriers and accompanied by the sharp repaired theorem and downstream proofs:

1. **Proposition `gendiscprop` (`OptDeep_2024m2.tex:150–223`, eqs. `eq8.3`–`eq8.6`)**:
   - *Constraint qualification for fixed terminal state `x_N = X_N`*: Abnormal minimizers exist
     when `discreteLinearizedConstraint` fails to be surjective (`gendiscprop_counterexample_abnormal`
     in `DiscreteOptimalControl.lean`: `N = 1, n = 1, m = 1, l = 0`, `f(x, u) = u²`, `g(x, u) = (u - 1)²`).
     `discrete_optimal_control_fritz_john` establishes the unconditional Fritz John condition
     `(Λ₀, p, σ) ≠ 0`, and `discrete_optimal_control_extremal` establishes normal multipliers (`Λ₀ = 1`)
     under `Function.Surjective (discreteLinearizedConstraint P u)`.
   - *Terminal index `k = N` and `p_{N+1} = 0` (`OptDeep_2024m2.tex:161, 222`)*: Setting `p_{N+1} = 0`
     forces `p_N = -∇_x g(x_N, u_N^*)`, which conflicts with `x_N = X_N` (`gendiscprop_counterexample_terminal_index`).
     The repaired equations hold for `k : Fin P.horizon` (`0, …, N - 1`) with free boundary multiplier `p_N`.
   - *Time-varying multiplier `σ_k` (`OptDeep_2024m2.tex:167–176, 192`)*: Stepwise constraints
     `h(u_k) = 0` require a sequence `σ : Fin P.horizon → ℝˡ` rather than a constant `σ ∈ ℝˡ`
     (`gendiscprop_counterexample_constant_sigma`, `N = 2`).
2. **Definition `prob8.1m` & Proposition `gendiscpropm` (`OptDeep_2024m2.tex:294–392`, eq. `m8`)**:
   - *Free terminal states (`OptDeep_2024m2.tex:295, 318–320`)*: `prob8.1m` retains fixed `x_N^a = X_N^a`
     at L295, whereas the Bolza cost (L291) and proof (L361–379) vary `x_N^a` freely; `eq8.4m` (L318–320)
     prints `-φ(x_N^a)` inside `H` (dropped in `eq8.5m` and `multiDiscreteHam`).
   - *Terminal costate sign in eq. `m8` (`OptDeep_2024m2.tex:340`)*: Under
     `H = ∑_a (⟨p_{k+1}^a, f^a(x_k^a, u_k)⟩ - g(x_k^a, u_k))`, stationarity yields `p_N^a = -∇φ(x_N^a)`
     rather than `+∇φ(x_N^a)` (`gendiscpropm_counterexample_terminal_sign` in
     `DiscreteMLOptimalControl.lean`; repaired in `discrete_ml_optimal_control_extremal`).
   - *Time-varying multiplier `σ_k` (`OptDeep_2024m2.tex:324–334, 358–366`)*: Enforcing `h(u_k) = 0`
     per step requires `σ : Fin P.horizon → ℝˡ` (`gendiscpropm_counterexample_constant_sigma`).
3. **Theorem 1 (`discrbopteqns`, `OptDeep_2024m2.tex:444–462`, L452)**:
   - Costates `P_k` belong to `gl(n)` in general and cannot lie in `SO(n)` when `‖J_D(U₀)‖_op > 2`
     (`discrbopteqns_counterexample_not_SO` in `DiscreteRigidBody.lean`, `n = 2, N = 1, Λ = diag(1, 2)`).
     `discrete_rigid_body_extremal` establishes `P_k ∈ gl(n)` unconditionally, and
     `discrete_rigid_body_extremal_SO` proves `P_k ∈ SO(n)` under `‖J_D(U₀)‖_op < 2`.
4. **Definition `mvoptprobm1` (`OptDeep_2024m2.tex:589–616`, L591, L596–L597, L605)**:
   - Eqs. `discrboptm` and `discrbopt2m` start the running-cost sum at `k = 1` instead of `k = 0`,
     omitting `U₀` from the running cost and invalidating `Ukdef2` at `k = 0`
     (`mvoptprobm1_counterexample_lower_index` in `DiscreteRigidBody.lean`; L591/L597 also write
     `\overline{Q}_N^a` for free `Q_N^a`, and L600 writes `ℝ^n × ℝ^n` for the domain of `φ`).
     `DiscreteMLRigidBodyProblem`, `discreteMLRigidBodyCost`, and `discrete_ml_rigid_body_extremal`
     start at `k = 0` with free `Q_N^a`.
5. **Smooth rigid body Pontryagin Hamiltonian sign (`OptDeep_2024m2.tex:884–894`, eq. L888)**:
   - Remark L888 writes `H = ⟨P, Q U⟩ + (1/4) ⟨U, J(U)⟩` while maximizing over `U ∈ so(n)`, which
     is strictly convex and unbounded above (`smoothRigidBodyHam_plus_unbounded_above` in
     `ClassicalRigidBody.lean`). `smoothRigidBodyHam` uses `-(1/4) ⟨U, J(U)⟩`, uniquely maximized at
     `U* = J⁻¹(Qᵀ P - Pᵀ Q)` (`smooth_rigid_body_hamiltonian_max`).
6. **Definition `rboptcontprobm` & Smooth ML Rigid Body Proposition (`OptDeep_2024m2.tex:937–976`)**:
   - Line 938 retains fixed `Q_T` by copy-paste from `rboptcontprob` whereas L944/L950 treat `Q_T^a`
     as free, and L975 prints `P_T^a = +∂φ(Q_T^a)/∂Q_T^a` instead of `-∇_{gl} φ(Q_T^a) = -2 ∇_F φ(Q_T^a)`
     (`smooth_ml_rigid_body_counterexample_terminal_sign` in `SmoothMLRigidBody.lean`; repaired in
     `smooth_ml_rigid_body_optimal_control`).
7. **Corollary `opbm`, Equation `varm`, and Double-Bracket Reduction (`OptDeep_2024m2.tex:1215–1244`)**:
   - *Coupled shared-control sum (`OptDeep_2024m2.tex:1228–1230`)*: Corollary `opbm` omits the sum
     in the optimal shared control `u*(t) = ∑_{b=1}^M [p^b(t), x^b(t)]` (`opbm_counterexample_missing_sum`
     in `AdjointOrbits.lean`).
   - *Terminal costate sign (`OptDeep_2024m2.tex:1235`)*: L1235 prints `p_T^a = +∂φ/∂x_T^a` instead of
     `-∇φ(x_T^a)` (`opbm_counterexample_terminal_sign`).
   - *Functional and notation in `varm` (`OptDeep_2024m2.tex:1215–1229`)*: L1217 places `1/2` outside
     the integral and omits `∑_{a=1}^M` on `V(x^a)`, L1215 types `φ^a : ℝ × ℝ → ℝ⁺`, L1226 cites
     `\ref{orb}` instead of L1220, and L1229 omits superscript `a` on `x` in `[p^a, x]`.
   - *Linear terminal cost `φ(x) = ⟨x, n⟩` (`OptDeep_2024m2.tex:1241–1244`)*: `φ` is not `ℝ⁺`-valued,
     and the reduction to `ẋ = [x, [x, n]]` with vanishing second costate term holds for `M = 1`
     (`double_bracket_constant_costate_of_linear_terminal_cost`) and fails for `M ≥ 2` under the
     coupled control `u*` (`opbm_counterexample_double_bracket_multi`). Repaired ML extremals are
     proved in `multi_adjoint_orbit_maximum_principle`, `multi_adjoint_orbit_variational_necessity`,
     and `multi_brockett_variational_necessity`.

## Module Map

| Module | Source section | Contents |
| :--- | :--- | :--- |
| [`Papers/arxiv_2404_06556.lean`](Papers/arxiv_2404_06556/) | — | Root module re-exporting all submodules |
| [`Defs.lean`](Papers/arxiv_2404_06556/Defs.lean) | §2–§3 | Control problem structures, Hamiltonians, `so(n)`/`gl(n)` pairings, inertia operators, rigid-body Lagrangians and predicates, `SoSpace`, `CompactLieForm` |
| [`DiscreteOptimalControl.lean`](Papers/arxiv_2404_06556/DiscreteOptimalControl.lean) | §2 (L118–L267) | Single-trajectory discrete maximum principle (`gendiscprop`, `C:8.3`, `eq8.13`), witnesses, and counterexamples |
| [`DiscreteMLOptimalControl.lean`](Papers/arxiv_2404_06556/DiscreteMLOptimalControl.lean) | §2 (L275–L395) | Multi-trajectory ML discrete maximum principle (`gendiscpropm`), witness, and terminal-sign / constant-`σ` counterexamples |
| [`DiscreteRigidBody.lean`](Papers/arxiv_2404_06556/DiscreteRigidBody.lean) | §2.1 (L409–L662) | Linear extrema on `SO(n)`, Moser–Veselov functional equivalence, Theorem 1 (`discrbopteqns`, `SO(n)` refinement), `J_D` local invertibility, Theorem 2 (`discrbopteqnsm`), witnesses, counterexamples |
| [`MoserVeselov.lean`](Papers/arxiv_2404_06556/MoserVeselov.lean) | §2.2 (L664–L747) | Classical Moser–Veselov equations from symmetric discrete rigid body (`Mdef1`), discrete variational principle (`mvl`), and nonzero-momentum witness |
| [`ClassicalRigidBody.lean`](Papers/arxiv_2404_06556/ClassicalRigidBody.lean) | §3.1–§3.2 (L749–L933) | Killing pairing on `so(n)`, 3D hat map, inertia operator positivity, Manakov Lax pair (`lambda_eqn`) and first integrals, Pontryagin Hamiltonian maximization, `SRBtoRB.prop`, McLachlan–Scovel (`rbnlms`), and witness |
| [`SmoothRigidBody.lean`](Papers/arxiv_2404_06556/SmoothRigidBody.lean) | §3.1–§3.2 (L808–L895) | Euler–Poincaré equivalence for `RBLag_group.eqn`, smooth rigid body optimal control (`srb1`), witness, and `SO(n)` variational calculus |
| [`SmoothMLRigidBody.lean`](Papers/arxiv_2404_06556/SmoothMLRigidBody.lean) | §3.2 (L937–L976) | Smooth ML symmetric rigid body optimal control (`rboptcontprobm`), witness, and terminal-sign counterexample |
| [`LocalEquivalence.lean`](Papers/arxiv_2404_06556/LocalEquivalence.lean) | §3.3 (L978–L1118) | Operator norm bound, `C`/`S` invariance, matrix `sinh`/`arsinh`, local equivalence (`Pequ`), `gl(n) × gl(n)` symplectic Hamiltonian form (`gln_symp`, `ourHam`), witnesses |
| [`AdjointOrbits.lean`](Papers/arxiv_2404_06556/AdjointOrbits.lean) | §3.4 (L1121–L1248) | `SoSpace 3` Killing-form witness, adjoint-orbit maximum principle and variational necessity (`op`, `opb`, repaired `opbm`), `M = 1` double-bracket limit, counterexamples |

## Source-to-Lean Correspondence

| Compiled source (`OptDeep_2024m2.tex`) | Lean declaration(s) |
| :--- | :--- |
| Def. `prob8.1`, eq. `eq8.1` (L125–L147) | `DiscreteControlProblem`, `discreteControlCost` |
| Prop. `gendiscprop`, `eq8.3`–`eq8.6` (L150–L223) | `discrete_optimal_control_fritz_john`, `discrete_optimal_control_extremal`, `discrete_optimal_control_witness`, `gendiscprop_counterexample_{abnormal,terminal_index,constant_sigma}` |
| Cor. `C:8.3` (L241–L253) & symplecticity `eq8.13` (L256–L267) | `reducedDiscreteHam`, `discrete_extremal_envelope`, `discrete_extremal_linearized`, `discrete_extremal_advance_symplectic`, `reducedDiscreteHam_advance_symplectic`, `reducedDiscreteHam_advance_symplectic_witness` |
| Def. `prob8.1m`, eq. `eq8.1m` (L277–L298) | `DiscreteMLControlProblem`, `discreteMLCost` |
| Prop. `gendiscpropm`, `eq8.3m`–`m8` (L307–L392) | `discrete_ml_optimal_control_extremal`, `discrete_ml_optimal_control_witness`, `gendiscpropm_counterexample_{terminal_sign,constant_sigma}` |
| Def. `mvoptprobm`, `discrbopt`–`discrbeq` (L414–L442) | `DiscreteRigidBodyProblem`, `discreteRigidBodyCost`, `matrixRollout` |
| Thm. 1 `discrbopteqns`, `Ukdef`, `mvl` (L444–L565) | `discrete_rigid_body_extremal`, `discrete_rigid_body_extremal_SO`, `discreteRigidBodyCost_eq_moserVeselov`, `exists_local_inverse_discreteInertiaOp`, `discrbopteqns_counterexample_not_SO`, `discrete_rigid_body_extremal_SO_witness` |
| Def. `mvoptprobm1` (L589–L616) & Thm. 2 `discrbopteqnsm`, `Ukdef2` (L620–L662) | `DiscreteMLRigidBodyProblem`, `discreteMLRigidBodyCost`, `discrete_ml_rigid_body_extremal`, `discrete_ml_rigid_body_witness`, `mvoptprobm1_counterexample_lower_index` |
| §2.2 Moser–Veselov `mv1`–`mv3`, `mvl`, `Mdef1` (L664–L747) | `IsMoserVeselovSol`, `moser_veselov_of_sym_discrete_rigid_body`, `moser_veselov_of_discrete_variational`, `moser_veselov_witness_fin_two` |
| §3.1 `killing.eqn`, `rbl`, `RBLag_group.eqn`, `lambda_eqn` (L754–L842) | `soInner`, `hatMap`, `inertiaOp_hatMap_fin3`, `inertiaOp_posDef_soInner`, `rigidBodyReducedLagrangian`, `rigidBodyGroupLagrangian`, `rigidBodyGroupLagrangian_mul`, `euler_poincare_rigid_body_iff`, `manakov_lax_commutator_identity`, `manakov_lax_iff_rigid_body`, `trace_pow_manakov_const` |
| Def. `rboptcontprob` & Prop. `srb1`, Remark L888 (L848–L895) | `smoothRigidBodyCost`, `smoothRigidBodyHam`, `smooth_rigid_body_hamiltonian_max`, `smoothRigidBodyHam_plus_unbounded_above`, `smooth_rigid_body_optimal_control`, `smooth_rigid_body_optimal_control_witness` |
| Prop. `SRBtoRB.prop` (L899–L908) & `rbnlms` (L917–L929) | `classical_rigid_body_of_sym_rigid_body`, `mclachlan_scovel_invariance`, `mclachlan_scovel_of_sym_rigid_body`, `mclachlan_scovel_witness_fin_two` |
| Def. `rboptcontprobm` & Smooth ML Prop. (L937–L976) | `smoothMLRigidBodyCost`, `IsSymMLRigidBodySol`, `smooth_ml_rigid_body_optimal_control`, `smooth_ml_rigid_body_optimal_control_witness`, `smooth_ml_rigid_body_counterexample_terminal_sign` |
| Def. `CandS.definition` & `‖M‖_op ≤ 2` (L981–L1024) | `setC`, `setS`, `setSM`, `matOpNorm_sub_le_two_of_mem_SO`, `mem_setC_of_skew_orth` |
| Prop. `Pequ` & `sinh`/`arsinh` (L1026–L1057) | `matSinh`, `matArsinh`, `matSinh_matArsinh`, `exists_sym_lift_of_opNorm_lt_two`, `sym_rigid_body_of_classical_rigid_body_on_SM` |
| `C`/`S` invariance Prop. (L1062–L1079) | `mem_SO_of_isSymRigidBodySol`, `matOpNorm_momentum_const_of_isSymRigidBodySol`, `setC_invariant_of_isSymRigidBodySol`, `setS_invariant_of_isSymRigidBodySol` |
| `gln_symp`, `ourHam` Prop. (L1089–L1117) | `glnSymplecticForm`, `symRigidBodyHam`, `symRigidBodyHam_eq_classical`, `hamiltonianVectorField_symRigidBodyHam`, `symRigidBody_hamiltonian_flow_invariant_SO` |
| Thm. `op` (L1162–L1192) & Cor. `opb` (L1196–L1208) | `adjoint_orbit_hamiltonian_unique_max`, `hamiltonianVectorField_adjointOrbitReducedHam`, `brockett_maximum_principle`, `adjoint_orbit_variational_necessity`, `brockett_variational_necessity` |
| ML orbit `varm`, Cor. `opbm` (L1215–L1238), & `M = 1` double-bracket limit (L1241–L1244) | `multi_adjoint_orbit_maximum_principle`, `multi_adjoint_orbit_variational_necessity`, `multi_brockett_variational_necessity`, `double_bracket_constant_costate_of_linear_terminal_cost` (`M = 1`), `opbm_counterexample_{missing_sum,terminal_sign,double_bracket_multi}` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2404_06556'
```
