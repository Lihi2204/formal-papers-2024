# Better Bounds for Low-Energy Product Formulas (`arXiv:2402.10362`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Better bounds for low-energy product formulas* by Kasra Hejazi, Modjtaba Shokrian Zini, and Juan Miguel Arrazola (`arXiv:2402.10362v1`). All definitions, intermediate lemmas, and main results — including the Arad–Kuwahara–Landau Theorem 2.1 energy-leakage bound, the Dyson-series product-formula leakage bound, the projected nested-commutator retained-error bound, the recursive commutator resolution for both general and positive-semidefinite grouped local Hamiltonians, and the arbitrary-order Trotter-number cost scaling and Table 1 specializations — are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Better bounds for low-energy product formulas*
- **Author(s)**: Kasra Hejazi, Modjtaba Shokrian Zini, Juan Miguel Arrazola
- **Copyright**: Copyright © 2024 Kasra Hejazi, Modjtaba Shokrian Zini, Juan Miguel Arrazola (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.10362 (`arXiv:2402.10362v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2402_10362`, exported through [Papers/arxiv_2402_10362.lean](Papers/arxiv_2402_10362/), building on Mathlib and upstream `TauCeti` spectral/ODE modules (`TauCeti.Analysis.ODE.DysonSeries`, `TauCeti.Analysis.InnerProductSpace.PointSpectrum`, and `TauCeti.Analysis.InnerProductSpace.Symmetric.FunctionalCalculus`):

| Module | Mathematical scope |
| :--- | :--- |
| [Papers/arxiv_2402_10362/Defs.lean](Papers/arxiv_2402_10362/Defs.lean) | Commutators, spectral projectors `Π_{≤Δ}` / `Π_{>Δ}`, restricted norm `‖·‖_{≤Δ}`, `LocalHamiltonian`, `ProductFormula`, `IsOrder`, and `leakageRadius` |
| [Papers/arxiv_2402_10362/EnergyLeakage.lean](Papers/arxiv_2402_10362/EnergyLeakage.lean) | Hadamard expansion (`exp_conj_hasSum_iteratedComm`) and unconditional proof of Arad–Kuwahara–Landau Theorem 2.1 |
| [Papers/arxiv_2402_10362/NestedCommutators.lean](Papers/arxiv_2402_10362/NestedCommutators.lean) | Table II local-term decompositions, commutator norm bounds, and single/product nested-commutator leakage bounds |
| [Papers/arxiv_2402_10362/ErrorOperator.lean](Papers/arxiv_2402_10362/ErrorOperator.lean) | Differentiability, time-ordered Dyson series for `W(s)` and `e^{iHs} W(s)`, variation-of-constants integral, and factorial `L¹` weight bounds |
| [Papers/arxiv_2402_10362/HadamardExpansion.lean](Papers/arxiv_2402_10362/HadamardExpansion.lean) | Exact nested-commutator Hadamard series for `F(s)`, `E(s)`, and `E^I(s)`, plus unprojected order-`p` error bounds |
| [Papers/arxiv_2402_10362/LeakageBound.lean](Papers/arxiv_2402_10362/LeakageBound.lean) | Convergence radius, monotonicity, leading-order expansion of `R^W(s)`, and exponential product-formula leakage bounds |
| [Papers/arxiv_2402_10362/RetainedError.lean](Papers/arxiv_2402_10362/RetainedError.lean) | Multi-step error accumulation, retained vs. leakage decomposition, and general projected nested-commutator error bounds |
| [Papers/arxiv_2402_10362/CommutatorResolution.lean](Papers/arxiv_2402_10362/CommutatorResolution.lean) | Recursive cutoff-ladder commutator resolution, general shifted-group and positive-semidefinite all-orders bounds, and polylogarithmic specialization |
| [Papers/arxiv_2402_10362/CostScaling.lean](Papers/arxiv_2402_10362/CostScaling.lean) | Explicit arbitrary-order Trotter cost scaling, Table 1 specializations (`p = 1, 2, 3`), and system-size exponent comparisons (Fig. 1) |
| [Papers/arxiv_2402_10362/Examples.lean](Papers/arxiv_2402_10362/Examples.lean) | Lie–Trotter (`p = 1`), second-order Suzuki (`p = 2`), and a concrete non-commuting 2-qubit TFIM joint non-vacuity witness |

## Source-to-Lean Correspondence

All line and equation references below refer to the compiled equation numbering of `main.tex` (`arXiv:2402.10362v1`), where the Supplemental Material continues the main-text equation counter from `(14)` through `(51)`.

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2402_10362` |
| :--- | :--- |
| Setting (`L84–88`, `L280–283`): grouped `k`-local Hamiltonian `H = ∑ H_m`, parameters `k, d, L, J` | `LocalTerm`, `LocalHamiltonian`, `LocalHamiltonian.groupOp`, `LocalHamiltonian.totalOp`, `LocalHamiltonian.IsPosSemidefGroups` |
| Main Eq. (1) (`L90–92`), SM Eq. (14) (`L286–288`): product formula `W(s)` | `ProductFormula`, `ProductFormula.eval`, `ProductFormula.weightNorm` |
| Main Eq. (2) (`L98–103`), SM Eq. (22) (`L352–354`): unprojected order-`p` error bound | `ProductFormula.IsOrder`, `norm_eval_sub_timeEvolution_order_bound` |
| Main Eq. (3) (`L116–120`), SM Eq. (33) (`L466–470`): low-energy error `ε_Δ(s)` and `‖A‖_{≤Λ}` | `lowEnergyProj`, `highEnergyProj`, `restrictedNorm`, `ProductFormula.lowEnergyError` |
| Multi-step error accumulation (`L95`, `L233`) | `multiStep_lowEnergyError_le` |
| Main Eq. (4) (`L130–135`), SM Eq. (34) (`L472–477`): retained + leakage split | `ProductFormula.retainedError`, `ProductFormula.leakageError`, `lowEnergyError_le_retained_add_leakage` |
| Main Eq. (5) (`L142–144`), SM Eq. (30) (`L416–418`): product-formula leakage bound | `leakage_productFormula_le`, `leakage_productFormula_le_sharp`, `leakage_productFormula_le_exp_sub_one` |
| Main Eq. (6) (`L146–149`), SM Eqs. (31)–(32) (`L421–433`): `R^W(s)` and leading order | `ProductFormula.scaledLeakageRadius`, `ProductFormula.leakageRadius`, `ProductFormula.leadingLeakageCoeff`, `leakageRadius_eq_leading_add_tail`, `leakageRadius_sub_leading_le` |
| Main Eq. (7) (`L153–159`), SM Eq. (46) (`L549–551`): projected nested-commutator low-energy error | `lowEnergyError_le_projected_sum_add_tail`, `lowEnergyError_le_leading_projected_commutators` |
| Main Eqs. (8)–(9) (`L168–178`), SM Eq. (50) (`L587–589`): PSD low-energy error bound | `lowEnergyError_posSemidef_allOrders_bound`, `lowEnergyError_posSemidef_polylog_bound` |
| Main Eq. (10) (`L184–187`), SM Eq. (26) (`L382–388`): Arad–Kuwahara–Landau Theorem 2.1 | `norm_exp_conj_le_of_localHamiltonian`, `norm_highEnergyProj_mul_lowEnergyProj_le`, `norm_highEnergyProj_mul_lowEnergyProj_le_of_supp` |
| Main Eq. (11) (`L196–198`), SM Eqs. (15)–(17) (`L296–310`): `dW/ds = -i F(s) W(s)` & Dyson series | `ProductFormula.generator`, `hasDerivAt_eval`, `eval_eq_dysonSeriesLeft` |
| Main Eq. (12) (`L207–209`), SM Eqs. (41)–(45) (`L506–543`): retained integral + leakage bound | `retainedError_le_projected_add_leakage_integral`, `retainedError_le_projected_add_leakage`, `lowEnergyError_le_projected_integral_add_leakage` |
| Main Eq. (13) (`L237–242`): arbitrary-order Trotter-number cost scaling | `trotter_cost_scaling`, `costPolylogFactor` |
| Table 1 (`L63–78`): explicit cost scaling for orders `p = 1, 2, 3` | `trotter_cost_order_one`, `trotter_cost_order_two`, `trotter_cost_order_three`, `costPolylogFactor` |
| Section IV & Fig. 1 (`L225–249`): system-size exponent comparisons | `presentSystemExponent`, `generalSystemExponent`, `previousLowEnergyExponent`, `presentSystemExponent_eq_inv_form`, `presentSystemExponent_lt_general`, `presentSystemExponent_lt_previous`, `previousLowEnergyExponent_lt_general_iff`, `presentSystemExponent_one`, `presentSystemExponent_two`, `presentSystemExponent_three` |
| SM Eqs. (18)–(21), (23)–(25) (`L313–379`): Hadamard formula & `F(s), E(s), E^I(s)` series | `exp_conj_hasSum_iteratedComm`, `generator_hasSum_generatorCoeff`, `errorOp_hasSum_of_isOrder`, `eval_eq_timeEvolution_mul_interactionDyson`, `interactionErrorOp_hasSum_of_isOrder` |
| SM Table II & Eqs. (27)–(29) (`L393–462`): nested-commutator decomposition & leakage | `SupportedOp`, `exists_supportedOp_decomp_groupOp`, `exists_supportedOp_decomp_nestedCommFin`, `norm_nestedCommFin_le`, `leakage_groupOp_le`, `leakage_nestedCommFin_le`, `leakage_prod_nestedCommFin_le` |
| SM Eqs. (35)–(40) (`L482–503`): variation-of-constants integral & total error bound | `eval_sub_timeEvolution_eq_integral`, `norm_eval_sub_timeEvolution_le_integral` |
| SM Eqs. (47)–(49) (`L556–580`): recursive commutator resolution across cutoff ladder | `restrictedNorm_opComm_le_step`, `restrictedNorm_nestedCommFin_le_chain`, `restrictedNorm_nestedCommFin_le_uniform` |
| SM Eq. (51) (`L592–595`): general shifted-group low-energy error bound | `shiftedGroupOp`, `lowEnergyError_shifted_allOrders_bound` |
| Standard product formulas & non-commuting 2-qubit TFIM witness | `lieTrotter`, `lieTrotter_isOrder_one`, `suzukiOrder2`, `suzukiOrder2_isOrder_two`, `tfimHamiltonian`, `tfimHamiltonian_noncommuting`, `tfimHamiltonian_isPosSemidefGroups`, `tfimHamiltonian_joint_nonvacuity` |

## Formalization Notes

- **Unified qubit and fermionic generality**: `LocalHamiltonian` models interactions on an arbitrary finite mode/site set `V` via the `disjoint_commute` axiom (local terms with disjoint supports commute), capturing both qubit Hamiltonians and even-parity fermionic Hamiltonians as discussed in Sections I and III of `arXiv:2402.10362v1`.
- **Non-positive local terms and shifted strength `J`**: Following Section I footnote 1 (`L87`) and Supplemental Material Section III (`L386–388`), `LocalHamiltonian.shifted_norm_le` requires `∃ c : ℝ, ‖h + c I‖ ≤ J / 2` for each local interaction `h`, so every bound applies uniformly to non-positive-semidefinite local terms without doubling `J` unnecessarily.
- **Explicit non-asymptotic constants**: Whereas the paper writes `O(·)` and `\tilde{O}(·)` in several bounds (e.g., Main Eqs. (2), (6), (7), (8), (9), (13), and Table 1), the Lean theorems state explicit, closed-form non-asymptotic constants and explicit convergence-radius hypotheses (`s * leakageConvRate H W < 1` or `≤ 1 / 2`), and keep the explicit degree-4 polylogarithmic factor `Q` in `trotter_cost_scaling`.
- **Minor presentation clarifications aligned across main text and Supplemental Material**:
  - In `eval_sub_timeEvolution_eq_integral`, the exact variation-of-constants identity carries the unit-modulus factor `-i` inside the integral (`W(s) - e^{-iHs} = ∫_0^s (-i) e^{-iH(s-σ)} E(σ) W(σ) dσ`), matching the derivative in SM Eq. (37) (`L491`), clarifying SM Eq. (38) (`L495`), and yielding the same norm inequality in SM Eq. (39) (`L501`).
  - In `retainedError_le_projected_add_leakage`, the leakage integral is bounded using the monotone exponential upper bound `ξ_1 e^{-λ(Δ' - Δ - 2 R^W(s))}` as in SM Eq. (44) (`L534`) rather than the pointwise norm `‖Π_{>Δ'} W(s) Π_{≤Δ}‖` sketched in the main-text summary Eq. (12) (`L208`).
  - In `restrictedNorm_nestedCommFin_le_chain` and `restrictedNorm_nestedCommFin_le_uniform`, resolving an order-`p` nested commutator uses `p` cutoff increments `Δ' = Δ_0 ≤ Δ_1 ≤ ... ≤ Δ_p = Δ_f`, matching the main-text proof overview (`L215`).
  - `ProductFormula.IsOrder H p` requires `1 ≤ p`, `F_0 = H`, and `F_n = 0` for all `1 ≤ n < p`, matching the paper's equations where an order-`p` formula has leading error commutator of order `p` and step error `O(s^{p+1})`.
- **Concrete joint non-vacuity**: [Papers/arxiv_2402_10362/Examples.lean](Papers/arxiv_2402_10362/Examples.lean) instantiates the framework on a concrete non-commuting 2-qubit transverse-field Ising Hamiltonian `tfimHamiltonian` on `EuclideanSpace ℂ (Fin 4)` (`H_0 = I - Z_0 Z_1`, `H_1 = (I - X_0) + (I - X_1)`, `[H_0, H_1] ≠ 0`, `IsPosSemidefGroups`), together with both first-order Lie–Trotter (`lieTrotter`) and second-order Suzuki (`suzukiOrder2`) product formulas (`tfimHamiltonian_joint_nonvacuity`).
