# Parameterized Quantum Comb and Simpler Circuits for Reversing Unknown Qubit-Unitary Operations

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of `arXiv:2403.03761v2` (*npj Quantum Information* 11, Article 32 (2025)) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero unproved axioms or external megatheorems.

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` of `arXiv:2403.03761v2`. Every discrepancy is accompanied by a compiling Lean 4 counterexample in `Papers/arxiv-2403.03761/MainTheorems.lean` (`namespace Papers.arxiv_2403_03761`) and the amended theorem proved under standard Lean axioms.

### 1. Global phase `(det U)^3` in Corollary 2 (`coro:5 3`, Eq. (8), lines 315–322, 597–603)

- **Compiled claim**: For a single-qubit unitary $U$, $C_{\mathrm{V}}(U)\lvert 000, \psi\rangle = \lvert 000\rangle \otimes U^{-1}\lvert\psi\rangle$.
- **Note**: Writing $U = \alpha g$ with $\lvert\alpha\rvert = 1$ and $g \in \mathrm{SU}(2)$, the circuit $C_{\mathrm{V}}(U)$ applies $U$ five times (contributing $\alpha^5$), whereas $U^{-1} = \alpha^{-1} g^{-1}$ carries $\alpha^{-1}$. The relative scalar factor is $\alpha^6 = (\det U)^3$, which is nontrivial for general $U \in \mathrm{U}(2)$ when $\det U$ is not a cube root of unity.
- **Lean counterexample**: `erratum_coro5_3_counterexample` shows that for $U = e^{i\pi/6} I \in \mathrm{U}(2)$, $(\det U)^3 = -1$ and $C_{\mathrm{V}}(U)\lvert 000, 0\rangle \neq \lvert 000\rangle \otimes U^{-1}\lvert 0\rangle$.
- **Repair proved**:
  - `coro_5_3_su2`: exact vector equality holds for all $g \in \mathrm{SU}(2)$.
  - `coro_5_3_u2_phase` and `coro_5_3_circuitC5_exists`: exact vector phase law $C_{\mathrm{V}}(U)\lvert 000,\psi\rangle = (\det U)^3 \lvert 000\rangle \otimes U^{-1}\lvert\psi\rangle$ and exact pure-state density-matrix equality for all $U \in \mathrm{U}(2)$.
  - `combC5_eval`: exact quantum-channel equality `combC5.eval (ofUnitary U) = ofUnitary U⁻¹` for all $U \in \mathrm{U}(2)$.

### 2. Prefactor, signs, and `|11⟩` phase in Eq. (7) (lines 301–307) and Appendix B output display (lines 718–722)

- **Compiled claim**: For $U = \cos\frac{\theta}{2} I - i\sin\frac{\theta}{2} \vec{n}\cdot\vec{\sigma} \in \mathrm{SU}(2)$,
  $$\lvert\Psi_{\mathrm{OUT}}\rangle = \frac{1}{2}\lvert 0\rangle \otimes \Bigl(\cos\frac{\theta}{2}\lvert 00\rangle - i\sin\frac{\theta}{2}n_y\lvert 01\rangle - i\sin\frac{\theta}{2}n_x\lvert 10\rangle - i\sin\frac{\theta}{2}n_z\lvert 11\rangle\Bigr) \otimes U^{-1}\lvert\varphi\rangle.$$
- **Note**: (i) The prefactor $\frac{1}{2}$ is spurious (leaving the printed vector with norm $\frac{1}{2}$ instead of $1$); (ii) the $\lvert 01\rangle$ and $\lvert 10\rangle$ coefficients have positive sign $+i\sin\frac{\theta}{2}n_y$ and $+i\sin\frac{\theta}{2}n_x$; (iii) on $\lvert 11\rangle$, applying $CY_{3\to 4}$ then $CX_{2\to 4}$ multiplies $i\sin\frac{\theta}{2}n_z Z$ on the left by $XY = iZ$, giving $i^2\sin\frac{\theta}{2}n_z I = -\sin\frac{\theta}{2}n_z I$ (real negative) rather than $-i\sin\frac{\theta}{2}n_z$.
- **Lean counterexample**: `erratum_eq_8_psiOut_counterexample` evaluates at $g_Z = i Z \in \mathrm{SU}(2)$ ($\theta = \pi$, $\vec{n} = (0,0,-1)$), proving the actual output at $\lvert 0,11,0\rangle$ is $-i$ whereas the printed Eq. (7) / lines 718–722 expression evaluates to $+1/2$ and has squared norm $1/4$.
- **Repair proved**: `chi23_norm`, `chi23_angle_eq`, `circuitC4Of_su2_mulVec`, and `circuitC4Of_su2_angle_mulVec`.

### 3. Missing imaginary factor `i` in Appendix B commutator display (lines 713–715)

- **Compiled claim**: $U^{-1}\sigma_i - \sigma_i U = 2\sin\frac{\theta}{2} n_i I$.
- **Note**: For $U = \cos\frac{\theta}{2}I - i\sin\frac{\theta}{2}\vec{n}\cdot\vec{\sigma}$, $U^{-1} = \cos\frac{\theta}{2}I + i\sin\frac{\theta}{2}\vec{n}\cdot\vec{\sigma}$, so $U^{-1}\sigma_i - \sigma_i U = i\sin\frac{\theta}{2}\{\vec{n}\cdot\vec{\sigma}, \sigma_i\} = 2i\sin\frac{\theta}{2} n_i I$, retaining the factor $i$.
- **Lean counterexample**: `erratum_commutator_counterexample` proves that at $g_X = i X \in \mathrm{SU}(2)$, $(iX)^{-1} X - X (iX) = (-2i) I \neq (-2) I$.
- **Repair proved**: `inv_mul_pauliX_sub`, `inv_mul_pauliY_sub`, and `inv_mul_pauliZ_sub`.

### 4. Appendix B Stage I, Stage III, and Stage IV intermediate slips (lines 622–712)

- **Stage I sign and gate $O$**: Since $2U^{-1} = XUX + YUY + ZUZ - U$ (Eq. (S2)), applying $O = \frac{1}{2}(I - X\otimes I - I\otimes X - X\otimes X)$ produces an overall minus sign (`stage_I_eq`, `psiI`), omitted in both the post-$O$ display and the $\lvert\Psi_{\mathrm{I}}\rangle$ / post-$X$ displays. Moreover, the definition of $O$ writes $O = H^{\otimes 2}(-\lvert 0\rangle\langle 0\rvert\otimes Z + \lvert 1\rangle\langle 1\rvert\otimes I)$, omitting the right-hand $H^{\otimes 2}$ shown in Fig. 2(d) (`gateO`).
  - **Lean counterexample**: `erratum_stage_I_counterexample` (at $g = 1 \in \mathrm{SU}(2)$, $\lvert\varphi\rangle = \lvert 0\rangle$, $F = \mathrm{concreteGateF}$) witnesses inequality against both the printed post-$O$ state and printed $\lvert\Psi_{\mathrm{I}}\rangle$, as well as `(hadamardH ⊗ₖ hadamardH) * ctrl0NegZ ≠ gateO`.
- **Stage III register labels and amplitude**: The anti-Toffoli gate maps $\lvert 0\rangle_1\lvert 00\rangle_{23} \mapsto \lvert 1\rangle_1\lvert 00\rangle_{23}$ and leaves $\lvert 01\rangle,\lvert 10\rangle,\lvert 11\rangle$ on $\lvert 0\rangle_1$; thus the Stage III displays swap $\lvert 0\rangle_1$ and $\lvert 1\rangle_1$ in $\lvert\Psi_{\mathrm{III}}\rangle$ and after $X_1$, and the post-$\mathcal{Q}_{U_{\mathrm{in}}}$ display prints $-\frac{\sqrt{3}}{2}$ instead of $-\frac{1}{2}$ on the $\lvert 0\rangle_1$ branch (both branches actually carry $-\frac{1}{2}$; see `psiIII`, `stage_III_eq`, `stage_IV_eq`).
  - **Lean counterexample**: `erratum_stage_III_counterexample` (at $g = 1 \in \mathrm{SU}(2)$, $\lvert\varphi\rangle = \lvert 0\rangle$, $F = \mathrm{concreteGateF}$) witnesses inequality against both the printed $\lvert\Psi_{\mathrm{III}}\rangle$ and the printed post-$\mathcal{Q}_{U_{\mathrm{in}}}$ state.
- **Stage IV normalization, factors of $2$, and $i$ in $XY = iZ$**: The $\lvert\Psi_{\mathrm{IV}}\rangle$ display omits the normalization factor $\frac{1}{2}$ (`psiIV`); the subsequent $H^{\otimes 2}$ and $\mathrm{CX}\&\mathrm{CY}$ displays omit the factor $2$ on the $\lvert 01\rangle$, $\lvert 10\rangle$, and $\lvert 11\rangle$ terms (`pauli_conj_diff_terms`); and the final step omits the factor $i$ in $XY = iZ$ on the $\lvert 11\rangle$ term.
  - **Lean counterexample**: `erratum_stage_IV_counterexample` at $g_Y = i Y \in \mathrm{SU}(2)$ witnesses both the factor-of-$2$ discrepancy $(Y g_Y^{-1} Y - g_Y) \neq g_Y^{-1} - X g_Y^{-1} X + Y g_Y^{-1} Y - Z g_Y^{-1} Z$ and `pauliX * pauliY ≠ pauliZ`.

## Source & Attribution

- **Title**: *Parameterized quantum comb and simpler circuits for reversing unknown qubit-unitary operations*
- **Author(s)**: Yin Mo, Lei Zhang, Yu-Ao Chen, Yingjian Liu, Tengxiang Lin, Xin Wang
- **Copyright**: Copyright © 2024 Yin Mo, Lei Zhang, Yu-Ao Chen, Yingjian Liu, Tengxiang Lin, Xin Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.03761 (`arXiv:2403.03761v2`); DOI: https://doi.org/10.1038/s41534-025-00979-1; npj Quantum Information volume 11, Article number: 32 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

This formalization covers all mathematical definitions, equations, theorems, corollaries, and proofs in `arXiv:2403.03761v2` (`main.tex`) under **standard Lean axioms**:

- **Section 2.1 (Eqs. (1)–(4), PQComb framework)**: Parameterized sequential quantum combs (`ParameterizedComb`), Hilbert–Schmidt Choi similarity and normalized process fidelity (`choiInnerSimilarity`, `processFidelity`), process-based loss (`processLoss`), comb-based loss (`combLoss`), empirical performance operators (`avgPerformanceOp`), and the exact equivalence `processLoss_eq_combLoss` (specialized unconditionally in `processLoss_choiInner_eq_combLoss` and `processLoss_fidelity_eq_combLoss`).
- **Section 2.2 (Eqs. (5)–(6), Unitary inversion performance operator)**: `unitaryInversionPerfOp`, continuity and Bochner integrability on both `U(2)` and `SU(2)`, Haar-averaged performance operators `haarInversionPerfOp` (over `TauCeti.SU2`) and `haarInversionPerfOpU2` (over `U(2)`), Monte Carlo empirical operator `empiricalInversionPerfOp`, link-product trace identities, and zero-loss optimality theorems for exact inversion combs.
- **Theorem 1 (`thm:4 3`, 4 queries, 3 ancillas)**: Formalized for **every** unitary `F ∈ U(4)` with `F |00⟩ = |0^⊥⟩` and **every** `U ∈ U(2)` in partial-trace form (`thm_4_3_partial_trace`), existential circuit form with concrete unitary witness `concreteGateF` (`thm_4_3_circuitC4_exists`), full sequential quantum-channel equivalence (`combC4_eval`), and unit Haar fidelity / zero comb loss (`combC4_haar_loss_eq_zero`, `combC4_haarU2_loss_eq_zero`), via the Appendix B stage-by-stage statevector proof (`stage_I_eq` through `stage_IV_eq` and `circuitC4Of_su2_mulVec`).
- **Corollary 2 (`coro:5 3`, 5 queries, 3 ancillas)**: Formalized both verbatim on `SU(2)` (`coro_5_3_su2`: exact ancilla reset `C_V(g)|000,ψ⟩ = |000⟩ ⊗ g⁻¹|ψ⟩`) and over all of `U(2)` with the exact global phase `(U.det)^3` (`coro_5_3_u2_phase`, `coro_5_3_circuitC5_exists`), together with full quantum-channel equivalence (`combC5_eval`) and unit Haar fidelity / zero comb loss (`combC5_haar_loss_eq_zero`, `combC5_haarU2_loss_eq_zero`).
- **Appendix A (`appendix:ansatz`, Fig. S1)**: Trainable PQComb circuit ansatzes `ansatzCircuitC4` / `ansatzCombC4` (4 queries, `fig:4 3 pqc`) and `ansatzCircuitC5` / `ansatzCombC5` (5 queries, `fig:5 3 pqc`) parameterized by `Universal3` three-qubit unitaries `W_k ∈ U(8)`, together with analytical parameter specializations `optimalParamsC4` and `optimalParamsC5` reducing them to `circuitC4Of` / `combC4Of` and `circuitC5Of` / `combC5Of`.
- **Non-theorem empirical content**: Table 1 / Figure 3 report numerical variational quantum algorithm optimization tables (`1 ≤ m ≤ 5`, gradient-descent tolerances `10^{-3}`/`10^{-6}`); those empirical simulation benchmarks are non-theorem experimental results outside the formalization scope.
- **Source discrepancies**: Minor sign, scalar-factor, register-label, and `U(2)` global-phase discrepancies in `coro:5 3` (Eq. (8)), Eq. (7) (`main.tex:301-307`), and Appendix B of `arXiv:2403.03761v2` are resolved in the formal proofs and documented with compiling counterexamples in `## Formalization Notes`.

## Architecture & Module Map

### Upstream Shared Carriers Reused

- `PaperLib.InformationTheory.QuantumChannel.Channel`, `Tensor`, `SequentialComb`, and `CombChoi`: Finite-dimensional `CStarMatrix` quantum channels, Kronecker products, partial traces, `QuantumInformation.SequentialComb`, `unitaryChainOp`, `choiOperator`, and `performanceTensor`.
- `TauCeti.LinearAlgebra.Matrix.Pauli`, `TauCeti.RepresentationTheory.SU2.Basic`, `TauCeti.Analysis.Matrix.UnitaryGroup.Basic`, and `TauCeti.RepresentationTheory.Compact.{Haar,Averaging}`: Pauli matrices, `TauCeti.SU2`, `U(2)` phase extraction, and normalized Haar probability measures.

### Paper Modules (`namespace Papers.arxiv_2403_03761`)

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2403_03761.PQCombFramework` | Eqs. (1)–(6): `ParameterizedComb`, `choiInnerSimilarity`, `processFidelity`, `processLoss`, `combLoss`, `processLoss_eq_combLoss`, `unitaryInversionPerfOp`, `haarInversionPerfOp`, `empiricalInversionPerfOp`, `demoRXComb` |
| `Papers.arxiv_2403_03761.PauliAndGates` | Pauli algebra, `SU(2)` Pauli decomposition, Eq. (S2) and corrected commutator (`main.tex:713-715`), gate library (`gateO`, `concreteGateF`, `gateG`, `gateQU`, `ctrl24X`, `ctrl34Y`, ...), `circuitC4` / `combC4`, `circuitC5` / `combC5` |
| `Papers.arxiv_2403_03761.StageVerification` | Appendix B stage vectors (`psiIn`, `psiI`, `psiII`, `psiIII`, `psiIV`, `chi23`, `psiOut`), `stage_{I..IV}_eq`, `circuitC4Of_su2_mulVec`, `circuitC4Of_su2_angle_mulVec` (corrected Eq. (7), `main.tex:301-307, 718-722`) |
| `Papers.arxiv_2403_03761.MainTheorems` | `thm_4_3_partial_trace`, `thm_4_3_circuitC4_exists`, `combC4_eval`, `combC4_haar_loss_eq_zero`, `coro_5_3_su2`, `coro_5_3_u2_phase`, `coro_5_3_circuitC5_exists`, `combC5_eval`, `combC5_haar_loss_eq_zero`, `hadamardH_inversion_witness`, and `## Formalization Notes` counterexamples |
| `Papers.arxiv_2403_03761.TrainableAnsatz` | Appendix A (`fig:4 3 pqc`, `fig:5 3 pqc`) trainable `Universal3` PQC ansatzes `ansatzCircuitC4` / `ansatzCombC4`, `ansatzCircuitC5` / `ansatzCombC5`, reductions `optimalParamsC4` / `optimalParamsC5`, and `U(2)` Haar performance operator `haarInversionPerfOpU2` |
| `Papers.arxiv_2403_03761` | Root export module |

## Verification

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2403_03761'
```
